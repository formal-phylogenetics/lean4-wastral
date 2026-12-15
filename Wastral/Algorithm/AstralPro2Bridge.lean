module

public import Wastral.Algorithm.Place
public import Phylogenetics.Tree.Splits
public import Phylogenetics.Tree.Metric
public import Phylogenetics.Hierarchy.Counts

/-!
# Theorem 3 and the final dynamic program in the vocabulary of ASTRAL-Pro 2

The formalization of ASTRAL-Pro 2 (Zhang, Mirarab 2022, *ASTRAL-Pro 2: ultrafast species tree
reconstruction from multi-copy gene family trees*) uses wASTRAL's placement search and states the
two results of this paper it needs, for any quartet weights `w : QuartetTree X → ℝ`, in the
collection's vocabulary: Theorem 3 (the placement step returns an optimal placement) and the
correctness of the final dynamic program of Algorithm S2. Its definitions are restated here word for
word, in the namespace `Wastral.AstralPro2`: the dynamic program over allowed rooted nodes
(`rootedNodes`, `IsNodeTree`, `nodeSplits`, `nodeValue`, `nodeOptimalSplits`, `nodeTrace`), the
output of `Place` (`placementNodes`, `placeBest`), the final step (`finalNodes`, `finalTree`,
`NodesIn`) and the two statements (`Theorem3`, `DynamicProgram`). Its `restrictWeight`, `place` and
`placements` are `Wastral.restrictWeight`, `Wastral.place` and `Wastral.placements`, which have the
same definitions.

`theorem3` and `dynamicProgram` prove the two statements. `isNodeTree_placementNodes_iff` is the
search space of the placement step in this vocabulary (the trees whose nodes are nodes of
placements are the placements), `nodeTrace_spec` the correctness of the recursion, and
`placeSpecies_score_eq_placeBest` relates the output of Algorithm S1 (`Wastral.placeSpecies`, which
computes the tripartition weights from the gene trees) to `placeBest`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics PhyloAstral
open scoped Classical

namespace Wastral.AstralPro2

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The recursion over allowed nodes -/

/-- The nodes of a rooted tree `R`, given by its clusters: the pairs `(U, A)` of a cluster `U` and
one of its children `A`. A binary node appears twice, once with each child. -/
def rootedNodes (R : Finset (Finset X)) : Finset (Finset X × Finset X) :=
  R.biUnion fun U => (childClusters R U).image fun A => (U, A)

/-- `R` is a binary rooted tree on the taxa `C`, given by its clusters, whose nodes all lie in the
set of nodes `𝒩`. -/
inductive IsNodeTree (𝒩 : Finset (Finset X × Finset X)) : Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsNodeTree 𝒩 {x} {{x}}
  | node {A B : Finset X} {RA RB : Finset (Finset X)} (hA : (A ∪ B, A) ∈ 𝒩) (hB : (A ∪ B, B) ∈ 𝒩)
      (hAB : Disjoint A B) (hRA : IsNodeTree 𝒩 A RA) (hRB : IsNodeTree 𝒩 B RB) :
      IsNodeTree 𝒩 (A ∪ B) (insert (A ∪ B) (RA ∪ RB))

/-- The allowed splits of `C`: the nonempty `A ⊂ C` such that `(C, A)` and `(C, C \ A)` are nodes of
`𝒩`. -/
def nodeSplits (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) : Finset (Finset X) :=
  (univ : Finset (Finset X)).filter fun A => A.Nonempty ∧ A ⊂ C ∧ (C, A) ∈ 𝒩 ∧ (C, C \ A) ∈ 𝒩

theorem card_lt_of_mem_nodeSplits {𝒩 : Finset (Finset X × Finset X)} {C A : Finset X}
    (h : A ∈ nodeSplits 𝒩 C) : A.card < C.card :=
  card_lt_card (mem_filter.1 h).2.2.1

theorem card_sdiff_lt_of_mem_nodeSplits {𝒩 : Finset (Finset X × Finset X)} {C A : Finset X}
    (h : A ∈ nodeSplits 𝒩 C) : (C \ A).card < C.card := by
  obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 h
  exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The recursion of `OptimalTreeDP` (Supplementary Algorithm S2), that of ASTRAL over the allowed
nodes: `V(C) = max {V(A) + V(C \ A) + W(A|C \ A|Cᶜ)}` over the allowed splits of `C`, with
`V({x}) = 0`. The value `⊥` means that `C` has no binary tree with nodes in `𝒩`. -/
def nodeValue (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    WithBot ℝ :=
  if C.card = 1 then 0 else
    (nodeSplits 𝒩 C).attach.sup fun A =>
      nodeValue w 𝒩 A.1 + nodeValue w 𝒩 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_nodeSplits A.2
  · exact card_sdiff_lt_of_mem_nodeSplits A.2

/-- The allowed splits of `C` attaining the maximum in the recursion. -/
def nodeOptimalSplits (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    (C : Finset X) : Finset (Finset X) :=
  (nodeSplits 𝒩 C).filter fun A =>
    nodeValue w 𝒩 C = nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking (`DPTree` of Supplementary Algorithm S2), with an arbitrary choice among the
optimal splits. On a `C` of value `⊥` the result means nothing. -/
def nodeTrace (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) (C : Finset X) :
    Finset (Finset X) :=
  if h : (nodeOptimalSplits w 𝒩 C).Nonempty then
    insert C (nodeTrace w 𝒩 h.choose ∪ nodeTrace w 𝒩 (C \ h.choose))
  else {C}
termination_by C.card
decreasing_by
  · exact card_lt_of_mem_nodeSplits (mem_filter.1 h.choose_spec).1
  · exact card_sdiff_lt_of_mem_nodeSplits (mem_filter.1 h.choose_spec).1

/-! ### Placement (Supplementary Algorithm S1) -/

/-- The nodes of all the placements of `i` on `R`: the tripartitions whose weights `Place`
computes. -/
def placementNodes (R : Finset (Finset X)) (i : X) : Finset (Finset X × Finset X) :=
  (placements R i).biUnion rootedNodes

/-- The output `O` of `Place` (Supplementary Algorithm S1): the dynamic program over the nodes of
all placements of `i` on the tree `R` on the species `C`, for the weights `w` restricted to the
quartets on `insert i C`. -/
def placeBest (w : QuartetTree X → ℝ) (R : Finset (Finset X)) (C : Finset X) (i : X) :
    Finset (Finset X) :=
  nodeTrace (restrictWeight (insert i C) w) (placementNodes R i) (insert i C)

/-- The statement of **Theorem 3** (`wastral:thm:3`) of Zhang, Mirarab 2022, for any quartet
weights: for a binary rooted tree `R` on the species `C` and a species `i ∉ C`, the output of
`Place` is one of the placements of `i` on `R`, and its score, for the weights restricted to
`insert i C`, is the largest among the placements. -/
def Theorem3 (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (w : QuartetTree X → ℝ) (𝒞 : Finset (Finset X)) (C : Finset X) (R : Finset (Finset X))
    (i : X), IsBinaryClusterTree 𝒞 C R → i ∉ C →
      placeBest w R C i ∈ placements R i ∧
        ∀ P ∈ placements R i, quartetSupport (restrictWeight (insert i C) w) P ≤
          quartetSupport (restrictWeight (insert i C) w) (placeBest w R C i)

/-! ### The final dynamic program (Supplementary Algorithm S2) -/

/-- The search space of the final step: the nodes of the greedy trees `T j`, each rooted at the
pendant edge of the taxon `x₀`. -/
def finalNodes (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) : Finset (Finset X × Finset X) :=
  univ.biUnion fun j => rootedNodes (rootedAt (T j) x₀)

/-- The output of the final step: the unrooted tree of the tree that the dynamic program over the
nodes of the greedy trees returns. -/
def finalTree (w : QuartetTree X → ℝ) (x₀ : X) {r : ℕ} (T : Fin r → Finset (Finset X)) :
    Finset (Finset X) :=
  unroot (nodeTrace w (finalNodes x₀ T) univ)

/-- Each internal node of `T'` is an internal node of one of the trees `T j`. -/
def NodesIn {r : ℕ} (T : Fin r → Finset (Finset X)) (T' : Finset (Finset X)) : Prop :=
  ∀ P, IsVertexPartition T' P → ∃ j, IsVertexPartition (T j) P

/-- The statement of the correctness of the final dynamic program (`wastral:dp`; Zhang, Mirarab
2022, "Dynamic Programming": "The DP step computes an optimal species tree restricted to the
tripartitions of `W*`"), for any quartet weights: for at least one greedy tree, all binary, the
output is a binary tree, each of its internal nodes is an internal node of a greedy tree, and no
binary tree with that property has a larger quartet score. -/
def DynamicProgram (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  ∀ (w : QuartetTree X → ℝ) (x₀ : X) (r : ℕ) (T : Fin r → Finset (Finset X)), 0 < r →
    (∀ j, IsBinaryTree (T j)) →
      IsBinaryTree (finalTree w x₀ T) ∧ NodesIn T (finalTree w x₀ T) ∧
        ∀ T', IsBinaryTree T' → NodesIn T T' →
          quartetSupport w T' ≤ quartetSupport w (finalTree w x₀ T)

/-! ### Trees over allowed nodes -/

/-- The nodes of a tree are its clusters with one of their children. -/
theorem mem_rootedNodes {R : Finset (Finset X)} {U A : Finset X} :
    (U, A) ∈ rootedNodes R ↔ U ∈ R ∧ A ∈ childClusters R U := by
  unfold rootedNodes
  simp only [mem_biUnion, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨U', hU', A', hA', rfl, rfl⟩
    exact ⟨hU', hA'⟩
  · rintro ⟨hU, hA⟩
    exact ⟨U, hU, A, hA, rfl, rfl⟩

/-- A tree over allowed nodes is a binary tree on its taxa. -/
theorem IsNodeTree.isBinaryClusterTree {𝒩 : Finset (Finset X × Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsNodeTree 𝒩 C R) : IsBinaryClusterTree univ C R := by
  induction h with
  | leaf x => exact .leaf x
  | node _ _ hAB _ _ ihA ihB => exact .node (mem_univ _) (mem_univ _) hAB ihA ihB

omit [Fintype X] in
/-- Trees over allowed nodes are trees over any larger set of nodes. -/
theorem IsNodeTree.mono {𝒩 𝒩' : Finset (Finset X × Finset X)} (h𝒩 : 𝒩 ⊆ 𝒩') {C : Finset X}
    {R : Finset (Finset X)} (h : IsNodeTree 𝒩 C R) : IsNodeTree 𝒩' C R := by
  induction h with
  | leaf x => exact .leaf x
  | node hA hB hAB _ _ ihA ihB => exact .node (h𝒩 hA) (h𝒩 hB) hAB ihA ihB

/-- The nodes of a tree over allowed nodes are allowed. -/
theorem IsNodeTree.mem_of_mem_childClusters {𝒩 : Finset (Finset X × Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsNodeTree 𝒩 C R) :
    ∀ U ∈ R, ∀ A ∈ childClusters R U, (U, A) ∈ 𝒩 := by
  induction h with
  | leaf x =>
    intro U hU A hA
    rw [mem_singleton] at hU
    rw [hU, childClusters_singleton_eq_empty (fun V hV => by
      rw [mem_singleton] at hV; rw [hV]; exact singleton_nonempty x)] at hA
    simp at hA
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    intro U hU A' hA'
    have hQ := (IsNodeTree.node hA hB hAB hRA hRB).isBinaryClusterTree
    have hQA := hRA.isBinaryClusterTree
    have hQB := hRB.isBinaryClusterTree
    have hsubA : RA ⊆ insert (A ∪ B) (RA ∪ RB) :=
      fun V hV => mem_insert_of_mem (mem_union_left _ hV)
    have hsubB : RB ⊆ insert (A ∪ B) (RA ∪ RB) :=
      fun V hV => mem_insert_of_mem (mem_union_right _ hV)
    rcases mem_insert.1 hU with rfl | hU
    · rw [childClusters_eq_pair_of_laminar hQ.laminar hQ.nonempty (hsubA hQA.self_mem)
        (hsubB hQB.self_mem) hAB, mem_insert, mem_singleton] at hA'
      rcases hA' with rfl | rfl
      · exact hA
      · exact hB
    · rcases mem_union.1 hU with hU | hU
      · rw [IsBinaryClusterTree.childClusters_eq_of_subset hQA hsubA hQ.laminar hQ.nonempty hU]
          at hA'
        exact ihA U hU A' hA'
      · rw [IsBinaryClusterTree.childClusters_eq_of_subset hQB hsubB hQ.laminar hQ.nonempty hU]
          at hA'
        exact ihB U hU A' hA'

/-- A binary tree is a tree over its own nodes. -/
theorem IsBinaryClusterTree.isNodeTree_rootedNodes {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} (h : IsBinaryClusterTree 𝒞 C R) : IsNodeTree (rootedNodes R) C R := by
  have key : ∀ {R' : Finset (Finset X)}, R ⊆ R' →
      (∀ U ∈ R', ∀ V ∈ R', U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) → (∀ U ∈ R', U.Nonempty) →
      IsNodeTree (rootedNodes R') C R := by
    induction h with
    | leaf x => exact fun _ _ _ => .leaf x
    | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
      intro R' hsub hlam hne
      have hsubA : RA ⊆ R' := fun V hV => hsub (mem_insert_of_mem (mem_union_left _ hV))
      have hsubB : RB ⊆ R' := fun V hV => hsub (mem_insert_of_mem (mem_union_right _ hV))
      have hch := childClusters_eq_pair_of_laminar hlam hne (hsubA hRA.self_mem)
        (hsubB hRB.self_mem) hAB
      have hAB' : A ∪ B ∈ R' := hsub (mem_insert_self _ _)
      exact .node (mem_rootedNodes.2 ⟨hAB', by rw [hch]; simp⟩)
        (mem_rootedNodes.2 ⟨hAB', by rw [hch]; simp⟩) hAB (ihA hsubA hlam hne)
        (ihB hsubB hlam hne)
  exact key Subset.rfl h.laminar h.nonempty

/-- The value of a singleton is `0`. -/
theorem nodeValue_of_card_eq_one (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    {C : Finset X} (h : C.card = 1) : nodeValue w 𝒩 C = 0 := by
  rw [nodeValue, ite_eq_left h]

/-- The value of `C` with `|C| ≠ 1`, as a supremum over the allowed splits. -/
theorem nodeValue_of_card_ne_one (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    {C : Finset X} (h : C.card ≠ 1) :
    nodeValue w 𝒩 C = (nodeSplits 𝒩 C).sup fun A =>
      nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
        ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ) := by
  rw [nodeValue, ite_eq_right h]
  exact sup_attach (nodeSplits 𝒩 C) fun A =>
    nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- The weight of a tree over allowed nodes is at most the value of the recursion. -/
theorem IsNodeTree.coe_treeWeight_le (w : QuartetTree X → ℝ) {𝒩 : Finset (Finset X × Finset X)}
    {C : Finset X} {R : Finset (Finset X)} (h : IsNodeTree 𝒩 C R) :
    ((treeWeight w R : ℝ) : WithBot ℝ) ≤ nodeValue w 𝒩 C := by
  induction h with
  | leaf x =>
    rw [IsBinaryClusterTree.treeWeight_leaf, nodeValue_of_card_eq_one w 𝒩 (card_singleton x)]
    exact le_rfl
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    have hAne := hRA.isBinaryClusterTree.nonempty A hRA.isBinaryClusterTree.self_mem
    have hBne := hRB.isBinaryClusterTree.nonempty B hRB.isBinaryClusterTree.self_mem
    have hcard : (A ∪ B).card ≠ 1 := by
      rw [card_union_of_disjoint hAB]
      have h1 := card_pos.2 hAne
      have h2 := card_pos.2 hBne
      omega
    have hAT : A ⊂ A ∪ B := by
      obtain ⟨x, hx⟩ := hBne
      exact (ssubset_iff_of_subset subset_union_left).2
        ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    have hmem : A ∈ nodeSplits 𝒩 (A ∪ B) :=
      mem_filter.2 ⟨mem_univ _, hAne, hAT, hA, by rwa [hsd]⟩
    rw [IsBinaryClusterTree.treeWeight_node w hRA.isBinaryClusterTree hRB.isBinaryClusterTree hAB,
      nodeValue_of_card_ne_one w 𝒩 hcard]
    refine le_trans ?_ (le_sup hmem)
    simp only [hsd]
    rw [WithBot.coe_add, WithBot.coe_add]
    exact add_le_add (add_le_add ihA ihB) le_rfl

/-- Backtracking from a feasible `C` gives a tree over allowed nodes whose weight is the value of
the recursion. -/
theorem nodeTrace_spec_of_ne_bot (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X))
    {C : Finset X} (hC : nodeValue w 𝒩 C ≠ ⊥) :
    IsNodeTree 𝒩 C (nodeTrace w 𝒩 C) ∧
      nodeValue w 𝒩 C = ((treeWeight w (nodeTrace w 𝒩 C) : ℝ) : WithBot ℝ) := by
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : C.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
      have hemp : ¬ (nodeOptimalSplits w 𝒩 {x}).Nonempty := by
        rintro ⟨A, hA⟩
        obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 (mem_filter.1 hA).1
        have h1' := card_lt_card hAC
        have h2' := card_pos.2 hne
        rw [card_singleton] at h1'
        omega
      rw [nodeTrace, dite_eq_right hemp, nodeValue_of_card_eq_one w 𝒩 (card_singleton x),
        IsBinaryClusterTree.treeWeight_leaf]
      exact ⟨.leaf x, rfl⟩
    · have hsup := nodeValue_of_card_ne_one w 𝒩 h1
      have hne : (nodeSplits 𝒩 C).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty] at he
        rw [he, sup_empty] at hsup
        exact hC hsup
      obtain ⟨A₀, hA₀, hval₀⟩ := exists_mem_eq_sup (nodeSplits 𝒩 C) hne fun A =>
        nodeValue w 𝒩 A + nodeValue w 𝒩 (C \ A) +
          ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)
      have hopt : (nodeOptimalSplits w 𝒩 C).Nonempty :=
        ⟨A₀, mem_filter.2 ⟨hA₀, hsup.trans hval₀⟩⟩
      rw [nodeTrace, dite_eq_left hopt]
      have hA := hopt.choose_spec
      generalize hopt.choose = A at hA
      obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
      obtain ⟨-, -, hAC, hCA, hCCA⟩ := mem_filter.1 hsplit
      rw [hval] at hC
      have hbot : nodeValue w 𝒩 A ≠ ⊥ ∧ nodeValue w 𝒩 (C \ A) ≠ ⊥ := by
        constructor
        · intro hb
          exact hC (by rw [hb]; simp)
        · intro hb
          exact hC (by rw [hb]; simp)
      obtain ⟨h₁, v₁⟩ := ih _ (hn ▸ card_lt_of_mem_nodeSplits hsplit) hbot.1 rfl
      obtain ⟨h₂, v₂⟩ := ih _ (hn ▸ card_sdiff_lt_of_mem_nodeSplits hsplit) hbot.2 rfl
      have hCe : A ∪ (C \ A) = C := union_sdiff_of_subset hAC.subset
      have htree := IsNodeTree.node (hCe.symm ▸ hCA) (hCe.symm ▸ hCCA) disjoint_sdiff h₁ h₂
      have hw := IsBinaryClusterTree.treeWeight_node w h₁.isBinaryClusterTree
        h₂.isBinaryClusterTree disjoint_sdiff
      rw [hCe] at htree hw
      refine ⟨htree, ?_⟩
      rw [hval, v₁, v₂, hw, WithBot.coe_add, WithBot.coe_add]


/-! ### The placements as trees over allowed nodes -/

/-- The table with an entry `0` at each tripartition of `placeEntries`. -/
def placeTable (R : Finset (Finset X)) (C : Finset X) (i : X) : Table X :=
  fun t => if t ∈ placeEntries R C {i} then some 0 else none

/-- The entries of `placeTable` are those of `placeEntries`. -/
theorem placeTable_isSome_iff (R : Finset (Finset X)) (C : Finset X) (i : X) (t : Tripartition X) :
    (placeTable R C i t).isSome ↔ t ∈ placeEntries R C {i} := by
  unfold placeTable
  split_ifs with h <;> simp [h]

/-- A tree of the search space of a table is a tree over its own nodes. -/
theorem IsTableTree.isNodeTree {W : Table X} {L D : Finset X} {Q : Finset (Finset X)} {v : ℝ}
    (h : IsTableTree W L D Q v) {𝒩 : Finset (Finset X × Finset X)} (h𝒩 : rootedNodes Q ⊆ 𝒩) :
    IsNodeTree 𝒩 D Q :=
  (IsBinaryClusterTree.isNodeTree_rootedNodes h.isBinaryClusterTree).mono h𝒩

/-- A tree over the nodes of the placements is a tree of the search space of `placeTable`. -/
theorem IsNodeTree.isTableTree_placeTable {R : Finset (Finset X)} {C : Finset X} {i : X}
    (hR : IsBinaryClusterTree univ C R) (hi : i ∉ C) {D : Finset X} {Q : Finset (Finset X)}
    (h : IsNodeTree (placementNodes R i) D Q) :
    ∃ v, IsTableTree (placeTable R C i) (C ∪ {i}) D Q v := by
  induction h with
  | leaf x => exact ⟨0, .leaf x⟩
  | @node A B RA RB hA hB hAB hRA hRB ihA ihB =>
    obtain ⟨vA, hTA⟩ := ihA
    obtain ⟨vB, hTB⟩ := ihB
    have hAne := hRA.isBinaryClusterTree.nonempty A hRA.isBinaryClusterTree.self_mem
    have hBne := hRB.isBinaryClusterTree.nonempty B hRB.isBinaryClusterTree.self_mem
    obtain ⟨P, hP, hAP⟩ := mem_biUnion.1 hA
    obtain ⟨hU, hAch⟩ := mem_rootedNodes.1 hAP
    obtain ⟨v, hT⟩ := isTableTree_of_mem_placements hR hi
      (fun t ht => (placeTable_isSome_iff R C i t).2 ht) hP
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    rcases hT.isSome_of_mem_childClusters _ hU A hAch with h | h
    · rw [hsd] at h
      exact IsTableTree.node_of hAne hBne hAB rfl h hTA hTB
    · rw [hsd] at h
      obtain ⟨v', h'⟩ := IsTableTree.node_of hBne hAne hAB.symm (union_comm B A) h hTB hTA
      rw [union_comm RB RA] at h'
      exact ⟨v', h'⟩

/-! ### Rootings at a taxon -/

/-- The rooting of a binary tree on at least two taxa at a taxon is a binary cluster tree on all the
taxa. -/
theorem isBinaryClusterTree_rootedAt {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hX : 2 ≤ Fintype.card X) (x₀ : X) : IsBinaryClusterTree univ univ (rootedAt T x₀) := by
  obtain ⟨G, hG, rfl⟩ := isBinaryTree_iff.1 hT
  have hx : {x₀} ∈ unroot G := mem_unroot.2 (Or.inl ⟨hG.1.2.1 x₀, fun h => by
    have := congrArg card h
    rw [card_singleton, card_univ] at this
    omega⟩)
  have hb := (counts_reroot_spec hG hX hx).1
  have he : rootedAt (unroot G) x₀ = counts_reroot (unroot G) {x₀} := by
    ext C
    rw [mem_rootedAt, counts_mem_reroot]
    constructor
    · rintro (rfl | rfl | ⟨hC, hxC⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, Or.inl Subset.rfl⟩
      · refine Or.inr ⟨hC, Or.inr fun y hy => mem_compl.2 fun h => hxC ?_⟩
        rw [mem_singleton] at h
        exact h ▸ hy
    · rintro (rfl | ⟨hC, hsub | hsub⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ((subset_singleton_iff.1 hsub).resolve_left
          (counts_nonempty_of_mem_unroot hG.1 hC).1.ne_empty))
      · exact Or.inr (Or.inr ⟨hC, fun h => mem_compl.1 (hsub h) (mem_singleton_self x₀)⟩)
  rw [he]
  obtain ⟨hH, hbin⟩ := isBinaryHierarchy_iff_card_childClusters.1 hb
  exact .of_isHierarchy hH hbin fun _ _ _ => mem_univ _

/-- The children of the root of a rooting at `x₀`: `{x₀}` and its complement. -/
theorem childClusters_rootedAt_univ {T : Finset (Finset X)} (hT : IsSplitFamily T) (x₀ : X) :
    childClusters (rootedAt T x₀) univ = {{x₀}, {x₀}ᶜ} :=
  (rootedAt_isHierarchy hT x₀).childClusters_eq_pair (mem_rootedAt.2 (Or.inr (Or.inl rfl)))
    (mem_rootedAt.2 (Or.inr (Or.inr ⟨hT.compl_mem _ (hT.singleton_mem x₀), by simp⟩)))
    disjoint_compl_right (union_compl _)

/-- When the root has the children `{x₀}` and `{x₀}ᶜ`, each vertex of the unrooted tree is
`Uᶜ | A | A'` for a cluster `U ∌ x₀` with children `A`, `A'`. -/
theorem eq_insert_childClusters_of_isVertexPartition {R : Finset (Finset X)} {x₀ : X}
    (hR : IsBinaryClusterTree univ univ R) (hroot : childClusters R univ = {{x₀}, {x₀}ᶜ})
    {P : Finset (Finset X)} (hP : IsVertexPartition (unroot R) P) :
    ∃ U ∈ R, U ≠ univ ∧ 2 ≤ U.card ∧ x₀ ∉ U ∧ P = insert Uᶜ (childClusters R U) := by
  have hx₀R : {x₀} ∈ R :=
    (mem_childClusters.1 (by rw [hroot]; simp : {x₀} ∈ childClusters R univ)).1
  have hx₀cR : {x₀}ᶜ ∈ R :=
    (mem_childClusters.1 (by rw [hroot]; simp : {x₀}ᶜ ∈ childClusters R univ)).1
  -- the clusters containing `x₀` are `univ` and `{x₀}`
  have hF2 : ∀ V ∈ R, x₀ ∈ V → V = univ ∨ V = {x₀} := by
    intro V hV hxV
    by_cases hVu : V = univ
    · exact Or.inl hVu
    right
    have hs : V ⊂ {x₀} ∪ {x₀}ᶜ := by
      rw [union_compl]
      exact ssubset_univ_iff.2 hVu
    rcases subset_or_subset_of_ssubset_union hR.laminar hx₀R hx₀cR hV disjoint_compl_right hs
      with h | h
    · exact Subset.antisymm h (singleton_subset_iff.2 hxV)
    · exact absurd (h hxV) (by simp)
  -- the sides avoiding `x₀` are clusters
  have hF3 : ∀ B ∈ unroot R, x₀ ∉ B → B ∈ R := by
    intro B hB hxB
    rcases mem_unroot.1 hB with ⟨h, -⟩ | ⟨h, hne⟩
    · exact h
    · rcases hF2 _ h (mem_compl.2 hxB) with h' | h'
      · exact absurd h' hne
      · rw [← compl_compl B, h']
        exact hx₀cR
  have hnonempty : ∀ B ∈ P, B.Nonempty := by
    intro B hB
    rcases mem_unroot.1 (hP.mem B hB) with ⟨h, -⟩ | ⟨-, hne⟩
    · exact hR.nonempty B h
    · exact (compl_ne_univ_iff_nonempty B).1 hne
  have heq : ∀ B ∈ P, ∀ B' ∈ P, ∀ x, x ∈ B → x ∈ B' → B = B' := by
    intro B hB B' hB' x hx hx'
    by_contra hne
    exact disjoint_left.1 (hP.pairwiseDisjoint B hB B' hB' hne) hx hx'
  obtain ⟨B₀, hB₀, hxB₀⟩ := hP.exists_mem_block x₀
  set U := B₀ᶜ with hU_def
  have hxU : x₀ ∉ U := by simp [hU_def, hxB₀]
  have hUR : U ∈ R := hF3 U (compl_mem_unroot.2 (hP.mem B₀ hB₀)) hxU
  have hUu : U ≠ univ := fun h => hxU (h ▸ mem_univ x₀)
  have hinU : ∀ B ∈ P, B ≠ B₀ → B ⊆ U := fun B hB hne x hx =>
    mem_compl.2 fun hx' => hne (heq B hB B₀ hB₀ x hx hx')
  -- two blocks other than `B₀`
  have h2 : 2 ≤ (P.erase B₀).card := by
    have := hP.three_le
    rw [card_erase_of_mem hB₀]
    omega
  obtain ⟨B₁, hB₁, B₂, hB₂, h12⟩ := one_lt_card.1 h2
  obtain ⟨hB₁0, hB₁P⟩ := mem_erase.1 hB₁
  obtain ⟨hB₂0, hB₂P⟩ := mem_erase.1 hB₂
  have hUc : 2 ≤ U.card := by
    have hd : Disjoint B₁ B₂ := hP.pairwiseDisjoint B₁ hB₁P B₂ hB₂P h12
    have := card_le_card (union_subset (hinU B₁ hB₁P hB₁0) (hinU B₂ hB₂P hB₂0))
    rw [card_union_of_disjoint hd] at this
    have := card_pos.2 (hnonempty B₁ hB₁P)
    have := card_pos.2 (hnonempty B₂ hB₂P)
    omega
  obtain ⟨A, hA, A', hA', hAA', hU⟩ := IsBinaryClusterTree.exists_split hR U hUR hUc
  have hch := childClusters_eq_pair_of_laminar hR.laminar hR.nonempty hA hA' hAA'
  rw [hU] at hch
  -- each child of `U` is a block
  have key : ∀ A A', A ∈ R → A' ∈ R → Disjoint A A' → A ∪ A' = U → A ∈ P := by
    intro A A' hA hA' hAA' hU
    have hAne := hR.nonempty A hA
    have hA'ne := hR.nonempty A' hA'
    have hAU : A ⊂ U := by
      rw [← hU]
      obtain ⟨y, hy⟩ := hA'ne
      exact (ssubset_iff_of_subset subset_union_left).2
        ⟨y, mem_union_right _ hy, fun h => disjoint_left.1 hAA' h hy⟩
    have hAu : A ≠ univ := fun h => hUu (Subset.antisymm (subset_univ U) (h ▸ hAU.subset))
    rcases hP.edge_in_block A (mem_unroot.2 (Or.inl ⟨hA, hAu⟩)) with ⟨B, hB, hAB⟩ | ⟨B, hB, hAB⟩
    · obtain ⟨y, hy⟩ := hAne
      have hBB₀ : B ≠ B₀ := by
        rintro rfl
        exact mem_compl.1 (hAU.subset hy) (hAB hy)
      have hBU := hinU B hB hBB₀
      have hBR : B ∈ R := hF3 B (hP.mem B hB) fun h => hxU (hBU h)
      have hBne : B ≠ U := by
        intro hBU'
        obtain ⟨B₃, hB₃, hB₃ne⟩ : ∃ B₃ ∈ P, B₃ ≠ B₀ ∧ B₃ ≠ B := by
          by_cases h1 : B₁ = B
          · exact ⟨B₂, hB₂P, hB₂0, fun h => h12 (h1.trans h.symm)⟩
          · exact ⟨B₁, hB₁P, hB₁0, h1⟩
        obtain ⟨z, hz⟩ := hnonempty B₃ hB₃
        have hzB : z ∈ B := hBU' ▸ hinU B₃ hB₃ hB₃ne.1 hz
        exact hB₃ne.2 (heq B₃ hB₃ B hB z hz hzB)
      have hBs : B ⊂ A ∪ A' := by
        rw [hU]
        exact ssubset_of_subset_of_ne hBU hBne
      rcases subset_or_subset_of_ssubset_union hR.laminar hA hA' hBR hAA' hBs with h | h
      · exact (Subset.antisymm h hAB) ▸ hB
      · exact absurd (h (hAB hy)) (disjoint_left.1 hAA' hy)
    · have hxA : x₀ ∈ Aᶜ := mem_compl.2 fun h => hxU (hAU.subset h)
      have hBB₀ : B = B₀ := heq B hB B₀ hB₀ x₀ (hAB hxA) hxB₀
      subst hBB₀
      exfalso
      have : U ⊆ A := by
        intro y hy
        by_contra hyA
        exact mem_compl.1 hy (hAB (mem_compl.2 hyA))
      exact not_subset_of_ssubset hAU this
  have hAP := key A A' hA hA' hAA' hU
  have hA'P := key A' A hA' hA hAA'.symm ((union_comm _ _).trans hU)
  refine ⟨U, hUR, hUu, hUc, hxU, ?_⟩
  rw [hch, hU_def, compl_compl]
  ext B
  simp only [mem_insert, mem_singleton]
  constructor
  · intro hB
    obtain ⟨y, hy⟩ := hnonempty B hB
    by_cases hyB₀ : y ∈ B₀
    · exact Or.inl (heq B hB B₀ hB₀ y hy hyB₀)
    · have hyU : y ∈ A ∪ A' := by rw [hU]; exact mem_compl.2 hyB₀
      rcases mem_union.1 hyU with h | h
      · exact Or.inr (Or.inl (heq B hB A hAP y hy h))
      · exact Or.inr (Or.inr (heq B hB A' hA'P y hy h))
  · rintro (rfl | rfl | rfl)
    · exact hB₀
    · exact hAP
    · exact hA'P

/-! ### The statements proved -/

/-- **The search space of the placement step** (in the vocabulary of ASTRAL-Pro 2): for a binary
rooted tree `R` on `C` and `i ∉ C`, the binary trees on `insert i C` all of whose nodes are nodes of
placements of `i` are exactly the placements. -/
theorem isNodeTree_placementNodes_iff {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} {i : X} (hR : IsBinaryClusterTree 𝒞 C R) (hi : i ∉ C)
    (P : Finset (Finset X)) :
    IsNodeTree (placementNodes R i) (insert i C) P ↔ P ∈ placements R i := by
  have hR' := isBinaryClusterTree_univ hR
  have hL : insert i C = C ∪ {i} := (union_singleton_eq_insert (i := i) C).symm
  constructor
  · intro h
    obtain ⟨v, hT⟩ := IsNodeTree.isTableTree_placeTable hR' hi h
    rw [hL] at hT
    exact mem_placements_of_isTableTree hR' hi
      (fun t ht => (placeTable_isSome_iff R C i t).1 ht) hT
  · intro hP
    obtain ⟨v, hT⟩ := isTableTree_of_mem_placements hR' hi
      (fun t ht => (placeTable_isSome_iff R C i t).2 ht) hP
    rw [← hL] at hT
    exact IsTableTree.isNodeTree hT fun n hn => mem_biUnion.2 ⟨P, hP, hn⟩

/-- **Correctness of the recursion over allowed nodes** (`dp:correct`): when `C` has a binary tree
with nodes in `𝒩`, backtracking returns one, and it maximizes `treeWeight` (the sum of the
tripartition weights of the nodes) among them. -/
theorem nodeTrace_spec (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) {C : Finset X}
    (h : ∃ R, IsNodeTree 𝒩 C R) :
    IsNodeTree 𝒩 C (nodeTrace w 𝒩 C) ∧
      ∀ R, IsNodeTree 𝒩 C R → treeWeight w R ≤ treeWeight w (nodeTrace w 𝒩 C) := by
  obtain ⟨R₀, hR₀⟩ := h
  have hne : nodeValue w 𝒩 C ≠ ⊥ := by
    intro hb
    have := hR₀.coe_treeWeight_le w
    rw [hb, le_bot_iff] at this
    exact WithBot.coe_ne_bot this
  obtain ⟨hT, hval⟩ := nodeTrace_spec_of_ne_bot w 𝒩 hne
  refine ⟨hT, fun R hR => ?_⟩
  have := hR.coe_treeWeight_le w
  rw [hval] at this
  exact_mod_cast this

/-- **Theorem 3** (`thm:3`) in the vocabulary of ASTRAL-Pro 2. -/
theorem theorem3 : Theorem3 X := by
  intro w 𝒞 C R i hR hi
  have hne : ∃ P, IsNodeTree (placementNodes R i) (insert i C) P :=
    ⟨place R C i, (isNodeTree_placementNodes_iff hR hi _).2 (mem_image.2 ⟨C, hR.self_mem, rfl⟩)⟩
  obtain ⟨hT, hmax⟩ := nodeTrace_spec (restrictWeight (insert i C) w) (placementNodes R i) hne
  refine ⟨(isNodeTree_placementNodes_iff hR hi _).1 hT, fun P hP => ?_⟩
  have hP' := (isNodeTree_placementNodes_iff hR hi P).2 hP
  have h1 := two_mul_quartetSupport_restrictWeight w hP'.isBinaryClusterTree
  have h2 := two_mul_quartetSupport_restrictWeight w hT.isBinaryClusterTree
  have h3 := hmax P hP'
  unfold placeBest
  linarith

/-- **Correctness of the final dynamic program** (`dp:correct`) in the vocabulary of ASTRAL-Pro 2:
the dynamic program of the main text ("each internal node of the output is constrained to be in at
least one of the `r` greedy trees"), over the nodes of the greedy trees rooted at a taxon `x₀`.
Algorithm S2, line 9, runs it over the tables that each round collects (`naivePlacement`), whose
domains contain these nodes. -/
theorem dynamicProgram : DynamicProgram X := by
  intro w x₀ r T hr hT
  have hunr : ∀ {T' : Finset (Finset X)}, IsBinaryTree T' → IsUnrootedTree T' :=
    fun ⟨H, hH, he, _⟩ => ⟨H, hH, he⟩
  by_cases hX : Fintype.card X < 2
  · have huniv : (univ : Finset X) = {x₀} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_univ x₀, fun y _ => ?_⟩
      exact Fintype.card_le_one_iff.1 (by omega) y x₀
    have hne : ∃ R, IsNodeTree (finalNodes x₀ T) univ R := ⟨{{x₀}}, by rw [huniv]; exact .leaf x₀⟩
    obtain ⟨hTr, -⟩ := nodeTrace_spec w (finalNodes x₀ T) hne
    have hbin := hTr.isBinaryClusterTree.isBinaryTree_unroot
    have hempty : finalTree w x₀ T = ∅ := TreeMetric.eq_empty_of_card_lt_two hX (hunr hbin)
    refine ⟨hbin, fun P hP => ?_, fun T' hT' _ => ?_⟩
    · exfalso
      rw [hempty] at hP
      obtain ⟨B, hB⟩ := card_pos.1 (by have := hP.three_le; omega : 0 < P.card)
      exact absurd (hP.mem B hB) (notMem_empty B)
    · rw [TreeMetric.eq_empty_of_card_lt_two hX (hunr hT'), hempty]
  rw [not_lt] at hX
  have hsplit : ∀ {T' : Finset (Finset X)}, IsBinaryTree T' → IsSplitFamily T' :=
    fun h => (hunr h).isSplitFamily hX
  set 𝒩 := finalNodes x₀ T with h𝒩
  have hsub₀ : rootedNodes (rootedAt (T ⟨0, hr⟩) x₀) ⊆ 𝒩 :=
    fun n hn => mem_biUnion.2 ⟨⟨0, hr⟩, mem_univ _, hn⟩
  have hne : ∃ R, IsNodeTree 𝒩 univ R :=
    ⟨_, (IsBinaryClusterTree.isNodeTree_rootedNodes
      (isBinaryClusterTree_rootedAt (hT ⟨0, hr⟩) hX x₀)).mono hsub₀⟩
  obtain ⟨hTr, hmax⟩ := nodeTrace_spec w 𝒩 hne
  set Rf := nodeTrace w 𝒩 univ with hRf_def
  have hRf := hTr.isBinaryClusterTree
  have hft : finalTree w x₀ T = unroot Rf := rfl
  rw [hft]
  refine ⟨hRf.isBinaryTree_unroot, fun P hP => ?_, fun T' hT' hN => ?_⟩
  · -- each vertex of the output is a vertex of a greedy tree
    have hroot : childClusters Rf univ = {{x₀}, {x₀}ᶜ} := by
      obtain ⟨B, hB, D, hD, hBD, hBDu⟩ := IsBinaryClusterTree.exists_split hRf univ hRf.self_mem
        (by rw [card_univ]; exact hX)
      have hch := childClusters_eq_pair_of_laminar hRf.laminar hRf.nonempty hB hD hBD
      rw [hBDu] at hch
      have hBn : (univ, B) ∈ 𝒩 :=
        hTr.mem_of_mem_childClusters univ hRf.self_mem B (by rw [hch]; simp)
      obtain ⟨j, -, hj⟩ := mem_biUnion.1 hBn
      obtain ⟨-, hBj⟩ := mem_rootedNodes.1 hj
      rw [childClusters_rootedAt_univ (hsplit (hT j)), mem_insert, mem_singleton] at hBj
      have hD' : D = Bᶜ := by
        rw [compl_eq_univ_sdiff, ← hBDu, union_sdiff_cancel_left hBD]
      rw [hch, hD']
      rcases hBj with rfl | rfl
      · rfl
      · rw [compl_compl, pair_comm]
    obtain ⟨U, hUR, hUu, hUc, hxU, rfl⟩ :=
      eq_insert_childClusters_of_isVertexPartition hRf hroot hP
    obtain ⟨A, hA, A', hA', hAA', hU⟩ := IsBinaryClusterTree.exists_split hRf U hUR hUc
    have hch := childClusters_eq_pair_of_laminar hRf.laminar hRf.nonempty hA hA' hAA'
    rw [hU] at hch
    have hAn : (U, A) ∈ 𝒩 := hTr.mem_of_mem_childClusters U hUR A (by rw [hch]; simp)
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hAn
    obtain ⟨hUj, hAj⟩ := mem_rootedNodes.1 hj
    refine ⟨j, ?_⟩
    have hHj := isBinaryClusterTree_rootedAt (hT j) hX x₀
    have hVP := hHj.isHierarchy.isVertexPartition_insert_compl hUj hUu hUc
    rw [unroot_rootedAt (hsplit (hT j))] at hVP
    obtain ⟨B, hB, D, hD, hBD, hBDU⟩ := IsBinaryClusterTree.exists_split hHj U hUj hUc
    have hchj := childClusters_eq_pair_of_laminar hHj.laminar hHj.nonempty hB hD hBD
    rw [hBDU] at hchj
    have hA'eq : A' = U \ A := by rw [← hU, union_sdiff_cancel_left hAA']
    have heq : childClusters (rootedAt (T j) x₀) U = childClusters Rf U := by
      rw [hchj, hch]
      rw [hchj, mem_insert, mem_singleton] at hAj
      rcases hAj with rfl | rfl
      · rw [hA'eq, ← hBDU, union_sdiff_cancel_left hBD]
      · rw [hA'eq, ← hBDU, union_sdiff_cancel_right hBD, pair_comm]
    rwa [heq] at hVP
  · -- optimality among the binary trees whose vertices are vertices of the greedy trees
    have hH' := isBinaryClusterTree_rootedAt hT' hX x₀
    have hsub' : rootedNodes (rootedAt T' x₀) ⊆ 𝒩 := by
      rintro ⟨U, A⟩ hn
      obtain ⟨hU, hA⟩ := mem_rootedNodes.1 hn
      by_cases hUu : U = univ
      · subst hUu
        rw [childClusters_rootedAt_univ (hsplit hT')] at hA
        exact mem_biUnion.2 ⟨⟨0, hr⟩, mem_univ _, mem_rootedNodes.2 ⟨mem_rootedAt.2 (Or.inl rfl),
          by rw [childClusters_rootedAt_univ (hsplit (hT _))]; exact hA⟩⟩
      have hUc : 2 ≤ U.card := by
        by_contra hc
        have h1 : U.card = 1 := by
          have := card_pos.2 (hH'.nonempty U hU)
          omega
        obtain ⟨x, rfl⟩ := card_eq_one.1 h1
        rw [childClusters_singleton_eq_empty hH'.nonempty] at hA
        simp at hA
      have hxU : x₀ ∉ U := by
        rcases mem_rootedAt.1 hU with h | h | ⟨-, h⟩
        · exact absurd h hUu
        · rw [h, card_singleton] at hUc
          omega
        · exact h
      have hVP := hH'.isHierarchy.isVertexPartition_insert_compl hU hUu hUc
      rw [unroot_rootedAt (hsplit hT')] at hVP
      obtain ⟨B, hB, D, hD, hBD, hBDU⟩ := IsBinaryClusterTree.exists_split hH' U hU hUc
      have hch := childClusters_eq_pair_of_laminar hH'.laminar hH'.nonempty hB hD hBD
      rw [hBDU] at hch
      rw [hch] at hVP hA
      obtain ⟨j, hj⟩ := hN _ hVP
      have hSj := hsplit (hT j)
      have hBj := hj.mem B (by simp)
      have hDj := hj.mem D (by simp)
      have hUj : U ∈ T j := by
        rw [← compl_compl U]
        exact hSj.compl_mem _ (hj.mem _ (by simp))
      have hBU : B ⊆ U := by rw [← hBDU]; exact subset_union_left
      have hDU : D ⊆ U := by rw [← hBDU]; exact subset_union_right
      have hmem : ∀ {V}, V ∈ T j → V ⊆ U → V ∈ rootedAt (T j) x₀ := fun hV hVU =>
        mem_rootedAt.2 (Or.inr (Or.inr ⟨hV, fun h => hxU (hVU h)⟩))
      have hchj := (rootedAt_isHierarchy hSj x₀).childClusters_eq_pair (hmem hBj hBU)
        (hmem hDj hDU) hBD hBDU
      exact mem_biUnion.2 ⟨j, mem_univ _,
        mem_rootedNodes.2 ⟨hmem hUj Subset.rfl, by rw [hchj]; exact hA⟩⟩
    have hN' : IsNodeTree 𝒩 univ (rootedAt T' x₀) :=
      (IsBinaryClusterTree.isNodeTree_rootedNodes hH').mono hsub'
    have h1 := hmax _ hN'
    have h2 := hH'.two_mul_quartetSupport w
    rw [unroot_rootedAt (hsplit hT')] at h2
    have h3 := hRf.two_mul_quartetSupport w
    linarith

/-- The output of Algorithm S1 (`Wastral.placeSpecies`, from the gene trees) has the score of
`placeBest` for the total hybrid weights: both are optimal placements (Theorem 3). -/
theorem placeSpecies_score_eq_placeBest {k : ℕ} {𝒢 : Fin k → GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {R : Finset (Finset X)} {LS : Finset X} {i : X}
    (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) :
    quartetSupport (restrictWeight (insert i LS) fun s => ∑ g, (𝒢 g).weightHybrid s)
        (placeSpecies 𝒢 R LS i).tree =
      quartetSupport (restrictWeight (insert i LS) fun s => ∑ g, (𝒢 g).weightHybrid s)
        (placeBest (fun s => ∑ g, (𝒢 g).weightHybrid s) R LS i) := by
  obtain ⟨hmem, -, hopt⟩ := placeSpecies_optimal hG hR hi hcov
  obtain ⟨hmem', hopt'⟩ := (theorem3 : Theorem3 X) (fun s => ∑ g, (𝒢 g).weightHybrid s) univ LS R i
    hR hi
  have hL : insert i LS = LS ∪ {i} := (union_singleton_eq_insert (i := i) LS).symm
  have h1 := hopt _ hmem'
  have h2 := hopt' _ hmem
  rw [treeScore_eq_quartetSupport, treeScore_eq_quartetSupport, ← hL] at h1
  linarith

end Wastral.AstralPro2
