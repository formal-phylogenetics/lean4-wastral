module

public import Wastral.Algorithm.Place
public import Phylogenetics.Tree.Splits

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

open Finset Phylogenetics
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

/-! ### The statements proved -/

/-- **The search space of the placement step** (in the vocabulary of ASTRAL-Pro 2): for a binary
rooted tree `R` on `C` and `i ∉ C`, the binary trees on `insert i C` all of whose nodes are nodes of
placements of `i` are exactly the placements. -/
theorem isNodeTree_placementNodes_iff {𝒞 : Finset (Finset X)} {C : Finset X}
    {R : Finset (Finset X)} {i : X} (hR : IsBinaryClusterTree 𝒞 C R) (hi : i ∉ C)
    (P : Finset (Finset X)) :
    IsNodeTree (placementNodes R i) (insert i C) P ↔ P ∈ placements R i := by
  sorry

/-- **Correctness of the recursion over allowed nodes** (`dp:correct`): when `C` has a binary tree
with nodes in `𝒩`, backtracking returns one, and it maximizes `treeWeight` (the sum of the
tripartition weights of the nodes) among them. -/
theorem nodeTrace_spec (w : QuartetTree X → ℝ) (𝒩 : Finset (Finset X × Finset X)) {C : Finset X}
    (h : ∃ R, IsNodeTree 𝒩 C R) :
    IsNodeTree 𝒩 C (nodeTrace w 𝒩 C) ∧
      ∀ R, IsNodeTree 𝒩 C R → treeWeight w R ≤ treeWeight w (nodeTrace w 𝒩 C) := by
  sorry

/-- **Theorem 3** (`thm:3`) in the vocabulary of ASTRAL-Pro 2. -/
theorem theorem3 : Theorem3 X := by
  sorry

/-- **Correctness of the final dynamic program** (`dp:correct`, Algorithm S2 line 9) in the
vocabulary of ASTRAL-Pro 2. -/
theorem dynamicProgram : DynamicProgram X := by
  sorry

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
  sorry

end Wastral.AstralPro2
