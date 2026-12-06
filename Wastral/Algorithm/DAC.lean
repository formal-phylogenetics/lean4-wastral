module

public import Wastral.Algorithm.Cost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The divide-and-conquer algorithm `TwoStepPlacement` (Algorithm S3; Theorems 5, 6, Proposition 8)

Zhang, Mirarab 2022, Methods "DAC Algorithm" (Theorems 5 and 6, the `2m - 3` clusters, the merge,
`O(n^{2.5+ε} k)`), Supplementary Algorithm S3 and the proofs of Theorems 5 and 6 (Proposition 8).

## The algorithm

`TwoStepPlacement(T, 𝒢, r)` runs `r` rounds. Round `i` draws `T_i ⊆ T`, each species kept
independently with probability `1/√|T|` (line 4), computes the backbone
`S_i = NaivePlacement(T_i, 𝒢, ⌈√|T|⌉)` (line 5), places every other species `j ∈ T - T_i` on `S_i`
and groups the species by the edge `e` of `S_i` they are placed on, `C_e` (lines 6-10). For each
edge `e` it grows `S_e` from `S_i` by placing the species of `C_e` one by one, keeping a species
when it lands on `e` or on an edge derived from `e`, and putting it in the list of orphans `C_∅`
otherwise (lines 13-20), and merges `S_e` into `S'_i` (line 21). The orphans are then placed on
`S'_i` (lines 22-23), and `W_i` is the table of the last call to `Place` (lines 23, 25) and goes to
`W*` (line 26). The output is `OptimalTreeDP(T, T, W*)` (line 27).

`dacRound` is one round and `twoStepPlacement` the algorithm, both deterministic functions of the
subsamples `T_i` and of the shuffles of the calls to `NaivePlacement` (for round `i`, the shuffle
`π i j` of its round `j`); the loops over the sets `T - T_i` and over the edges of `S_i` run in a
fixed order. The probabilities are over the subsamples (`subsampleProb`, `roundsProb`: the product
Bernoulli measure, as finite sums).

The printed pseudo-code has two slips, read as follows. Line 10 reads "add `T_j` to `C_e`": the
species added is `j`. Line 25 reads `Place(∅, S'_i, 𝒢)`: it is `Place` with no species to add
(`placeProc` with `I = ∅`), whose line 20 records the tripartition `L_u|L_v|L_S - L_w` of every
internal node `w` of `S'_i`, so `W_i` holds the tripartitions of the nodes of `S'_i`.

## Edges, merges and the sets `C_{u,v}`

The edges of a rooted binary tree `R` on `C` are those of its unrooted tree, the bipartitions
`{U, C \ U}` (`edgesOf`); `edgeAt R C U` is the edge above the node `U` (the edge on which the root
lies, for the root). An edge `e'` of `S_e` is derived from `e` when its restriction to `T_i`
(`restrictEdge`) is `e` or has an empty side; the species is an orphan when the restriction is
another edge of `S_i`. `IsMergeOf M A B`: `M` is a rooted binary tree on the species of `A` and `B`
whose restrictions are `A` and `B` (as unrooted trees, by their quartets); the algorithm takes such
a merge (`merge`, a choice). For nodes `u`, `v` of `S*`, `C_{u,v}` (`pathSpecies`) is the set of the
species `x` such that `u` is not on the path `P_{x,v}` and `v` is not on `P_{x,u}`: the species
hanging from the path between `u` and `v`.

## The claims

* `dac:2m-3` (`card_edgesOf`): a binary tree on `m ≥ 2` species has `2m - 3` edges, hence the
  `2m - 3` clusters `C_e`.
* `dac:merge` (`exists_merge`): trees that induce the backbone on their shared species, the new
  species of one on a single edge `e` and those of the other on other edges, have a merge, unique as
  an unrooted tree.
* `supp:Ce` (`dacRound_orphans_eq_nil`, `dacRound_groups_eq_pathSpecies`): under (6), there are no
  orphans and every `C_e` is `C_{u,v}` for nodes `u`, `v` of `S*`.
* Theorem 6 (`twoStepPlacement_eq`): under (6), the output is `S*`, when every `T_i` has at least
  four species. With fewer, `NaivePlacement(T_i, ·)` returns no tree
  (`Wastral.Algorithm.NaivePlacement`), and this has positive probability for every number of
  species (`subsampleProb_card_lt_four_pos`).
* Proposition 8 (`subsampleProb_exists_pathSpecies_le`, `pathSpecies_prob_tendsto`): with high
  probability `max_e |C_e| ≤ 2√n log n + O(√n)`.
* Theorem 5 (`twoStepPlacement_cost`) and its consequence `O(n^{2.5+ε} k)`
  (`twoStepPlacement_cost_rpow`): under (6), the running time is `O(n^{1.5+ε} k H)` with arbitrarily
  high probability. The merges of line 21 are not counted (neither does the paper count them).
-/

@[expose] public noncomputable section

open Finset Phylogenetics Filter Topology
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Edges and merges -/

/-- The edges of the unrooted tree of the rooted binary tree `R` on `C`: the bipartitions
`{U, C \ U}` for the clusters `U ≠ C`; the two clusters below the root give one edge. -/
def edgesOf (R : Finset (Finset X)) (C : Finset X) : Finset (Finset (Finset X)) :=
  (R.erase C).image fun U => {U, C \ U}

/-- The edge of the unrooted tree of `R` (on `C`) above the node `U`: `{U, C \ U}`, and for the root
`C` the edge on which the root lies, between its two children. -/
def edgeAt (R : Finset (Finset X)) (C U : Finset X) : Finset (Finset X) :=
  if U = C then childClusters R C else {U, C \ U}

/-- The restriction of the bipartition `e` to the species `T`. -/
def restrictEdge (e : Finset (Finset X)) (T : Finset X) : Finset (Finset X) := e.image (· ∩ T)

/-- `M` merges `A` (on `L_A`) and `B` (on `L_B`): a rooted binary tree on `L_A ∪ L_B` whose
restrictions to `L_A` and `L_B` are the unrooted trees of `A` and `B`. -/
def IsMergeOf (M A : Finset (Finset X)) (LA : Finset X) (B : Finset (Finset X)) (LB : Finset X) :
    Prop :=
  IsBinaryClusterTree univ (LA ∪ LB) M ∧ Agrees M LA A ∧ Agrees M LB B

/-- "The merger of compatible trees `A` and `B`" (line 21): a merge when one exists, `A`
otherwise. -/
def merge (A : Finset (Finset X)) (LA : Finset X) (B : Finset (Finset X)) (LB : Finset X) :
    Finset (Finset X) :=
  if h : ∃ M, IsMergeOf M A LA B LB then h.choose else A

/-- The tree `A` has a split whose restriction to the species `L` is `S | L \ S`. -/
def HasSplitOn (A : Finset (Finset X)) (L S : Finset X) : Prop :=
  ∃ D ∈ A, D ∩ L = S ∨ D ∩ L = L \ S

/-- In the tree `A`, the species `x` hangs on the edge `e = {U, C₀ \ U}` of the tree on `C₀`: `A`
restricted to `C₀ ∪ {x}` has the splits `U ∪ {x} | C₀ \ U` and `U | (C₀ \ U) ∪ {x}`. -/
def AttachesOn (A : Finset (Finset X)) (C₀ : Finset X) (x : X) (e : Finset (Finset X)) : Prop :=
  ∃ U ∈ e, HasSplitOn A (insert x C₀) (insert x U) ∧ HasSplitOn A (insert x C₀) U

/-- The restriction of the rooted tree `H` to the species `Y`: `{U ∩ Y | U ∈ H, U ∩ Y ≠ ∅}`. -/
def restrictTree (H : Finset (Finset X)) (Y : Finset X) : Finset (Finset X) :=
  (H.filter fun U => (U ∩ Y).Nonempty).image (· ∩ Y)

/-- **Compatibility is restriction.** For a rooted binary tree `R` on `C` and a binary tree `S*`
with a binary rooting `H`, `R` and `S*` display the same quartet trees on `C` exactly when the
unrooted tree of `R` is the restriction of `S*` to `C`: the same edges as `H` restricted to `C`. -/
theorem agrees_iff_edgesOf_eq {R H : Finset (Finset X)} {C : Finset X}
    (hR : IsBinaryClusterTree univ C R) (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) :
    Agrees R C (unroot H) ↔ edgesOf R C = edgesOf (restrictTree H C) C := by
  sorry

/-- **`2m - 3` clusters** (`dac:2m-3`): the unrooted tree of a rooted binary tree on `m ≥ 2` species
has `2m - 3` edges. -/
theorem card_edgesOf {R : Finset (Finset X)} {C : Finset X} (hR : IsBinaryClusterTree univ C R)
    (hC : 2 ≤ C.card) : (edgesOf R C).card = 2 * C.card - 3 := by
  cases hR with
  | leaf x => simp at hC
  | @node A B RA RB _ _ hAB hRA hRB =>
    have hAne := hRA.nonempty A hRA.self_mem
    have hBne := hRB.nonempty B hRB.self_mem
    have hdisj : Disjoint RA RB := disjoint_left.2 fun U hUA hUB => by
      obtain ⟨x, hx⟩ := hRA.nonempty U hUA
      exact disjoint_left.1 hAB (hRA.subset U hUA hx) (hRB.subset U hUB hx)
    have hnot : A ∪ B ∉ RA ∪ RB := by
      intro hm
      rcases mem_union.1 hm with hm | hm
      · obtain ⟨y, hy⟩ := hBne
        exact disjoint_left.1 hAB (hRA.subset _ hm (mem_union_right _ hy)) hy
      · obtain ⟨y, hy⟩ := hAne
        exact disjoint_left.1 hAB hy (hRB.subset _ hm (mem_union_left _ hy))
    have hAB' : A ≠ B := by
      rintro rfl
      obtain ⟨x, hx⟩ := hAne
      exact disjoint_left.1 hAB hx hx
    have hsub : ∀ U ∈ RA ∪ RB, U ⊆ A ∨ U ⊆ B := fun U hU => by
      rcases mem_union.1 hU with hU | hU
      · exact Or.inl (hRA.subset U hU)
      · exact Or.inr (hRB.subset U hU)
    have hcA : (A ∪ B) \ A = B := by
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint hAB.symm]
    have hcB : (A ∪ B) \ B = A := by
      rw [union_sdiff_right, sdiff_eq_self_of_disjoint hAB]
    set f : Finset X → Finset (Finset X) := fun U => {U, (A ∪ B) \ U}
    have hfAB : f A = f B := by
      simp only [f, hcA, hcB]
      exact pair_comm _ _
    have himg : (RA ∪ RB).image f = ((RA ∪ RB).erase B).image f := by
      refine Subset.antisymm (fun e he => ?_) (image_subset_image (erase_subset _ _))
      obtain ⟨U, hU, rfl⟩ := mem_image.1 he
      by_cases hUB : U = B
      · subst hUB
        rw [← hfAB]
        exact mem_image_of_mem _ (mem_erase.2 ⟨hAB', mem_union_left _ hRA.self_mem⟩)
      · exact mem_image_of_mem _ (mem_erase.2 ⟨hUB, hU⟩)
    have hinj : Set.InjOn f ((RA ∪ RB).erase B : Set (Finset X)) := by
      intro U hU V hV hUV
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hU hV
      have hUV' := congrArg (fun s : Finset (Finset X) => (s : Set (Finset X))) hUV
      simp only [f, coe_pair] at hUV'
      rcases Set.pair_eq_pair_iff.1 hUV' with ⟨h, -⟩ | ⟨hU', hV'⟩
      · exact h
      · exfalso
        rcases hsub U hU.1 with hUA | hUB
        · rcases hsub V hV.1 with hVA | hVB
          · obtain ⟨y, hy⟩ := hBne
            have : y ∈ V := by rw [← hV']; exact mem_sdiff.2 ⟨mem_union_right _ hy,
              fun h => disjoint_left.1 hAB (hUA h) hy⟩
            exact disjoint_left.1 hAB (hVA this) hy
          · apply hV.2
            refine Subset.antisymm hVB fun y hy => ?_
            rw [← hV']
            exact mem_sdiff.2 ⟨mem_union_right _ hy, fun h => disjoint_left.1 hAB (hUA h) hy⟩
        · rcases hsub V hV.1 with hVA | hVB
          · apply hU.2
            refine Subset.antisymm hUB fun y hy => ?_
            by_contra hyU
            have : y ∈ V := by rw [← hV']; exact mem_sdiff.2 ⟨mem_union_right _ hy, hyU⟩
            exact disjoint_left.1 hAB (hVA this) hy
          · obtain ⟨y, hy⟩ := hAne
            have : y ∈ V := by rw [← hV']; exact mem_sdiff.2 ⟨mem_union_left _ hy,
              fun h => disjoint_left.1 hAB hy (hUB h)⟩
            exact disjoint_left.1 hAB hy (hVB this)
    have hA := card_add_one_of_isBinaryClusterTree hRA
    have hB := card_add_one_of_isBinaryClusterTree hRB
    have hBmem : B ∈ RA ∪ RB := mem_union_right _ hRB.self_mem
    unfold edgesOf
    rw [erase_insert hnot, himg, card_image_of_injOn hinj, card_erase_of_mem hBmem,
      card_union_of_disjoint hdisj, card_union_of_disjoint hAB]
    omega

/-- **The merge** (`dac:merge`): "All trees in `{S_e : e ∈ E_{S_i}}` induce the same scaffold tree
`S_i` on their shared taxa. Thus, they can be easily merged into a uniquely defined tree `S'_i`."
Let `A` on `L_A` and `B` on `L_B` be rooted binary trees sharing the species `C₀ = L_A ∩ L_B`, on
which both induce the binary tree `S` (at least three species), with every species of `L_A - C₀`
hanging in `A` on one edge `e` of `S` and every species of `L_B - C₀` hanging in `B` on an edge of
`S` other than `e`. Then a merge of `A` and `B` exists, and any two merges have the same unrooted
tree. -/
theorem exists_merge {S A B : Finset (Finset X)} {C₀ LA LB : Finset X}
    (hS : IsBinaryClusterTree univ C₀ S) (hC₀ : 3 ≤ C₀.card) (hA : IsBinaryClusterTree univ LA A)
    (hB : IsBinaryClusterTree univ LB B) (hAB : LA ∩ LB = C₀) (hAS : Agrees A C₀ S)
    (hBS : Agrees B C₀ S) {e : Finset (Finset X)} (he : e ∈ edgesOf S C₀)
    (hAe : ∀ x ∈ LA \ C₀, AttachesOn A C₀ x e)
    (hBe : ∀ x ∈ LB \ C₀, ∃ e' ∈ edgesOf S C₀, e' ≠ e ∧ AttachesOn B C₀ x e') :
    (∃ M, IsMergeOf M A LA B LB) ∧
      ∀ M M', IsMergeOf M A LA B LB → IsMergeOf M' A LA B LB → Agrees M (LA ∪ LB) M' := by
  sorry

/-! ### `TwoStepPlacement` -/

/-- The number of rounds `⌈√n⌉` of the calls to `NaivePlacement` in line 5 on `n` species. -/
def dacRounds (n : ℕ) : ℕ := ⌈Real.sqrt n⌉₊

/-- Lines 6-10: for the species `j` of `rest` in turn, `Place(j, S_i, 𝒢)` and `j` added to `C_e` for
the edge `e` of `S_i` on which `j` is placed; with the running time. -/
def groupSpecies {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (Si : Finset (Finset X)) (Ti : Finset X)
    (rest : List X) : (Finset (Finset X) → List X) × ℕ :=
  rest.foldl (fun acc j =>
    let out := placeSpecies 𝒢 Si Ti j
    let e := edgeAt Si Ti out.node
    (Function.update acc.1 e (acc.1 e ++ [j]), acc.2 + out.cost)) (fun _ => [], 0)

/-- The state of lines 11-21: a tree (`S_e` or `S'_i`) with its species, the orphans `C_∅` so far,
and the running time. -/
structure DACState (X : Type*) where
  /-- The tree. -/
  tree : Finset (Finset X)
  /-- Its species. -/
  taxa : Finset X
  /-- The orphans `C_∅`. -/
  orphans : List X
  /-- The running time so far. -/
  cost : ℕ

/-- Lines 15-20 for the edge `e` of `S_i`: for `j ∈ C_e` in turn, `Place(j, S_e, 𝒢)` returns the
edge `e'` of `S_e`; `j` is an orphan when `e'` restricts to an edge of `S_i` other than `e`, and
otherwise `S_e` becomes the output of `Place`. -/
def growEdge {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (Si : Finset (Finset X)) (Ti : Finset X)
    (e : Finset (Finset X)) (Ce : List X) (ρ : DACState X) : DACState X :=
  Ce.foldl (fun ρ j =>
    let out := placeSpecies 𝒢 ρ.tree ρ.taxa j
    let e' := edgeAt ρ.tree ρ.taxa out.node
    if restrictEdge e' Ti ∈ (edgesOf Si Ti).erase e then
      { ρ with orphans := ρ.orphans ++ [j], cost := ρ.cost + out.cost }
    else ⟨out.tree, insert j ρ.taxa, ρ.orphans, ρ.cost + out.cost⟩) ρ

/-- Lines 12-21: for each edge `e` of `S_i` in turn, `S_e ← S_i` (line 14), lines 15-20, and
`S'_i ←` the merger of `S_e` and `S'_i` (line 21); from `S'_i = S_i` (line 12). -/
def refineEdges {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (Si : Finset (Finset X)) (Ti : Finset X)
    (groups : Finset (Finset X) → List X) (ρ : DACState X) : DACState X :=
  (edgesOf Si Ti).toList.foldl (fun ρ e =>
    let ε := growEdge 𝒢 Si Ti e (groups e) ⟨Si, Ti, ρ.orphans, ρ.cost⟩
    ⟨merge ε.tree ε.taxa ρ.tree ρ.taxa, ε.taxa ∪ ρ.taxa, ε.orphans, ε.cost⟩) ρ

/-- Lines 22-25: the orphans placed on `S'_i` one by one; with no orphan, `Place(∅, S'_i, 𝒢)`. The
table `W_i` of the last call, and the running time. -/
def placeOrphans {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (S : Finset (Finset X)) (L : Finset X)
    (orphans : List X) (cost : ℕ) : Table X × ℕ :=
  match orphans with
  | [] =>
    let out := placeProc 𝒢 S L ∅
    (out.table, cost + out.cost)
  | _ =>
    let ρ := placeAll 𝒢 ⟨S, L, fun _ => none, cost⟩ orphans
    (ρ.table, ρ.cost)

/-- What a round of Algorithm S3 computes. -/
structure DACRound (X : Type*) where
  /-- The backbone `S_i` (line 5). -/
  backbone : Finset (Finset X)
  /-- The lists `C_e` (lines 6-10). -/
  groups : Finset (Finset X) → List X
  /-- The orphans `C_∅` (lines 11-20). -/
  orphans : List X
  /-- The merged tree `S'_i` after line 21. -/
  merged : Finset (Finset X)
  /-- The species of `S'_i`. -/
  mergedTaxa : Finset X
  /-- The table `W_i` (lines 22-25). -/
  table : Table X
  /-- The running time of the round. -/
  cost : ℕ

/-- One round of Algorithm S3 (lines 5-25) on the species `T`, with the subsample `T_i` (line 4)
and the shuffles `π` of the `r'` rounds of `NaivePlacement` (line 5). -/
def dacRound {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (T Ti : Finset X) (r' : ℕ)
    (π : Fin r' → List X) : DACRound X :=
  let nb := naivePlacement 𝒢 Ti r' π
  let gr := groupSpecies 𝒢 nb.1 Ti (T \ Ti).toList
  let mg := refineEdges 𝒢 nb.1 Ti gr.1 ⟨nb.1, Ti, [], nb.2 + gr.2⟩
  let po := placeOrphans 𝒢 mg.tree mg.taxa mg.orphans mg.cost
  ⟨nb.1, gr.1, mg.orphans, mg.tree, mg.taxa, po.1, po.2⟩

/-- `TwoStepPlacement(T, 𝒢, r)` (Algorithm S3), with the subsamples `T_i` and the shuffles
`π i j` (round `j` of the call to `NaivePlacement` in round `i`) as inputs: the output tree
`OptimalTreeDP(T, T, W*)` and the running time. -/
def twoStepPlacement {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (T : Finset X) (r : ℕ)
    (Ti : Fin r → Finset X) (π : Fin r → ℕ → List X) : Finset (Finset X) × ℕ :=
  let rd := fun i => dacRound 𝒢 T (Ti i) (dacRounds T.card) (fun j => π i j)
  let Wstar := collectTables fun i => (rd i).table
  (optimalTreeDP Wstar T T, ∑ i, (rd i).cost + dpCost Wstar T)

/-! ### The sets `C_e` and Theorem 6 -/

/-- The node `U` of the rooted tree `H` lies on the path between its nodes `A` and `B`: it is above
exactly one of them, or it is their most recent common ancestor. -/
def OnPath (H : Finset (Finset X)) (U A B : Finset X) : Prop :=
  (A ⊆ U ∧ ¬ B ⊆ U) ∨ (B ⊆ U ∧ ¬ A ⊆ U) ∨
    (A ⊆ U ∧ B ⊆ U ∧ ∀ V ∈ H, V ⊂ U → ¬ (A ⊆ V ∧ B ⊆ V))

/-- `C_{u,v} = {x : u is not on P_{x,v} and v is not on P_{x,u}}` (proof of Proposition 8), for the
nodes `U`, `V` of the rooted tree `H`. -/
def pathSpecies (H : Finset (Finset X)) (U V : Finset X) : Finset X :=
  univ.filter fun x => ¬ OnPath H U {x} V ∧ ¬ OnPath H V {x} U

variable {k : ℕ} {𝒢 : Fin k → GeneTreeData X} {Sstar : Finset (Finset X)}

/-- **No orphans** (`supp:Ce`, proof of Theorem 5: "It is easy to confirm that `C_∅ = ∅`"): under
(6), in a round whose subsample has at least four species, every species placed on an edge `e` of
`S_i` lands on `e` or on an edge derived from `e` in `S_e`. -/
theorem dacRound_orphans_eq_nil (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {Ti : Finset X} (hTi : 4 ≤ Ti.card)
    {r' : ℕ} (hr' : 0 < r') (π : Fin r' → List X) (hπ : ∀ j, (π j).Nodup ∧ (π j).toFinset = Ti) :
    (dacRound 𝒢 univ Ti r' π).orphans = [] := by
  sorry

/-- **`C_e = C_{u,v}`** (`supp:Ce`, proof of Proposition 8: "for every `e` of `S_i`, `C_e = C_{u,v}`
for some nodes `u, v` of `S*`"): under (6), in a round whose subsample has at least four species,
for every rooting `H` of `S*`, the species placed on each edge `e` of `S_i` are those hanging from
the path of `S*` between two nodes. -/
theorem dacRound_groups_eq_pathSpecies (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    (hS : IsBinaryTree Sstar) (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {Ti : Finset X}
    (hTi : 4 ≤ Ti.card) {r' : ℕ} (hr' : 0 < r') (π : Fin r' → List X)
    (hπ : ∀ j, (π j).Nodup ∧ (π j).toFinset = Ti) {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) (hHS : unroot H = Sstar) :
    ∀ e ∈ edgesOf (dacRound 𝒢 univ Ti r' π).backbone Ti,
      ∃ U ∈ H, ∃ V ∈ H, ((dacRound 𝒢 univ Ti r' π).groups e).toFinset = pathSpecies H U V := by
  sorry

/-- **Theorem 6** (`thm:6`). Under the conditions of Theorem 4 ((6) for a binary `S*` on all the
species, gene trees with distinct leaf labels), for every `r ≥ 1`, subsamples and shuffles, the
output of Algorithm S3 is `S*`, when every subsample `T_i` has at least four species. The printed
statement has no condition on the `T_i`; on a `T_i` of fewer than four species `NaivePlacement`
returns no tree, which happens with positive probability (`subsampleProb_card_lt_four_pos`). -/
theorem twoStepPlacement_eq (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {r : ℕ} (hr : 0 < r)
    (Ti : Fin r → Finset X) (hTi : ∀ i, 4 ≤ (Ti i).card) (π : Fin r → ℕ → List X)
    (hπ : ∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) :
    unroot (twoStepPlacement 𝒢 univ r Ti π).1 = Sstar := by
  sorry

/-! ### Probabilities over the subsamples -/

/-- The probability that the subsample `T_i` of line 4 satisfies `E`, each of the `n` species being
kept independently with probability `1/√n`. -/
def subsampleProb (n : ℕ) (E : Finset (Fin n) → Prop) : ℝ :=
  ∑ T ∈ univ.filter E, (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card)

/-- The probability that the subsamples `T_1, …, T_r` of the `r` rounds, independent, satisfy
`E`. -/
def roundsProb (n r : ℕ) (E : (Fin r → Finset (Fin n)) → Prop) : ℝ :=
  ∑ Ti ∈ univ.filter E,
    ∏ i, (1 / Real.sqrt n) ^ (Ti i).card * (1 - 1 / Real.sqrt n) ^ (n - (Ti i).card)

/-- The probability `1 / √n` of keeping a species is at most `1`. -/
theorem one_div_sqrt_le_one (n : ℕ) : 1 / Real.sqrt n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs : 1 ≤ Real.sqrt n := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
      exact_mod_cast hn
    rw [div_le_one (by linarith)]
    exact hs

/-- The probability that the subsample misses the species of `D` is `(1 - 1/√n)^|D|`. -/
theorem subsampleProb_disjoint (n : ℕ) (D : Finset (Fin n)) :
    subsampleProb n (fun T => Disjoint D T) = (1 - 1 / Real.sqrt n) ^ D.card := by
  unfold subsampleProb
  set p := 1 / Real.sqrt n
  refine (sum_congr (s₂ := Dᶜ.powerset) ?_ fun _ _ => rfl).trans ?_
  · ext T
    simp [subset_compl_iff_disjoint_left]
  have hn : n = D.card + Dᶜ.card := by
    rw [card_compl, Fintype.card_fin]
    have := card_le_univ D
    rw [Fintype.card_fin] at this
    omega
  calc ∑ T ∈ Dᶜ.powerset, p ^ T.card * (1 - p) ^ (n - T.card)
      = ∑ T ∈ Dᶜ.powerset, (1 - p) ^ D.card * (p ^ T.card * (1 - p) ^ (Dᶜ.card - T.card)) := by
        refine sum_congr rfl fun T hT => ?_
        have hT' := card_le_card (mem_powerset.1 hT)
        rw [show n - T.card = D.card + (Dᶜ.card - T.card) by omega, pow_add]
        ring
    _ = (1 - p) ^ D.card := by
        rw [← mul_sum, sum_pow_mul_eq_add_pow]
        simp

/-- A subsample has fewer than four species with positive probability, for every number of
species: Theorem 6 needs its hypothesis `hTi`, and Algorithm S3 fails with positive probability on
any fixed set of species. -/
theorem subsampleProb_card_lt_four_pos (n : ℕ) : 0 < subsampleProb n fun T => T.card < 4 := by
  unfold subsampleProb
  have hp1 := one_div_sqrt_le_one n
  apply sum_pos'
  · intro T _
    have : 0 ≤ 1 - 1 / Real.sqrt n := by linarith
    positivity
  · rcases lt_or_ge n 2 with hn | hn
    · refine ⟨univ, by simp; omega, ?_⟩
      obtain _ | _ | n := n
      · simp
      · simp
      · omega
    · refine ⟨∅, by simp, ?_⟩
      have hs : 1 < Real.sqrt n := by
        rw [Real.lt_sqrt zero_le_one, one_pow]
        exact_mod_cast hn
      have : 1 / Real.sqrt n < 1 := by
        rw [div_lt_one (by linarith)]
        exact hs
      simp only [card_empty, pow_zero, one_mul, Nat.sub_zero]
      have : 0 < 1 - 1 / Real.sqrt n := by linarith
      positivity

/-- The probability of an event of the subsample is monotone in the event. -/
theorem subsampleProb_mono (n : ℕ) {E F : Finset (Fin n) → Prop} (h : ∀ T, E T → F T) :
    subsampleProb n E ≤ subsampleProb n F := by
  unfold subsampleProb
  have hq0 : 0 ≤ 1 - 1 / Real.sqrt n := by have := one_div_sqrt_le_one n; linarith
  refine sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => by positivity
  simp only [mem_filter, mem_univ, true_and] at hT ⊢
  exact h T hT

/-- The union bound over the subsample: the probability that it misses one of the sets `D i`,
`i ∈ P`, each of at least `m` species, is at most `|P| (1 - 1/√n)^m`. -/
theorem subsampleProb_exists_disjoint_le (n : ℕ) {ι : Type*} (P : Finset ι)
    (D : ι → Finset (Fin n)) (m : ℕ) (hm : ∀ i ∈ P, m ≤ (D i).card) :
    subsampleProb n (fun T => ∃ i ∈ P, Disjoint (D i) T) ≤
      P.card * (1 - 1 / Real.sqrt n) ^ m := by
  have hq0 : 0 ≤ 1 - 1 / Real.sqrt n := by have := one_div_sqrt_le_one n; linarith
  have hq1 : 1 - 1 / Real.sqrt n ≤ 1 := by
    have : 0 ≤ 1 / Real.sqrt n := by positivity
    linarith
  have hw : ∀ T : Finset (Fin n),
      0 ≤ (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card) := fun T => by
    positivity
  have hdisj : ∀ i, subsampleProb n (fun T => Disjoint (D i) T) =
      ∑ T, if Disjoint (D i) T then
        (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card) else 0 := by
    intro i
    rw [subsampleProb, sum_filter]
    convert rfl
  calc subsampleProb n (fun T => ∃ i ∈ P, Disjoint (D i) T)
      ≤ ∑ T, ∑ i ∈ P, if Disjoint (D i) T then
          (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card) else 0 := by
        rw [subsampleProb, sum_filter]
        refine sum_le_sum fun T _ => ?_
        split_ifs with hT
        · obtain ⟨i, hi, hD⟩ := hT
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i => if Disjoint (D i) T then
            (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card) else 0)
            (fun j _ => by split_ifs; exacts [hw T, le_rfl]) hi)
          simp only [hD, ite_true]
        · exact sum_nonneg fun j _ => by split_ifs; exacts [hw T, le_rfl]
    _ = ∑ i ∈ P, (1 - 1 / Real.sqrt n) ^ (D i).card := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [← hdisj, subsampleProb_disjoint]
    _ ≤ ∑ _i ∈ P, (1 - 1 / Real.sqrt n) ^ m :=
        sum_le_sum fun i hi => pow_le_pow_of_le_one hq0 hq1 (hm i hi)
    _ = P.card * (1 - 1 / Real.sqrt n) ^ m := by rw [sum_const, nsmul_eq_mul]

/-- **Proposition 8, the union bound** (`supp:prop8`): for a rooted tree `H` on `n` species and
`m ≥ 0`, the probability that some `C_{u,v}` with at least `m` species misses the subsample is at
most `|H|² (1 - 1/√n)^m`. -/
theorem subsampleProb_exists_pathSpecies_le (n : ℕ) (H : Finset (Finset (Fin n))) (m : ℕ) :
    subsampleProb n (fun T => ∃ U ∈ H, ∃ V ∈ H, m ≤ (pathSpecies H U V).card ∧
      Disjoint (pathSpecies H U V) T) ≤ (H.card : ℝ) ^ 2 * (1 - 1 / Real.sqrt n) ^ m := by
  set P := (H ×ˢ H).filter fun uv => m ≤ (pathSpecies H uv.1 uv.2).card
  refine (subsampleProb_mono n fun T hT => ?_).trans
    ((subsampleProb_exists_disjoint_le n P (fun uv => pathSpecies H uv.1 uv.2) m
      fun uv huv => (mem_filter.1 huv).2).trans ?_)
  · obtain ⟨U, hU, V, hV, hm, hD⟩ := hT
    exact ⟨(U, V), mem_filter.2 ⟨mem_product.2 ⟨hU, hV⟩, hm⟩, hD⟩
  · have hq0 : 0 ≤ 1 - 1 / Real.sqrt n := by have := one_div_sqrt_le_one n; linarith
    have : P.card ≤ H.card ^ 2 := by
      rw [sq, ← card_product]
      exact card_filter_le _ _
    have : (P.card : ℝ) ≤ (H.card : ℝ) ^ 2 := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (pow_nonneg hq0 _)

/-- **Proposition 8** (`supp:prop8`): with high probability `max_e |C_e| ≤ 2√n log n + O(√n)`. For
every `g → ∞` and `ε > 0`, for all large `n`, for every instance on `n` species satisfying (6) (gene
trees with distinct leaf labels, `S*` binary), the probability over the subsample `T_i` that some
`C_e` of the round has at least `2√n log n + g(n)√n` species is at most `ε`, whatever the
shuffles. -/
theorem pathSpecies_prob_tendsto (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (𝒢 : Fin k → GeneTreeData (Fin n))
      (Sstar : Finset (Finset (Fin n))), (∀ g, (𝒢 g).tree.leaves.Nodup) → IsBinaryTree Sstar →
        GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar →
        subsampleProb n (fun Ti => ∃ π : Fin (dacRounds n) → List (Fin n),
          (∀ j, (π j).Nodup ∧ (π j).toFinset = Ti) ∧
          ∃ e ∈ edgesOf (dacRound 𝒢 univ Ti (dacRounds n) π).backbone Ti,
            2 * Real.sqrt n * Real.log n + g n * Real.sqrt n ≤
              ((dacRound 𝒢 univ Ti (dacRounds n) π).groups e).length) ≤ ε := by
  sorry

/-! ### Theorem 5 -/

/-- **Theorem 5** (`thm:5`). When (6) holds, the running time of Algorithm S3 is `O(n^{1.5+ε} k H)`
with arbitrarily high probability: for all `ε > 0`, `δ > 0` and `r`, there are `C` and `N` such that
for every instance on `n ≥ N` species satisfying (6) (gene trees with distinct leaf labels, `S*`
binary), with probability at least `1 - δ` over the subsamples, the running time is at most
`C r n^{1.5+ε} Σ_G (H_G + 1)` for all shuffles. -/
theorem twoStepPlacement_cost {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (r : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (𝒢 : Fin k → GeneTreeData (Fin n))
      (Sstar : Finset (Finset (Fin n))), (∀ g, (𝒢 g).tree.leaves.Nodup) → IsBinaryTree Sstar →
        GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar →
        1 - δ ≤ roundsProb n r (fun Ti => ∀ π : Fin r → ℕ → List (Fin n),
          (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
          ((twoStepPlacement 𝒢 univ r Ti π).2 : ℝ) ≤
            C * r * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) := by
  sorry

/-- **`O(n^{2.5+ε} k)`** (`opt:2.5`, Methods "Optimization Algorithm": "This strategy improves the
running time to `O(n^{2.5+ϵ}k)` under some assumptions"): Theorem 5 with `H_G < n`. -/
theorem twoStepPlacement_cost_rpow {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (r : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (𝒢 : Fin k → GeneTreeData (Fin n))
      (Sstar : Finset (Finset (Fin n))), (∀ g, (𝒢 g).tree.leaves.Nodup) → IsBinaryTree Sstar →
        GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar →
        1 - δ ≤ roundsProb n r (fun Ti => ∀ π : Fin r → ℕ → List (Fin n),
          (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
          ((twoStepPlacement 𝒢 univ r Ti π).2 : ℝ) ≤ C * r * (n : ℝ) ^ ((5 : ℝ) / 2 + ε) * k) := by
  sorry

end Wastral
