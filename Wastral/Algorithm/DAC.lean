module

public import Wastral.Algorithm.Quartets
public import Phylogenetics.Coalescent.Trace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
Bernoulli measure, as finite sums). The Methods section describes the backbone differently: it
draws exactly `m = ⌈√n⌉` species. The formalization follows Algorithm S3 and the proof of
Proposition 8, which keep each species independently; with exactly `⌈√n⌉` species every backbone
has at least four species once `n ≥ 10`, and Theorem 6 needs no condition on the subsamples.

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

open Finset Phylogenetics Filter Topology PhyloAstral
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

/-- The restriction of the rooted tree `H` to the species `Y`: `{U ∩ Y | U ∈ H, U ∩ Y ≠ ∅}`, the
trace of `H` on `Y` (`Phylogenetics.traceForest`). -/
abbrev restrictTree (H : Finset (Finset X)) (Y : Finset X) : Finset (Finset X) :=
  traceForest Y H

/-- Two rooted binary trees on `C` display the same quartet trees on `C` exactly when their
unrooted trees have the same edges. -/
theorem agrees_iff_edgesOf_eq_of_isBinaryClusterTree {R R' : Finset (Finset X)} {C : Finset X}
    (hR : IsBinaryClusterTree univ C R) (hR' : IsBinaryClusterTree univ C R') :
    (∀ s : QuartetTree X, s.taxa ⊆ C → (Displays R s ↔ Displays R' s)) ↔
      edgesOf R C = edgesOf R' C := by
  -- the edges of one tree are edges of a tree displaying its quartets
  have hsub : ∀ {R₁ R₂ : Finset (Finset X)}, IsBinaryClusterTree univ C R₁ →
      IsBinaryClusterTree univ C R₂ →
      (∀ s : QuartetTree X, s.taxa ⊆ C → Displays R₁ s → Displays R₂ s) →
      edgesOf R₁ C ⊆ edgesOf R₂ C := by
    intro R₁ R₂ h₁ h₂ himp e he
    obtain ⟨D, hD, rfl⟩ := mem_image.1 he
    obtain ⟨hDC, hD⟩ := mem_erase.1 hD
    have hDsub := h₁.subset D hD
    have hDne := h₁.nonempty D hD
    have hCD : (C \ D).Nonempty := by
      obtain ⟨y, hy, hyD⟩ := not_subset.1 fun h' => hDC (Subset.antisymm hDsub h')
      exact ⟨y, Finset.mem_sdiff.2 ⟨hy, hyD⟩⟩
    obtain ⟨D', hD', hD'C⟩ := exists_hasSplit_of_displays_imp h₂ Subset.rfl himp hDsub hDne hCD
      ⟨D, hD, Or.inl (inter_eq_left.2 hDsub)⟩
    rw [inter_eq_left.2 (h₂.subset D' hD')] at hD'C
    rcases hD'C with rfl | rfl
    · exact mem_image.2 ⟨D', mem_erase.2 ⟨hDC, hD'⟩, rfl⟩
    · refine mem_image.2 ⟨C \ D, mem_erase.2 ⟨fun h' => ?_, hD'⟩, ?_⟩
      · obtain ⟨y, hy⟩ := hDne
        have : y ∈ C \ D := by rw [h']; exact hDsub hy
        exact (Finset.mem_sdiff.1 this).2 hy
      · rw [Finset.sdiff_sdiff_eq_self hDsub, pair_comm]
  -- a cluster displaying a quartet gives an edge displaying it
  have hdisp : ∀ {R₁ R₂ : Finset (Finset X)}, IsBinaryClusterTree univ C R₁ →
      IsBinaryClusterTree univ C R₂ → edgesOf R₁ C ⊆ edgesOf R₂ C →
      ∀ s : QuartetTree X, s.taxa ⊆ C → Displays R₁ s → Displays R₂ s := by
    intro R₁ R₂ h₁ h₂ hE s hs ⟨D, hD, hDs⟩
    have hDC : D ≠ C := fun h' => by
      rw [h', inter_eq_right.2 hs] at hDs
      have h1 := s.card_of_mem hDs
      have h2 := s.card_taxa
      omega
    obtain ⟨D', hD', hDD'⟩ := mem_image.1 (hE (mem_image.2 ⟨D, mem_erase.2 ⟨hDC, hD⟩, rfl⟩))
    have hD'R := (mem_erase.1 hD').2
    have hmem : D ∈ ({D', C \ D'} : Finset (Finset X)) := hDD' ▸ mem_insert_self _ _
    rw [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | hDeq
    · exact ⟨D, hD'R, hDs⟩
    · refine ⟨D', hD'R, ?_⟩
      have hD'C := h₂.subset D' hD'R
      have : D' ∩ s.taxa = s.taxa \ (D ∩ s.taxa) := by
        ext y
        simp only [mem_inter, Finset.mem_sdiff, not_and]
        constructor
        · rintro ⟨hy, hys⟩
          refine ⟨hys, fun hyD _ => ?_⟩
          rw [hDeq] at hyD
          exact (Finset.mem_sdiff.1 hyD).2 hy
        · rintro ⟨hys, h'⟩
          refine ⟨?_, hys⟩
          by_contra hy
          exact h' (by rw [hDeq]; exact Finset.mem_sdiff.2 ⟨hs hys, hy⟩) hys
      rw [this]
      exact s.sdiff_mem hDs
  constructor
  · intro h
    exact Subset.antisymm (hsub hR hR' fun s hs => (h s hs).1)
      (hsub hR' hR fun s hs => (h s hs).2)
  · intro h s hs
    exact ⟨hdisp hR hR' h.le s hs, hdisp hR' hR h.ge s hs⟩

/-- **Compatibility is restriction.** For a rooted binary tree `R` on `C` and a binary tree `S*`
with a binary rooting `H`, `R` and `S*` display the same quartet trees on `C` exactly when the
unrooted tree of `R` is the restriction of `S*` to `C`: the same edges as `H` restricted to `C`. -/
theorem agrees_iff_edgesOf_eq {R H : Finset (Finset X)} {C : Finset X}
    (hR : IsBinaryClusterTree univ C R) (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) :
    Agrees R C (unroot H) ↔ edgesOf R C = edgesOf (restrictTree H C) C := by
  have hCne := hR.nonempty C hR.self_mem
  have hR' : IsBinaryClusterTree univ C (restrictTree H C) :=
      isBinaryClusterTree_restrict hH hbin C hCne
  have hdisp : ∀ s : QuartetTree X, s.taxa ⊆ C →
      (Displays (unroot H) s ↔ Displays (restrictTree H C) s) := fun s hs =>
    (displays_restrict_iff hs).symm
  rw [show Agrees R C (unroot H) ↔ ∀ s : QuartetTree X, s.taxa ⊆ C →
      (Displays R s ↔ Displays (restrictTree H C) s) from
    forall_congr' fun s => imp_congr_right fun hs => by rw [hdisp s hs]]
  exact agrees_iff_edgesOf_eq_of_isBinaryClusterTree hR hR'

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
            have : y ∈ V := by rw [← hV']; exact Finset.mem_sdiff.2 ⟨mem_union_right _ hy,
              fun h => disjoint_left.1 hAB (hUA h) hy⟩
            exact disjoint_left.1 hAB (hVA this) hy
          · apply hV.2
            refine Subset.antisymm hVB fun y hy => ?_
            rw [← hV']
            exact Finset.mem_sdiff.2 ⟨mem_union_right _ hy, fun h => disjoint_left.1 hAB (hUA h) hy⟩
        · rcases hsub V hV.1 with hVA | hVB
          · apply hU.2
            refine Subset.antisymm hUB fun y hy => ?_
            by_contra hyU
            have : y ∈ V := by rw [← hV']; exact Finset.mem_sdiff.2 ⟨mem_union_right _ hy, hyU⟩
            exact disjoint_left.1 hAB (hVA this) hy
          · obtain ⟨y, hy⟩ := hAne
            have : y ∈ V := by rw [← hV']; exact Finset.mem_sdiff.2 ⟨mem_union_left _ hy,
              fun h => disjoint_left.1 hAB hy (hUB h)⟩
            exact disjoint_left.1 hAB hy (hVB this)
    have hA := card_add_one_of_isBinaryClusterTree hRA
    have hB := card_add_one_of_isBinaryClusterTree hRB
    have hBmem : B ∈ RA ∪ RB := mem_union_right _ hRB.self_mem
    unfold edgesOf
    rw [erase_insert hnot, himg, card_image_of_injOn hinj, card_erase_of_mem hBmem,
      card_union_of_disjoint hdisj, card_union_of_disjoint hAB]
    omega

/-! ### Splits on a set of species -/

omit [Fintype X] in
/-- A split given by one side is given by the other. -/
theorem hasSplitOn_sdiff_iff {A : Finset (Finset X)} {L S : Finset X} (hS : S ⊆ L) :
    HasSplitOn A L (L \ S) ↔ HasSplitOn A L S := by
  unfold HasSplitOn
  rw [Finset.sdiff_sdiff_eq_self hS]
  exact exists_congr fun D => and_congr_right fun _ => or_comm

omit [Fintype X] in
/-- A split on `L` restricts to a split on a subset `Y` of `L`. -/
theorem HasSplitOn.restrict {A : Finset (Finset X)} {L S Y : Finset X} (h : HasSplitOn A L S)
    (hY : Y ⊆ L) : HasSplitOn A Y (S ∩ Y) := by
  obtain ⟨D, hD, h | h⟩ := h
  · refine ⟨D, hD, Or.inl ?_⟩
    rw [← h, inter_assoc, inter_eq_right.2 hY]
  · refine ⟨D, hD, Or.inr ?_⟩
    ext x
    have hx := Finset.ext_iff.1 h x
    have hYx := @hY x
    simp only [mem_inter, Finset.mem_sdiff] at hx ⊢
    tauto

omit [Fintype X] in
/-- A split by membership: the cluster contains exactly one side among the species of `L`. -/
theorem hasSplitOn_iff_mem {A : Finset (Finset X)} {L S : Finset X} (hS : S ⊆ L) :
    HasSplitOn A L S ↔ ∃ D ∈ A, (∀ x ∈ L, x ∈ D ↔ x ∈ S) ∨ (∀ x ∈ L, x ∈ D ↔ x ∉ S) := by
  unfold HasSplitOn
  refine exists_congr fun D => and_congr_right fun _ => or_congr ?_ ?_
  · constructor
    · intro h x hx
      rw [← h, mem_inter]
      exact ⟨fun h' => ⟨h', hx⟩, fun h' => h'.1⟩
    · intro h
      ext x
      rw [mem_inter]
      exact ⟨fun h' => (h x h'.2).1 h'.1, fun h' => ⟨(h x (hS h')).2 h', hS h'⟩⟩
  · constructor
    · intro h x hx
      rw [← Finset.mem_sdiff.trans (and_iff_right hx), ← h, mem_inter]
      exact ⟨fun h' => ⟨h', hx⟩, fun h' => h'.1⟩
    · intro h
      ext x
      rw [mem_inter, Finset.mem_sdiff]
      exact ⟨fun h' => ⟨h'.2, (h x h'.2).1 h'.1⟩, fun h' => ⟨(h x h'.1).2 h'.2, h'.1⟩⟩

omit [Fintype X] in
/-- **Compatibility of splits.** Two splits of a laminar family of clusters on `L` do not cut `L`
into four nonempty parts. -/
theorem not_four_of_hasSplitOn {A : Finset (Finset X)}
    (hlam : ∀ U ∈ A, ∀ V ∈ A, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) {L P Q : Finset X}
    (hP : HasSplitOn A L P) (hQ : HasSplitOn A L Q) (hPL : P ⊆ L) (hQL : Q ⊆ L) {a b c d : X}
    (ha : a ∈ P ∧ a ∈ Q) (hb : b ∈ P ∧ b ∉ Q) (hc : c ∉ P ∧ c ∈ Q)
    (hd : d ∈ L ∧ d ∉ P ∧ d ∉ Q) : False := by
  have haL : a ∈ L := hPL ha.1
  have hbL : b ∈ L := hPL hb.1
  have hcL : c ∈ L := hQL hc.2
  obtain ⟨D, hD, h1⟩ := (hasSplitOn_iff_mem hPL).1 hP
  obtain ⟨E, hE, h2⟩ := (hasSplitOn_iff_mem hQL).1 hQ
  have key : ∀ p q r s : X, p ∈ D → p ∈ E → q ∈ D → q ∉ E → r ∉ D → r ∈ E → s ∉ D → s ∉ E →
      False := by
    intro p q r s hp1 hp2 hq1 hq2 hr1 hr2 hs1 hs2
    rcases hlam D hD E hE with h | h | h
    · exact hq2 (h hq1)
    · exact hr1 (h hr2)
    · exact disjoint_left.1 h hp1 hp2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact key a b c d ((h1 a haL).2 ha.1) ((h2 a haL).2 ha.2) ((h1 b hbL).2 hb.1)
      (fun h => hb.2 ((h2 b hbL).1 h)) (fun h => hc.1 ((h1 c hcL).1 h)) ((h2 c hcL).2 hc.2)
      (fun h => hd.2.1 ((h1 d hd.1).1 h)) (fun h => hd.2.2 ((h2 d hd.1).1 h))
  · exact key b a d c ((h1 b hbL).2 hb.1) ((h2 b hbL).2 hb.2) ((h1 a haL).2 ha.1)
      (fun h => (h2 a haL).1 h ha.2) (fun h => hd.2.1 ((h1 d hd.1).1 h)) ((h2 d hd.1).2 hd.2.2)
      (fun h => hc.1 ((h1 c hcL).1 h)) (fun h => (h2 c hcL).1 h hc.2)
  · exact key c d a b ((h1 c hcL).2 hc.1) ((h2 c hcL).2 hc.2) ((h1 d hd.1).2 hd.2.1)
      (fun h => hd.2.2 ((h2 d hd.1).1 h)) (fun h => (h1 a haL).1 h ha.1) ((h2 a haL).2 ha.2)
      (fun h => (h1 b hbL).1 h hb.1) (fun h => hb.2 ((h2 b hbL).1 h))
  · exact key d c b a ((h1 d hd.1).2 hd.2.1) ((h2 d hd.1).2 hd.2.2) ((h1 c hcL).2 hc.1)
      (fun h => (h2 c hcL).1 h hc.2) (fun h => (h1 b hbL).1 h hb.1) ((h2 b hbL).2 hb.2)
      (fun h => (h1 a haL).1 h ha.1) (fun h => (h2 a haL).1 h ha.2)

omit [Fintype X] in
/-- **The edge of a species is unique.** In a laminar family, if the species `x ∉ C` hangs on the
edges `σ | C - σ` and `U | C - U` of `C` (the splits `σ ∪ {x}`, `σ`, `U ∪ {x}`, `U` on
`C ∪ {x}`), the two edges are the same. -/
theorem eq_or_eq_sdiff_of_hasSplitOn {A : Finset (Finset X)}
    (hlam : ∀ U ∈ A, ∀ V ∈ A, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) {C σ U : Finset X} {x : X}
    (hx : x ∉ C) (hσC : σ ⊆ C) (hUC : U ⊆ C) (hσ : σ.Nonempty) (hσ' : (C \ σ).Nonempty)
    (hU : U.Nonempty) (hU' : (C \ U).Nonempty)
    (h₁ : HasSplitOn A (insert x C) (insert x σ)) (h₂ : HasSplitOn A (insert x C) σ)
    (h₃ : HasSplitOn A (insert x C) (insert x U)) (h₄ : HasSplitOn A (insert x C) U) :
    σ = U ∨ σ = C \ U := by
  have s₁ : insert x σ ⊆ insert x C := insert_subset_insert x hσC
  have s₂ : σ ⊆ insert x C := hσC.trans (subset_insert x C)
  have s₃ : insert x U ⊆ insert x C := insert_subset_insert x hUC
  have s₄ : U ⊆ insert x C := hUC.trans (subset_insert x C)
  have hxσ : x ∉ σ := fun h => hx (hσC h)
  have hxU : x ∉ U := fun h => hx (hUC h)
  have hne : ∀ {y}, y ∈ C → y ≠ x := fun hy h => hx (h ▸ hy)
  by_cases ha : (σ ∩ U).Nonempty
  · obtain ⟨a, ha'⟩ := ha
    obtain ⟨haσ, haU⟩ := mem_inter.1 ha'
    by_cases hd : (C \ (σ ∪ U)).Nonempty
    · obtain ⟨d, hd'⟩ := hd
      obtain ⟨hdC, hdσU⟩ := Finset.mem_sdiff.1 hd'
      rw [mem_union, not_or] at hdσU
      left
      refine Subset.antisymm (fun b hbσ => ?_) (fun c hcU => ?_)
      · by_contra hbU
        exact not_four_of_hasSplitOn hlam h₂ h₃ s₂ s₃ (a := a) (b := b) (c := x) (d := d)
          ⟨haσ, mem_insert_of_mem haU⟩ ⟨hbσ, by simp [hne (hσC hbσ), hbU]⟩
          ⟨hxσ, mem_insert_self x U⟩ ⟨mem_insert_of_mem hdC, hdσU.1, by simp [hne hdC, hdσU.2]⟩
      · by_contra hcσ
        exact not_four_of_hasSplitOn hlam h₁ h₄ s₁ s₄ (a := a) (b := x) (c := c) (d := d)
          ⟨mem_insert_of_mem haσ, haU⟩ ⟨mem_insert_self x σ, hxU⟩
          ⟨by simp [hne (hUC hcU), hcσ], hcU⟩
          ⟨mem_insert_of_mem hdC, by simp [hne hdC, hdσU.1], hdσU.2⟩
    · exfalso
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hd
      have hb : (σ \ U).Nonempty := by
        rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty_iff_subset]
        intro hσU
        obtain ⟨y, hy⟩ := hU'
        rw [Finset.mem_sdiff] at hy
        rcases mem_union.1 (hd hy.1) with h | h
        · exact hy.2 (hσU h)
        · exact hy.2 h
      have hc : (U \ σ).Nonempty := by
        rw [← ne_empty_iff_nonempty, Ne, sdiff_eq_empty_iff_subset]
        intro hUσ
        obtain ⟨y, hy⟩ := hσ'
        rw [Finset.mem_sdiff] at hy
        rcases mem_union.1 (hd hy.1) with h | h
        · exact hy.2 h
        · exact hy.2 (hUσ h)
      obtain ⟨b, hb'⟩ := hb
      obtain ⟨hbσ, hbU⟩ := Finset.mem_sdiff.1 hb'
      obtain ⟨c, hc'⟩ := hc
      obtain ⟨hcU, hcσ⟩ := Finset.mem_sdiff.1 hc'
      exact not_four_of_hasSplitOn hlam h₂ h₄ s₂ s₄ (a := a) (b := b) (c := c) (d := x)
        ⟨haσ, haU⟩ ⟨hbσ, hbU⟩ ⟨hcσ, hcU⟩ ⟨mem_insert_self x C, hxσ, hxU⟩
  · right
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at ha
    have hcov : C ⊆ σ ∪ U := by
      intro d hdC
      by_contra hdσU
      rw [mem_union, not_or] at hdσU
      obtain ⟨b, hb⟩ := hσ
      obtain ⟨c, hc⟩ := hU
      exact not_four_of_hasSplitOn hlam h₁ h₃ s₁ s₃ (a := x) (b := b) (c := c) (d := d)
        ⟨mem_insert_self x σ, mem_insert_self x U⟩
        ⟨mem_insert_of_mem hb, by simp [hne (hσC hb), disjoint_left.1 ha hb]⟩
        ⟨by simp [hne (hUC hc), disjoint_right.1 ha hc], mem_insert_of_mem hc⟩
        ⟨mem_insert_of_mem hdC, by simp [hne hdC, hdσU.1], by simp [hne hdC, hdσU.2]⟩
    ext y
    rw [Finset.mem_sdiff]
    constructor
    · intro hy
      exact ⟨hσC hy, disjoint_left.1 ha hy⟩
    · rintro ⟨hy, hyU⟩
      exact (mem_union.1 (hcov hy)).resolve_right hyU

/-- An edge of a rooted binary tree on `C₀`, given by one of its sides `U`: `U` is a nonempty proper
subset of `C₀` and the edge is `{U, C₀ - U}`. -/
theorem eq_pair_of_mem_edgesOf {S : Finset (Finset X)} {C₀ : Finset X}
    (hS : IsBinaryClusterTree univ C₀ S) {e : Finset (Finset X)} (he : e ∈ edgesOf S C₀)
    {U : Finset X} (hU : U ∈ e) : U ⊆ C₀ ∧ U.Nonempty ∧ (C₀ \ U).Nonempty ∧ e = {U, C₀ \ U} := by
  obtain ⟨V, hV, rfl⟩ := mem_image.1 he
  obtain ⟨hVC, hV⟩ := mem_erase.1 hV
  have hVsub := hS.subset V hV
  have hVne := hS.nonempty V hV
  have hCV : (C₀ \ V).Nonempty := by
    obtain ⟨y, hy, hyV⟩ := not_subset.1 fun h' => hVC (Subset.antisymm hVsub h')
    exact ⟨y, Finset.mem_sdiff.2 ⟨hy, hyV⟩⟩
  rcases mem_insert.1 hU with rfl | hU
  · exact ⟨hVsub, hVne, hCV, rfl⟩
  · rw [mem_singleton] at hU
    subst hU
    refine ⟨sdiff_subset, hCV, ?_, ?_⟩
    · rwa [Finset.sdiff_sdiff_eq_self hVsub]
    · rw [Finset.sdiff_sdiff_eq_self hVsub, pair_comm]

/-- Two edges of a rooted binary tree with a common side are equal. -/
theorem eq_of_mem_edgesOf {S : Finset (Finset X)} {C₀ : Finset X}
    (hS : IsBinaryClusterTree univ C₀ S) {e e' : Finset (Finset X)} (he : e ∈ edgesOf S C₀)
    (he' : e' ∈ edgesOf S C₀) {U : Finset X} (hU : U ∈ e) (hU' : U ∈ e') : e = e' := by
  rw [(eq_pair_of_mem_edgesOf hS he hU).2.2.2, (eq_pair_of_mem_edgesOf hS he' hU').2.2.2]

/-- In a rooted binary tree on `C₀`, a side `σ` that is `U` or `C₀ - U` for a side `U` of an edge
is a side of that edge. -/
theorem mem_edge_of_eq_or_eq_sdiff {S : Finset (Finset X)} {C₀ : Finset X}
    (hS : IsBinaryClusterTree univ C₀ S) {e : Finset (Finset X)} (he : e ∈ edgesOf S C₀)
    {U σ : Finset X} (hU : U ∈ e) (h : σ = U ∨ σ = C₀ \ U) : σ ∈ e := by
  rw [(eq_pair_of_mem_edgesOf hS he hU).2.2.2]
  rcases h with rfl | rfl
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_singleton_self _)

/-- **Transfer of splits** between trees: a split on `Y` of a family whose quartet trees on `Y` a
rooted binary tree `R₁` on `C₁ ⊇ Y` displays is a split of `R₁`. -/
theorem HasSplitOn.transfer {R₁ R₂ : Finset (Finset X)} {C₁ Y S : Finset X}
    (h : HasSplitOn R₂ Y S) (hR₁ : IsBinaryClusterTree univ C₁ R₁) (hY : Y ⊆ C₁)
    (himp : ∀ s : QuartetTree X, s.taxa ⊆ Y → Displays R₂ s → Displays R₁ s) (hSY : S ⊆ Y)
    (hS : S.Nonempty) (hS' : (Y \ S).Nonempty) : HasSplitOn R₁ Y S :=
  exists_hasSplit_of_displays_imp hR₁ hY himp hSY hS hS' h

omit [Fintype X] in
/-- A split on `L` gives a split on `L ∪ {y}`, with `y` on one side or the other. -/
theorem HasSplitOn.insert {A : Finset (Finset X)} {L P : Finset X} {y : X} (h : HasSplitOn A L P)
    (hy : y ∉ L) (hP : P ⊆ L) :
    HasSplitOn A (insert y L) P ∨ HasSplitOn A (insert y L) (insert y P) := by
  have hyP : y ∉ P := fun h' => hy (hP h')
  obtain ⟨D, hD, h | h⟩ := h <;> by_cases hyD : y ∈ D
  · exact Or.inr ⟨D, hD, Or.inl (by rw [inter_insert_of_mem hyD, h])⟩
  · exact Or.inl ⟨D, hD, Or.inl (by rw [inter_insert_of_notMem hyD, h])⟩
  · exact Or.inl ⟨D, hD, Or.inr (by rw [inter_insert_of_mem hyD, h, insert_sdiff_of_notMem _ hyP])⟩
  · exact Or.inr ⟨D, hD, Or.inr (by rw [inter_insert_of_notMem hyD, h, insert_sdiff_insert,
      sdiff_insert_of_notMem hy])⟩

omit [Fintype X] in
/-- A split side on `L ⊆ L'` extends to a split side on `L'`. -/
theorem HasSplitOn.exists_extend {A : Finset (Finset X)} {L L' P : Finset X} (h : HasSplitOn A L P)
    (hL : L ⊆ L') (hP : P ⊆ L) : ∃ K ⊆ L', K ∩ L = P ∧ HasSplitOn A L' K := by
  obtain ⟨D, hD, h | h⟩ := h
  · refine ⟨D ∩ L', inter_subset_right, ?_, D, hD, Or.inl rfl⟩
    rw [inter_assoc, inter_eq_right.2 hL, h]
  · refine ⟨L' \ D, sdiff_subset, ?_, D, hD, Or.inr ?_⟩
    · ext x
      have hx := Finset.ext_iff.1 h x
      have hLx := @hL x
      have hPx := @hP x
      simp only [mem_inter, Finset.mem_sdiff] at hx ⊢
      tauto
    · rw [sdiff_sdiff_right_self, inter_comm]

omit [Fintype X] in
/-- **Quartet trees from splits.** If every split on `L` of `T₁` with two species or more on each
side is a split of `T₂`, then `T₂` displays the quartet trees on `L` that `T₁` displays. -/
theorem displays_of_hasSplitOn_imp {T₁ T₂ : Finset (Finset X)} {L : Finset X}
    (h : ∀ K ⊆ L, 2 ≤ K.card → 2 ≤ (L \ K).card → HasSplitOn T₁ L K → HasSplitOn T₂ L K)
    {s : QuartetTree X} (hs : s.taxa ⊆ L) (hd : Displays T₁ s) : Displays T₂ s := by
  obtain ⟨D, hD, hDs⟩ := hd
  have h2 := s.card_of_mem hDs
  have h2' := s.card_of_mem (s.sdiff_mem hDs)
  have hsub : D ∩ s.taxa ⊆ D ∩ L := inter_subset_inter_left hs
  have hsub' : s.taxa \ (D ∩ s.taxa) ⊆ L \ (D ∩ L) := by
    intro x hx
    simp only [Finset.mem_sdiff, mem_inter, not_and] at hx ⊢
    exact ⟨hs hx.1, fun hxD _ => hx.2 hxD hx.1⟩
  obtain ⟨E, hE, hE'⟩ := h (D ∩ L) inter_subset_right (h2 ▸ card_le_card hsub)
    (h2' ▸ card_le_card hsub') ⟨D, hD, Or.inl rfl⟩
  have htr : ∀ F : Finset X, F ∩ L ∩ s.taxa = F ∩ s.taxa := fun F => by
    rw [inter_assoc, inter_eq_right.2 hs]
  refine ⟨E, hE, ?_⟩
  rcases hE' with hE' | hE'
  · rw [← htr E, hE', htr]
    exact hDs
  · have : E ∩ s.taxa = s.taxa \ (D ∩ s.taxa) := by
      rw [← htr E, hE']
      ext x
      have := @hs x
      simp only [mem_inter, Finset.mem_sdiff]
      tauto
    rw [this]
    exact s.sdiff_mem hDs

omit [Fintype X] in
/-- **The splits with a given trace.** In a laminar family, two split sides on `L` with the same
trace `σ` on `C ⊆ L` are equal, unless some species of `L - C` hangs on the edge `σ | C - σ`. -/
theorem eq_of_hasSplitOn_of_inter_eq {T : Finset (Finset X)} {L C P₁ P₂ σ : Finset X}
    (h₁ : HasSplitOn T L P₁) (h₂ : HasSplitOn T L P₂) (hP₁ : P₁ ⊆ L) (hP₂ : P₂ ⊆ L)
    (e₁ : P₁ ∩ C = σ) (e₂ : P₂ ∩ C = σ)
    (hno : ∀ x ∈ L, x ∉ C →
      ¬ (HasSplitOn T (insert x C) (insert x σ) ∧ HasSplitOn T (insert x C) σ)) (hC : C ⊆ L) :
    P₁ = P₂ := by
  have key : ∀ {Q₁ Q₂ : Finset X}, HasSplitOn T L Q₁ → HasSplitOn T L Q₂ → Q₁ ∩ C = σ →
      Q₂ ∩ C = σ → ∀ x ∈ Q₁, x ∈ Q₂ ∨ x ∉ L := by
    intro Q₁ Q₂ g₁ g₂ f₁ f₂ x hx₁
    by_contra hx
    rw [not_or, not_not] at hx
    obtain ⟨hx₂, hxL⟩ := hx
    have hxC : x ∉ C := fun h => hx₂ (mem_inter.1 (f₂ ▸ f₁ ▸ mem_inter.2 ⟨hx₁, h⟩)).1
    have hY : insert x C ⊆ L := insert_subset hxL hC
    have t₁ := g₁.restrict hY
    have t₂ := g₂.restrict hY
    rw [inter_insert_of_mem hx₁, f₁] at t₁
    rw [inter_insert_of_notMem hx₂, f₂] at t₂
    exact hno x hxL hxC ⟨t₁, t₂⟩
  ext x
  constructor
  · intro hx
    exact (key h₁ h₂ e₁ e₂ x hx).resolve_right fun h => h (hP₁ hx)
  · intro hx
    exact (key h₂ h₁ e₂ e₁ x hx).resolve_right fun h => h (hP₂ hx)

/-- A split of `M` on `L` inside a part `L₁` of `L` is a split of a rooted binary tree `M'` on `L`
displaying the quartet trees of `M` on `L₁`, when every split side of `M'` tracing it on `L₁` lies
in `L₁`. -/
theorem hasSplitOn_of_subset_side {M M' : Finset (Finset X)} {L L₁ K : Finset X}
    (hM' : IsBinaryClusterTree univ L M') (hL₁ : L₁ ⊆ L)
    (himp : ∀ s : QuartetTree X, s.taxa ⊆ L₁ → Displays M s → Displays M' s) (hK₁ : K ⊆ L₁)
    (hK : K.Nonempty) (hK' : (L₁ \ K).Nonempty) (h : HasSplitOn M L K)
    (hpure : ∀ K₁ ⊆ L, K₁ ∩ L₁ = K → HasSplitOn M' L K₁ → K₁ ⊆ L₁) : HasSplitOn M' L K := by
  have h₁ := h.restrict hL₁
  rw [inter_eq_left.2 hK₁] at h₁
  obtain ⟨K₁, hK₁L, hK₁e, hK₁s⟩ := (h₁.transfer hM' hL₁ himp hK₁ hK hK').exists_extend hL₁ hK₁
  have := hpure K₁ hK₁L hK₁e hK₁s
  rwa [← inter_eq_left.2 this, hK₁e] at hK₁s

/-- A split of `M` on `L = L₁ ∪ L₂` cutting `C₀ ⊆ L₁ ∩ L₂` as `σ | C₀ - σ` is a split of a rooted
binary tree `M'` on `L` that agrees with `M` on `L₂`, when the tree `T₁` on `L₁`, which both
display there, has no species of `L₁ - C₀` hanging on the edge `σ | C₀ - σ`. -/
theorem hasSplitOn_of_trace_unique {M M' T₁ : Finset (Finset X)} {L L₁ L₂ C₀ K : Finset X}
    (hL : L₁ ∪ L₂ = L) (hC₁ : C₀ ⊆ L₁) (hC₂ : C₀ ⊆ L₂) (hM' : IsBinaryClusterTree univ L M')
    (hT₁ : IsBinaryClusterTree univ L₁ T₁)
    (himp₂ : ∀ s : QuartetTree X, s.taxa ⊆ L₂ → Displays M s → Displays M' s)
    (himp₁ : ∀ s : QuartetTree X, s.taxa ⊆ L₁ → Displays M s → Displays T₁ s)
    (himp₁' : ∀ s : QuartetTree X, s.taxa ⊆ L₁ → Displays M' s → Displays T₁ s)
    (hKL : K ⊆ L) (hσ : (K ∩ C₀).Nonempty) (hσ' : (C₀ \ K).Nonempty)
    (hno : ∀ x ∈ L₁, x ∉ C₀ → ¬ (HasSplitOn T₁ (insert x C₀) (insert x (K ∩ C₀)) ∧
      HasSplitOn T₁ (insert x C₀) (K ∩ C₀)))
    (h : HasSplitOn M L K) : HasSplitOn M' L K := by
  have hL₁ : L₁ ⊆ L := hL ▸ subset_union_left
  have hL₂ : L₂ ⊆ L := hL ▸ subset_union_right
  obtain ⟨c, hc⟩ := hσ'
  obtain ⟨hcC, hcK⟩ := Finset.mem_sdiff.1 hc
  -- the side on `L₂`, carried to `M'` and extended to `L`
  have hne₂ : (K ∩ L₂).Nonempty := hσ.mono (inter_subset_inter_left hC₂)
  have hne₂' : (L₂ \ (K ∩ L₂)).Nonempty :=
    ⟨c, Finset.mem_sdiff.2 ⟨hC₂ hcC, fun h' => hcK (mem_inter.1 h').1⟩⟩
  obtain ⟨K₂, hK₂L, hK₂e, hK₂s⟩ := ((h.restrict hL₂).transfer hM' hL₂ himp₂ inter_subset_right
    hne₂ hne₂').exists_extend hL₂ inter_subset_right
  -- both traces on `L₁` are splits of `T₁` tracing `σ` on `C₀`
  have htr : ∀ F : Finset X, F ∩ L₂ ∩ C₀ = F ∩ C₀ := fun F => by
    rw [inter_assoc, inter_eq_right.2 hC₂]
  have htr₁ : ∀ F : Finset X, F ∩ L₁ ∩ C₀ = F ∩ C₀ := fun F => by
    rw [inter_assoc, inter_eq_right.2 hC₁]
  have hσ₂ : K₂ ∩ C₀ = K ∩ C₀ := by rw [← htr K₂, hK₂e, htr]
  have hne₁ : ∀ F : Finset X, F ∩ C₀ = K ∩ C₀ → (F ∩ L₁).Nonempty ∧ (L₁ \ (F ∩ L₁)).Nonempty :=
    fun F hF => ⟨(hF ▸ hσ).mono (inter_subset_inter_left hC₁),
      ⟨c, Finset.mem_sdiff.2 ⟨hC₁ hcC, fun h' =>
        hcK (mem_inter.1 (hF ▸ mem_inter.2 ⟨(mem_inter.1 h').1, hcC⟩ : c ∈ K ∩ C₀)).1⟩⟩⟩
  have hA₁ := (h.restrict hL₁).transfer hT₁ Subset.rfl himp₁ inter_subset_right
    (hne₁ K rfl).1 (hne₁ K rfl).2
  have hA₂ := (hK₂s.restrict hL₁).transfer hT₁ Subset.rfl himp₁' inter_subset_right
    (hne₁ K₂ hσ₂).1 (hne₁ K₂ hσ₂).2
  have heq := eq_of_hasSplitOn_of_inter_eq hA₁ hA₂ inter_subset_right inter_subset_right
    (htr₁ K) (by rw [htr₁, hσ₂]) hno hC₁
  have hK₂K : K₂ = K := by
    ext z
    constructor
    · intro hz
      rcases mem_union.1 (hL ▸ hK₂L hz : z ∈ L₁ ∪ L₂) with h' | h'
      · exact (mem_inter.1 (heq ▸ mem_inter.2 ⟨hz, h'⟩ : z ∈ K ∩ L₁)).1
      · exact (mem_inter.1 (hK₂e ▸ mem_inter.2 ⟨hz, h'⟩ : z ∈ K ∩ L₂)).1
    · intro hz
      rcases mem_union.1 (hL ▸ hKL hz : z ∈ L₁ ∪ L₂) with h' | h'
      · exact (mem_inter.1 (heq.symm ▸ mem_inter.2 ⟨hz, h'⟩ : z ∈ K₂ ∩ L₁)).1
      · exact (mem_inter.1 (hK₂e.symm ▸ mem_inter.2 ⟨hz, h'⟩ : z ∈ K₂ ∩ L₂)).1
  rwa [hK₂K] at hK₂s

/-! ### Existence of the merge -/

/-- **Every new species hangs on an edge.** In a rooted binary tree on `L_B ⊇ Z ∪ {y}`, with
`y ∉ Z` and `|Z| ≥ 2`, the species `y` hangs on an edge `P | Z - P` of the tree restricted to `Z`:
the tree has the splits `P` and `P ∪ {y}` on `Z ∪ {y}`. -/
theorem exists_hasSplitOn_insert {B : Finset (Finset X)} {LB Z : Finset X} {y : X}
    (hB : IsBinaryClusterTree univ LB B) (hZ : insert y Z ⊆ LB) (hy : y ∉ Z) (hZ2 : 2 ≤ Z.card) :
    ∃ P ⊆ Z, P.Nonempty ∧ (Z \ P).Nonempty ∧ HasSplitOn B (insert y Z) P ∧
      HasSplitOn B (insert y Z) (insert y P) := by
  have hcard : (insert y Z).card = Z.card + 1 := card_insert_of_notMem hy
  obtain ⟨D, hDF, hmin⟩ := (B.filter fun D => y ∈ D ∧ 2 ≤ (D ∩ insert y Z).card).exists_min_image
    (fun D => (D ∩ insert y Z).card) ⟨LB, mem_filter.2 ⟨hB.self_mem, hZ (mem_insert_self y Z), by
      rw [inter_eq_right.2 hZ]; omega⟩⟩
  obtain ⟨hD, hyD, hD2⟩ := mem_filter.1 hDF
  obtain ⟨D₁, h₁, D₂, h₂, hne₁, hne₂, hdisj, hun⟩ :=
    exists_split_of_isBinaryClusterTree hB (insert y Z) D hD hD2
  -- the child containing `y` meets `Z ∪ {y}` in `y` alone
  have key : ∀ E₁ ∈ B, ∀ E₂ ∈ B, (E₂ ∩ insert y Z).Nonempty →
      Disjoint (E₁ ∩ insert y Z) (E₂ ∩ insert y Z) →
      E₁ ∩ insert y Z ∪ E₂ ∩ insert y Z = D ∩ insert y Z → y ∈ E₁ →
      ∃ P ⊆ Z, P.Nonempty ∧ (Z \ P).Nonempty ∧ HasSplitOn B (insert y Z) P ∧
        HasSplitOn B (insert y Z) (insert y P) := by
    intro E₁ hE₁ E₂ hE₂ hne hd hu hyE₁
    have hyE₁' : y ∈ E₁ ∩ insert y Z := mem_inter.2 ⟨hyE₁, mem_insert_self y Z⟩
    have hE₁y : E₁ ∩ insert y Z = {y} := by
      by_contra hne'
      have h2 : 2 ≤ (E₁ ∩ insert y Z).card := by
        have := card_pos.2 ⟨y, hyE₁'⟩
        have : (E₁ ∩ insert y Z).card ≠ 1 := fun h1 => by
          obtain ⟨a, ha⟩ := card_eq_one.1 h1
          rw [ha, mem_singleton] at hyE₁'
          exact hne' (hyE₁' ▸ ha)
        omega
      have hlt : (E₁ ∩ insert y Z).card < (D ∩ insert y Z).card := by
        rw [← hu, card_union_of_disjoint hd]
        have := card_pos.2 hne
        omega
      exact absurd (hmin E₁ (mem_filter.2 ⟨hE₁, hyE₁, h2⟩)) (not_le.2 hlt)
    have hyP₀ : y ∉ E₂ ∩ insert y Z := fun h => disjoint_left.1 hd hyE₁' h
    have hP₀Z : E₂ ∩ insert y Z ⊆ Z := fun z hz => by
      rcases mem_insert.1 (mem_inter.1 hz).2 with rfl | h
      · exact absurd hz hyP₀
      · exact h
    have hDP₀ : D ∩ insert y Z = insert y (E₂ ∩ insert y Z) := by
      rw [← hu, hE₁y]
      exact (insert_eq y _).symm
    by_cases hP₀' : (Z \ (E₂ ∩ insert y Z)).Nonempty
    · exact ⟨E₂ ∩ insert y Z, hP₀Z, hne, hP₀', ⟨E₂, hE₂, Or.inl rfl⟩, ⟨D, hD, Or.inl hDP₀⟩⟩
    · -- `y` above the root of the tree on `Z`: the edge between the two children of the root
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hP₀'
      have hP₀eq : E₂ ∩ insert y Z = Z := Subset.antisymm hP₀Z hP₀'
      obtain ⟨F₁, hF₁, F₂, hF₂, hn₁, hn₂, hd', hu'⟩ :=
        exists_split_of_isBinaryClusterTree hB (insert y Z) E₂ hE₂ (by rw [hP₀eq]; exact hZ2)
      rw [hP₀eq] at hu'
      have hmem : ∀ z, z ∈ Z ↔ z ∈ F₁ ∩ insert y Z ∨ z ∈ F₂ ∩ insert y Z := fun z => by
        rw [← mem_union, hu']
      have hF₁Z : F₁ ∩ insert y Z ⊆ Z := fun z hz => (hmem z).2 (Or.inl hz)
      have hF₂Z : F₂ ∩ insert y Z = Z \ (F₁ ∩ insert y Z) := by
        ext z
        rw [Finset.mem_sdiff]
        constructor
        · intro hz
          exact ⟨(hmem z).2 (Or.inr hz), fun h => disjoint_left.1 hd' h hz⟩
        · rintro ⟨hz, hz'⟩
          exact ((hmem z).1 hz).resolve_left hz'
      refine ⟨F₁ ∩ insert y Z, hF₁Z, hn₁, hF₂Z ▸ hn₂, ⟨F₁, hF₁, Or.inl rfl⟩, ⟨F₂, hF₂, Or.inr ?_⟩⟩
      rw [hF₂Z, insert_sdiff_insert, sdiff_insert_of_notMem hy]
  have hyu : y ∈ D₁ ∩ insert y Z ∪ D₂ ∩ insert y Z :=
    hun ▸ mem_inter.2 ⟨hyD, mem_insert_self y Z⟩
  rcases mem_union.1 hyu with h | h
  · exact key D₁ h₁ D₂ h₂ hne₂ hdisj hun (mem_inter.1 h).1
  · exact key D₂ h₂ D₁ h₁ hne₁ hdisj.symm (by rw [union_comm]; exact hun) (mem_inter.1 h).1

omit [Fintype X] in
/-- **The side of a new species.** In a laminar family where the species `y ∉ Z` hangs on the edge
`P | Z - P` (the splits `P` and `P ∪ {y}` on `Z ∪ {y}`), for every other split `Q | Z - Q` of `Z`
the side of `Q` taking `y` is the one containing `P` or `Z - P`. -/
theorem side_of_hasSplitOn {T : Finset (Finset X)}
    (hlam : ∀ U ∈ T, ∀ V ∈ T, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V) {Z P Q : Finset X} {y : X}
    (hy : y ∉ Z) (hPZ : P ⊆ Z) (hQZ : Q ⊆ Z) (hP : P.Nonempty) (hP' : (Z \ P).Nonempty)
    (hQ : Q.Nonempty) (hQ' : (Z \ Q).Nonempty) (hQP : Q ≠ P) (hQP' : Q ≠ Z \ P)
    (a : HasSplitOn T (insert y Z) P) (b : HasSplitOn T (insert y Z) (insert y P)) :
    (HasSplitOn T (insert y Z) (insert y Q) → P ⊆ Q ∨ Z \ P ⊆ Q) ∧
      (HasSplitOn T (insert y Z) Q → ¬ (P ⊆ Q ∨ Z \ P ⊆ Q)) := by
  have hyP : y ∉ P := fun h => hy (hPZ h)
  have hyQ : y ∉ Q := fun h => hy (hQZ h)
  have sP : P ⊆ insert y Z := hPZ.trans (subset_insert y Z)
  have sQ : Q ⊆ insert y Z := hQZ.trans (subset_insert y Z)
  have sP' : insert y P ⊆ insert y Z := insert_subset_insert y hPZ
  have sQ' : insert y Q ⊆ insert y Z := insert_subset_insert y hQZ
  have hne : ∀ {z}, z ∈ Z → z ≠ y := fun hz h => hy (h ▸ hz)
  constructor
  · intro c
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨p, hpP, hpQ⟩ := not_subset.1 hcon.1
    obtain ⟨z, hzP, hzQ⟩ := not_subset.1 hcon.2
    obtain ⟨hzZ, hzP'⟩ := Finset.mem_sdiff.1 hzP
    have hQP'' : Q ⊆ P := by
      intro q hq
      by_contra hqP
      exact not_four_of_hasSplitOn hlam c b sQ' sP' (a := y) (b := q) (c := p) (d := z)
        ⟨mem_insert_self _ _, mem_insert_self _ _⟩
        ⟨mem_insert_of_mem hq, by simp [hne (hQZ hq), hqP]⟩
        ⟨by simp [hne (hPZ hpP), hpQ], mem_insert_of_mem hpP⟩
        ⟨mem_insert_of_mem hzZ, by simp [hne hzZ, hzQ], by simp [hne hzZ, hzP']⟩
    obtain ⟨q, hq⟩ := hQ
    exact not_four_of_hasSplitOn hlam c a sQ' sP (a := q) (b := y) (c := p) (d := z)
      ⟨mem_insert_of_mem hq, hQP'' hq⟩ ⟨mem_insert_self _ _, hyP⟩
      ⟨by simp [hne (hPZ hpP), hpQ], hpP⟩ ⟨mem_insert_of_mem hzZ, by simp [hne hzZ, hzQ], hzP'⟩
  · intro c hside
    rcases hside with hPQ | hPQ
    · obtain ⟨q, hqQ, hqP⟩ := not_subset.1 fun h => hQP (Subset.antisymm h hPQ)
      obtain ⟨p, hp⟩ := hP
      obtain ⟨z, hz⟩ := hQ'
      obtain ⟨hzZ, hzQ⟩ := Finset.mem_sdiff.1 hz
      have hzP : z ∉ P := fun h => hzQ (hPQ h)
      exact not_four_of_hasSplitOn hlam c b sQ sP' (a := p) (b := q) (c := y) (d := z)
        ⟨hPQ hp, mem_insert_of_mem hp⟩ ⟨hqQ, by simp [hne (hQZ hqQ), hqP]⟩
        ⟨hyQ, mem_insert_self _ _⟩
        ⟨mem_insert_of_mem hzZ, hzQ, by simp [hne hzZ, hzP]⟩
    · obtain ⟨a', ha'Q, ha'P⟩ : ∃ a ∈ Q, a ∈ P := by
        by_contra hcon
        push Not at hcon
        exact hQP' (Subset.antisymm (fun q hq => Finset.mem_sdiff.2 ⟨hQZ hq, hcon q hq⟩) hPQ)
      obtain ⟨b', hb'⟩ := hP'
      obtain ⟨c', hc'⟩ := hQ'
      obtain ⟨hc'Z, hc'Q⟩ := Finset.mem_sdiff.1 hc'
      have hc'P : c' ∈ P := by
        by_contra h
        exact hc'Q (hPQ (Finset.mem_sdiff.2 ⟨hc'Z, h⟩))
      exact not_four_of_hasSplitOn hlam c a sQ sP (a := a') (b := b') (c := c') (d := y)
        ⟨ha'Q, ha'P⟩ ⟨hPQ hb', (Finset.mem_sdiff.1 hb').2⟩ ⟨hc'Q, hc'P⟩
        ⟨mem_insert_self _ _, hyQ, hyP⟩

/-- **Placing a species on the same edge** (one direction). Let `T₁` and `T₂` agree on `Z`, with
`T₂` a rooted binary tree, and let the species `y ∉ Z` hang in both on the same edge `P | Z - P`.
Every split of `T₁` on `Z ∪ {y}` cutting `Z` is a split of `T₂`. -/
theorem hasSplitOn_of_attach {T₁ T₂ : Finset (Finset X)} {C₂ Z P₁ P₂ Q' : Finset X} {y : X}
    (hlam₁ : ∀ U ∈ T₁, ∀ V ∈ T₁, U ⊆ V ∨ V ⊆ U ∨ Disjoint U V)
    (h₂ : IsBinaryClusterTree univ C₂ T₂) (hZ₂ : insert y Z ⊆ C₂) (hy : y ∉ Z)
    (himp : ∀ s : QuartetTree X, s.taxa ⊆ Z → Displays T₁ s → Displays T₂ s)
    (hP₁ : P₁ ⊆ Z) (hP₁ne : P₁.Nonempty) (hP₁ne' : (Z \ P₁).Nonempty) (hP : P₂ = P₁ ∨ P₂ = Z \ P₁)
    (a₁ : HasSplitOn T₁ (insert y Z) P₁) (b₁ : HasSplitOn T₁ (insert y Z) (insert y P₁))
    (a₂ : HasSplitOn T₂ (insert y Z) P₂) (b₂ : HasSplitOn T₂ (insert y Z) (insert y P₂))
    (hQ'Z : Q' ⊆ insert y Z) (hQ : (Q' ∩ Z).Nonempty) (hQ' : (Z \ Q').Nonempty)
    (h : HasSplitOn T₁ (insert y Z) Q') : HasSplitOn T₂ (insert y Z) Q' := by
  have hZ : Z ⊆ insert y Z := subset_insert y Z
  have hQZ : Q' ∩ Z ⊆ Z := inter_subset_right
  have hZQ : Z \ (Q' ∩ Z) = Z \ Q' := by
    ext z
    simp only [Finset.mem_sdiff, mem_inter]
    tauto
  have hQ'eq : Q' = Q' ∩ Z ∨ Q' = insert y (Q' ∩ Z) := by
    by_cases hyQ : y ∈ Q'
    · right
      ext z
      simp only [mem_insert, mem_inter]
      constructor
      · intro hz
        rcases mem_insert.1 (hQ'Z hz) with rfl | h'
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, h'⟩
      · rintro (rfl | ⟨hz, -⟩)
        · exact hyQ
        · exact hz
    · left
      ext z
      simp only [mem_inter]
      constructor
      · intro hz
        rcases mem_insert.1 (hQ'Z hz) with rfl | h'
        · exact absurd hz hyQ
        · exact ⟨hz, h'⟩
      · exact fun h' => h'.1
  have hlift := ((h.restrict hZ).transfer h₂ (hZ.trans hZ₂) himp hQZ hQ (hZQ ▸ hQ')).insert hy hQZ
  have hP₂ : P₂ ⊆ Z ∧ P₂.Nonempty ∧ (Z \ P₂).Nonempty := by
    rcases hP with rfl | rfl
    · exact ⟨hP₁, hP₁ne, hP₁ne'⟩
    · exact ⟨sdiff_subset, hP₁ne', by rwa [Finset.sdiff_sdiff_eq_self hP₁]⟩
  -- the four splits of the edge of `y` in `T₂`
  have hyP₂ : y ∉ P₂ := fun h' => hy (hP₂.1 h')
  have c₂ : HasSplitOn T₂ (insert y Z) (Z \ P₂) := by
    rw [← sdiff_insert_of_notMem hy, ← insert_sdiff_insert, hasSplitOn_sdiff_iff
      (insert_subset_insert y hP₂.1)]
    exact b₂
  have d₂ : HasSplitOn T₂ (insert y Z) (insert y (Z \ P₂)) := by
    rw [← insert_sdiff_of_notMem _ hyP₂, hasSplitOn_sdiff_iff (hP₂.1.trans hZ)]
    exact a₂
  by_cases hQP : Q' ∩ Z = P₂ ∨ Q' ∩ Z = Z \ P₂
  · rcases hQ'eq with h' | h' <;> rw [h'] <;> rcases hQP with h'' | h'' <;> rw [h'']
    exacts [a₂, c₂, b₂, d₂]
  push Not at hQP
  have hside : (P₁ ⊆ Q' ∩ Z ∨ Z \ P₁ ⊆ Q' ∩ Z) ↔ (P₂ ⊆ Q' ∩ Z ∨ Z \ P₂ ⊆ Q' ∩ Z) := by
    rcases hP with rfl | rfl
    · rfl
    · rw [Finset.sdiff_sdiff_eq_self hP₁]
      exact or_comm
  have hQP₁ : Q' ∩ Z ≠ P₁ ∧ Q' ∩ Z ≠ Z \ P₁ := by
    rcases hP with rfl | rfl
    · exact hQP
    · rw [Finset.sdiff_sdiff_eq_self hP₁] at hQP
      exact ⟨hQP.2, hQP.1⟩
  have s₁ := side_of_hasSplitOn hlam₁ hy hP₁ hQZ hP₁ne hP₁ne' hQ (hZQ ▸ hQ') hQP₁.1 hQP₁.2 a₁ b₁
  have s₂ := side_of_hasSplitOn h₂.laminar hy hP₂.1 hQZ hP₂.2.1 hP₂.2.2 hQ (hZQ ▸ hQ') hQP.1
    hQP.2 a₂ b₂
  rcases hQ'eq with h' | h' <;> rw [h'] at h ⊢
  · rcases hlift with h'' | h''
    · exact h''
    · exact absurd (hside.2 (s₂.1 h'')) (s₁.2 h)
  · rcases hlift with h'' | h''
    · exact absurd (hside.1 (s₁.1 h)) (s₂.2 h'')
    · exact h''

/-- **Placing a species on the same edge.** Two rooted binary trees that agree on `Z`, in which the
species `y ∉ Z` hangs on the same edge `P | Z - P`, agree on `Z ∪ {y}`. -/
theorem agrees_of_attach {T₁ T₂ : Finset (Finset X)} {C₁ C₂ Z P₁ P₂ : Finset X} {y : X}
    (h₁ : IsBinaryClusterTree univ C₁ T₁) (h₂ : IsBinaryClusterTree univ C₂ T₂)
    (hZ₁ : insert y Z ⊆ C₁) (hZ₂ : insert y Z ⊆ C₂) (hy : y ∉ Z)
    (hagr : ∀ s : QuartetTree X, s.taxa ⊆ Z → (Displays T₁ s ↔ Displays T₂ s))
    (hP₁ : P₁ ⊆ Z) (hP₁ne : P₁.Nonempty) (hP₁ne' : (Z \ P₁).Nonempty) (hP : P₂ = P₁ ∨ P₂ = Z \ P₁)
    (a₁ : HasSplitOn T₁ (insert y Z) P₁) (b₁ : HasSplitOn T₁ (insert y Z) (insert y P₁))
    (a₂ : HasSplitOn T₂ (insert y Z) P₂) (b₂ : HasSplitOn T₂ (insert y Z) (insert y P₂)) :
    ∀ s : QuartetTree X, s.taxa ⊆ insert y Z → (Displays T₁ s ↔ Displays T₂ s) := by
  have hP₂ : P₂ ⊆ Z ∧ P₂.Nonempty ∧ (Z \ P₂).Nonempty ∧ (P₁ = P₂ ∨ P₁ = Z \ P₂) := by
    rcases hP with rfl | rfl
    · exact ⟨hP₁, hP₁ne, hP₁ne', Or.inl rfl⟩
    · exact ⟨sdiff_subset, hP₁ne', by rwa [Finset.sdiff_sdiff_eq_self hP₁],
        Or.inr (Finset.sdiff_sdiff_eq_self hP₁).symm⟩
  have hcard : ∀ K ⊆ insert y Z, 2 ≤ K.card → 2 ≤ (insert y Z \ K).card →
      (K ∩ Z).Nonempty ∧ (Z \ K).Nonempty := by
    intro K hK h2 h2'
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < K.card)
    obtain ⟨c, hc, d, hd, hcd⟩ := one_lt_card.1 (by omega : 1 < (insert y Z \ K).card)
    constructor
    · by_cases hay : a = y
      · subst hay
        exact ⟨b, mem_inter.2 ⟨hb, (mem_insert.1 (hK hb)).resolve_left (Ne.symm hab)⟩⟩
      · exact ⟨a, mem_inter.2 ⟨ha, (mem_insert.1 (hK ha)).resolve_left hay⟩⟩
    · obtain ⟨hc₁, hc₂⟩ := Finset.mem_sdiff.1 hc
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_sdiff.1 hd
      by_cases hcy : c = y
      · subst hcy
        exact ⟨d, Finset.mem_sdiff.2 ⟨(mem_insert.1 hd₁).resolve_left (Ne.symm hcd), hd₂⟩⟩
      · exact ⟨c, Finset.mem_sdiff.2 ⟨(mem_insert.1 hc₁).resolve_left hcy, hc₂⟩⟩
  intro s hs
  constructor
  · exact displays_of_hasSplitOn_imp (fun K hK h2 h2' h => hasSplitOn_of_attach h₁.laminar h₂ hZ₂
      hy (fun s hs => (hagr s hs).1) hP₁ hP₁ne hP₁ne' hP a₁ b₁ a₂ b₂ hK (hcard K hK h2 h2').1
      (hcard K hK h2 h2').2 h) hs
  · exact displays_of_hasSplitOn_imp (fun K hK h2 h2' h => hasSplitOn_of_attach h₂.laminar h₁ hZ₁
      hy (fun s hs => (hagr s hs).2) hP₂.1 hP₂.2.1 hP₂.2.2.1 hP₂.2.2.2 a₂ b₂ a₁ b₁ hK
      (hcard K hK h2 h2').1 (hcard K hK h2 h2').2 h) hs

omit [Fintype X] in
/-- Placing a species changes no quartet tree on the other species. -/
theorem displays_place_iff {R : Finset (Finset X)} {V : Finset X} {y : X} (hV : V ∈ R)
    {s : QuartetTree X} (hy : y ∉ s.taxa) : Displays (place R V y) s ↔ Displays R s := by
  have htr : ∀ F : Finset X, insert y F ∩ s.taxa = F ∩ s.taxa := fun F => insert_inter_of_notMem hy
  constructor
  · rintro ⟨K, hK, hKs⟩
    rcases mem_place_iff.1 hK with hKe | hKe | ⟨W, hW, ⟨-, hKe⟩ | ⟨-, hKe⟩⟩ <;> rw [hKe] at hKs
    · exfalso
      rw [singleton_inter_of_notMem hy] at hKs
      have := s.card_of_mem hKs
      simp at this
    · exact ⟨V, hV, hKs⟩
    · exact ⟨W, hW, by rwa [htr] at hKs⟩
    · exact ⟨W, hW, hKs⟩
  · rintro ⟨W, hW, hWs⟩
    by_cases hVW : V ⊆ W
    · exact ⟨insert y W, insert_mem_place y hW hVW, by rwa [htr]⟩
    · exact ⟨W, mem_place_of_not_subset y hW hVW, hWs⟩

/-- **Existence of the merge** (proof of `dac:merge`): two rooted binary trees displaying the same
quartet trees on their common species (at least two) have a merge, obtained by placing the species
of the second missing from the first one at a time, each on its edge. -/
theorem exists_isMergeOf {A B : Finset (Finset X)} {LA LB : Finset X}
    (hA : IsBinaryClusterTree univ LA A) (hB : IsBinaryClusterTree univ LB B)
    (hC₀ : 2 ≤ (LA ∩ LB).card)
    (hAB : ∀ s : QuartetTree X, s.taxa ⊆ LA ∩ LB → (Displays A s ↔ Displays B s)) :
    ∃ M, IsMergeOf M A LA B LB := by
  suffices h : ∀ D ⊆ LB \ LA, ∃ M, IsBinaryClusterTree univ (LA ∪ D) M ∧ Agrees M LA A ∧
      Agrees M (LA ∩ LB ∪ D) B by
    obtain ⟨M, h1, h2, h3⟩ := h (LB \ LA) Subset.rfl
    refine ⟨M, ?_, h2, ?_⟩
    · rwa [union_sdiff_self_eq_union] at h1
    · have : LA ∩ LB ∪ LB \ LA = LB := by
        ext z
        simp only [mem_union, mem_inter, Finset.mem_sdiff]
        tauto
      rwa [this] at h3
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨A, by rwa [union_empty], fun s _ => Iff.rfl, ?_⟩
    rw [union_empty]
    exact hAB
  | insert y D hyD ih =>
    intro hD
    obtain ⟨hyB, hyA⟩ := Finset.mem_sdiff.1 (hD (mem_insert_self y D))
    obtain ⟨M, hM, hMA, hMB⟩ := ih ((subset_insert y D).trans hD)
    have hDB : D ⊆ LB := fun z hz => (Finset.mem_sdiff.1 (hD (mem_insert_of_mem hz))).1
    have hyZ : y ∉ LA ∩ LB ∪ D := by simp [hyA, hyD]
    have hyY : y ∉ LA ∪ D := by simp [hyA, hyD]
    have hZY : LA ∩ LB ∪ D ⊆ LA ∪ D := union_subset_union inter_subset_left Subset.rfl
    have hZ'B : insert y (LA ∩ LB ∪ D) ⊆ LB :=
      insert_subset hyB (union_subset inter_subset_right hDB)
    have hZ2 : 2 ≤ (LA ∩ LB ∪ D).card := hC₀.trans (card_le_card subset_union_left)
    obtain ⟨P, hPZ, hPne, hPne', hB₁, hB₂⟩ := exists_hasSplitOn_insert hB hZ'B hyZ hZ2
    have hBZ : HasSplitOn B (LA ∩ LB ∪ D) P := by
      have := hB₁.restrict (subset_insert y _)
      rwa [inter_eq_left.2 hPZ] at this
    obtain ⟨V, hV, hVZ⟩ := hBZ.transfer hM hZY (fun s hs hd => (hMB s hs).2 hd) hPZ hPne hPne'
    have hyV : y ∉ V := fun h => hyY (hM.subset V hV h)
    have hM' := hM.place hyY hV
    have hVZ' : (V ∩ (LA ∩ LB ∪ D)).Nonempty ∧ ((LA ∩ LB ∪ D) \ (V ∩ (LA ∩ LB ∪ D))).Nonempty ∧
        (P = V ∩ (LA ∩ LB ∪ D) ∨ P = (LA ∩ LB ∪ D) \ (V ∩ (LA ∩ LB ∪ D))) := by
      rcases hVZ with h | h <;> rw [h]
      · exact ⟨hPne, hPne', Or.inl rfl⟩
      · rw [Finset.sdiff_sdiff_eq_self hPZ]
        exact ⟨hPne', hPne, Or.inr rfl⟩
    refine ⟨place M V y, by rwa [union_insert], fun s hs => ?_, ?_⟩
    · rw [displays_place_iff hV (fun h => hyA (hs h))]
      exact hMA s hs
    · rw [union_insert]
      exact agrees_of_attach hM' hB (insert_subset_insert y hZY) hZ'B hyZ
        (fun s hs => by rw [displays_place_iff hV (fun h => hyZ (hs h))]; exact hMB s hs)
        inter_subset_right hVZ'.1 hVZ'.2.1 hVZ'.2.2
        ⟨V, self_mem_place M V y, Or.inl (by rw [inter_insert_of_notMem hyV])⟩
        ⟨insert y V, insert_mem_place y hV Subset.rfl, Or.inl (insert_inter_distrib _ _ _).symm⟩
        hB₁ hB₂

section MergeUnique

variable {S A B : Finset (Finset X)} {C₀ LA LB : Finset X} {e : Finset (Finset X)}

/-- **The species off the backbone** (proof of `dac:merge`). In a merge `M` of trees `A` and `B` as
in `exists_merge`, no split side of `M` missing `C₀` holds a species of `A` and a species of `B`:
they hang on different edges of the backbone. -/
theorem false_of_isMergeOf_of_disjoint (hS : IsBinaryClusterTree univ C₀ S)
    (hB : IsBinaryClusterTree univ LB B) (hAB : LA ∩ LB = C₀) (he : e ∈ edgesOf S C₀)
    (hAe : ∀ x ∈ LA \ C₀, AttachesOn A C₀ x e)
    (hBe : ∀ x ∈ LB \ C₀, ∃ e' ∈ edgesOf S C₀, e' ≠ e ∧ AttachesOn B C₀ x e')
    {M : Finset (Finset X)} (hM : IsMergeOf M A LA B LB) {K : Finset X}
    (hK : HasSplitOn M (LA ∪ LB) K) (hKC : Disjoint K C₀) {x y : X} (hxK : x ∈ K) (hyK : y ∈ K)
    (hx : x ∈ LA) (hy : y ∈ LB) : False := by
  have hxC : x ∉ C₀ := disjoint_left.1 hKC hxK
  have hyC : y ∉ C₀ := disjoint_left.1 hKC hyK
  have hCA : C₀ ⊆ LA := hAB ▸ inter_subset_left
  have hCB : C₀ ⊆ LB := hAB ▸ inter_subset_right
  have hyA : y ∉ LA := fun h => hyC (hAB ▸ mem_inter.2 ⟨h, hy⟩)
  have hxy : x ≠ y := fun h => hyA (h ▸ hx)
  obtain ⟨hMb, hMA, hMB⟩ := hM
  have hlam := hMb.laminar
  -- the edge of `x` in `A`, and in `M`
  obtain ⟨U, hUe, hA₁, hA₂⟩ := hAe x (Finset.mem_sdiff.2 ⟨hx, hxC⟩)
  obtain ⟨hUC, ⟨u, hu⟩, ⟨w, hw⟩, -⟩ := eq_pair_of_mem_edgesOf hS he hUe
  obtain ⟨hwC, hwU⟩ := Finset.mem_sdiff.1 hw
  have huC := hUC hu
  have hxU : x ∉ U := fun h => hxC (hUC h)
  have hyU : y ∉ U := fun h => hyC (hUC h)
  have hne : ∀ {z}, z ∈ C₀ → z ≠ x ∧ z ≠ y :=
    fun hz => ⟨fun h => hxC (h ▸ hz), fun h => hyC (h ▸ hz)⟩
  have hXA : insert x C₀ ⊆ LA := insert_subset hx hCA
  have hXL : insert x C₀ ⊆ LA ∪ LB := hXA.trans subset_union_left
  have himpA : ∀ s : QuartetTree X, s.taxa ⊆ insert x C₀ → Displays A s → Displays M s :=
    fun s hs hd => (hMA s (hs.trans hXA)).2 hd
  have hM₁ := hA₁.transfer hMb hXL himpA (insert_subset_insert x hUC) (insert_nonempty _ _)
    (by rw [insert_sdiff_insert, sdiff_insert_of_notMem hxC]; exact ⟨w, hw⟩)
  have hM₂ := hA₂.transfer hMb hXL himpA (hUC.trans (subset_insert _ _)) ⟨u, hu⟩
    ⟨x, Finset.mem_sdiff.2 ⟨mem_insert_self _ _, hxU⟩⟩
  -- the split `{x, y}` on `C₀ ∪ {x, y}`
  have hyX : y ∉ insert x C₀ := by
    rw [mem_insert, not_or]
    exact ⟨Ne.symm hxy, hyC⟩
  have hYL : insert y (insert x C₀) ⊆ LA ∪ LB := insert_subset (mem_union_right _ hy) hXL
  have hK₀ : HasSplitOn M (insert y (insert x C₀)) {x, y} := by
    have := hK.restrict hYL
    convert this using 1
    ext z
    simp only [mem_insert, mem_singleton, mem_inter]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨hxK, Or.inr (Or.inl rfl)⟩
      · exact ⟨hyK, Or.inl rfl⟩
    · rintro ⟨hzK, rfl | rfl | hz⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact absurd hz (disjoint_left.1 hKC hzK)
  have hxyY : ({x, y} : Finset X) ⊆ insert y (insert x C₀) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz ⊢
    tauto
  have hUY : U ⊆ insert y (insert x C₀) :=
    hUC.trans ((subset_insert x C₀).trans (subset_insert y _))
  -- `y` is on the side of `x` in both splits of the edge of `x`
  have hM₁' : HasSplitOn M (insert y (insert x C₀)) (insert y (insert x U)) := by
    rcases hM₁.insert hyX (insert_subset_insert x hUC) with h | h
    · exfalso
      exact not_four_of_hasSplitOn hlam hK₀ h hxyY (insert_subset (by simp) hUY)
        (a := x) (b := y) (c := u) (d := w) ⟨by simp, by simp⟩
        ⟨by simp, by simp [Ne.symm hxy, hyU]⟩ ⟨by simp [hne huC], by simp [hu]⟩
        ⟨by simp [hwC], by simp [hne hwC], by simp [hne hwC, hwU]⟩
    · exact h
  have hM₂' : HasSplitOn M (insert y (insert x C₀)) U := by
    rcases hM₂.insert hyX (hUC.trans (subset_insert _ _)) with h | h
    · exact h
    · exfalso
      exact not_four_of_hasSplitOn hlam hK₀ h hxyY (insert_subset (by simp) hUY)
        (a := y) (b := x) (c := u) (d := w) ⟨by simp, by simp⟩
        ⟨by simp, by simp [hxy, hxU]⟩ ⟨by simp [hne huC], by simp [hu]⟩
        ⟨by simp [hwC], by simp [hne hwC], by simp [hne hwC, hwU]⟩
  -- so `y` hangs on the edge of `x`, in `M` and in `B`
  have hYC : insert y C₀ ⊆ insert y (insert x C₀) := insert_subset_insert y (subset_insert x C₀)
  have hB₁ := hM₁'.restrict hYC
  have hB₂ := hM₂'.restrict hYC
  have e₁ : insert y (insert x U) ∩ insert y C₀ = insert y U := by
    rw [← insert_inter_distrib, insert_inter_of_notMem hxC, inter_eq_left.2 hUC]
  rw [e₁] at hB₁
  rw [inter_eq_left.2 (hUC.trans (subset_insert y C₀))] at hB₂
  have hYB : insert y C₀ ⊆ LB := insert_subset hy hCB
  have himpB : ∀ s : QuartetTree X, s.taxa ⊆ insert y C₀ → Displays M s → Displays B s :=
    fun s hs hd => (hMB s (hs.trans hYB)).1 hd
  have hB₁' := hB₁.transfer hB hYB himpB (insert_subset_insert y hUC) (insert_nonempty _ _)
    (by rw [insert_sdiff_insert, sdiff_insert_of_notMem hyC]; exact ⟨w, hw⟩)
  have hB₂' := hB₂.transfer hB hYB himpB (hUC.trans (subset_insert _ _)) ⟨u, hu⟩
    ⟨y, Finset.mem_sdiff.2 ⟨mem_insert_self _ _, hyU⟩⟩
  obtain ⟨e', he', hne', U', hU'e', hB₃, hB₄⟩ := hBe y (Finset.mem_sdiff.2 ⟨hy, hyC⟩)
  obtain ⟨hU'C, hU'ne, hU'ne', -⟩ := eq_pair_of_mem_edgesOf hS he' hU'e'
  have := eq_or_eq_sdiff_of_hasSplitOn hB.laminar hyC hUC hU'C ⟨u, hu⟩ ⟨w, hw⟩ hU'ne hU'ne'
    hB₁' hB₂' hB₃ hB₄
  exact hne' (eq_of_mem_edgesOf hS he' he (mem_edge_of_eq_or_eq_sdiff hS he' hU'e' this) hUe)

/-- **The splits of a merge are determined** (proof of `dac:merge`): for trees `A` and `B` as in
`exists_merge`, every split of a merge `M` on `L_A ∪ L_B` is a split of every other merge `M'`. -/
theorem hasSplitOn_of_isMergeOf (hS : IsBinaryClusterTree univ C₀ S) (hC₀ : C₀.Nonempty)
    (hA : IsBinaryClusterTree univ LA A) (hB : IsBinaryClusterTree univ LB B) (hAB : LA ∩ LB = C₀)
    (he : e ∈ edgesOf S C₀) (hAe : ∀ x ∈ LA \ C₀, AttachesOn A C₀ x e)
    (hBe : ∀ x ∈ LB \ C₀, ∃ e' ∈ edgesOf S C₀, e' ≠ e ∧ AttachesOn B C₀ x e')
    {M M' : Finset (Finset X)} (hM : IsMergeOf M A LA B LB) (hM' : IsMergeOf M' A LA B LB)
    {K : Finset X} (hKL : K ⊆ LA ∪ LB) (hK : K.Nonempty) (hK' : ((LA ∪ LB) \ K).Nonempty)
    (h : HasSplitOn M (LA ∪ LB) K) : HasSplitOn M' (LA ∪ LB) K := by
  have hCA : C₀ ⊆ LA := hAB ▸ inter_subset_left
  have hCB : C₀ ⊆ LB := hAB ▸ inter_subset_right
  have himpA : ∀ s : QuartetTree X, s.taxa ⊆ LA → Displays M s → Displays M' s :=
    fun s hs hd => (hM'.2.1 s hs).2 ((hM.2.1 s hs).1 hd)
  have himpB : ∀ s : QuartetTree X, s.taxa ⊆ LB → Displays M s → Displays M' s :=
    fun s hs hd => (hM'.2.2 s hs).2 ((hM.2.2 s hs).1 hd)
  have hfalse : ∀ {M : Finset (Finset X)}, IsMergeOf M A LA B LB → ∀ {K : Finset X},
      HasSplitOn M (LA ∪ LB) K → Disjoint K C₀ → ∀ {x y : X}, x ∈ K → y ∈ K → x ∈ LA → y ∈ LB →
        False :=
    fun hM _ hK hKC _ _ hxK hyK hx hy =>
      false_of_isMergeOf_of_disjoint hS hB hAB he hAe hBe hM hK hKC hxK hyK hx hy
  -- a split side of `M'` tracing a side missing `C₀` misses `C₀`
  have hdisj : ∀ {K K₁ L₁ : Finset X}, C₀ ⊆ L₁ → K₁ ∩ L₁ = K → Disjoint K C₀ → Disjoint K₁ C₀ :=
    fun hC₁ hK₁e hKC => by
      rw [disjoint_iff_inter_eq_empty, ← inter_eq_right.2 hC₁, ← inter_assoc, hK₁e]
      exact disjoint_iff_inter_eq_empty.1 hKC
  -- the sides missing `C₀`
  have hpure : ∀ {K : Finset X}, K ⊆ LA ∪ LB → K.Nonempty → Disjoint K C₀ →
      HasSplitOn M (LA ∪ LB) K → HasSplitOn M' (LA ∪ LB) K := by
    intro K hKL hK hKC h
    obtain ⟨c, hc⟩ := hC₀
    have hcK : c ∉ K := fun h' => disjoint_left.1 hKC h' hc
    by_cases hKA : K ⊆ LA
    · refine hasSplitOn_of_subset_side hM'.1 subset_union_left himpA hKA hK
        ⟨c, Finset.mem_sdiff.2 ⟨hCA hc, hcK⟩⟩ h fun K₁ hK₁L hK₁e hK₁s z hz => ?_
      by_contra hzA
      obtain ⟨x, hx⟩ := hK
      exact hfalse hM' hK₁s (hdisj hCA hK₁e hKC) (mem_inter.1 (hK₁e ▸ hx : x ∈ K₁ ∩ LA)).1 hz
        (hKA hx) ((mem_union.1 (hK₁L hz)).resolve_left hzA)
    · obtain ⟨y, hyK, hyA⟩ := not_subset.1 hKA
      have hyB : y ∈ LB := (mem_union.1 (hKL hyK)).resolve_left hyA
      have hKB : K ⊆ LB := fun z hz => by
        by_contra hzB
        exact hfalse hM h hKC hz hyK ((mem_union.1 (hKL hz)).resolve_right hzB) hyB
      refine hasSplitOn_of_subset_side hM'.1 subset_union_right himpB hKB hK
        ⟨c, Finset.mem_sdiff.2 ⟨hCB hc, hcK⟩⟩ h fun K₁ hK₁L hK₁e hK₁s z hz => ?_
      by_contra hzB
      exact hfalse hM' hK₁s (hdisj hCB hK₁e hKC) hz (mem_inter.1 (hK₁e ▸ hyK : y ∈ K₁ ∩ LB)).1
        ((mem_union.1 (hK₁L hz)).resolve_right hzB) hyB
  by_cases h₁ : Disjoint K C₀
  · exact hpure hKL hK h₁ h
  by_cases h₂ : C₀ ⊆ K
  · rw [← hasSplitOn_sdiff_iff hKL] at h ⊢
    exact hpure sdiff_subset hK' (disjoint_left.2 fun z hz hzC =>
        (Finset.mem_sdiff.1 hz).2 (h₂ hzC))
      h
  -- the sides cutting `C₀`
  have hσ : (K ∩ C₀).Nonempty := not_disjoint_iff_nonempty_inter.1 h₁
  obtain ⟨c, hcC, hcK⟩ := not_subset.1 h₂
  have hσ' : (C₀ \ K).Nonempty := ⟨c, Finset.mem_sdiff.2 ⟨hcC, hcK⟩⟩
  have hσ'' : (C₀ \ (K ∩ C₀)).Nonempty :=
    ⟨c, Finset.mem_sdiff.2 ⟨hcC, fun h' => hcK (mem_inter.1 h').1⟩⟩
  -- the edge `σ | C₀ - σ` carries no species of `A` or no species of `B`
  have hno : (∀ x ∈ LA, x ∉ C₀ → ¬ (HasSplitOn A (insert x C₀) (insert x (K ∩ C₀)) ∧
        HasSplitOn A (insert x C₀) (K ∩ C₀))) ∨
      (∀ y ∈ LB, y ∉ C₀ → ¬ (HasSplitOn B (insert y C₀) (insert y (K ∩ C₀)) ∧
        HasSplitOn B (insert y C₀) (K ∩ C₀))) := by
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hcA, hcB⟩ := hcon
    push Not at hcA hcB
    obtain ⟨x, hx, hxC, hx₁, hx₂⟩ := hcA
    obtain ⟨y, hy, hyC, hy₁, hy₂⟩ := hcB
    obtain ⟨U, hUe, hA₁, hA₂⟩ := hAe x (Finset.mem_sdiff.2 ⟨hx, hxC⟩)
    obtain ⟨e', he', hne, U', hU'e', hB₁, hB₂⟩ := hBe y (Finset.mem_sdiff.2 ⟨hy, hyC⟩)
    obtain ⟨hUC, hUne, hUne', -⟩ := eq_pair_of_mem_edgesOf hS he hUe
    obtain ⟨hU'C, hU'ne, hU'ne', -⟩ := eq_pair_of_mem_edgesOf hS he' hU'e'
    have h₁ := eq_or_eq_sdiff_of_hasSplitOn hA.laminar hxC inter_subset_right hUC hσ hσ'' hUne
      hUne' hx₁ hx₂ hA₁ hA₂
    have h₂ := eq_or_eq_sdiff_of_hasSplitOn hB.laminar hyC inter_subset_right hU'C hσ hσ'' hU'ne
      hU'ne' hy₁ hy₂ hB₁ hB₂
    exact hne (eq_of_mem_edgesOf hS he' he (mem_edge_of_eq_or_eq_sdiff hS he' hU'e' h₂)
      (mem_edge_of_eq_or_eq_sdiff hS he hUe h₁))
  rcases hno with hno | hno
  · exact hasSplitOn_of_trace_unique rfl hCA hCB hM'.1 hA himpB
      (fun s hs hd => (hM.2.1 s hs).1 hd) (fun s hs hd => (hM'.2.1 s hs).1 hd) hKL hσ hσ' hno h
  · exact hasSplitOn_of_trace_unique (union_comm _ _) hCB hCA hM'.1 hB himpA
      (fun s hs hd => (hM.2.2 s hs).1 hd) (fun s hs hd => (hM'.2.2 s hs).1 hd) hKL hσ hσ' hno h

/-- **Uniqueness of the merge** (`dac:merge`): two merges of trees `A` and `B` as in
`exists_merge` have the same unrooted tree. -/
theorem agrees_of_isMergeOf (hS : IsBinaryClusterTree univ C₀ S) (hC₀ : C₀.Nonempty)
    (hA : IsBinaryClusterTree univ LA A) (hB : IsBinaryClusterTree univ LB B) (hAB : LA ∩ LB = C₀)
    (he : e ∈ edgesOf S C₀) (hAe : ∀ x ∈ LA \ C₀, AttachesOn A C₀ x e)
    (hBe : ∀ x ∈ LB \ C₀, ∃ e' ∈ edgesOf S C₀, e' ≠ e ∧ AttachesOn B C₀ x e')
    {M M' : Finset (Finset X)} (hM : IsMergeOf M A LA B LB) (hM' : IsMergeOf M' A LA B LB) :
    Agrees M (LA ∪ LB) M' := by
  have key : ∀ {M M' : Finset (Finset X)}, IsMergeOf M A LA B LB → IsMergeOf M' A LA B LB →
      ∀ s : QuartetTree X, s.taxa ⊆ LA ∪ LB → Displays M s → Displays M' s :=
    fun hM hM' s hs => displays_of_hasSplitOn_imp (fun K hKL h2 h2' h =>
      hasSplitOn_of_isMergeOf hS hC₀ hA hB hAB he hAe hBe hM hM' hKL (card_pos.1 (by omega))
        (card_pos.1 (by omega)) h) hs
  exact fun s hs => ⟨key hM hM' s hs, key hM' hM s hs⟩

end MergeUnique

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
  refine ⟨exists_isMergeOf hA hB (by rw [hAB]; omega) fun s hs => ?_,
    fun M M' hM hM' => agrees_of_isMergeOf hS (card_pos.1 (by omega)) hA hB hAB he hAe hBe hM hM'⟩
  rw [hAB] at hs
  exact (hAS s hs).trans (hBS s hs).symm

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

/-- **Algorithm S3** (`alg:S3`): `TwoStepPlacement(T, 𝒢, r)`, with the subsamples `T_i` and the
shuffles `π i j` (round `j` of the call to `NaivePlacement` in round `i`) as inputs: the output tree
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

/-! ### The sets `C_{u,v}` of a rooted binary tree -/

omit [DecidableEq X] in
/-- Membership in `C_{u,v}`. -/
theorem mem_pathSpecies {H : Finset (Finset X)} {U V : Finset X} {x : X} :
    x ∈ pathSpecies H U V ↔ ¬ OnPath H U {x} V ∧ ¬ OnPath H V {x} U := by
  simp [pathSpecies]

omit [Fintype X] [DecidableEq X] in
/-- For a node `U` not containing the node `V`, `U` lies on the path from a species `x` to `V`
exactly when `x` is under `U`. -/
theorem onPath_iff_of_not_subset {H : Finset (Finset X)} {U V : Finset X} (h : ¬ V ⊆ U) (x : X) :
    OnPath H U {x} V ↔ x ∈ U := by
  simp only [OnPath, singleton_subset_iff, h, not_false_eq_true, and_true, false_and, or_false,
    and_false]

omit [Fintype X] in
/-- For nodes `U ⊆ V`, `V` is off the path from a species `x` to `U` exactly when `x` is under `V`
and below some node under `V` containing `U`. -/
theorem not_onPath_iff_of_subset {H : Finset (Finset X)} {U V : Finset X} (h : U ⊆ V) (x : X) :
    ¬ OnPath H V {x} U ↔ x ∈ V ∧ ∃ W ∈ H, W ⊂ V ∧ x ∈ W ∧ U ⊆ W := by
  unfold OnPath
  simp only [singleton_subset_iff]
  constructor
  · intro hn
    have hx : x ∈ V := by
      by_contra hx
      exact hn (Or.inr (Or.inl ⟨h, hx⟩))
    refine ⟨hx, ?_⟩
    by_contra hW
    exact hn (Or.inr (Or.inr ⟨hx, h, fun W hW' hWV hxU => hW ⟨W, hW', hWV, hxU.1, hxU.2⟩⟩))
  · rintro ⟨hx, W, hW, hWV, hxW, hUW⟩ (h1 | h1 | h1)
    · exact h1.2 h
    · exact h1.2 hx
    · exact h1.2.2 W hW hWV ⟨hxW, hUW⟩

/-- **The species hanging from a path** (proof of Proposition 8). In a rooted binary tree `H` on
all the species, let `P | Q` be a bipartition of `T_i` with `P` the trace on `T_i` of a node. There
are nodes `u, v` such that `C_{u,v}` is the set of the species `x ∉ T_i` for which `H` has, on
`T_i ∪ {x}`, the splits `P | Q ∪ {x}` and `P ∪ {x} | Q`: the species that `H` restricted to
`T_i ∪ {x}` puts on the edge `P | Q`. -/
theorem exists_pathSpecies_eq {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) {Ti P : Finset X}
    (hP : P.Nonempty) (hQ : (Ti \ P).Nonempty) (hPTi : P ⊆ Ti) {K₀ : Finset X} (hK₀ : K₀ ∈ H)
    (hK₀P : K₀ ∩ Ti = P) :
    ∃ U ∈ H, ∃ V ∈ H, ∀ x, x ∈ pathSpecies H U V ↔ x ∉ Ti ∧
      (∃ K ∈ H, K ∩ insert x Ti = P ∨ K ∩ insert x Ti = insert x Ti \ P) ∧
      (∃ K ∈ H, K ∩ insert x Ti = insert x P ∨ K ∩ insert x Ti = insert x Ti \ insert x P) := by
  set Q := Ti \ P with hQdef
  have hlam := hH.2.2.2
  -- `A`: the node of `P`
  set A := lca H P
  have hA : A ∈ H := hH.lca_mem hP
  have hPA : P ⊆ A := subset_lca H P
  have hAK₀ : A ⊆ K₀ := lca_subset hK₀ (by rw [← hK₀P]; exact inter_subset_left)
  have hATi : A ∩ Ti = P := Subset.antisymm (hK₀P ▸ inter_subset_inter_right hAK₀)
    (subset_inter hPA hPTi)
  have hAQ : Disjoint A Q := by
    rw [disjoint_left]
    intro y hyA hyQ
    have : y ∈ A ∩ Ti := mem_inter.2 ⟨hyA, (Finset.mem_sdiff.1 hyQ).1⟩
    rw [hATi] at this
    exact (Finset.mem_sdiff.1 hyQ).2 this
  have hPQ : Ti = P ∪ Q := (union_sdiff_of_subset hPTi).symm
  -- traces on `T_i`
  have htrace : ∀ K : Finset X, K ∩ Ti = P → P ⊆ K ∧ Disjoint K Q := by
    intro K hK
    refine ⟨fun y hy => ?_, disjoint_left.2 fun y hyK hyQ => ?_⟩
    · have : y ∈ K ∩ Ti := by rw [hK]; exact hy
      exact (mem_inter.1 this).1
    · have : y ∈ K ∩ Ti := mem_inter.2 ⟨hyK, (Finset.mem_sdiff.1 hyQ).1⟩
      rw [hK] at this
      exact (Finset.mem_sdiff.1 hyQ).2 this
  have htraceQ : ∀ K : Finset X, K ∩ Ti = Q → Q ⊆ K ∧ Disjoint K P := by
    intro K hK
    refine ⟨fun y hy => ?_, disjoint_left.2 fun y hyK hyP => ?_⟩
    · have : y ∈ K ∩ Ti := by rw [hK]; exact hy
      exact (mem_inter.1 this).1
    · have : y ∈ K ∩ Ti := mem_inter.2 ⟨hyK, hPTi hyP⟩
      rw [hK] at this
      exact (Finset.mem_sdiff.1 this).2 hyP
  -- traces on `T_i ∪ {x}` for `x ∉ T_i`
  have hYP : ∀ x, x ∉ Ti → insert x Ti \ P = insert x Q := fun x hx => by
    rw [insert_sdiff_of_notMem _ (fun h => hx (hPTi h))]
  have hYP' : ∀ x, x ∉ Ti → insert x Ti \ insert x P = Q := fun x hx => by
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hx]
  have hcut : ∀ (K : Finset X) (x : X) (S : Finset X), x ∉ Ti → S ⊆ Ti →
      (K ∩ insert x Ti = S ↔ x ∉ K ∧ K ∩ Ti = S) := by
    intro K x S hx hS
    constructor
    · intro h
      have hxK : x ∉ K := fun hxK => hx (hS (h ▸ mem_inter.2 ⟨hxK, mem_insert_self x Ti⟩))
      refine ⟨hxK, ?_⟩
      rw [← h, inter_insert_of_notMem hxK]
    · rintro ⟨hxK, h⟩
      rw [inter_insert_of_notMem hxK, h]
  have hcut' : ∀ (K : Finset X) (x : X) (S : Finset X), x ∉ Ti → S ⊆ Ti →
      (K ∩ insert x Ti = insert x S ↔ x ∈ K ∧ K ∩ Ti = S) := by
    intro K x S hx hS
    constructor
    · intro h
      have hxK : x ∈ K := (mem_inter.1 (h ▸ mem_insert_self x S : x ∈ K ∩ insert x Ti)).1
      refine ⟨hxK, ?_⟩
      rw [inter_insert_of_mem hxK] at h
      have := congrArg (·.erase x) h
      simp only [erase_insert_eq_erase] at this
      rw [erase_eq_of_notMem (fun h' => hx (mem_inter.1 h').2),
        erase_eq_of_notMem (fun h' => hx (hS h'))] at this
      exact this
    · rintro ⟨hxK, h⟩
      rw [inter_insert_of_mem hxK, h]
  have hQTi : Q ⊆ Ti := sdiff_subset
  -- `B`: the lowest node strictly above `A` meeting `Q`
  obtain ⟨B, hBf, hBmin'⟩ := (H.filter fun K => A ⊂ K ∧ (K ∩ Q).Nonempty).exists_min_image card
    ⟨univ, mem_filter.2 ⟨hH.1, (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun h => by
      obtain ⟨q, hq⟩ := hQ
      exact disjoint_left.1 hAQ (h ▸ mem_univ q) hq⟩), by rwa [univ_inter]⟩⟩
  obtain ⟨hB, hAB, hBQ⟩ := mem_filter.1 hBf
  have hBmin : ∀ K ∈ H, A ⊂ K → (K ∩ Q).Nonempty → B ⊆ K := by
    intro K hK hAK hKQ
    obtain ⟨a, ha⟩ := hH.2.2.1 A hA
    rcases hlam B hB K hK with h | h | h
    · exact h
    · rcases eq_or_ne K B with rfl | hne
      · exact Subset.rfl
      · exact absurd (hBmin' K (mem_filter.2 ⟨hK, hAK, hKQ⟩))
          (not_le.2 (card_lt_card (h.ssubset_of_ne hne)))
    · exact absurd (hAK.subset ha) (disjoint_left.1 h (hAB.subset ha))
  have hbetween : ∀ W ∈ H, A ⊆ W → Disjoint W Q → W ⊂ B := by
    intro W hW hAW hWQ
    obtain ⟨a, ha⟩ := hH.2.2.1 A hA
    rcases hlam W hW B hB with h | h | h
    · refine h.ssubset_of_ne fun hWB => ?_
      obtain ⟨q, hq⟩ := hBQ
      rw [← hWB] at hq
      exact disjoint_left.1 hWQ (mem_inter.1 hq).1 (mem_inter.1 hq).2
    · exfalso
      obtain ⟨q, hq⟩ := hBQ
      exact disjoint_left.1 hWQ (h (mem_inter.1 hq).1) (mem_inter.1 hq).2
    · exact absurd (hAB.subset ha) (disjoint_left.1 h (hAW ha))
  have hbetween' : ∀ W ∈ H, A ⊂ W → W ⊂ B → Disjoint W Q := by
    intro W hW hAW hWB
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun hWQ => not_subset_of_ssubset hWB (hBmin W hW hAW hWQ)
  by_cases hQB : Q ⊆ B
  · -- the edge passes through the root of the span of `T_i`: `u = A`, `v` the node of `Q`
    set C := lca H Q
    have hC : C ∈ H := hH.lca_mem hQ
    have hQC : Q ⊆ C := subset_lca H Q
    have hCB : C ⊆ B := lca_subset hB hQB
    have hAC : Disjoint A C := by
      obtain ⟨q, hq⟩ := hQ
      rcases hlam A hA C hC with h | h | h
      · exfalso
        have hAC' : A ⊂ C := (Finset.ssubset_iff_of_subset h).2
          ⟨q, hQC hq, fun hqA => disjoint_left.1 hAQ hqA hq⟩
        have hBC := hBmin C hC hAC' ⟨q, mem_inter.2 ⟨hQC hq, hq⟩⟩
        have hCeq : C = B := Subset.antisymm hCB hBC
        have hB2 : 2 ≤ B.card := by
          obtain ⟨a, ha⟩ := hH.2.2.1 A hA
          have h1 : A.card < B.card := card_lt_card hAB
          have h2 : 0 < A.card := card_pos.2 ⟨a, ha⟩
          omega
        obtain ⟨c₁, hc₁, c₂, hc₂, hc₁B, hc₂B, hd, hu, hsub⟩ :=
          exists_two_children_of_isHierarchy hH hbin hB hB2
        -- the child of `B` above `A` misses `Q`, so `Q` lies in the other child
        have hside : ∀ c ∈ H, A ⊆ c → c ⊂ B → Disjoint c Q := fun c hc hAc hcB => by
          rcases eq_or_ne A c with rfl | hne
          · exact hAQ
          · exact hbetween' c hc (hAc.ssubset_of_ne hne) hcB
        have hlt : ∀ c ∈ H, c ⊂ B → Q ⊆ c → False := fun c hc hcB hQc => by
          rw [← hCeq] at hcB
          exact not_subset_of_ssubset hcB (lca_subset hc hQc)
        rcases hsub A hA hAB with h₁ | h₁
        · refine hlt c₂ hc₂ hc₂B fun y hy => ?_
          have : y ∈ c₁ ∪ c₂ := hu ▸ hQB hy
          rcases mem_union.1 this with h' | h'
          · exact absurd hy (disjoint_left.1 (hside c₁ hc₁ h₁ hc₁B) h')
          · exact h'
        · refine hlt c₁ hc₁ hc₁B fun y hy => ?_
          have : y ∈ c₁ ∪ c₂ := hu ▸ hQB hy
          rcases mem_union.1 this with h' | h'
          · exact h'
          · exact absurd hy (disjoint_left.1 (hside c₂ hc₂ h₁ hc₂B) h')
      · exfalso
        exact disjoint_left.1 hAQ (h (hQC hq)) hq
      · exact h
    have hCA : ¬ C ⊆ A := fun h => by
      obtain ⟨q, hq⟩ := hQ
      exact disjoint_left.1 hAQ (h (hQC hq)) hq
    have hAC' : ¬ A ⊆ C := fun h => by
      obtain ⟨a, ha⟩ := hH.2.2.1 A hA
      exact disjoint_left.1 hAC ha (h ha)
    have hCTi : C ∩ Ti = Q := by
      rw [hPQ, inter_union_distrib_left, inter_eq_right.2 hQC]
      have : C ∩ P = ∅ := by
        rw [← disjoint_iff_inter_eq_empty]
        exact hAC.symm.mono_right hPA
      rw [this, empty_union]
    refine ⟨A, hA, C, hC, fun x => ?_⟩
    rw [mem_pathSpecies, onPath_iff_of_not_subset hCA, onPath_iff_of_not_subset hAC']
    constructor
    · rintro ⟨hxA, hxC⟩
      have hxTi : x ∉ Ti := by
        intro hxTi
        rw [hPQ] at hxTi
        rcases mem_union.1 hxTi with h | h
        · exact hxA (hPA h)
        · exact hxC (hQC h)
      refine ⟨hxTi, ⟨A, hA, Or.inl ((hcut A x P hxTi hPTi).2 ⟨hxA, hATi⟩)⟩,
        ⟨C, hC, Or.inr ?_⟩⟩
      rw [hYP' x hxTi]
      exact (hcut C x Q hxTi hQTi).2 ⟨hxC, hCTi⟩
    · rintro ⟨hxTi, ⟨Ka, hKa, hKa'⟩, ⟨Kb, hKb, hKb'⟩⟩
      rw [hYP x hxTi, hcut' Ka x Q hxTi hQTi] at hKa'
      rw [hYP' x hxTi, hcut Kb x Q hxTi hQTi] at hKb'
      rw [hcut Ka x P hxTi hPTi] at hKa'
      rw [hcut' Kb x P hxTi hPTi] at hKb'
      -- a cluster tracing `P` contains `A`, one tracing `Q` contains `C`
      have hP' : ∀ K ∈ H, K ∩ Ti = P → A ⊆ K ∧ Disjoint K C := fun K hK hKP => by
        have hAK := lca_subset hK (htrace K hKP).1
        refine ⟨hAK, ?_⟩
        rcases hlam K hK C hC with h | h | h
        · exact absurd (h.trans' hAK) hAC'
        · obtain ⟨q, hq⟩ := hQ
          exact absurd (h (hQC hq)) (disjoint_left.1 (htrace K hKP).2 · hq)
        · exact h
      have hQ' : ∀ K ∈ H, K ∩ Ti = Q → C ⊆ K ∧ Disjoint K A := fun K hK hKQ => by
        have hCK := lca_subset hK (htraceQ K hKQ).1
        refine ⟨hCK, ?_⟩
        rcases hlam K hK A hA with h | h | h
        · exact absurd (h.trans' hCK) hCA
        · obtain ⟨p, hp⟩ := hP
          exact absurd (h (hPA hp)) (disjoint_left.1 (htraceQ K hKQ).2 · hp)
        · exact h
      rcases hKa' with ⟨hxKa, hKaP⟩ | ⟨hxKa, hKaQ⟩ <;>
        rcases hKb' with ⟨hxKb, hKbP⟩ | ⟨hxKb, hKbQ⟩
      · exact ⟨fun h => hxKa ((hP' Ka hKa hKaP).1 h),
          fun h => disjoint_left.1 (hP' Kb hKb hKbP).2 hxKb h⟩
      · exact ⟨fun h => hxKa ((hP' Ka hKa hKaP).1 h), fun h => hxKb ((hQ' Kb hKb hKbQ).1 h)⟩
      · exfalso
        rcases hlam Ka hKa Kb hKb with h | h | h
        · obtain ⟨q, hq⟩ := hQ
          exact disjoint_left.1 (htrace Kb hKbP).2 (h ((htraceQ Ka hKaQ).1 hq)) hq
        · obtain ⟨p, hp⟩ := hP
          exact disjoint_left.1 (htraceQ Ka hKaQ).2 (h ((htrace Kb hKbP).1 hp)) hp
        · exact disjoint_left.1 h hxKa hxKb
      · exact ⟨fun h => disjoint_left.1 (hQ' Ka hKa hKaQ).2 hxKa h,
          fun h => hxKb ((hQ' Kb hKb hKbQ).1 h)⟩
  · -- the edge does not reach the root of the span of `T_i`: `u = A`, `v = B`
    have hnoQ : ∀ K ∈ H, K ∩ Ti ≠ Q := by
      intro K hK hKQ
      obtain ⟨hQK, hKP⟩ := htraceQ K hKQ
      obtain ⟨q, hq⟩ := hBQ
      rcases hlam K hK B hB with h | h | h
      · exact hQB (hQK.trans h)
      · obtain ⟨p, hp⟩ := hP
        exact disjoint_left.1 hKP (h (hAB.subset (hPA hp))) hp
      · exact disjoint_left.1 h (hQK (mem_inter.1 hq).2) (mem_inter.1 hq).1
    refine ⟨A, hA, B, hB, fun x => ?_⟩
    rw [mem_pathSpecies, onPath_iff_of_not_subset (not_subset_of_ssubset hAB),
      not_onPath_iff_of_subset hAB.subset]
    constructor
    · rintro ⟨hxA, hxB, W, hW, hWB, hxW, hAW⟩
      have hAW' : A ⊂ W := (Finset.ssubset_iff_of_subset hAW).2 ⟨x, hxW, hxA⟩
      have hWQ := hbetween' W hW hAW' hWB
      have hxTi : x ∉ Ti := by
        intro hxTi
        rw [hPQ] at hxTi
        rcases mem_union.1 hxTi with h | h
        · exact hxA (hPA h)
        · exact disjoint_left.1 hWQ hxW h
      have hWTi : W ∩ Ti = P := by
        rw [hPQ, inter_union_distrib_left, disjoint_iff_inter_eq_empty.1 hWQ, union_empty,
          inter_eq_right.2 (hPA.trans hAW)]
      refine ⟨hxTi, ⟨A, hA, Or.inl ((hcut A x P hxTi hPTi).2 ⟨hxA, hATi⟩)⟩,
        ⟨W, hW, Or.inl ((hcut' W x P hxTi hPTi).2 ⟨hxW, hWTi⟩)⟩⟩
    · rintro ⟨hxTi, ⟨Ka, hKa, hKa'⟩, ⟨Kb, hKb, hKb'⟩⟩
      rw [hYP x hxTi, hcut' Ka x Q hxTi hQTi] at hKa'
      rw [hYP' x hxTi, hcut Kb x Q hxTi hQTi] at hKb'
      rw [hcut Ka x P hxTi hPTi] at hKa'
      rw [hcut' Kb x P hxTi hPTi] at hKb'
      rcases hKa' with ⟨hxKa, hKaP⟩ | ⟨-, hKaQ⟩
      swap; · exact absurd hKaQ (hnoQ Ka hKa)
      rcases hKb' with ⟨hxKb, hKbP⟩ | ⟨-, hKbQ⟩
      swap; · exact absurd hKbQ (hnoQ Kb hKb)
      have hAKa : A ⊆ Ka := lca_subset hKa (htrace Ka hKaP).1
      have hAKb : A ⊆ Kb := lca_subset hKb (htrace Kb hKbP).1
      have hKbB := hbetween Kb hKb hAKb (htrace Kb hKbP).2
      exact ⟨fun h => hxKa (hAKa h), hKbB.subset hxKb, Kb, hKb, hKbB, hxKb, hAKb⟩

variable {k : ℕ} {𝒢 : Fin k → GeneTreeData X} {Sstar : Finset (Finset X)}

/-! ### The edges of the backbone on which the species are placed -/

/-- Lines 6-10 list, for each edge `e`, the species of `rest` that `Place` puts on `e`, in order. -/
theorem groupSpecies_fst (𝒢 : Fin k → GeneTreeData X) (Si : Finset (Finset X)) (Ti : Finset X)
    (rest : List X) (e : Finset (Finset X)) :
    (groupSpecies 𝒢 Si Ti rest).1 e =
      rest.filter fun j => edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e := by
  unfold groupSpecies
  suffices ∀ acc : (Finset (Finset X) → List X) × ℕ, (rest.foldl (fun acc j =>
      (Function.update acc.1 (edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node)
        (acc.1 (edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node) ++ [j]),
        acc.2 + (placeSpecies 𝒢 Si Ti j).cost)) acc).1 e =
      acc.1 e ++ rest.filter fun j => edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e by
    simpa using this (fun _ => [], 0)
  induction rest with
  | nil => simp
  | cons j rest ih =>
    intro acc
    rw [List.foldl_cons, ih, List.filter_cons]
    by_cases h : edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e
    · simp only [h, Function.update_self, decide_true, ite_true, List.append_assoc,
        List.cons_append, List.nil_append]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [Function.update_of_ne (Ne.symm h)]

omit [Fintype X] in
/-- `insert i L = L ∪ {i}`. -/
theorem insert_eq_union_singleton (i : X) (L : Finset X) : insert i L = L ∪ {i} := by
  rw [insert_eq, union_comm]

/-- **`Place` under (6)** (Theorem 3 and Corollary 1): on a rooted binary tree compatible with
`S*`, `Place(i, ·)` puts `i` above a node of the tree, and its output is a rooted binary tree
compatible with `S*`. -/
theorem placeSpecies_spec (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {R : Finset (Finset X)} {LS : Finset X} {i : X} (hR : IsBinaryClusterTree univ LS R)
    (hi : i ∉ LS) (hRS : Agrees R LS Sstar) :
    (placeSpecies 𝒢 R LS i).node ∈ R ∧
      (placeSpecies 𝒢 R LS i).tree = place R (placeSpecies 𝒢 R LS i).node i ∧
      IsBinaryClusterTree univ (insert i LS) (placeSpecies 𝒢 R LS i).tree ∧
      Agrees (placeSpecies 𝒢 R LS i).tree (insert i LS) Sstar := by
  have hcov' : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet := fun j _ => hcov j
  obtain ⟨hmem, hagr⟩ := placeSpecies_agrees hG hS h6 hR hi hcov' hRS
  obtain ⟨-, heq, -⟩ := placeSpecies_optimal hG hR hi hcov'
  have hbin := placeSpecies_isBinaryClusterTree hR hi hcov'
  rw [← insert_eq_union_singleton] at hagr hbin
  obtain ⟨U, hU, hUeq⟩ := mem_image.1 hmem
  have hnode : (placeSpecies 𝒢 R LS i).node = U := by
    change attachNode (placeSpecies 𝒢 R LS i).tree {i} = U
    rw [← hUeq]
    exact attachNode_place_of_mem hR hU hi
  exact ⟨hnode ▸ hU, heq, hbin, hagr⟩

omit [Fintype X] in
/-- A set not containing `j` meets `insert j T` where it meets `T`. -/
theorem inter_insert_of_notMem' {D T : Finset X} {j : X} (hj : j ∉ D) :
    D ∩ insert j T = D ∩ T := by
  ext x
  simp only [mem_inter, mem_insert]
  constructor
  · rintro ⟨hx, rfl | hx'⟩
    · exact absurd hx hj
    · exact ⟨hx, hx'⟩
  · rintro ⟨hx, hx'⟩
    exact ⟨hx, Or.inr hx'⟩

/-- **The splits at the new species** (proof of `supp:Ce`). In the placement of `j` above the node
`U` of a rooted binary tree on `L ⊇ T_i`, each side `X` of the restriction to `T_i` of the edge
above `U` gives the splits `X | (T_i - X) ∪ {j}` and `X ∪ {j} | T_i - X` on `T_i ∪ {j}`. -/
theorem hasSplitOn_place_of_mem_restrictEdge {R : Finset (Finset X)} {L Ti U : Finset X} {j : X}
    (hR : IsBinaryClusterTree univ L R) (hU : U ∈ R) (hj : j ∉ L) (hTi : Ti ⊆ L)
    (hL : 2 ≤ L.card) {Xs : Finset X} (hX : Xs ∈ restrictEdge (edgeAt R L U) Ti) :
    HasSplitOn (place R U j) (insert j Ti) Xs ∧
      HasSplitOn (place R U j) (insert j Ti) (insert j Xs) := by
  have hjTi : j ∉ Ti := fun h => hj (hTi h)
  have hjU : j ∉ U := fun h => hj (hR.subset U hU h)
  -- the two clusters at the new species, and their traces on `T_i ∪ {j}`
  have hins : ∀ D : Finset X, insert j D ∩ insert j Ti = insert j (D ∩ Ti) := fun D => by
    rw [insert_inter_distrib]
  have hcompl : ∀ D : Finset X, D ⊆ L → insert j Ti \ insert j (D ∩ Ti) = Ti \ D := by
    intro D _
    ext x
    simp only [Finset.mem_sdiff, mem_insert, mem_inter, not_or, not_and]
    constructor
    · rintro ⟨rfl | hx, hxj, hxD⟩
      · exact absurd rfl hxj
      · exact ⟨hx, fun h => hxD h hx⟩
    · rintro ⟨hx, hxD⟩
      exact ⟨Or.inr hx, fun h => hjTi (h ▸ hx), fun h _ => hxD h⟩
  have hcompl' : ∀ D : Finset X, D ⊆ L → insert j Ti \ (Ti \ D) = insert j (D ∩ Ti) := by
    intro D _
    ext x
    simp only [Finset.mem_sdiff, mem_insert, mem_inter, not_and, not_not]
    constructor
    · rintro ⟨rfl | hx, h⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h hx, hx⟩
    · rintro (rfl | ⟨hxD, hx⟩)
      · exact ⟨Or.inl rfl, fun h => absurd h hjTi⟩
      · exact ⟨Or.inr hx, fun _ => hxD⟩
  unfold restrictEdge at hX
  obtain ⟨K, hK, rfl⟩ := mem_image.1 hX
  unfold edgeAt at hK
  split_ifs at hK with hUL
  · -- `j` above the root: the edge between the two children of the root
    obtain ⟨A, hA, B, hB, hAB, hABL, hch, -⟩ := childClusters_root hR hL
    rw [hch] at hK
    have hAL : ¬ U ⊆ A := fun h => by
      obtain ⟨y, hy⟩ := hR.nonempty B hB
      exact disjoint_left.1 hAB (h (hUL ▸ hABL ▸ mem_union_right _ hy)) hy
    have hBL : ¬ U ⊆ B := fun h => by
      obtain ⟨y, hy⟩ := hR.nonempty A hA
      exact disjoint_left.1 hAB hy (h (hUL ▸ hABL ▸ mem_union_left _ hy))
    have hjA : j ∉ A := fun h => hj (hR.subset A hA h)
    have hjB : j ∉ B := fun h => hj (hR.subset B hB h)
    have hTAB : ∀ {D D' : Finset X}, Disjoint D D' → D ∪ D' = L →
        insert j Ti \ insert j (D ∩ Ti) = D' ∩ Ti := by
      intro D D' hd hu
      ext x
      simp only [Finset.mem_sdiff, mem_insert, mem_inter, not_or, not_and]
      constructor
      · rintro ⟨rfl | hx, hxj, hxD⟩
        · exact absurd rfl hxj
        · have : x ∈ D ∪ D' := hu ▸ hTi hx
          rcases mem_union.1 this with h | h
          · exact absurd hx (hxD h)
          · exact ⟨h, hx⟩
      · rintro ⟨hxD', hx⟩
        exact ⟨Or.inr hx, fun h => hjTi (h ▸ hx), fun h => absurd hxD' (disjoint_left.1 hd h)⟩
    rcases mem_insert.1 hK with rfl | hK
    · refine ⟨⟨K, mem_place_of_not_subset j hA hAL, Or.inl (inter_insert_of_notMem' hjA)⟩,
        ⟨B, mem_place_of_not_subset j hB hBL, Or.inr ?_⟩⟩
      rw [inter_insert_of_notMem' hjB, hTAB hAB hABL]
    · rw [mem_singleton] at hK
      subst hK
      refine ⟨⟨K, mem_place_of_not_subset j hB hBL, Or.inl (inter_insert_of_notMem' hjB)⟩,
        ⟨A, mem_place_of_not_subset j hA hAL, Or.inr ?_⟩⟩
      rw [inter_insert_of_notMem' hjA, hTAB hAB.symm (by rw [union_comm]; exact hABL)]
  · rcases mem_insert.1 hK with rfl | hK
    · exact ⟨⟨K, self_mem_place R K j, Or.inl (inter_insert_of_notMem' hjU)⟩,
        ⟨insert j K, insert_mem_place j hU Subset.rfl, Or.inl (hins K)⟩⟩
    · rw [mem_singleton] at hK
      subst hK
      have hLU : (L \ U) ∩ Ti = Ti \ U := by
        ext x
        simp only [mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨⟨_, h⟩, hx⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨hTi hx, h⟩, hx⟩⟩
      rw [hLU]
      refine ⟨⟨insert j U, insert_mem_place j hU Subset.rfl, Or.inr ?_⟩,
        ⟨U, self_mem_place R U j, Or.inr ?_⟩⟩
      · rw [hins, hcompl' U (hR.subset U hU)]
      · rw [inter_insert_of_notMem' hjU]
        ext x
        simp only [mem_inter, Finset.mem_sdiff, mem_insert, not_or, not_and, not_not]
        constructor
        · rintro ⟨hxU, hx⟩
          exact ⟨Or.inr hx, fun h => hjU (h ▸ hxU), fun _ => hxU⟩
        · rintro ⟨rfl | hx, hxj, h⟩
          · exact absurd rfl hxj
          · exact ⟨h hx, hx⟩

/-- **The edge of the new species** (proof of `supp:Ce`). In the placement of `j` above the node `U`
of a rooted binary tree `S_i` on `T_i`, the only bipartition `X | T_i - X` of `T_i` giving both
splits `X | (T_i - X) ∪ {j}` and `X ∪ {j} | T_i - X` is the edge of `S_i` above `U`. -/
theorem eq_edgeAt_of_hasSplitOn_place {Si : Finset (Finset X)} {Ti U Xs : Finset X} {j : X}
    (hSi : IsBinaryClusterTree univ Ti Si) (hU : U ∈ Si) (hj : j ∉ Ti) (hXs : Xs ⊆ Ti)
    (hne : Xs.Nonempty) (hne' : (Ti \ Xs).Nonempty)
    (h₁ : HasSplitOn (place Si U j) (insert j Ti) Xs)
    (h₂ : HasSplitOn (place Si U j) (insert j Ti) (insert j Xs)) :
    {Xs, Ti \ Xs} = edgeAt Si Ti U := by
  have hUTi := hSi.subset U hU
  have hUne := hSi.nonempty U hU
  have hjU : j ∉ U := fun h => hj (hUTi h)
  have hjX : j ∉ Xs := fun h => hj (hXs h)
  have hlam := hSi.laminar
  -- `U ≠ T_i` unless the edge is at the root
  have hedge : U ≠ Ti → edgeAt Si Ti U = {U, Ti \ U} := fun h => by simp [edgeAt, h]
  have hXsdiff : Ti \ (Ti \ Xs) = Xs := Finset.sdiff_sdiff_eq_self hXs
  -- the traces on `T_i ∪ {j}` of the clusters of the placement
  have htr : ∀ D ∈ place Si U j, D = {j} ∨ (D = U) ∨
      (∃ V ∈ Si, U ⊆ V ∧ D = insert j V) ∨ (∃ V ∈ Si, ¬ U ⊆ V ∧ D = V) := by
    intro D hD
    rcases mem_place_iff.1 hD with h | h | ⟨V, hV, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨V, hV, h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨V, hV, h1, h2⟩))
  have hjnot : ∀ V ∈ Si, j ∉ V := fun V hV h => hj (hSi.subset V hV h)
  have htrV : ∀ V ∈ Si, V ∩ insert j Ti = V := fun V hV => by
    rw [inter_insert_of_notMem' (hjnot V hV), inter_eq_left.2 (hSi.subset V hV)]
  have htrU : U ∩ insert j Ti = U := htrV U hU
  have htrI : ∀ V ∈ Si, insert j V ∩ insert j Ti = insert j V := fun V hV => by
    rw [← insert_inter_distrib, inter_eq_left.2 (hSi.subset V hV)]
  have hcY : insert j Ti \ Xs = insert j (Ti \ Xs) := by
    rw [insert_sdiff_of_notMem _ hjX]
  have hcY' : insert j Ti \ insert j Xs = Ti \ Xs := by
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hj]
  have herase : ∀ {A B : Finset X}, j ∉ A → j ∉ B → insert j A = insert j B → A = B :=
    fun hA hB h => by rw [← erase_insert hA, h, erase_insert hB]
  obtain ⟨t, ht⟩ := hne'
  have htTi := (Finset.mem_sdiff.1 ht).1
  obtain ⟨x, hx⟩ := hne
  have hjY : j ∈ insert j Ti \ Xs := Finset.mem_sdiff.2 ⟨mem_insert_self j Ti, hjX⟩
  -- the first split
  obtain ⟨D, hD, hDX⟩ := h₁
  have r : Xs = U ∨ (∃ V ∈ Si, U ⊆ V ∧ V = Ti \ Xs) ∨ (∃ V ∈ Si, ¬ U ⊆ V ∧ Xs = V) := by
    rcases htr D hD with hDj | hDU | ⟨V, hV, hUV, hDV⟩ | ⟨V, hV, hUV, hDV⟩
    · rw [hDj, inter_comm, inter_singleton_of_mem (mem_insert_self _ _)] at hDX
      rcases hDX with h | h
      · exact absurd (h ▸ mem_singleton_self j : j ∈ Xs) hjX
      · rw [hcY] at h
        have : t ∈ ({j} : Finset X) := h ▸ mem_insert_of_mem ht
        exact absurd (mem_singleton.1 this ▸ htTi) hj
    · rw [hDU, htrU] at hDX
      rcases hDX with h | h
      · exact Or.inl h.symm
      · rw [← h] at hjY
        exact absurd hjY hjU
    · rw [hDV, htrI V hV] at hDX
      rcases hDX with h | h
      · exact absurd (h ▸ mem_insert_self j V) hjX
      · rw [hcY] at h
        exact Or.inr (Or.inl ⟨V, hV, hUV, herase (hjnot V hV)
          (fun h' => hj (Finset.mem_sdiff.1 h').1) h⟩)
    · rw [hDV, htrV V hV] at hDX
      rcases hDX with h | h
      · exact Or.inr (Or.inr ⟨V, hV, hUV, h.symm⟩)
      · rw [← h] at hjY
        exact absurd hjY (hjnot V hV)
  -- the second split
  obtain ⟨D', hD', hDX'⟩ := h₂
  have q : U = Ti \ Xs ∨ (∃ V ∈ Si, U ⊆ V ∧ Xs = V) ∨ (∃ V ∈ Si, ¬ U ⊆ V ∧ V = Ti \ Xs) := by
    rcases htr D' hD' with hDj | hDU | ⟨V, hV, hUV, hDV⟩ | ⟨V, hV, hUV, hDV⟩
    · rw [hDj, inter_comm, inter_singleton_of_mem (mem_insert_self _ _)] at hDX'
      rcases hDX' with h | h
      · have : x ∈ ({j} : Finset X) := h ▸ mem_insert_of_mem hx
        exact absurd (mem_singleton.1 this ▸ hx) hjX
      · rw [hcY'] at h
        have : t ∈ ({j} : Finset X) := h ▸ ht
        exact absurd (mem_singleton.1 this ▸ htTi) hj
    · rw [hDU, htrU] at hDX'
      rcases hDX' with h | h
      · exact absurd (h ▸ mem_insert_self j Xs) hjU
      · rw [hcY'] at h
        exact Or.inl h
    · rw [hDV, htrI V hV] at hDX'
      rcases hDX' with h | h
      · exact Or.inr (Or.inl ⟨V, hV, hUV, (herase (hjnot V hV) hjX h).symm⟩)
      · rw [hcY'] at h
        exact absurd (h ▸ mem_insert_self j V) fun h' => hj (Finset.mem_sdiff.1 h').1
    · rw [hDV, htrV V hV] at hDX'
      rcases hDX' with h | h
      · exact absurd (h ▸ mem_insert_self j Xs) (hjnot V hV)
      · rw [hcY'] at h
        exact Or.inr (Or.inr ⟨V, hV, hUV, h⟩)
  -- the cases
  rcases r with hXU | ⟨V₁, hV₁, hUV₁, hV₁eq⟩ | ⟨V₁, hV₁, hUV₁, hXV₁⟩
  · have hne : U ≠ Ti := fun h => by
      rw [hXU, h] at ht
      simp at ht
    rw [hedge hne, hXU]
  · rcases q with hq | ⟨V₂, hV₂, hUV₂, hXV₂⟩ | ⟨V₂, hV₂, hUV₂, hV₂eq⟩
    · have hne : U ≠ Ti := fun h => by
        have hxT : x ∈ Ti := hXs hx
        rw [h] at hq
        rw [hq] at hxT
        exact (Finset.mem_sdiff.1 hxT).2 hx
      rw [hedge hne, hq, hXsdiff, pair_comm]
    · obtain ⟨u, hu⟩ := hUne
      have h1 := hUV₁ hu
      rw [hV₁eq] at h1
      exact absurd (hXV₂ ▸ hUV₂ hu) (Finset.mem_sdiff.1 h1).2
    · rw [← hV₂eq] at hV₁eq
      exact absurd (hV₁eq ▸ hUV₁) hUV₂
  · rcases q with hq | ⟨V₂, hV₂, hUV₂, hXV₂⟩ | ⟨V₂, hV₂, hUV₂, hV₂eq⟩
    · have hne : U ≠ Ti := fun h => by
        have hxT : x ∈ Ti := hXs hx
        rw [h] at hq
        rw [hq] at hxT
        exact (Finset.mem_sdiff.1 hxT).2 hx
      rw [hedge hne, hq, hXsdiff, pair_comm]
    · rw [hXV₁] at hXV₂
      exact absurd (hXV₂ ▸ hUV₂) hUV₁
    · -- both sides are clusters not containing `U`: `U` is the root
      have hV₁U : V₁ ⊆ U := by
        rcases hlam U hU V₁ hV₁ with h | h | h
        · exact absurd h hUV₁
        · exact h
        · refine absurd (fun y hy => ?_) hUV₂
          rw [hV₂eq]
          exact Finset.mem_sdiff.2 ⟨hUTi hy, fun hy' => disjoint_left.1 h hy (hXV₁ ▸ hy')⟩
      have hV₂U : V₂ ⊆ U := by
        rcases hlam U hU V₂ hV₂ with h | h | h
        · exact absurd h hUV₂
        · exact h
        · refine absurd (fun y hy => ?_) hUV₁
          rw [← hXV₁]
          by_contra hyX
          exact disjoint_left.1 h hy (hV₂eq ▸ Finset.mem_sdiff.2 ⟨hUTi hy, hyX⟩)
      have hUT : U = Ti := by
        refine Subset.antisymm hUTi fun y hy => ?_
        by_cases hyX : y ∈ Xs
        · exact hV₁U (hXV₁ ▸ hyX)
        · exact hV₂U (hV₂eq ▸ Finset.mem_sdiff.2 ⟨hy, hyX⟩)
      have hch : childClusters Si Ti = {V₁, V₂} := by
        refine eq_childClusters_root hSi hV₁ hV₂ ?_ ?_
        · rw [hV₂eq, ← hXV₁]
          exact disjoint_sdiff
        · rw [hV₂eq, ← hXV₁]
          exact union_sdiff_of_subset hXs
      simp only [edgeAt, hUT, ite_true, hch, hXV₁, hV₂eq]

/-- **No orphan in `S_e`** (proof of `supp:Ce`). Under (6), with the backbone `S_i` compatible with
`S*` and at least four species in `T_i`: when `Place(j, S_i)` puts `j` on the edge `e` of `S_i` and
`Place(j, S_e)` puts it on the edge `e'` of a tree `S_e ⊇ S_i` compatible with `S*`, the restriction
of `e'` to `T_i` is `e` or has an empty side, never another edge of `S_i`. -/
theorem not_mem_erase_edgesOf (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {Si : Finset (Finset X)} {Ti : Finset X} (hSi : IsBinaryClusterTree univ Ti Si)
    (hSiS : Agrees Si Ti Sstar) (hTi : 4 ≤ Ti.card) {R : Finset (Finset X)} {L : Finset X}
    (hR : IsBinaryClusterTree univ L R) (hRS : Agrees R L Sstar) (hTiL : Ti ⊆ L) {j : X}
    (hjL : j ∉ L) :
    restrictEdge (edgeAt R L (placeSpecies 𝒢 R L j).node) Ti ∉
      (edgesOf Si Ti).erase (edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node) := by
  have hjTi : j ∉ Ti := fun h => hjL (hTiL h)
  obtain ⟨hU₁, ht₁, hb₁, ha₁⟩ := placeSpecies_spec hG hS h6 hcov hSi hjTi hSiS
  obtain ⟨hU₂, ht₂, hb₂, ha₂⟩ := placeSpecies_spec hG hS h6 hcov hR hjL hRS
  set U₁ := (placeSpecies 𝒢 Si Ti j).node
  set U₂ := (placeSpecies 𝒢 R L j).node
  intro h
  obtain ⟨hne, hmem⟩ := mem_erase.1 h
  obtain ⟨V, hV, hVeq⟩ := mem_image.1 hmem
  obtain ⟨hVTi, hV⟩ := mem_erase.1 hV
  have hVsub := hSi.subset V hV
  have hVmem : V ∈ restrictEdge (edgeAt R L U₂) Ti := hVeq ▸ mem_insert_self _ _
  have hL : 2 ≤ L.card := by have := card_le_card hTiL; omega
  obtain ⟨hs₁, hs₂⟩ := hasSplitOn_place_of_mem_restrictEdge hR hU₂ hjL hTiL hL hVmem
  rw [← ht₂] at hs₁ hs₂
  have himp : ∀ s : QuartetTree X, s.taxa ⊆ insert j Ti →
      Displays (placeSpecies 𝒢 R L j).tree s → Displays (placeSpecies 𝒢 Si Ti j).tree s :=
    fun s hs hd => (ha₁ s hs).2 ((ha₂ s (hs.trans (insert_subset_insert j hTiL))).1 hd)
  have hVne := hSi.nonempty V hV
  have hY : insert j Ti ⊆ insert j Ti := Subset.rfl
  have hTV : (Ti \ V).Nonempty := by
    obtain ⟨y, hy, hyV⟩ := not_subset.1 fun h' => hVTi (Subset.antisymm hVsub h')
    exact ⟨y, Finset.mem_sdiff.2 ⟨hy, hyV⟩⟩
  have h₁ := exists_hasSplit_of_displays_imp hb₁ hY himp (hVsub.trans (subset_insert _ _)) hVne
    ⟨j, Finset.mem_sdiff.2 ⟨mem_insert_self _ _, fun h' => hjTi (hVsub h')⟩⟩ hs₁
  have h₂ := exists_hasSplit_of_displays_imp hb₁ hY himp (insert_subset_insert j hVsub)
    (insert_nonempty _ _) (by rwa [insert_sdiff_insert, sdiff_insert_of_notMem hjTi]) hs₂
  rw [ht₁] at h₁ h₂
  have := eq_edgeAt_of_hasSplitOn_place hSi hU₁ hjTi hVsub hVne hTV h₁ h₂
  exact hne (hVeq.symm.trans this)

/-- **`S_e` under (6)** (proof of `supp:Ce`): placing the species of `C_e`, all put on the edge `e`
of `S_i` by `Place(·, S_i)`, makes no orphan, and the tree stays a rooted binary tree compatible
with `S*` on its species. -/
theorem growEdge_spec (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {Si : Finset (Finset X)} {Ti : Finset X} (hSi : IsBinaryClusterTree univ Ti Si)
    (hSiS : Agrees Si Ti Sstar) (hTi : 4 ≤ Ti.card) (e : Finset (Finset X)) :
    ∀ (Ce : List X) (ρ : DACState X), IsBinaryClusterTree univ ρ.taxa ρ.tree →
      Agrees ρ.tree ρ.taxa Sstar → Ti ⊆ ρ.taxa → Ce.Nodup →
      (∀ j ∈ Ce, j ∉ ρ.taxa ∧ edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e) →
      (growEdge 𝒢 Si Ti e Ce ρ).orphans = ρ.orphans ∧
        IsBinaryClusterTree univ (growEdge 𝒢 Si Ti e Ce ρ).taxa (growEdge 𝒢 Si Ti e Ce ρ).tree ∧
        Agrees (growEdge 𝒢 Si Ti e Ce ρ).tree (growEdge 𝒢 Si Ti e Ce ρ).taxa Sstar ∧
        (growEdge 𝒢 Si Ti e Ce ρ).taxa = ρ.taxa ∪ Ce.toFinset
  | [], ρ, hR, hRS, _, _, _ => by simp [growEdge, hR, hRS]
  | j :: Ce, ρ, hR, hRS, hTiρ, hnd, hCe => by
    obtain ⟨hjρ, hje⟩ := hCe j (List.mem_cons_self ..)
    rw [List.nodup_cons] at hnd
    have hno := not_mem_erase_edgesOf hG hS h6 hcov hSi hSiS hTi hR hRS hTiρ hjρ
    rw [hje] at hno
    obtain ⟨-, -, hb, ha⟩ := placeSpecies_spec hG hS h6 hcov hR hjρ hRS
    have hstep : growEdge 𝒢 Si Ti e (j :: Ce) ρ = growEdge 𝒢 Si Ti e Ce
        ⟨(placeSpecies 𝒢 ρ.tree ρ.taxa j).tree, insert j ρ.taxa, ρ.orphans,
          ρ.cost + (placeSpecies 𝒢 ρ.tree ρ.taxa j).cost⟩ := by
      simp only [growEdge, List.foldl_cons, ite_eq_right hno]
    rw [hstep]
    obtain ⟨h1, h2, h3, h4⟩ := growEdge_spec hG hS h6 hcov hSi hSiS hTi e Ce
      ⟨(placeSpecies 𝒢 ρ.tree ρ.taxa j).tree, insert j ρ.taxa, ρ.orphans,
          ρ.cost + (placeSpecies 𝒢 ρ.tree ρ.taxa j).cost⟩ hb ha
      (hTiρ.trans (subset_insert _ _)) hnd.2 fun x hx => ⟨by
        rw [mem_insert, not_or]
        exact ⟨fun h => hnd.1 (h ▸ hx), (hCe x (List.mem_cons_of_mem _ hx)).1⟩,
        (hCe x (List.mem_cons_of_mem _ hx)).2⟩
    refine ⟨h1, h2, h3, ?_⟩
    rw [h4]
    ext x
    simp only [mem_union, mem_insert, List.toFinset_cons, List.mem_toFinset]
    tauto

/-- Lines 12-21 under (6): each `S_e` is grown from `S_i` without orphans, so the orphans after the
loop are those before it. -/
theorem refineEdges_orphans (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {Si : Finset (Finset X)} {Ti : Finset X} (hSi : IsBinaryClusterTree univ Ti Si)
    (hSiS : Agrees Si Ti Sstar) (hTi : 4 ≤ Ti.card) {groups : Finset (Finset X) → List X}
    (hgr : ∀ e, (groups e).Nodup ∧
      ∀ j ∈ groups e, j ∉ Ti ∧ edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e)
    (ρ : DACState X) : (refineEdges 𝒢 Si Ti groups ρ).orphans = ρ.orphans := by
  unfold refineEdges
  generalize (edgesOf Si Ti).toList = es
  induction es generalizing ρ with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    exact (growEdge_spec hG hS h6 hcov hSi hSiS hTi e (groups e) ⟨Si, Ti, ρ.orphans, ρ.cost⟩ hSi
      hSiS Subset.rfl (hgr e).1 (hgr e).2).1

/-- The lists `C_e` of lines 6-10: without repetition, of species outside `T_i`, each put on `e` by
`Place(·, S_i)`. -/
theorem groupSpecies_spec (Si : Finset (Finset X)) (T Ti : Finset X) (e : Finset (Finset X)) :
    ((groupSpecies 𝒢 Si Ti (T \ Ti).toList).1 e).Nodup ∧
      ∀ j ∈ (groupSpecies 𝒢 Si Ti (T \ Ti).toList).1 e,
        j ∈ T ∧ j ∉ Ti ∧ edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e := by
  rw [groupSpecies_fst]
  refine ⟨(nodup_toList _).filter _, fun j hj => ?_⟩
  rw [List.mem_filter, mem_toList, Finset.mem_sdiff] at hj
  exact ⟨hj.1.1, hj.1.2, of_decide_eq_true hj.2⟩

omit [Fintype X] in
/-- The splits on `Y` of the restriction of a hierarchy to `Y` are the traces of its clusters. -/
theorem hasSplitOn_restrictTree_iff {H : Finset (Finset X)} {Y S : Finset X} (hS : S.Nonempty)
    (hS' : (Y \ S).Nonempty) :
    HasSplitOn (restrictTree H Y) Y S ↔ ∃ K ∈ H, K ∩ Y = S ∨ K ∩ Y = Y \ S := by
  unfold HasSplitOn restrictTree traceForest
  constructor
  · rintro ⟨D, hD, hDS⟩
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hD
    rw [inter_assoc, inter_self] at hDS
    exact ⟨K, (mem_filter.1 hK).1, hDS⟩
  · rintro ⟨K, hK, hKS⟩
    refine ⟨K ∩ Y, mem_image.2 ⟨K, mem_filter.2 ⟨hK, ?_⟩, rfl⟩, by rwa [inter_assoc, inter_self]⟩
    rcases hKS with h | h
    · rw [h]; exact hS
    · rw [h]; exact hS'

/-- **The edge of a species** (proof of `supp:Ce`). Under (6), `Place(j, S_i)` puts `j ∉ T_i` on the
edge `P | T_i - P` of `S_i` exactly when the rooting `H` of `S*` has, on `T_i ∪ {j}`, the splits
`P | (T_i - P) ∪ {j}` and `P ∪ {j} | T_i - P`. -/
theorem edgeAt_placeSpecies_eq_iff (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {Si : Finset (Finset X)} {Ti : Finset X} (hSi : IsBinaryClusterTree univ Ti Si)
    (hSiS : Agrees Si Ti Sstar) (hTi : 4 ≤ Ti.card) {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) (hHS : unroot H = Sstar)
    {P : Finset X} (hPTi : P ⊆ Ti) (hP : P.Nonempty) (hQ : (Ti \ P).Nonempty) {j : X}
    (hj : j ∉ Ti) :
    edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = {P, Ti \ P} ↔
      (∃ K ∈ H, K ∩ insert j Ti = P ∨ K ∩ insert j Ti = insert j Ti \ P) ∧
      (∃ K ∈ H, K ∩ insert j Ti = insert j P ∨ K ∩ insert j Ti = insert j Ti \ insert j P) := by
  obtain ⟨hU, ht, hb, ha⟩ := placeSpecies_spec hG hS h6 hcov hSi hj hSiS
  set U := (placeSpecies 𝒢 Si Ti j).node
  set Y := insert j Ti
  have hR := isBinaryClusterTree_restrict hH hbin Y (insert_nonempty _ _)
  have hRS : ∀ s : QuartetTree X, s.taxa ⊆ Y →
      (Displays (restrictTree H Y) s ↔ Displays (placeSpecies 𝒢 Si Ti j).tree s) := by
    intro s hs
    rw [(ha s hs), ← hHS]
    exact displays_restrict_iff hs
  have hY : Y ⊆ Y := Subset.rfl
  have hPY : P ⊆ Y := hPTi.trans (subset_insert _ _)
  have hjP : j ∉ P := fun h => hj (hPTi h)
  have hYP : (Y \ P).Nonempty := ⟨j, Finset.mem_sdiff.2 ⟨mem_insert_self _ _, hjP⟩⟩
  have hYP' : (Y \ insert j P).Nonempty := by
    rwa [insert_sdiff_insert, sdiff_insert_of_notMem hj]
  have hTi2 : 2 ≤ Ti.card := by omega
  constructor
  · intro he
    have hPm : P ∈ restrictEdge (edgeAt Si Ti U) Ti := by
      rw [he]
      exact mem_image.2 ⟨P, mem_insert_self _ _, inter_eq_left.2 hPTi⟩
    obtain ⟨h₁, h₂⟩ := hasSplitOn_place_of_mem_restrictEdge hSi hU hj Subset.rfl hTi2 hPm
    rw [← ht] at h₁ h₂
    have h₁' := exists_hasSplit_of_displays_imp hR hY (fun s hs => (hRS s hs).2) hPY hP hYP h₁
    have h₂' := exists_hasSplit_of_displays_imp hR hY (fun s hs => (hRS s hs).2)
      (insert_subset_insert j hPTi) (insert_nonempty _ _) hYP' h₂
    exact ⟨(hasSplitOn_restrictTree_iff hP hYP).1 h₁',
      (hasSplitOn_restrictTree_iff (insert_nonempty _ _) hYP').1 h₂'⟩
  · rintro ⟨h₁, h₂⟩
    have h₁' := exists_hasSplit_of_displays_imp hb (subset_refl _) (fun s hs => (hRS s hs).1) hPY
      hP hYP ((hasSplitOn_restrictTree_iff hP hYP).2 h₁)
    have h₂' := exists_hasSplit_of_displays_imp hb (subset_refl _) (fun s hs => (hRS s hs).1)
      (insert_subset_insert j hPTi) (insert_nonempty _ _) hYP'
      ((hasSplitOn_restrictTree_iff (insert_nonempty _ _) hYP').2 h₂)
    rw [ht] at h₁' h₂'
    exact (eq_edgeAt_of_hasSplitOn_place hSi hU hj hPTi hP hQ h₁' h₂').symm

/-- **No orphans** (`supp:Ce`, proof of Theorem 5: "It is easy to confirm that `C_∅ = ∅`"): under
(6), in a round whose subsample has at least four species, every species placed on an edge `e` of
`S_i` lands on `e` or on an edge derived from `e` in `S_e`. -/
theorem dacRound_orphans_eq_nil (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {Ti : Finset X} (hTi : 4 ≤ Ti.card)
    {r' : ℕ} (hr' : 0 < r') (π : Fin r' → List X) (hπ : ∀ j, (π j).Nodup ∧ (π j).toFinset = Ti) :
    (dacRound 𝒢 univ Ti r' π).orphans = [] := by
  have hcov := GeneCondition6.exists_mem_leafSet hS h6 (hTi.trans (card_le_univ _))
  obtain ⟨hSi, hSiS⟩ := naivePlacement_agrees hG hS h6 hTi hr' π hπ
  exact refineEdges_orphans hG hS h6 hcov hSi hSiS hTi
    (fun e => ⟨(groupSpecies_spec _ univ Ti e).1, fun j hj =>
      ((groupSpecies_spec _ univ Ti e).2 j hj).2⟩) _

/-- **`C_e = C_{u,v}`** (`supp:Ce`, proof of Proposition 8: "for every `e` of `S_i`, `C_e = C_{u,v}`
for some nodes `u, v` of `S*`"): under (6), in a round whose subsample has at least four species,
for every rooting `H` of `S*`, the species placed on each edge `e` of `S_i` are those hanging from
the path of `S*` between two nodes. -/
theorem dacRound_groups_eq_pathSpecies (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    (hS : IsBinaryTree Sstar) (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar)
    {Ti : Finset X}
    (hTi : 4 ≤ Ti.card) {r' : ℕ} (hr' : 0 < r') (π : Fin r' → List X)
    (hπ : ∀ j, (π j).Nodup ∧ (π j).toFinset = Ti) {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) (hHS : unroot H = Sstar) :
    ∀ e ∈ edgesOf (dacRound 𝒢 univ Ti r' π).backbone Ti,
      ∃ U ∈ H, ∃ V ∈ H, ((dacRound 𝒢 univ Ti r' π).groups e).toFinset = pathSpecies H U V := by
  have hcov := GeneCondition6.exists_mem_leafSet hS h6 (hTi.trans (card_le_univ _))
  obtain ⟨hSi, hSiS⟩ := naivePlacement_agrees hG hS h6 hTi hr' π hπ
  intro e he
  change e ∈ edgesOf (naivePlacement 𝒢 Ti r' π).1 Ti at he
  set Si := (naivePlacement 𝒢 Ti r' π).1
  obtain ⟨P₀, hP₀, rfl⟩ := mem_image.1 he
  obtain ⟨hP₀Ti, hP₀⟩ := mem_erase.1 hP₀
  have hP₀sub := hSi.subset P₀ hP₀
  have hP₀ne := hSi.nonempty P₀ hP₀
  -- orient the edge by a node of `H`
  have hRT := isBinaryClusterTree_restrict hH hbin Ti (card_pos.1 (by omega))
  have hQ₀ne : (Ti \ P₀).Nonempty := by
    obtain ⟨y, hy, hyP⟩ := not_subset.1 fun h' => hP₀Ti (Subset.antisymm hP₀sub h')
    exact ⟨y, Finset.mem_sdiff.2 ⟨hy, hyP⟩⟩
  obtain ⟨K₀, hK₀, hK₀P⟩ := (hasSplitOn_restrictTree_iff hP₀ne hQ₀ne).1
    (exists_hasSplit_of_displays_imp hRT Subset.rfl (fun s hs hd => by
      rw [show restrictTree H Ti = (H.filter fun U => (U ∩ Ti).Nonempty).image (· ∩ Ti) from rfl,
        displays_restrict_iff hs, hHS]
      exact (hSiS s hs).1 hd) hP₀sub hP₀ne hQ₀ne ⟨P₀, hP₀, Or.inl (inter_eq_left.2 hP₀sub)⟩)
  obtain ⟨P, hPdef, hP, hQ, hPTi, hePQ⟩ : ∃ P, K₀ ∩ Ti = P ∧ P.Nonempty ∧ (Ti \ P).Nonempty ∧
      P ⊆ Ti ∧ ({P₀, Ti \ P₀} : Finset (Finset X)) = {P, Ti \ P} := by
    rcases hK₀P with h | h
    · exact ⟨P₀, h, hP₀ne, hQ₀ne, hP₀sub, rfl⟩
    · refine ⟨Ti \ P₀, h, hQ₀ne, ?_, sdiff_subset, ?_⟩
      · rwa [Finset.sdiff_sdiff_eq_self hP₀sub]
      · rw [Finset.sdiff_sdiff_eq_self hP₀sub, pair_comm]
  obtain ⟨U, hU, V, hV, hUV⟩ := exists_pathSpecies_eq hH hbin hP hQ hPTi hK₀ hPdef
  refine ⟨U, hU, V, hV, ?_⟩
  ext x
  rw [hUV, List.mem_toFinset]
  change x ∈ (groupSpecies 𝒢 Si Ti (univ \ Ti).toList).1 _ ↔ _
  rw [groupSpecies_fst, List.mem_filter, mem_toList, Finset.mem_sdiff, decide_eq_true_eq, hePQ]
  constructor
  · rintro ⟨⟨-, hx⟩, hxe⟩
    exact ⟨hx, (edgeAt_placeSpecies_eq_iff hG hS h6 hcov hSi hSiS hTi hH hbin hHS hPTi hP hQ
      hx).1 hxe⟩
  · rintro ⟨hx, hxa⟩
    exact ⟨⟨mem_univ _, hx⟩, (edgeAt_placeSpecies_eq_iff hG hS h6 hcov hSi hSiS hTi hH hbin hHS
      hPTi hP hQ hx).2 hxa⟩

/-! ### `Place(∅, S'_i, 𝒢)`: the table of the nodes of `S'_i` -/

section PlaceEmpty

variable {LS u v : Finset X}

omit [Fintype X] in
/-- The four kinds of species at a node with children `u`, `v` when no species is added: under `u`,
under `v`, the other species of `S`, and the species of neither. -/
theorem classify_species_empty (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) (j : X) :
    (j ∈ u ∧ j ∉ v ∧ j ∈ LS) ∨ (j ∉ u ∧ j ∈ v ∧ j ∈ LS) ∨ (j ∉ u ∧ j ∉ v ∧ j ∈ LS) ∨
      (j ∉ u ∧ j ∉ v ∧ j ∉ LS) := by
  by_cases hju : j ∈ u
  · exact Or.inl ⟨hju, fun h => disjoint_left.1 huv hju h, hu hju⟩
  by_cases hjv : j ∈ v
  · exact Or.inr (Or.inl ⟨hju, hjv, hv hjv⟩)
  by_cases hjL : j ∈ LS
  · exact Or.inr (Or.inr (Or.inl ⟨hju, hjv, hjL⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hju, hjv, hjL⟩))

omit [Fintype X] in
/-- Line 18 restores the coloring on start, with no species added. -/
theorem recolor_line18_empty (hv : v ⊆ LS) :
    recolor (recolor (startColor LS ∅) v 0) v 2 = startColor LS ∅ := by
  funext j
  by_cases hjv : j ∈ v
  · simp [recolor, startColor, hjv, hv hjv]
  · simp [recolor, hjv]

omit [Fintype X] in
/-- The precondition of line 20, with no species added. -/
theorem preMatches_line20_empty (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) :
    PreMatches (recolor (startColor LS ∅) u 0) v 1 (u, ∅ ∪ v, LS \ (u ∪ v)) := by
  intro j c
  rcases classify_species_empty hu hv huv j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;> fin_cases c <;> simp [recolor, startColor, Tripartition.part, h1, h2, h3]

omit [Fintype X] in
/-- The precondition of line 21, with no species added. -/
theorem preMatches_line21_empty (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) :
    PreMatches (recolor (recolor (startColor LS ∅) u 0) v 1) ∅ 0 (∅ ∪ u, v, LS \ (u ∪ v)) := by
  intro j c
  rcases classify_species_empty hu hv huv j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;> fin_cases c <;> simp [recolor, startColor, Tripartition.part, h1, h2, h3]

omit [Fintype X] in
/-- The precondition of line 22, with no species added. -/
theorem preMatches_line22_empty (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) :
    PreMatches (recolor (recolor (recolor (startColor LS ∅) u 0) v 1) ∅ 0) ∅ 2
      (u, v, ∅ ∪ (LS \ (u ∪ v))) := by
  intro j c
  rcases classify_species_empty hu hv huv j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;> fin_cases c <;> simp [recolor, startColor, Tripartition.part, h1, h2, h3]

omit [Fintype X] in
/-- The precondition of line 24, with no species added. -/
theorem preMatches_line24_empty (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) :
    PreMatches (recolor (recolor (recolor (recolor (recolor (startColor LS ∅) u 0) v 1) ∅ 0)
      ∅ 2) ∅ 1) v 0 (u ∪ v, ∅, LS \ (u ∪ v)) := by
  intro j c
  rcases classify_species_empty hu hv huv j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;> fin_cases c <;> simp [recolor, startColor, Tripartition.part, h1, h2, h3]

omit [Fintype X] in
/-- On exit from `ColorNode(w)` with no species added, the species under `w` are colored `A`, the
others as on start. -/
theorem recolor_line24_empty (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) :
    recolor (recolor (recolor (recolor (recolor (recolor (startColor LS ∅) u 0) v 1) ∅ 0)
      ∅ 2) ∅ 1) v 0 = recolor (startColor LS ∅) (u ∪ v) 0 := by
  funext j
  rcases classify_species_empty hu hv huv j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩ <;> simp [recolor, startColor, h1, h2, h3]

omit [Fintype X] in
/-- The precondition of line 14, with no species added. -/
theorem preMatches_line14_empty {x : X} (hx : x ∈ LS) :
    PreMatches (startColor LS ∅) {x} 0 ({x}, ∅, LS \ {x}) := by
  intro j c
  by_cases hjx : j = x
  · subst hjx
    fin_cases c <;> simp [recolor, Tripartition.part, hx]
  · fin_cases c <;> simp [recolor, startColor, Tripartition.part, hjx]

end PlaceEmpty

/-- Eight nested conditionals with the same value in each branch, two of their conditions false. -/
private theorem ite_chain_empty {α : Type*} {p8 p7 p6 p5 p4 p3 p2 p1 q : Prop} {_ : Decidable p8}
    {_ : Decidable p7} {_ : Decidable p6} {_ : Decidable p5} {_ : Decidable p4}
    {_ : Decidable p3} {_ : Decidable p2} {_ : Decidable p1} {_ : Decidable q} (h7 : ¬ p7)
    (h2 : ¬ p2) (hq : q ↔ (p4 ∨ p5 ∨ p6 ∨ p8) ∨ p3 ∨ p1) (a b : α) :
    (if p8 then a else if p7 then a else if p6 then a else if p5 then a else if p4 then a
      else if p3 then a else if p2 then a else if p1 then a else b) = if q then a else b := by
  by_cases h : q
  · rw [ite_eq_left h]
    have := hq.1 h
    split_ifs <;> first | rfl | (exfalso; tauto)
  · rw [ite_eq_right h]
    rw [hq] at h
    split_ifs <;> first | rfl | (exfalso; tauto)

section PlaceEmptyTable

variable {R : Finset (Finset X)} {LS : Finset X}

/-- `ColorNode(w)` with no species added (Algorithm S3, line 25), from the coloring on start, keeps
the invariant, colors the species under `w` with `A`, and assigns the table exactly at the recorded
tripartitions, with their true scores (Proposition 5). -/
theorem colorNode_spec_empty (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    (hR : IsBinaryClusterTree univ LS R) : ∀ n, ∀ w ∈ R, w.card = n → ∀ σ : State X k,
      Inv 𝒢 σ → ColoredAs 𝒢 σ (startColor LS ∅) →
        Inv 𝒢 (colorNode 𝒢 R LS ∅ w σ) ∧
        ColoredAs 𝒢 (colorNode 𝒢 R LS ∅ w σ) (recolor (startColor LS ∅) w 0) ∧
        ∀ t, (colorNode 𝒢 R LS ∅ w σ).W t =
          if IsRecorded 𝒢 R LS ∅ w t then some (tripartitionScore 𝒢 t) else σ.W t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn σ hσ hκ
  by_cases hch : HasChildPair R w
  · obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw (childPair_spec hch)
    have hrec := isRecorded_iff_of_hasChildPair (𝒢 := 𝒢) (I := ∅) hR hw hch
    have hunf : colorNode 𝒢 R LS ∅ w σ =
        colorLeafSet 𝒢 (childPair R w).2 0 (some (w, ∅, LS \ w))
          (colorLeafSet 𝒢 ∅ 1 none
            (colorLeafSet 𝒢 ∅ 2
              (some ((childPair R w).1, (childPair R w).2, ∅ ∪ (LS \ w)))
              (colorLeafSet 𝒢 ∅ 0 (some (∅ ∪ (childPair R w).1, (childPair R w).2, LS \ w))
                (colorLeafSet 𝒢 (childPair R w).2 1
                  (some ((childPair R w).1, ∅ ∪ (childPair R w).2, LS \ w))
                  (colorNode 𝒢 R LS ∅ (childPair R w).1
                    (colorLeafSet 𝒢 (childPair R w).2 2 none
                      (colorNode 𝒢 R LS ∅ (childPair R w).2 σ))))))) := by
      rw [colorNode, dite_eq_left hch]
    have hcu : (childPair R w).1.card < n := hn ▸ card_lt_card (childPair_fst_ssubset hch)
    have hcv : (childPair R w).2.card < n := hn ▸ card_lt_card (childPair_snd_ssubset hch)
    rw [hunf]
    set u := (childPair R w).1 with hu_def
    set v := (childPair R w).2 with hv_def
    have huL : u ⊆ LS := hR.subset u hu
    have hvL : v ⊆ LS := hR.subset v hv
    -- line 17
    obtain ⟨h₁i, h₁c, h₁w⟩ := ih _ hcv v hv rfl σ hσ hκ
    -- line 18
    have s₂ := colorLeafSet_step hG h₁i h₁c v 2 none (by simp)
    have hκ₂ := recolor_line18_empty hvL ▸ s₂.2.1
    -- line 19
    obtain ⟨h₃i, h₃c, h₃w⟩ := ih _ hcu u hu rfl _ s₂.1 hκ₂
    -- lines 20-24
    have s₄ := colorLeafSet_step hG h₃i h₃c v 1 (some (u, ∅ ∪ v, LS \ w)) (by
      rintro t ht
      cases ht
      rw [← hw']
      exact preMatches_line20_empty huL hvL huv)
    have s₅ := colorLeafSet_step hG s₄.1 s₄.2.1 ∅ 0 (some (∅ ∪ u, v, LS \ w)) (by
      rintro t ht
      cases ht
      rw [← hw']
      exact preMatches_line21_empty huL hvL huv)
    have s₆ := colorLeafSet_step hG s₅.1 s₅.2.1 ∅ 2 (some (u, v, ∅ ∪ (LS \ w))) (by
      rintro t ht
      cases ht
      rw [← hw']
      exact preMatches_line22_empty huL hvL huv)
    have s₇ := colorLeafSet_step hG s₆.1 s₆.2.1 ∅ 1 none (by simp)
    have s₈ := colorLeafSet_step hG s₇.1 s₇.2.1 v 0 (some (w, ∅, LS \ w)) (by
      rintro t ht
      cases ht
      rw [← hw']
      exact preMatches_line24_empty huL hvL huv)
    refine ⟨s₈.1, ?_, fun t => ?_⟩
    · have e := recolor_line24_empty huL hvL huv
      rw [hw'] at e
      rw [← e]
      exact s₈.2.1
    · rw [s₈.2.2, s₇.2.2, s₆.2.2, s₅.2.2, s₄.2.2, h₃w, s₂.2.2, h₁w]
      refine ite_chain_empty (by simp) (by simp) ?_ _ _
      rw [hrec]
      simp only [Option.some.injEq]
  · obtain ⟨x, rfl⟩ := eq_singleton_of_not_hasChildPair hR hw hch
    have hx : x ∈ LS := hR.subset {x} hw (mem_singleton_self x)
    have hunf : colorNode 𝒢 R LS ∅ {x} σ =
        colorLeafSet 𝒢 {x} 0 (some ({x}, ∅, LS \ {x})) σ := by
      rw [colorNode, dite_eq_right hch]
    rw [hunf]
    have s := colorLeafSet_step hG hσ hκ {x} 0 (some ({x}, ∅, LS \ {x})) (by
      rintro t ht
      cases ht
      exact preMatches_line14_empty hx)
    refine ⟨s.1, s.2.1, fun t => ?_⟩
    rw [s.2.2, isRecorded_iff_of_not_hasChildPair hR hw hch]
    by_cases hc : ({x}, ∅, LS \ {x}) = t ∧ ∃ g, ({x} ∩ (𝒢 g).leafSet).Nonempty
    · rw [ite_eq_left hc, ite_eq_left ⟨congrArg some hc.1, hc.2⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨Option.some.inj h.1, h.2⟩)]

/-- **The table of `Place(∅, S, 𝒢)`** before line 6 (Proposition 5 with no species added): it holds
the true scores exactly at the recorded tripartitions. -/
theorem placeState_W_empty (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    (hR : IsBinaryClusterTree univ LS R) (t : Tripartition X) :
    (placeState 𝒢 R LS ∅).W t =
      if IsRecorded 𝒢 R LS ∅ LS t then some (tripartitionScore 𝒢 t) else none := by
  have s₁ := colorLeafSet_step (κ := fun _ => none) hG (Inv.init 𝒢) (fun _ _ _ => rfl) LS 2 none
    (by simp)
  have s₂ := colorLeafSet_step hG s₁.1 s₁.2.1 ∅ 1 none (by simp)
  obtain ⟨-, -, hW⟩ := colorNode_spec_empty hG hR _ LS hR.self_mem rfl _ s₂.1 s₂.2.1
  rw [placeState, hW, s₂.2.2, s₁.2.2]
  simp [State.init]

/-- The table of `Place(∅, S, 𝒢)` holds the true tripartition weights of the total hybrid weights
`Σ_G w_G` on all the species. -/
theorem isWeightTable_placeState_empty (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    (hR : IsBinaryClusterTree univ LS R) :
    IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) univ (placeState 𝒢 R LS ∅).W := by
  intro t c h
  rw [placeState_W_empty hG hR] at h
  split_ifs at h with hr
  rw [← Option.some.inj h, tripartitionScore, tripartitionWeight_restrictWeight_sum]
  refine sum_congr rfl fun g _ => tripartitionWeight_inter_eq _ (fun s hs => ?_) (subset_univ _)
  simp [GeneTreeData.weightHybrid, GeneTreeData.delta, GeneTreeData.Displays, hs]

/-- **The domain of the table of `Place(∅, S, 𝒢)`** (Proposition 6 with no species added): it holds
the tripartition of every internal node of `S`, when every species of `S` is a leaf of some gene
tree (line 20 with `I = ∅` records `L_u|L_v|L_S - L_w`). -/
theorem placeState_W_isSome_empty (hR : IsBinaryClusterTree univ LS R)
    (hcov : ∀ j ∈ LS, ∃ g, j ∈ (𝒢 g).leafSet) {U A : Finset X} (hU : U ∈ R)
    (hA : A ∈ childClusters R U) :
    ((placeState 𝒢 R LS ∅).W (A, U \ A, LS \ U)).isSome ∨
      ((placeState 𝒢 R LS ∅).W (U \ A, A, LS \ U)).isSome := by
  obtain ⟨hAR, hAU, -⟩ := mem_childClusters.1 hA
  have hU2 : 2 ≤ U.card := by
    obtain ⟨a, ha⟩ := hR.nonempty A hAR
    obtain ⟨b, hbU, hbA⟩ := not_subset.1 (not_subset_of_ssubset hAU)
    exact one_lt_card.2 ⟨a, hAU.subset ha, b, hbU, fun h => hbA (h ▸ ha)⟩
  have hch := hasChildPair_of_two_le_card hR hU hU2
  obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hU (childPair_spec hch)
  have hrec : IsRecorded 𝒢 R LS ∅ LS
      ((childPair R U).1, ∅ ∪ (childPair R U).2, LS \ U) := by
    obtain ⟨y, hy⟩ := hR.nonempty _ hv
    obtain ⟨g, hg⟩ := hcov y (hR.subset _ hv hy)
    refine ⟨U, mem_filter.2 ⟨hU, hR.subset U hU⟩,
      ((childPair R U).2, ((childPair R U).1, ∅ ∪ (childPair R U).2, LS \ U)), ?_, rfl, g, y,
      mem_inter.2 ⟨hy, hg⟩⟩
    rw [nodeCalls_of_hasChildPair hch]
    exact mem_insert_self _ _
  have hsome := (placeState_W_isSome_iff_isRecorded hR ∅ _).2 hrec
  rw [empty_union] at hsome
  set u := (childPair R U).1
  set v := (childPair R U).2
  have hch' : childClusters R U = {u, v} := by
    rw [← hw']
    exact childClusters_eq_pair_of_laminar hR.laminar hR.nonempty hu hv huv
  rw [hch', mem_insert, mem_singleton] at hA
  have hvU : U \ u = v := by rw [← hw', union_sdiff_cancel_left huv]
  have huU : U \ v = u := by rw [← hw', union_sdiff_cancel_right huv]
  rcases hA with rfl | rfl
  · left
    rwa [hvU]
  · right
    rwa [huU]

end PlaceEmptyTable

/-! ### `S'_i = S*` -/

section MergedTree

/-- The edge above a node of a rooted binary tree on at least two species is an edge of the tree. -/
theorem edgeAt_mem_edgesOf {R : Finset (Finset X)} {C U : Finset X}
    (hR : IsBinaryClusterTree univ C R) (hC : 2 ≤ C.card) (hU : U ∈ R) :
    edgeAt R C U ∈ edgesOf R C := by
  unfold edgeAt edgesOf
  split_ifs with h
  · obtain ⟨A, hA, B, hB, hAB, hABC, hch, -⟩ := childClusters_root hR hC
    rw [hch]
    have hAC : A ≠ C := fun h' => by
      obtain ⟨y, hy⟩ := hR.nonempty B hB
      exact disjoint_left.1 hAB (h' ▸ hABC ▸ mem_union_right _ hy) hy
    refine mem_image.2 ⟨A, mem_erase.2 ⟨hAC, hA⟩, ?_⟩
    rw [← hABC, union_sdiff_left, sdiff_eq_self_of_disjoint hAB.symm]
  · exact mem_image.2 ⟨U, mem_erase.2 ⟨h, hU⟩, rfl⟩

/-- **The edge of a species in a compatible tree** (proof of Theorem 6). Under (6), a species `x`
that `Place(x, S_i)` puts on the edge `e` of `S_i` hangs on `e` in every rooted binary tree
compatible with `S*` whose species contain `T_i ∪ {x}`. -/
theorem attachesOn_of_placeSpecies (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {Si : Finset (Finset X)} {Ti : Finset X} (hSi : IsBinaryClusterTree univ Ti Si)
    (hSiS : Agrees Si Ti Sstar) (hTi : 2 ≤ Ti.card) {x : X} (hx : x ∉ Ti)
    {R : Finset (Finset X)} {L : Finset X} (hR : IsBinaryClusterTree univ L R)
    (hRS : Agrees R L Sstar) (hxL : insert x Ti ⊆ L) :
    AttachesOn R Ti x (edgeAt Si Ti (placeSpecies 𝒢 Si Ti x).node) := by
  obtain ⟨hU, ht, -, ha⟩ := placeSpecies_spec hG hS h6 hcov hSi hx hSiS
  have he := edgeAt_mem_edgesOf hSi hTi hU
  obtain ⟨V, hV, hVe⟩ := mem_image.1 he
  have hVm : V ∈ edgeAt Si Ti (placeSpecies 𝒢 Si Ti x).node := hVe ▸ mem_insert_self _ _
  obtain ⟨hVTi, hVne, hVne', -⟩ := eq_pair_of_mem_edgesOf hSi he hVm
  obtain ⟨h₁, h₂⟩ := hasSplitOn_place_of_mem_restrictEdge hSi hU hx Subset.rfl hTi
    (mem_image.2 ⟨V, hVm, inter_eq_left.2 hVTi⟩)
  rw [← ht] at h₁ h₂
  have himp : ∀ s : QuartetTree X, s.taxa ⊆ insert x Ti →
      Displays (placeSpecies 𝒢 Si Ti x).tree s → Displays R s :=
    fun s hs hd => (hRS s (hs.trans hxL)).2 ((ha s hs).1 hd)
  have hxV : x ∉ V := fun h => hx (hVTi h)
  refine ⟨V, hVm, h₂.transfer hR hxL himp (insert_subset_insert x hVTi) (insert_nonempty _ _)
    (by rwa [insert_sdiff_insert, sdiff_insert_of_notMem hx]), h₁.transfer hR hxL himp
    (hVTi.trans (subset_insert _ _)) hVne ⟨x, Finset.mem_sdiff.2 ⟨mem_insert_self _ _, hxV⟩⟩⟩

/-- **`S'_i` under (6)** (proof of Theorem 6, lines 12-21): each `S_e` is compatible with `S*`
(Corollary 1, by induction), and the merger of `S_e` and `S'_i` is compatible with `S*` (the merge
is unique, `exists_merge`); so after the loop `S'_i` is a rooted binary tree on `T_i` and the
species of the lists `C_e`, compatible with `S*`. -/
theorem refineEdges_spec (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {Si : Finset (Finset X)} {Ti : Finset X} (hSi : IsBinaryClusterTree univ Ti Si)
    (hSiS : Agrees Si Ti Sstar) (hTi : 4 ≤ Ti.card) {groups : Finset (Finset X) → List X}
    (hgr : ∀ e, (groups e).Nodup ∧
      ∀ j ∈ groups e, j ∉ Ti ∧ edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e)
    (ρ : DACState X) (hR : IsBinaryClusterTree univ ρ.taxa ρ.tree)
    (hRS : Agrees ρ.tree ρ.taxa Sstar) (hρx : ρ.taxa = Ti) :
    IsBinaryClusterTree univ (refineEdges 𝒢 Si Ti groups ρ).taxa
        (refineEdges 𝒢 Si Ti groups ρ).tree ∧
      Agrees (refineEdges 𝒢 Si Ti groups ρ).tree (refineEdges 𝒢 Si Ti groups ρ).taxa Sstar ∧
      (refineEdges 𝒢 Si Ti groups ρ).taxa =
        ρ.taxa ∪ (edgesOf Si Ti).toList.toFinset.biUnion fun e => (groups e).toFinset := by
  obtain ⟨H, hH, hHS, hbin⟩ := hS
  have hS : IsBinaryTree Sstar := ⟨H, hH, hHS, hbin⟩
  have hTi2 : 2 ≤ Ti.card := by omega
  unfold refineEdges
  have hnd : (edgesOf Si Ti).toList.Nodup := nodup_toList _
  have hmem : ∀ e ∈ (edgesOf Si Ti).toList, e ∈ edgesOf Si Ti := fun e he => mem_toList.1 he
  have hTiρ : Ti ⊆ ρ.taxa := hρx.ge
  have hinv : ∀ x ∈ ρ.taxa, x ∉ Ti → edgeAt Si Ti (placeSpecies 𝒢 Si Ti x).node ∈ edgesOf Si Ti ∧
      edgeAt Si Ti (placeSpecies 𝒢 Si Ti x).node ∉ (edgesOf Si Ti).toList :=
    fun x hx hxT => absurd (hρx ▸ hx) hxT
  clear hρx
  generalize (edgesOf Si Ti).toList = es at hnd hmem hinv ⊢
  revert ρ
  induction es with
  | nil => exact fun ρ hR hRS _ _ => ⟨hR, hRS, by simp⟩
  | cons e es ih =>
    intro ρ hR hRS hTiρ hinv
    rw [List.foldl_cons]
    obtain ⟨hne, hnd'⟩ := List.nodup_cons.1 hnd
    have he : e ∈ edgesOf Si Ti := hmem e List.mem_cons_self
    set ε := growEdge 𝒢 Si Ti e (groups e) ⟨Si, Ti, ρ.orphans, ρ.cost⟩ with hε
    obtain ⟨-, hεb, hεS, hεt⟩ := growEdge_spec hG hS h6 hcov hSi hSiS hTi e (groups e)
      ⟨Si, Ti, ρ.orphans, ρ.cost⟩ hSi hSiS Subset.rfl (hgr e).1 (hgr e).2
    rw [← hε] at hεb hεS hεt
    -- the hypotheses of the merge
    have hTiε : Ti ⊆ ε.taxa := hεt ▸ subset_union_left
    have hεx : ∀ x ∈ ε.taxa, x ∉ Ti → edgeAt Si Ti (placeSpecies 𝒢 Si Ti x).node = e := by
      intro x hx hxT
      rw [hεt] at hx
      exact ((hgr e).2 x (List.mem_toFinset.1 ((mem_union.1 hx).resolve_left hxT))).2
    have hAB : ε.taxa ∩ ρ.taxa = Ti := by
      refine Subset.antisymm (fun x hx => ?_) (subset_inter hTiε hTiρ)
      obtain ⟨hx₁, hx₂⟩ := mem_inter.1 hx
      by_contra hxT
      exact (hinv x hx₂ hxT).2 (hεx x hx₁ hxT ▸ List.mem_cons_self)
    have hAS : Agrees ε.tree Ti Si := fun s hs =>
      (hεS s (hs.trans hTiε)).trans (hSiS s hs).symm
    have hBS : Agrees ρ.tree Ti Si := fun s hs =>
      (hRS s (hs.trans hTiρ)).trans (hSiS s hs).symm
    have hAe : ∀ x ∈ ε.taxa \ Ti, AttachesOn ε.tree Ti x e := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.1 hx
      rw [← hεx x hx₁ hx₂]
      exact attachesOn_of_placeSpecies hG hS h6 hcov hSi hSiS hTi2 hx₂ hεb hεS
        (insert_subset hx₁ hTiε)
    have hBe : ∀ x ∈ ρ.taxa \ Ti, ∃ e' ∈ edgesOf Si Ti, e' ≠ e ∧ AttachesOn ρ.tree Ti x e' := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨hx₃, hx₄⟩ := hinv x hx₁ hx₂
      exact ⟨_, hx₃, fun h => hx₄ (h ▸ List.mem_cons_self), attachesOn_of_placeSpecies hG hS h6
        hcov hSi hSiS hTi2 hx₂ hR hRS (insert_subset hx₁ hTiρ)⟩
    obtain ⟨-, huniq⟩ := exists_merge hSi (by omega) hεb hR hAB hAS hBS he hAe hBe
    -- the merge is `S*` restricted to the species
    have hY : (ε.taxa ∪ ρ.taxa).Nonempty := (card_pos.1 (by omega : 0 < Ti.card)).mono
      (hTiε.trans subset_union_left)
    have hR₀ := isBinaryClusterTree_restrict hH hbin _ hY
    have hR₀S : ∀ s : QuartetTree X, s.taxa ⊆ ε.taxa ∪ ρ.taxa →
        (Displays ((H.filter fun U => (U ∩ (ε.taxa ∪ ρ.taxa)).Nonempty).image
          (· ∩ (ε.taxa ∪ ρ.taxa))) s ↔ Displays Sstar s) := fun s hs => by
      rw [displays_restrict_iff hs, hHS]
    have hM₀ : IsMergeOf ((H.filter fun U => (U ∩ (ε.taxa ∪ ρ.taxa)).Nonempty).image
        (· ∩ (ε.taxa ∪ ρ.taxa))) ε.tree ε.taxa ρ.tree ρ.taxa :=
      ⟨hR₀, fun s hs => (hR₀S s (hs.trans subset_union_left)).trans (hεS s hs).symm,
        fun s hs => (hR₀S s (hs.trans subset_union_right)).trans (hRS s hs).symm⟩
    have hex : ∃ M, IsMergeOf M ε.tree ε.taxa ρ.tree ρ.taxa := ⟨_, hM₀⟩
    have hmerge : IsMergeOf (merge ε.tree ε.taxa ρ.tree ρ.taxa) ε.tree ε.taxa ρ.tree ρ.taxa := by
      unfold merge
      rw [dite_eq_left hex]
      exact hex.choose_spec
    have hagr : Agrees (merge ε.tree ε.taxa ρ.tree ρ.taxa) (ε.taxa ∪ ρ.taxa) Sstar :=
      fun s hs => (huniq _ _ hmerge hM₀ s hs).trans (hR₀S s hs)
    obtain ⟨r₁, r₂, r₃⟩ := ih hnd' (fun e' he' => hmem e' (List.mem_cons_of_mem _ he'))
      ⟨merge ε.tree ε.taxa ρ.tree ρ.taxa, ε.taxa ∪ ρ.taxa, ε.orphans, ε.cost⟩ hmerge.1 hagr
      (hTiρ.trans subset_union_right) (fun x hx hxT => by
        rcases mem_union.1 hx with hx | hx
        · rw [hεx x hx hxT]
          exact ⟨he, hne⟩
        · obtain ⟨h₁, h₂⟩ := hinv x hx hxT
          exact ⟨h₁, fun h => h₂ (List.mem_cons_of_mem _ h)⟩)
    refine ⟨r₁, r₂, ?_⟩
    rw [r₃, hεt, List.toFinset_cons, biUnion_insert]
    ext x
    simp only [mem_union]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (hTiρ h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h

/-- **`S'_i = S*`** (proof of Theorem 6): under (6), in a round whose subsample has at least four
species, the merged tree `S'_i` after line 21 is a rooted binary tree on all the species compatible
with `S*`, and the table `W_i` of line 25 holds the true weights of all its node tripartitions. -/
theorem dacRound_spec (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {Ti : Finset X} (hTi : 4 ≤ Ti.card)
    {r' : ℕ} (hr' : 0 < r') (π : Fin r' → List X) (hπ : ∀ j, (π j).Nodup ∧ (π j).toFinset = Ti) :
    IsBinaryClusterTree univ univ (dacRound 𝒢 univ Ti r' π).merged ∧
      Agrees (dacRound 𝒢 univ Ti r' π).merged univ Sstar ∧
      IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) univ (dacRound 𝒢 univ Ti r' π).table ∧
      ∀ U ∈ (dacRound 𝒢 univ Ti r' π).merged,
        ∀ A ∈ childClusters (dacRound 𝒢 univ Ti r' π).merged U,
          ((dacRound 𝒢 univ Ti r' π).table (A, U \ A, univ \ U)).isSome ∨
            ((dacRound 𝒢 univ Ti r' π).table (U \ A, A, univ \ U)).isSome := by
  have hcov := GeneCondition6.exists_mem_leafSet hS h6 (hTi.trans (card_le_univ _))
  obtain ⟨hSi, hSiS⟩ := naivePlacement_agrees hG hS h6 hTi hr' π hπ
  set Si := (naivePlacement 𝒢 Ti r' π).1
  set gr := groupSpecies 𝒢 Si Ti (univ \ Ti).toList
  have hgr : ∀ e, (gr.1 e).Nodup ∧
      ∀ j ∈ gr.1 e, j ∉ Ti ∧ edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e := fun e =>
    ⟨(groupSpecies_spec _ univ Ti e).1, fun j hj => ((groupSpecies_spec _ univ Ti e).2 j hj).2⟩
  have horph := refineEdges_orphans hG hS h6 hcov hSi hSiS hTi hgr
    ⟨Si, Ti, [], (naivePlacement 𝒢 Ti r' π).2 + gr.2⟩
  obtain ⟨hb, hagr, htaxa⟩ := refineEdges_spec hG hS h6 hcov hSi hSiS hTi hgr
    ⟨Si, Ti, [], (naivePlacement 𝒢 Ti r' π).2 + gr.2⟩ hSi hSiS rfl
  set mg := refineEdges 𝒢 Si Ti gr.1 ⟨Si, Ti, [], (naivePlacement 𝒢 Ti r' π).2 + gr.2⟩
  have hround : dacRound 𝒢 univ Ti r' π = ⟨Si, gr.1, mg.orphans, mg.tree, mg.taxa,
      (placeOrphans 𝒢 mg.tree mg.taxa mg.orphans mg.cost).1,
      (placeOrphans 𝒢 mg.tree mg.taxa mg.orphans mg.cost).2⟩ := rfl
  -- every species is in `S'_i`
  have huniv : mg.taxa = univ := by
    rw [htaxa]
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ Ti
    · exact mem_union_left _ hx
    · refine mem_union_right _ (mem_biUnion.2 ⟨edgeAt Si Ti (placeSpecies 𝒢 Si Ti x).node, ?_, ?_⟩)
      · rw [List.mem_toFinset, mem_toList]
        exact edgeAt_mem_edgesOf hSi (by omega) (placeSpecies_spec hG hS h6 hcov hSi hx hSiS).1
      · rw [List.mem_toFinset, groupSpecies_fst, List.mem_filter, mem_toList]
        exact ⟨Finset.mem_sdiff.2 ⟨mem_univ x, hx⟩, decide_eq_true rfl⟩
  rw [hround, horph]
  -- `W_i` is the table of `Place(∅, S'_i, 𝒢)` (line 25)
  change IsBinaryClusterTree univ univ mg.tree ∧ Agrees mg.tree univ Sstar ∧
    IsWeightTable _ univ (placeState 𝒢 mg.tree mg.taxa ∅).W ∧
      ∀ U ∈ mg.tree, ∀ A ∈ childClusters mg.tree U,
        ((placeState 𝒢 mg.tree mg.taxa ∅).W (A, U \ A, univ \ U)).isSome ∨
          ((placeState 𝒢 mg.tree mg.taxa ∅).W (U \ A, A, univ \ U)).isSome
  rw [huniv] at hb hagr ⊢
  exact ⟨hb, hagr, isWeightTable_placeState_empty hG hb,
    fun U hU A hA => placeState_W_isSome_empty hb (fun j _ => hcov j) hU hA⟩

end MergedTree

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
  have hX : 4 ≤ Fintype.card X := (hTi ⟨0, hr⟩).trans (card_le_univ _)
  have hr' : 0 < dacRounds (univ : Finset X).card := by
    unfold dacRounds
    refine Nat.ceil_pos.2 (Real.sqrt_pos.2 ?_)
    rw [card_univ]
    exact_mod_cast (by omega : 0 < Fintype.card X)
  have hround := fun i => dacRound_spec hG hS h6 (hTi i) hr' (fun j => π i j) (fun j => hπ i j)
  set Wstar := collectTables fun i =>
    (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset X).card) fun j => π i j).table with hWstar
  have hout : (twoStepPlacement 𝒢 univ r Ti π).1 = optimalTreeDP Wstar univ univ := rfl
  rw [hout]
  -- `W*` holds true weights
  have hWt : IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) univ Wstar := fun t v ht => by
    obtain ⟨i, hi⟩ := collectTables_eq_some ht
    exact (hround i).2.2.1 t v hi
  -- `S'_1 = S*` is in the search space of the final dynamic program: `W*` holds all the
  -- tripartitions of `S*`
  obtain ⟨hbin₀, hagr₀, -, hcov₀⟩ := hround ⟨0, hr⟩
  obtain ⟨v₀, hv₀⟩ := isTableTree_of_forall (W := Wstar) (L := univ) hbin₀ fun U hU A hA => by
    rcases hcov₀ U hU A hA with h | h
    · exact Or.inl (collectTables_isSome ⟨0, hr⟩ h)
    · exact Or.inr (collectTables_isSome ⟨0, hr⟩ h)
  obtain ⟨v, hv, -, hmax⟩ := optimalTreeDP_spec Wstar univ ⟨_, v₀, hv₀⟩
  have hbin := hv.isBinaryClusterTree
  -- under (6), `S*` is the only maximizer
  have hagr : Agrees (optimalTreeDP Wstar univ univ) univ Sstar := by
    by_contra hnot
    have hu : ∀ s s', Displays (optimalTreeDP Wstar univ univ) s →
        Displays (optimalTreeDP Wstar univ univ) s' → s.taxa = s'.taxa → s = s' :=
      fun _ _ h h' e => displays_eq_of_nested_or_disjoint hbin.laminar h h' e
    obtain ⟨s, hsT, hds, hnds⟩ := exists_of_not_agrees hS hu hnot
    have hlt := (quartetSupport_restrictWeight_lt (c := fun s => ∑ g, (𝒢 g).weightHybrid s)
      (fun q hq h4 => hbin.exists_displays hq h4) hu
      (fun q _ h4 => hS.exists_displays h4)
      (fun s s' h h' e => hS.isUnrootedTree.displays_unique h h' e)
      (fun s _ hs r hr => h6 s hs r hr)).2 ⟨s, hsT, hds, hnds⟩
    have e₀ := hv₀.value_eq hWt
    have e := hv.value_eq hWt
    have hle := hmax _ _ hv₀
    rw [quartetSupport_restrictWeight_congr hagr₀] at e₀
    linarith
  have hO : IsUnrootedTree (unroot (optimalTreeDP Wstar univ univ)) := ⟨_, hbin.isHierarchy, rfl⟩
  have hd : ∀ s, Displays (unroot (optimalTreeDP Wstar univ univ)) s ↔ Displays Sstar s :=
    fun s => displays_unroot_iff.trans (hagr s (subset_univ _))
  exact Subset.antisymm (subset_of_forall_displays hS.isUnrootedTree hO fun s h => (hd s).1 h)
    (subset_of_forall_displays hO hS.isUnrootedTree fun s h => (hd s).2 h)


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

/-- A round of `NaivePlacement` on at most three species records no table entry. -/
theorem naiveRound_table_of_length_le {k : ℕ} (𝒢 : Fin k → GeneTreeData X) {π : List X}
    (hπ : π.length ≤ 3) : (naiveRound 𝒢 π).table = fun _ => none := by
  rcases π with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [List.length_cons] at hπ
    omega

omit [Fintype X] in
/-- The dynamic program on an empty table returns the one-node tree. -/
theorem optimalTreeDP_of_forall_none {W : Table X} (hW : ∀ t, W t = none) (L P : Finset X) :
    optimalTreeDP W L P = {P} := by
  rw [optimalTreeDP, dite_eq_right_iff]
  intro h
  exfalso
  obtain ⟨A, hA⟩ := h
  have := (mem_filter.1 (mem_filter.1 hA).1).2.2.2
  rw [hW] at this
  simp at this

/-- On fewer than four species, the backbone of a round of Algorithm S3 has no edge. -/
theorem edgesOf_backbone_of_card_lt {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (T : Finset X)
    {Ti : Finset X} (hTi : Ti.card < 4) {r' : ℕ} (π : Fin r' → List X)
    (hπ : ∀ j, (π j).Nodup ∧ (π j).toFinset = Ti) :
    edgesOf (dacRound 𝒢 T Ti r' π).backbone Ti = ∅ := by
  have hnone : ∀ t, collectTables (fun i => (naiveRound 𝒢 (π i)).table) t = none := by
    intro t
    by_contra h
    obtain ⟨i, hi⟩ := exists_isSome_of_collectTables_isSome _ (Option.ne_none_iff_isSome.1 h)
    have hlen : (π i).length ≤ 3 := by
      rw [← List.toFinset_card_of_nodup (hπ i).1, (hπ i).2]
      omega
    rw [naiveRound_table_of_length_le 𝒢 hlen] at hi
    simp at hi
  change edgesOf (optimalTreeDP _ Ti Ti) Ti = ∅
  rw [optimalTreeDP_of_forall_none hnone]
  simp [edgesOf]

/-- A binary hierarchy on `n ≥ 1` species has `2 n - 1` clusters. -/
theorem card_add_one_of_isHierarchy {H : Finset (Finset X)} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) [Nonempty X] :
    H.card + 1 = 2 * Fintype.card X := by
  have hR := isBinaryClusterTree_restrict hH hbin univ univ_nonempty
  have : ((H.filter fun U => (U ∩ univ).Nonempty).image (· ∩ univ)) = H := by
    ext U
    simp only [mem_image, mem_filter, inter_univ]
    exact ⟨fun ⟨V, ⟨hV, _⟩, hVU⟩ => hVU ▸ hV, fun hU => ⟨U, ⟨hU, hH.2.2.1 U hU⟩, rfl⟩⟩
  rw [this] at hR
  rw [card_add_one_of_isBinaryClusterTree hR, card_univ]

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
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hg.eventually_ge_atTop (Real.log (4 / ε)))
  refine ⟨max N 1, fun n hn k 𝒢 Sstar hG hS h6 => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hgn := hN n (le_of_max_le_left hn)
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨H, hH, hHS, hbin⟩ := hS
  set x := 2 * Real.sqrt n * Real.log n + g n * Real.sqrt n
  set m := ⌈x⌉₊
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have hr' : 0 < dacRounds n := by
    unfold dacRounds
    exact Nat.ceil_pos.2 hsq
  -- the event lies in the union bound's event
  have hsub : ∀ Ti, (∃ π : Fin (dacRounds n) → List (Fin n),
      (∀ j, (π j).Nodup ∧ (π j).toFinset = Ti) ∧
      ∃ e ∈ edgesOf (dacRound 𝒢 univ Ti (dacRounds n) π).backbone Ti,
        x ≤ ((dacRound 𝒢 univ Ti (dacRounds n) π).groups e).length) →
      ∃ U ∈ H, ∃ V ∈ H, m ≤ (pathSpecies H U V).card ∧ Disjoint (pathSpecies H U V) Ti := by
    rintro Ti ⟨π, hπ, e, he, hxe⟩
    by_cases hTi : 4 ≤ Ti.card
    swap
    · rw [edgesOf_backbone_of_card_lt 𝒢 univ (not_le.1 hTi) π hπ] at he
      simp at he
    obtain ⟨U, hU, V, hV, hUV⟩ := dacRound_groups_eq_pathSpecies hG ⟨H, hH, hHS, hbin⟩ h6 hTi
      hr' π hπ hH hbin hHS e he
    have hgr : ((dacRound 𝒢 univ Ti (dacRounds n) π).groups e).Nodup ∧
        ∀ j ∈ (dacRound 𝒢 univ Ti (dacRounds n) π).groups e, j ∈ univ ∧ j ∉ Ti ∧ _ :=
      groupSpecies_spec (𝒢 := 𝒢) (naivePlacement 𝒢 Ti (dacRounds n) π).1 univ Ti e
    refine ⟨U, hU, V, hV, ?_, ?_⟩
    · rw [← hUV, List.toFinset_card_of_nodup hgr.1]
      exact Nat.ceil_le.2 hxe
    · rw [← hUV, disjoint_left]
      intro j hj
      exact (hgr.2 j (List.mem_toFinset.1 hj)).2.1
  refine (subsampleProb_mono n hsub).trans ((subsampleProb_exists_pathSpecies_le n H m).trans ?_)
  -- `|H|² (1 - 1/√n)^m ≤ 4 e^{-g(n)} ≤ ε`
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hH2 : (H.card : ℝ) ≤ 2 * n := by
    have := card_add_one_of_isHierarchy hH hbin
    rw [Fintype.card_fin] at this
    have : H.card ≤ 2 * n := by omega
    exact_mod_cast this
  set p := 1 / Real.sqrt n
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ 1 - p := by have := one_div_sqrt_le_one n; linarith
  have h1 : (1 - p) ^ m ≤ Real.exp (-(p * m)) := by
    rw [neg_mul_eq_neg_mul, Real.exp_mul_natCast]
    exact pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-p)]) m
  have hpx : p * x = 2 * Real.log n + g n := by
    simp only [p, x]
    field_simp
  have h2 : Real.exp (-(p * m)) ≤ Real.exp (-(2 * Real.log n + g n)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, ← hpx]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) hp0
  have h3 : Real.exp (-(2 * Real.log n + g n)) * n ^ 2 = Real.exp (-g n) := by
    rw [neg_add, Real.exp_add, mul_comm, ← mul_assoc, Real.exp_neg (2 * Real.log n),
      Real.exp_ofNat_mul, Real.exp_log hn0]
    field_simp
  have h4 : Real.exp (-g n) ≤ ε / 4 := by
    calc Real.exp (-g n) ≤ Real.exp (-Real.log (4 / ε)) := Real.exp_le_exp.2 (by linarith)
      _ = ε / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc (H.card : ℝ) ^ 2 * (1 - p) ^ m ≤ (2 * n) ^ 2 * Real.exp (-(2 * Real.log n + g n)) := by
        gcongr
        exact h1.trans h2
    _ = 4 * Real.exp (-g n) := by rw [← h3]; ring
    _ ≤ ε := by linarith

/-! ### The running time of a round -/

/-- The bound of Corollary 2 for `Place` on `c` species, with `S = Σ_G (H_G + 1)`. -/
def placeCostBound (S : ℝ) (c : ℕ) : ℝ := S * (11 * c * (Real.log c + 1)) + 8 * c

theorem placeCostBound_mono {S : ℝ} (hS : 0 ≤ S) {c c' : ℕ} (h : c ≤ c') :
    placeCostBound S c ≤ placeCostBound S c' := by
  unfold placeCostBound
  have := natCast_mul_log_add_one_le h
  have : (c : ℝ) ≤ c' := by exact_mod_cast h
  have : S * (11 * c * (Real.log c + 1)) ≤ S * (11 * c' * (Real.log c' + 1)) := by
    apply mul_le_mul_of_nonneg_left _ hS
    nlinarith
  linarith

/-- Lines 6-10 cost one call to `Place` on `S_i` per species of `rest`. -/
theorem groupSpecies_snd_le {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (Si : Finset (Finset X))
    (Ti : Finset X) (rest : List X) {B : ℝ}
    (hB : ∀ j ∈ rest, ((placeSpecies 𝒢 Si Ti j).cost : ℝ) ≤ B) :
    ((groupSpecies 𝒢 Si Ti rest).2 : ℝ) ≤ rest.length * B := by
  unfold groupSpecies
  suffices ∀ acc : (Finset (Finset X) → List X) × ℕ, (((rest.foldl (fun acc j =>
      (Function.update acc.1 (edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node)
        (acc.1 (edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node) ++ [j]),
        acc.2 + (placeSpecies 𝒢 Si Ti j).cost)) acc).2 : ℕ) : ℝ) ≤ acc.2 + rest.length * B by
    simpa using this (fun _ => [], 0)
  induction rest with
  | nil => simp
  | cons j rest ih =>
    intro acc
    rw [List.foldl_cons]
    refine (ih (fun j hj => hB j (List.mem_cons_of_mem _ hj)) _).trans ?_
    have := hB j (List.mem_cons_self ..)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **The running time of `S_e`** under (6): each call to `Place` on a tree with at most `c`
species costs at most the bound of Corollary 2. -/
theorem growEdge_cost_le (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {Si : Finset (Finset X)} {Ti : Finset X} (hSi : IsBinaryClusterTree univ Ti Si)
    (hSiS : Agrees Si Ti Sstar) (hTi : 4 ≤ Ti.card) (e : Finset (Finset X)) :
    ∀ (Ce : List X) (ρ : DACState X), IsBinaryClusterTree univ ρ.taxa ρ.tree →
      Agrees ρ.tree ρ.taxa Sstar → Ti ⊆ ρ.taxa → Ce.Nodup →
      (∀ j ∈ Ce, j ∉ ρ.taxa ∧ edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e) →
      ((growEdge 𝒢 Si Ti e Ce ρ).cost : ℝ) ≤ ρ.cost + Ce.length *
        placeCostBound (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) (ρ.taxa.card + Ce.length)
  | [], ρ, _, _, _, _, _ => by simp [growEdge]
  | j :: Ce, ρ, hR, hRS, hTiρ, hnd, hCe => by
    obtain ⟨hjρ, hje⟩ := hCe j (List.mem_cons_self ..)
    rw [List.nodup_cons] at hnd
    have hno := not_mem_erase_edgesOf hG hS h6 hcov hSi hSiS hTi hR hRS hTiρ hjρ
    rw [hje] at hno
    obtain ⟨-, -, hb, ha⟩ := placeSpecies_spec hG hS h6 hcov hR hjρ hRS
    have hstep : growEdge 𝒢 Si Ti e (j :: Ce) ρ = growEdge 𝒢 Si Ti e Ce
        ⟨(placeSpecies 𝒢 ρ.tree ρ.taxa j).tree, insert j ρ.taxa, ρ.orphans,
          ρ.cost + (placeSpecies 𝒢 ρ.tree ρ.taxa j).cost⟩ := by
      simp only [growEdge, List.foldl_cons, ite_eq_right hno]
    rw [hstep]
    have ih := growEdge_cost_le hG hS h6 hcov hSi hSiS hTi e Ce
      ⟨(placeSpecies 𝒢 ρ.tree ρ.taxa j).tree, insert j ρ.taxa, ρ.orphans,
          ρ.cost + (placeSpecies 𝒢 ρ.tree ρ.taxa j).cost⟩ hb ha
      (hTiρ.trans (subset_insert _ _)) hnd.2 fun x hx => ⟨by
        rw [mem_insert, not_or]
        exact ⟨fun h => hnd.1 (h ▸ hx), (hCe x (List.mem_cons_of_mem _ hx)).1⟩,
        (hCe x (List.mem_cons_of_mem _ hx)).2⟩
    simp only [card_insert_of_notMem hjρ] at ih
    have hS0 : (0 : ℝ) ≤ ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) :=
      sum_nonneg fun g _ => by positivity
    have hc : ((placeSpecies 𝒢 ρ.tree ρ.taxa j).cost : ℝ) ≤
        placeCostBound (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) (ρ.taxa.card + (j :: Ce).length) :=
      (placeSpecies_cost_le 𝒢 hR j).trans (placeCostBound_mono hS0 (by simp))
    have heq : ρ.taxa.card + 1 + Ce.length = ρ.taxa.card + (j :: Ce).length := by simp; ring
    rw [heq] at ih
    refine ih.trans ?_
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hc ⊢
    linarith

/-- The merger of line 21 is a rooted binary tree on some set of species. -/
theorem exists_isBinaryClusterTree_merge {A B : Finset (Finset X)} {LA LB : Finset X}
    (hA : IsBinaryClusterTree univ LA A) : ∃ C, IsBinaryClusterTree univ C (merge A LA B LB) := by
  unfold merge
  split_ifs with h
  · exact ⟨_, h.choose_spec.1⟩
  · exact ⟨LA, hA⟩

/-- The species of `rest` are spread over the lists `C_e`: for distinct edges, the lists together
have at most `|rest|` species. -/
theorem sum_length_groupSpecies_le {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (Si : Finset (Finset X))
    (Ti : Finset X) (rest : List X) (es : List (Finset (Finset X))) (hes : es.Nodup) :
    (es.map fun e => ((groupSpecies 𝒢 Si Ti rest).1 e).length).sum ≤ rest.length := by
  simp only [groupSpecies_fst]
  induction rest with
  | nil => simp
  | cons j rest ih =>
    simp only [List.filter_cons, List.length_cons]
    have : ∀ e, (if decide (edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e) = true then
        j :: rest.filter (fun j => edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e)
        else rest.filter (fun j => edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e)).length =
        (if edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e then 1 else 0) +
          (rest.filter (fun j => edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e)).length := by
      intro e
      by_cases h : edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e <;> simp [h, add_comm]
    simp only [this, List.sum_map_add]
    have hcount : ∀ (a : Finset (Finset X)) (es : List (Finset (Finset X))), es.Nodup →
        (es.map fun e => if a = e then 1 else 0).sum ≤ 1 := by
      intro a es hes
      induction es with
      | nil => simp
      | cons e es ihe =>
        rw [List.nodup_cons] at hes
        simp only [List.map_cons, List.sum_cons]
        by_cases hae : a = e
        · subst hae
          have : (es.map fun e => if a = e then 1 else 0).sum = 0 :=
            List.sum_eq_zero fun x hx => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
              simp only [ite_eq_right_iff, one_ne_zero, imp_false]
              exact fun h => hes.1 (h ▸ hy)
          simp [this]
        · simp only [hae, ite_false, zero_add]
          exact ihe hes.2
    have := hcount (edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node) es hes
    omega

/-- **The running time of lines 12-21** under (6): the calls to `Place` growing the trees `S_e`,
each on at most `c` species; the merged tree stays a rooted binary tree. -/
theorem refineEdges_cost_le (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) (hcov : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet)
    {Si : Finset (Finset X)} {Ti : Finset X} (hSi : IsBinaryClusterTree univ Ti Si)
    (hSiS : Agrees Si Ti Sstar) (hTi : 4 ≤ Ti.card) {groups : Finset (Finset X) → List X}
    (hgr : ∀ e, (groups e).Nodup ∧
      ∀ j ∈ groups e, j ∉ Ti ∧ edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e)
    {c : ℕ} (hc : ∀ e, Ti.card + (groups e).length ≤ c) (ρ : DACState X)
    (hρ : ∃ C, IsBinaryClusterTree univ C ρ.tree) :
    ((refineEdges 𝒢 Si Ti groups ρ).cost : ℝ) ≤ ρ.cost +
        ((edgesOf Si Ti).toList.map fun e => (groups e).length).sum *
          placeCostBound (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) c ∧
      ∃ C, IsBinaryClusterTree univ C (refineEdges 𝒢 Si Ti groups ρ).tree := by
  have hS0 : (0 : ℝ) ≤ ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) :=
    sum_nonneg fun g _ => by positivity
  unfold refineEdges
  generalize (edgesOf Si Ti).toList = es
  induction es generalizing ρ with
  | nil => simpa using hρ
  | cons e es ih =>
    rw [List.foldl_cons]
    obtain ⟨-, hb, -, -⟩ := growEdge_spec hG hS h6 hcov hSi hSiS hTi e (groups e)
      ⟨Si, Ti, ρ.orphans, ρ.cost⟩ hSi hSiS Subset.rfl (hgr e).1 (hgr e).2
    have hcost := growEdge_cost_le hG hS h6 hcov hSi hSiS hTi e (groups e)
      ⟨Si, Ti, ρ.orphans, ρ.cost⟩ hSi hSiS Subset.rfl (hgr e).1 (hgr e).2
    obtain ⟨h1, h2⟩ := ih ⟨merge (growEdge 𝒢 Si Ti e (groups e) ⟨Si, Ti, ρ.orphans, ρ.cost⟩).tree
      (growEdge 𝒢 Si Ti e (groups e) ⟨Si, Ti, ρ.orphans, ρ.cost⟩).taxa ρ.tree ρ.taxa,
      (growEdge 𝒢 Si Ti e (groups e) ⟨Si, Ti, ρ.orphans, ρ.cost⟩).taxa ∪ ρ.taxa,
      (growEdge 𝒢 Si Ti e (groups e) ⟨Si, Ti, ρ.orphans, ρ.cost⟩).orphans,
      (growEdge 𝒢 Si Ti e (groups e) ⟨Si, Ti, ρ.orphans, ρ.cost⟩).cost⟩
      (exists_isBinaryClusterTree_merge hb)
    refine ⟨h1.trans ?_, h2⟩
    have hB := placeCostBound_mono hS0 (hc e)
    have hB0 : 0 ≤ placeCostBound (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1))
        (Ti.card + (groups e).length) := by
      unfold placeCostBound
      have := Real.log_natCast_nonneg (Ti.card + (groups e).length)
      positivity
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hcost ⊢
    have : ((groups e).length : ℝ) * placeCostBound (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1))
        (Ti.card + (groups e).length) ≤ (groups e).length *
          placeCostBound (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) c :=
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
    push_cast
    nlinarith

/-- **The running time of a round** of Algorithm S3 under (6), when every list `C_e` has at most
`c - |T_i|` species: `NaivePlacement` (Proposition 4), one call to `Place` on `S_i` per species
(Corollary 2), the calls growing the trees `S_e`, each on at most `c` species, and `Place(∅, S'_i)`
on all the species (Proposition 7); the table `W_i` has at most `4 (2 n + 1)` entries. -/
theorem dacRound_cost_le (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar) {Ti : Finset X} (hTi : 4 ≤ Ti.card)
    {r' : ℕ} (hr' : 0 < r') (π : Fin r' → List X) (hπ : ∀ j, (π j).Nodup ∧ (π j).toFinset = Ti)
    {c : ℕ} (hc : ∀ e, Ti.card + ((dacRound 𝒢 univ Ti r' π).groups e).length ≤ c) :
    ((dacRound 𝒢 univ Ti r' π).cost : ℝ) ≤
        r' * Ti.card ^ 2 * (Real.log Ti.card + 1) *
            (11 * ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) + 16) +
          Fintype.card X * placeCostBound (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) Ti.card +
          Fintype.card X * placeCostBound (∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) c +
          ((∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)) *
              (Fintype.card X + 1 + 9 * Fintype.card X * (Real.log (Fintype.card X) + 1)) +
            4 * (2 * Fintype.card X)) ∧
      (tableDom (dacRound 𝒢 univ Ti r' π).table).card ≤ 4 * (2 * Fintype.card X) := by
  have hcov := GeneCondition6.exists_mem_leafSet hS h6 (hTi.trans (card_le_univ _))
  obtain ⟨hSi, hSiS⟩ := naivePlacement_agrees hG hS h6 hTi hr' π hπ
  set S := ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)
  have hS0 : 0 ≤ S := sum_nonneg fun g _ => by positivity
  set Si := (naivePlacement 𝒢 Ti r' π).1
  set gr := groupSpecies 𝒢 Si Ti (univ \ Ti).toList
  have hgr : ∀ e, (gr.1 e).Nodup ∧
      ∀ j ∈ gr.1 e, j ∉ Ti ∧ edgeAt Si Ti (placeSpecies 𝒢 Si Ti j).node = e := fun e =>
    ⟨(groupSpecies_spec _ univ Ti e).1, fun j hj => ((groupSpecies_spec _ univ Ti e).2 j hj).2⟩
  have horph := refineEdges_orphans hG hS h6 hcov hSi hSiS hTi hgr
    ⟨Si, Ti, [], (naivePlacement 𝒢 Ti r' π).2 + gr.2⟩
  obtain ⟨hmg, C, hC⟩ := refineEdges_cost_le hG hS h6 hcov hSi hSiS hTi hgr hc
    ⟨Si, Ti, [], (naivePlacement 𝒢 Ti r' π).2 + gr.2⟩ ⟨Ti, hSi⟩
  set mg := refineEdges 𝒢 Si Ti gr.1 ⟨Si, Ti, [], (naivePlacement 𝒢 Ti r' π).2 + gr.2⟩
  have hround : dacRound 𝒢 univ Ti r' π = ⟨Si, gr.1, mg.orphans, mg.tree, mg.taxa,
      (placeOrphans 𝒢 mg.tree mg.taxa mg.orphans mg.cost).1,
      (placeOrphans 𝒢 mg.tree mg.taxa mg.orphans mg.cost).2⟩ := rfl
  rw [hround, horph]
  -- the last call to `Place`
  have hR := card_add_one_of_isBinaryClusterTree hC
  have hCX : C.card ≤ Fintype.card X := card_le_univ C
  have hins : (insert mg.taxa mg.tree).card ≤ 2 * Fintype.card X := by
    have := card_insert_le mg.taxa mg.tree
    omega
  have hL : mg.taxa.card ≤ Fintype.card X := card_le_univ _
  have hlast := placeProc_cost_le_of_laminar 𝒢 (hC.nonempty) (hC.laminar) mg.taxa
    (I := ∅) (by simp)
  have hW := card_dom_placeState_le 𝒢 mg.tree mg.taxa ∅
  refine ⟨?_, ?_⟩
  swap
  · change (tableDom (placeState 𝒢 mg.tree mg.taxa ∅).W).card ≤ _
    unfold tableDom
    omega
  change ((mg.cost + (placeProc 𝒢 mg.tree mg.taxa ∅).cost : ℕ) : ℝ) ≤ _
  push_cast
  -- the calls before line 22
  have hnb := naivePlacement_cost_le 𝒢 (fun j _ => hcov j) r' π hπ
  have hgr2 : (gr.2 : ℝ) ≤ (univ \ Ti).toList.length * placeCostBound S Ti.card :=
    groupSpecies_snd_le 𝒢 Si Ti _ fun j _ => placeSpecies_cost_le 𝒢 hSi j
  have hlen : ((univ \ Ti).toList.length : ℝ) ≤ Fintype.card X := by
    rw [length_toList]
    exact_mod_cast card_le_univ _
  have hsum : ((((edgesOf Si Ti).toList.map fun e => (gr.1 e).length).sum : ℕ) : ℝ) ≤
      Fintype.card X := by
    have := sum_length_groupSpecies_le 𝒢 Si Ti (univ \ Ti).toList (edgesOf Si Ti).toList
      (nodup_toList _)
    rw [length_toList] at this
    exact_mod_cast this.trans (card_le_univ _)
  have hB0 : ∀ m : ℕ, 0 ≤ placeCostBound S m := fun m => by
    unfold placeCostBound
    have := Real.log_natCast_nonneg m
    positivity
  have e1 : ((univ \ Ti).toList.length : ℝ) * placeCostBound S Ti.card ≤
      Fintype.card X * placeCostBound S Ti.card := mul_le_mul_of_nonneg_right hlen (hB0 _)
  have e2 : ((((edgesOf Si Ti).toList.map fun e => (gr.1 e).length).sum : ℕ) : ℝ) *
      placeCostBound S c ≤ Fintype.card X * placeCostBound S c :=
    mul_le_mul_of_nonneg_right hsum (hB0 _)
  have e3 : S * ((mg.taxa.card : ℝ) + 1 + 9 * mg.taxa.card * (Real.log mg.taxa.card + 1)) ≤
      S * ((Fintype.card X : ℝ) + 1 + 9 * Fintype.card X * (Real.log (Fintype.card X) + 1)) := by
    apply mul_le_mul_of_nonneg_left _ hS0
    have := natCast_mul_log_add_one_le hL
    have : (mg.taxa.card : ℝ) ≤ Fintype.card X := by exact_mod_cast hL
    nlinarith
  have e4 : (4 * (insert mg.taxa mg.tree).card : ℝ) ≤ 4 * (2 * Fintype.card X) := by
    exact_mod_cast (by omega : 4 * (insert mg.taxa mg.tree).card ≤ 4 * (2 * Fintype.card X))
  simp only [Nat.cast_add] at hmg
  linarith

/-! ### The subsamples: sizes and rounds -/

/-- The weights of the subsamples add up to `1`. -/
theorem sum_subsampleWeight (n : ℕ) :
    ∑ T : Finset (Fin n), (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^
        (n - T.card) = 1 := by
  have h := subsampleProb_disjoint n ∅
  rw [card_empty, pow_zero, subsampleProb] at h
  refine Eq.trans ?_ h
  exact sum_congr (by ext T; simp) fun _ _ => rfl

/-- The probability of an event and that of its complement add up to `1`. -/
theorem subsampleProb_add_not (n : ℕ) (E : Finset (Fin n) → Prop) :
    subsampleProb n E + subsampleProb n (fun T => ¬ E T) = 1 := by
  unfold subsampleProb
  rw [sum_filter_add_sum_filter_not]
  exact sum_subsampleWeight n

/-- The union bound for two events. -/
theorem subsampleProb_or_le (n : ℕ) (E F : Finset (Fin n) → Prop) :
    subsampleProb n (fun T => E T ∨ F T) ≤ subsampleProb n E + subsampleProb n F := by
  have hq0 : 0 ≤ 1 - 1 / Real.sqrt n := by have := one_div_sqrt_le_one n; linarith
  unfold subsampleProb
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun T _ => ?_
  have hw : 0 ≤ (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card) := by positivity
  split_ifs <;> simp_all

/-- **The expected size of the subsample** is `n · (1/√n) = √n`. -/
theorem sum_card_mul_subsampleWeight (n : ℕ) :
    ∑ T : Finset (Fin n), (T.card : ℝ) *
      ((1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card)) = n *
      (1 / Real.sqrt n) := by
  set w : Finset (Fin n) → ℝ := fun T =>
    (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card)
  have hx : ∀ x : Fin n, ∑ T, (if x ∈ T then w T else 0) = 1 / Real.sqrt n := by
    intro x
    have h1 := subsampleProb_disjoint n {x}
    rw [card_singleton, pow_one, subsampleProb, sum_filter] at h1
    have h2 : ∑ T, (if x ∈ T then w T else 0) + ∑ T, (if Disjoint {x} T then w T else 0) = 1 := by
      rw [← sum_add_distrib, ← sum_subsampleWeight n]
      refine sum_congr rfl fun T _ => ?_
      by_cases h : x ∈ T
      · simp [h, w]
      · simp [h, w]
    have h3 : ∑ T, (if Disjoint {x} T then w T else 0) = 1 - 1 / Real.sqrt n := by
      rw [← h1]
      exact sum_congr rfl fun T _ => by congr 1
    linarith
  calc ∑ T, (T.card : ℝ) * w T = ∑ T, ∑ x : Fin n, (if x ∈ T then w T else 0) := by
        refine sum_congr rfl fun T _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 2
        rw [Finset.filter_mem_eq_inter, univ_inter]
    _ = ∑ x : Fin n, ∑ T, (if x ∈ T then w T else 0) := sum_comm
    _ = n * (1 / Real.sqrt n) := by
        simp only [hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Markov's inequality for the size of the subsample**: `P(|T_i| ≥ a) ≤ √n / a`. -/
theorem subsampleProb_card_ge_le (n : ℕ) {a : ℝ} (ha : 0 < a) :
    subsampleProb n (fun T => a ≤ T.card) ≤ Real.sqrt n / a := by
  have hq0 : 0 ≤ 1 - 1 / Real.sqrt n := by have := one_div_sqrt_le_one n; linarith
  have hE : (n : ℝ) * (1 / Real.sqrt n) ≤ Real.sqrt n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [mul_one_div, Real.div_sqrt]
  unfold subsampleProb
  rw [sum_filter]
  calc ∑ T : Finset (Fin n), (if a ≤ T.card then
        (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card) else 0)
      ≤ ∑ T : Finset (Fin n), (T.card / a) *
          ((1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card)) := by
        refine sum_le_sum fun T _ => ?_
        have hw : 0 ≤ (1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card) := by
          positivity
        split_ifs with h
        · have : 1 ≤ (T.card : ℝ) / a := by rwa [le_div_iff₀ ha, one_mul]
          nlinarith
        · positivity
    _ = (∑ T : Finset (Fin n), (T.card : ℝ) *
          ((1 / Real.sqrt n) ^ T.card * (1 - 1 / Real.sqrt n) ^ (n - T.card))) / a := by
        rw [eq_div_iff ha.ne', sum_mul]
        exact sum_congr rfl fun T _ => by field_simp
    _ ≤ Real.sqrt n / a := by
        rw [sum_card_mul_subsampleWeight]
        exact div_le_div_of_nonneg_right hE ha.le

/-- **A subsample of fewer than four species** misses one of four disjoint blocks of `⌊n/4⌋`
species: `P(|T_i| < 4) ≤ 4 (1 - 1/√n)^{⌊n/4⌋}`. -/
theorem subsampleProb_card_lt_four_le (n : ℕ) :
    subsampleProb n (fun T => T.card < 4) ≤ 4 * (1 - 1 / Real.sqrt n) ^ (n / 4) := by
  set q := n / 4
  have hq : 4 * q ≤ n := Nat.mul_div_le n 4
  set φ : Fin 4 × Fin q → Fin n := fun ia => Fin.castLE hq (finProdFinEquiv ia)
  have hφ : Function.Injective φ := fun a b h =>
    finProdFinEquiv.injective (Fin.castLE_injective hq h)
  set B : Fin 4 → Finset (Fin n) := fun i => (univ : Finset (Fin q)).image fun a => φ (i, a)
  have hB : ∀ i, (B i).card = q := fun i => by
    rw [card_image_of_injective _ fun a b h => (Prod.ext_iff.1 (hφ h)).2, card_univ,
      Fintype.card_fin]
  refine (subsampleProb_mono n fun T hT => ?_).trans
    ((subsampleProb_exists_disjoint_le n univ B q fun i _ => (hB i).ge).trans (by simp))
  by_contra h
  simp only [not_exists, not_and, not_disjoint_iff] at h
  choose t ht using fun i => h i (mem_univ i)
  have hinj : Set.InjOn t (univ : Finset (Fin 4)) := by
    intro i _ j _ hij
    obtain ⟨a, -, ha⟩ := mem_image.1 (ht i).1
    obtain ⟨b, -, hb⟩ := mem_image.1 (ht j).1
    rw [← ha, ← hb] at hij
    exact (Prod.ext_iff.1 (hφ hij.symm)).1.symm
  have := card_le_card_of_injOn t (fun i _ => (ht i).2) hinj
  simp at this
  omega

/-- The subsamples of the rounds are independent: the probability that every round's subsample
satisfies `G` is `P(G)^r`. -/
theorem roundsProb_forall (n r : ℕ) (G : Finset (Fin n) → Prop) :
    roundsProb n r (fun Ti => ∀ i, G (Ti i)) = subsampleProb n G ^ r := by
  unfold roundsProb subsampleProb
  rw [← Fin.prod_const, prod_univ_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext Ti
  simp [Fintype.mem_piFinset]

/-- The probability of an event of the rounds is monotone in the event. -/
theorem roundsProb_mono (n r : ℕ) {E F : (Fin r → Finset (Fin n)) → Prop} (h : ∀ Ti, E Ti → F Ti) :
    roundsProb n r E ≤ roundsProb n r F := by
  unfold roundsProb
  have hq0 : 0 ≤ 1 - 1 / Real.sqrt n := by have := one_div_sqrt_le_one n; linarith
  refine sum_le_sum_of_subset_of_nonneg (fun Ti hTi => ?_) fun Ti _ _ =>
    prod_nonneg fun i _ => by positivity
  simp only [mem_filter, mem_univ, true_and] at hTi ⊢
  exact h Ti hTi

/-- **The union bound of Proposition 8**, in closed form: on `n ≥ 1` species, for a rooted binary
tree `H`, `P(some C_{u,v} with at least x species misses T_i) ≤ 4 n² e^{-x/√n}`. -/
theorem subsampleProb_exists_pathSpecies_le_exp {n : ℕ} (hn : 1 ≤ n)
    {H : Finset (Finset (Fin n))} (hH : IsHierarchy H)
    (hbin : ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2) (x : ℝ) :
    subsampleProb n (fun T => ∃ U ∈ H, ∃ V ∈ H, ⌈x⌉₊ ≤ (pathSpecies H U V).card ∧
      Disjoint (pathSpecies H U V) T) ≤ 4 * n ^ 2 * Real.exp (-(x / Real.sqrt n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (subsampleProb_exists_pathSpecies_le n H _).trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hH2 : (H.card : ℝ) ≤ 2 * n := by
    have := card_add_one_of_isHierarchy hH hbin
    rw [Fintype.card_fin] at this
    have : H.card ≤ 2 * n := by omega
    exact_mod_cast this
  set p := 1 / Real.sqrt n
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ 1 - p := by have := one_div_sqrt_le_one n; linarith
  have h1 : (1 - p) ^ ⌈x⌉₊ ≤ Real.exp (-(p * ⌈x⌉₊)) := by
    rw [neg_mul_eq_neg_mul, Real.exp_mul_natCast]
    exact pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-p)]) _
  have h2 : Real.exp (-(p * ⌈x⌉₊)) ≤ Real.exp (-(x / Real.sqrt n)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) hp0
  calc (H.card : ℝ) ^ 2 * (1 - p) ^ ⌈x⌉₊ ≤ (2 * n) ^ 2 * Real.exp (-(x / Real.sqrt n)) := by
        gcongr
        exact h1.trans h2
    _ = 4 * n ^ 2 * Real.exp (-(x / Real.sqrt n)) := by ring

/-- The arithmetic of Theorem 5: on the good event (`4 ≤ |T_i| < K √n`, every `C_e` with fewer than
`3 √n log n + 1` species), the bound of `dacRound_cost_le` is at most
`(54 K² + 38 K + 95) n √n (log n + 1)² Σ_G (H_G + 1)`. -/
theorem dacRound_bound_le {S K : ℝ} (hS : 1 ≤ S) (hK : 0 < K) {n t c r' : ℕ} (hn : 1 ≤ n)
    (ht4 : 4 ≤ t) (htn : t ≤ n) (htK : (t : ℝ) < K * Real.sqrt n) (hcn : c ≤ n)
    (hc : (c : ℝ) ≤ t + (3 * Real.sqrt n * Real.log n + 1)) (hr' : (r' : ℝ) ≤ Real.sqrt n + 1) :
    r' * t ^ 2 * (Real.log t + 1) * (11 * S + 16) + n * placeCostBound S t + n *
    placeCostBound S c +
        (S * (n + 1 + 9 * n * (Real.log n + 1)) + 4 * (2 * n)) ≤
      (54 * K ^ 2 + 38 * K + 95) * (n * Real.sqrt n * (Real.log n + 1) ^ 2 * S) := by
  set s := Real.sqrt n
  set L := Real.log n + 1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ s := by
    rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
    exact hn'
  have hss : s * s = n := Real.mul_self_sqrt (by positivity)
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL1 : 1 ≤ L := by simp only [L]; linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htn' : (t : ℝ) ≤ n := by exact_mod_cast htn
  have hlogt : Real.log t ≤ Real.log n := Real.log_le_log ht0 htn'
  have hlogc : Real.log c ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact hlogn
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcn)
  have hc0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have hS0 : 0 ≤ S := by linarith
  set P := (n : ℝ) * s * L ^ 2 * S
  have hP : 0 ≤ (n : ℝ) * s * L * S := by positivity
  -- each term
  have A1 : r' * t ^ 2 * (Real.log t + 1) * (11 * S + 16) ≤ 54 * K ^ 2 * P := by
    have h1 : (r' : ℝ) ≤ 2 * s := by linarith
    have h2 : (t : ℝ) ^ 2 ≤ K ^ 2 * n := by
      rw [← hss]
      have : (0 : ℝ) ≤ t := t.cast_nonneg
      nlinarith
    have h3 : Real.log t + 1 ≤ L := by simp only [L]; linarith
    have h4 : 11 * S + 16 ≤ 27 * S := by linarith
    have hlt : 0 ≤ Real.log t + 1 := by have := Real.log_natCast_nonneg t; linarith
    calc (r' : ℝ) * t ^ 2 * (Real.log t + 1) * (11 * S + 16)
        ≤ (2 * s) * (K ^ 2 * n) * L * (27 * S) := by gcongr
      _ = 54 * K ^ 2 * (n * s * L * S) := by ring
      _ ≤ 54 * K ^ 2 * P := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [P]
        have : (n : ℝ) * s * L * S * 1 ≤ n * s * L * S * L := mul_le_mul_of_nonneg_left hL1 hP
        nlinarith
  have hB : ∀ (u : ℕ), Real.log u ≤ Real.log n →
      placeCostBound S u ≤ 19 * S * L * u := by
    intro u hu
    unfold placeCostBound
    have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
    have : S * (11 * u * (Real.log u + 1)) ≤ S * (11 * u * L) := by
      apply mul_le_mul_of_nonneg_left _ hS0
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simp only [L]; linarith
    have : 8 * (u : ℝ) ≤ 8 * S * L * u := by
      have : 1 ≤ S * L := by nlinarith
      nlinarith
    nlinarith
  have A2 : n * placeCostBound S t ≤ 19 * K * P := by
    have := hB t hlogt
    calc (n : ℝ) * placeCostBound S t ≤ n * (19 * S * L * t) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ n * (19 * S * L * (K * s)) := by gcongr
      _ = 19 * K * (n * s * L * S) := by ring
      _ ≤ 19 * K * P := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [P]
        have : (n : ℝ) * s * L * S * 1 ≤ n * s * L * S * L := mul_le_mul_of_nonneg_left hL1 hP
        nlinarith
  have A3 : n * placeCostBound S c ≤ 19 * (K + 4) * P := by
    have := hB c hlogc
    have hcs : (c : ℝ) ≤ s * ((K + 4) * L) := by
      have : (t : ℝ) + (3 * s * Real.log n + 1) ≤ s * ((K + 4) * L) := by
        simp only [L]
        nlinarith
      linarith
    calc (n : ℝ) * placeCostBound S c ≤ n * (19 * S * L * c) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ n * (19 * S * L * (s * ((K + 4) * L))) := by gcongr
      _ = 19 * (K + 4) * P := by simp only [P]; ring
  have A4 : S * (n + 1 + 9 * n * L) + 4 * (2 * n) ≤ 19 * P := by
    have h1 : (n : ℝ) + 1 ≤ 2 * n * L := by nlinarith
    have h2 : 8 * (n : ℝ) ≤ 8 * n * L * S := by
      have : 1 ≤ L * S := by nlinarith
      nlinarith
    have h3 : (n : ℝ) * L * S ≤ P := by
      simp only [P]
      have : (n : ℝ) * L * S * 1 ≤ n * L * S * s := mul_le_mul_of_nonneg_left hs1 (by positivity)
      have : (n : ℝ) * L * S * s * 1 ≤ n * L * S * s * L :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      nlinarith
    nlinarith
  linarith

/-- `(log n + 1)² ≤ n^ε` for all large `n`. -/
theorem eventually_log_add_one_sq_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (Real.log n + 1) ^ 2 ≤ (n : ℝ) ^ ε := by
  have h1 := (isLittleO_log_rpow_atTop (half_pos hε)).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have h2 := (tendsto_rpow_atTop (half_pos hε)).eventually_ge_atTop 2
  have h3 := (Filter.tendsto_atTop.1 (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)) 1
  have h := (h1.and (h2.and h3))
  refine (tendsto_natCast_atTop_atTop.eventually h).mono fun n hn => ?_
  obtain ⟨hlog, hrpow, hn1⟩ := hn
  simp only [Real.norm_eq_abs] at hlog
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  rw [abs_of_nonneg hlog0, abs_of_nonneg (Real.rpow_nonneg hn0 _)] at hlog
  have : Real.log n + 1 ≤ (n : ℝ) ^ (ε / 2) := by linarith
  calc (Real.log n + 1) ^ 2 ≤ ((n : ℝ) ^ (ε / 2)) ^ 2 := by gcongr
    _ = (n : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
      norm_num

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
  set η := δ / (3 * (r + 1))
  have hη : 0 < η := by positivity
  set K := 1 / η
  have hK : 0 < K := by positivity
  set C₀ := 54 * K ^ 2 + 38 * K + 95
  refine ⟨C₀ + 8, ?_⟩
  have E2 : ∀ᶠ n : ℕ in atTop, 4 * (Real.log (4 / η) + 1) ≤ Real.sqrt n :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have E3 : ∀ᶠ n : ℕ in atTop, 4 / η ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_log_add_one_sq_le_rpow hε).and
    (E2.and (E3.and (eventually_ge_atTop 4))))
  refine ⟨N, fun n hn k 𝒢 Sstar hG hS h6 => ?_⟩
  obtain ⟨hlogε, hsq, hnη, hn4⟩ := hN n hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hX : 4 ≤ Fintype.card (Fin n) := by simpa using hn4
  have hcov := GeneCondition6.exists_mem_leafSet hS h6 hX
  set S := ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)
  have hS1 : 1 ≤ S := by
    obtain ⟨g₀, -⟩ := hcov ⟨0, by omega⟩
    have := single_le_sum (f := fun g => (treeHeight (𝒢 g).tree : ℝ) + 1)
      (fun g _ => by positivity) (mem_univ g₀)
    have : (0 : ℝ) ≤ treeHeight (𝒢 g₀).tree := Nat.cast_nonneg _
    simp only [S] at *
    linarith
  obtain ⟨H, hH, hHS, hbin⟩ := hS
  set sn := Real.sqrt n
  have hsn0 : 0 < sn := Real.sqrt_pos.2 hn0
  have hsn1 : 1 ≤ sn := by
    rw [Real.le_sqrt zero_le_one hn0.le, one_pow]
    exact_mod_cast hn1
  set x := 3 * sn * Real.log n
  have hx0 : 0 ≤ x := by have := Real.log_natCast_nonneg n; positivity
  set m := ⌈x⌉₊
  set G : Finset (Fin n) → Prop := fun T => 4 ≤ T.card ∧ (T.card : ℝ) < K * sn ∧
    ¬ ∃ U ∈ H, ∃ V ∈ H, m ≤ (pathSpecies H U V).card ∧ Disjoint (pathSpecies H U V) T
  -- the good event has probability at least `1 - 3 η`
  have hbad : subsampleProb n (fun T => ¬ G T) ≤ 3 * η := by
    refine (subsampleProb_mono n (F := fun T => T.card < 4 ∨ (K * sn ≤ T.card ∨
      ∃ U ∈ H, ∃ V ∈ H, m ≤ (pathSpecies H U V).card ∧ Disjoint (pathSpecies H U V) T))
      fun T hT => ?_).trans ?_
    · simp only [G, not_and_or, not_le, not_lt, not_not] at hT
      tauto
    refine (subsampleProb_or_le n _ _).trans ?_
    have h1 : subsampleProb n (fun T => T.card < 4) ≤ η := by
      refine (subsampleProb_card_lt_four_le n).trans ?_
      set p := 1 / sn
      have hp0 : 0 ≤ p := by positivity
      have hq0 : 0 ≤ 1 - p := by have := one_div_sqrt_le_one n; linarith
      have hq : (1 - p) ^ (n / 4) ≤ Real.exp (-(p * (n / 4 : ℕ))) := by
        rw [neg_mul_eq_neg_mul, Real.exp_mul_natCast]
        exact pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-p)]) _
      have hfl : (n : ℝ) - 3 ≤ 4 * ((n / 4 : ℕ) : ℝ) := by
        have : n ≤ 4 * (n / 4) + 3 := by omega
        have : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast this
        linarith
      have hpn : sn / 4 - 1 ≤ p * (n / 4 : ℕ) := by
        have hss : sn * sn = n := Real.mul_self_sqrt hn0.le
        simp only [p]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hsn0]
        nlinarith
      have hlog : Real.log (4 / η) ≤ sn / 4 - 1 := by linarith
      calc 4 * (1 - p) ^ (n / 4) ≤ 4 * Real.exp (-(p * (n / 4 : ℕ))) := by linarith
        _ ≤ 4 * Real.exp (-Real.log (4 / η)) := by
          gcongr
          linarith
        _ = η := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
    have h2 : subsampleProb n (fun T => K * sn ≤ T.card) ≤ η := by
      refine (subsampleProb_card_ge_le n (by positivity)).trans (le_of_eq ?_)
      simp only [K, sn]
      field_simp
    have h3 : subsampleProb n (fun T => ∃ U ∈ H, ∃ V ∈ H, m ≤ (pathSpecies H U V).card ∧
        Disjoint (pathSpecies H U V) T) ≤ η := by
      refine (subsampleProb_exists_pathSpecies_le_exp hn1 hH hbin x).trans ?_
      have hxs : x / sn = 3 * Real.log n := by simp only [x]; field_simp
      rw [hxs]
      have : Real.exp (-(3 * Real.log n)) * n ^ 3 = 1 := by
        rw [Real.exp_neg, Real.exp_ofNat_mul, Real.exp_log hn0]
        field_simp
      have h4n : 4 / (n : ℝ) ≤ η := by
        rw [div_le_iff₀ hn0]
        rw [div_le_iff₀ hη] at hnη
        linarith
      calc 4 * (n : ℝ) ^ 2 * Real.exp (-(3 * Real.log n))
          = (4 : ℝ) / n * (Real.exp (-(3 * Real.log n)) * n ^ 3) := by field_simp
        _ = (4 : ℝ) / n := by rw [this, mul_one]
        _ ≤ η := h4n
    have := subsampleProb_or_le n (fun T => K * sn ≤ T.card) (fun T => ∃ U ∈ H, ∃ V ∈ H,
      m ≤ (pathSpecies H U V).card ∧ Disjoint (pathSpecies H U V) T)
    linarith
  have hgood : 1 - 3 * η ≤ subsampleProb n G := by
    have := subsampleProb_add_not n G
    linarith
  -- the running time on the good event
  have hcost : ∀ Ti : Fin r → Finset (Fin n), (∀ i, G (Ti i)) →
      ∀ π : Fin r → ℕ → List (Fin n), (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
        ((twoStepPlacement 𝒢 univ r Ti π).2 : ℝ) ≤
          (C₀ + 8) * r * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * S := by
    intro Ti hTi π hπ
    have hr' : 0 < dacRounds (univ : Finset (Fin n)).card := by
      rw [Finset.card_fin]
      exact Nat.ceil_pos.2 hsn0
    have hr'le : (dacRounds (univ : Finset (Fin n)).card : ℝ) ≤ sn + 1 := by
      rw [Finset.card_fin]
      exact (Nat.ceil_lt_add_one hsn0.le).le
    set P := (n : ℝ) * sn * (Real.log n + 1) ^ 2 * S
    have hround : ∀ i, ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
        (fun j => π i j)).cost : ℝ) ≤
        C₀ * P ∧
        (tableDom (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
        (fun j => π i j)).table).card ≤
          4 * (2 * n) := by
      intro i
      obtain ⟨ht4, htK, hnoC⟩ := hTi i
      set t := (Ti i).card
      have htn : t ≤ n := by simpa using card_le_univ (Ti i)
      have hπi : ∀ j : Fin (dacRounds (univ : Finset (Fin n)).card), (π i j).Nodup ∧
          (π i j).toFinset = Ti i :=
        fun j => hπ i j
      obtain ⟨hSi, -⟩ := naivePlacement_agrees hG ⟨H, hH, hHS, hbin⟩ h6 ht4 hr'
        (fun j => π i j) hπi
      have hc : ∀ e, t + ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
          (fun j => π i j)).groups e).length ≤
          min (t + m) n := by
        intro e
        have hgr : ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).groups e).Nodup ∧
            ∀ j ∈ (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).groups e,
              j ∈ univ ∧ j ∉ Ti i ∧ _ :=
          groupSpecies_spec (𝒢 := 𝒢) (naivePlacement 𝒢 (Ti i)
          (dacRounds (univ : Finset (Fin n)).card) (fun j => π i j)).1
            univ (Ti i) e
        have hlen : t + ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).groups e).length ≤
            n := by
          rw [← List.toFinset_card_of_nodup hgr.1]
          have : ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
              (fun j => π i j)).groups e).toFinset ⊆
              univ \ Ti i := fun j hj =>
            Finset.mem_sdiff.2 ⟨mem_univ _, (hgr.2 j (List.mem_toFinset.1 hj)).2.1⟩
          have hu : (univ \ Ti i).card = n - t := by
            rw [card_sdiff_of_subset (subset_univ _), Finset.card_fin]
          have := card_le_card this
          rw [hu] at this
          omega
        refine le_min ?_ hlen
        by_cases h : (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).groups e = []
        · rw [h]; simp
        obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ h
        obtain ⟨-, hjTi, hje⟩ := hgr.2 j hj
        have hcov' : ∀ j, ∃ g, j ∈ (𝒢 g).leafSet := hcov
        obtain ⟨hU, -, -, -⟩ := placeSpecies_spec hG ⟨H, hH, hHS, hbin⟩ h6 hcov' hSi hjTi
          (naivePlacement_agrees hG ⟨H, hH, hHS, hbin⟩ h6 ht4 hr' (fun j => π i j) hπi).2
        have he : e ∈ edgesOf (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).backbone
            (Ti i) := by
          rw [← hje]
          exact edgeAt_mem_edgesOf hSi (by omega) hU
        obtain ⟨U, hU', V, hV', hUV⟩ := dacRound_groups_eq_pathSpecies hG ⟨H, hH, hHS, hbin⟩ h6
          ht4 hr' (fun j => π i j) hπi hH hbin hHS e he
        have hlt : ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).groups e).length < m := by
          rw [← List.toFinset_card_of_nodup hgr.1, hUV]
          by_contra hge
          refine hnoC ⟨U, hU', V, hV', not_lt.1 hge, ?_⟩
          rw [← hUV, disjoint_left]
          intro y hy
          exact (hgr.2 y (List.mem_toFinset.1 hy)).2.1
        omega
      obtain ⟨hcost, hdom⟩ := dacRound_cost_le hG ⟨H, hH, hHS, hbin⟩ h6 ht4 hr' (fun j => π i j)
        hπi hc
      simp only [Fintype.card_fin] at hcost hdom
      refine ⟨hcost.trans ?_, hdom⟩
      refine dacRound_bound_le hS1 hK hn1 ht4 htn htK (min_le_right _ _) ?_ hr'le
      have : ((min (t + m) n : ℕ) : ℝ) ≤ t + m := by exact_mod_cast min_le_left _ _
      have hm : (m : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
      linarith
    -- adding up the rounds
    have heq : ((twoStepPlacement 𝒢 univ r Ti π).2 : ℝ) =
        ∑ i, ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).cost : ℝ) +
          (dpCost (collectTables fun i =>
            (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).table) univ : ℝ) := by
      simp only [twoStepPlacement, Nat.cast_add, Nat.cast_sum]
    rw [heq]
    have hdp : (dpCost (collectTables fun i =>
        (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
        (fun j => π i j)).table) univ : ℝ) ≤
        r * (8 * n) := by
      have h1 := dpCost_le_card_dom (collectTables fun i =>
        (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
        (fun j => π i j)).table) univ
      have h2 := card_tableDom_collectTables_le fun i =>
        (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card) (fun j => π i j)).table
      have h3 : ∑ i : Fin r, (tableDom (dacRound 𝒢 univ (Ti i)
          (dacRounds (univ : Finset (Fin n)).card)
          (fun j => π i j)).table).card ≤ ∑ _i : Fin r, 4 * (2 * n) :=
        sum_le_sum fun i _ => (hround i).2
      rw [sum_const, Finset.card_fin r, smul_eq_mul,
        show 4 * (2 * n) = 8 * n by ring] at h3
      have : dpCost (collectTables fun i =>
          (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card) (fun j => π i j)).table)
          univ ≤ r * (8 * n) := by
        unfold tableDom at h2 h3
        omega
      exact_mod_cast this
    have hsum : ∑ i, ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
        (fun j => π i j)).cost : ℝ) ≤
        r * (C₀ * P) := by
      have := sum_le_sum fun i (_ : i ∈ univ) => (hround i).1
      rwa [sum_const, Finset.card_fin r, nsmul_eq_mul] at this
    have hL1 : 1 ≤ (Real.log n + 1) ^ 2 := by
      have := Real.log_natCast_nonneg n
      nlinarith
    have hnP : (n : ℝ) ≤ P := by
      simp only [P]
      have h1 : (n : ℝ) * 1 ≤ n * sn := mul_le_mul_of_nonneg_left hsn1 hn0.le
      have h2 : (n : ℝ) * sn * 1 ≤ n * sn * (Real.log n + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
      have h3 : (n : ℝ) * sn * (Real.log n + 1) ^ 2 * 1 ≤ n * sn * (Real.log n + 1) ^ 2 * S :=
        mul_le_mul_of_nonneg_left hS1 (by positivity)
      linarith
    have hP : P ≤ (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * S := by
      have hpow : (n : ℝ) ^ ((3 : ℝ) / 2 + ε) = n * sn * (n : ℝ) ^ ε := by
        rw [Real.rpow_add hn0, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hn0,
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [hpow]
      simp only [P]
      have : (0 : ℝ) ≤ n * sn := by positivity
      have hS0 : (0 : ℝ) ≤ S := by linarith
      gcongr
    have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
    have hC0 : 0 ≤ C₀ := by positivity
    calc ∑ i, ((dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
        (fun j => π i j)).cost : ℝ) +
          (dpCost (collectTables fun i =>
            (dacRound 𝒢 univ (Ti i) (dacRounds (univ : Finset (Fin n)).card)
            (fun j => π i j)).table) univ : ℝ)
        ≤ r * (C₀ * P) + r * (8 * P) := by
          have : (r : ℝ) * (8 * n) ≤ r * (8 * P) := by gcongr
          linarith
      _ = (C₀ + 8) * r * P := by ring
      _ ≤ (C₀ + 8) * r * ((n : ℝ) ^ ((3 : ℝ) / 2 + ε) * S) := by gcongr
      _ = (C₀ + 8) * r * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * S := by ring
  -- independence of the rounds
  have hPG : subsampleProb n G ≤ 1 := by
    have := subsampleProb_add_not n G
    have : 0 ≤ subsampleProb n (fun T => ¬ G T) := by
      unfold subsampleProb
      have hq0 : 0 ≤ 1 - 1 / Real.sqrt n := by have := one_div_sqrt_le_one n; linarith
      exact sum_nonneg fun T _ => by positivity
    linarith
  calc 1 - δ ≤ 1 + r * (subsampleProb n G - 1) := by
        have : (r : ℝ) * (3 * η) ≤ δ := by
          have he : (r : ℝ) * (3 * η) = r * δ / (r + 1) := by
            simp only [η]
            field_simp
          rw [he, div_le_iff₀ (by positivity)]
          nlinarith
        have : (r : ℝ) * (subsampleProb n G - 1) ≥ -(r * (3 * η)) := by
          have : subsampleProb n G - 1 ≥ -(3 * η) := by linarith
          have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
          nlinarith
        linarith
    _ ≤ subsampleProb n G ^ r := by
        have := one_add_mul_le_pow (a := subsampleProb n G - 1) (by
          have : 0 ≤ subsampleProb n G := by
            unfold subsampleProb
            have hq0 : 0 ≤ 1 - 1 / Real.sqrt n := by have := one_div_sqrt_le_one n; linarith
            exact sum_nonneg fun T _ => by positivity
          linarith) r
        simpa using this
    _ = roundsProb n r (fun Ti => ∀ i, G (Ti i)) := (roundsProb_forall n r G).symm
    _ ≤ _ := roundsProb_mono n r fun Ti hTi π hπ => hcost Ti hTi π hπ

/-- **`O(n^{2.5+ε} k)`** (`opt:2.5`, Methods "Optimization Algorithm": "This strategy improves the
running time to `O(n^{2.5+ϵ}k)` under some assumptions"): Theorem 5 with `H_G < n`. -/
theorem twoStepPlacement_cost_rpow {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (r : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (𝒢 : Fin k → GeneTreeData (Fin n))
      (Sstar : Finset (Finset (Fin n))), (∀ g, (𝒢 g).tree.leaves.Nodup) → IsBinaryTree Sstar →
        GeneCondition6 GeneTreeData.weightHybrid 𝒢 Sstar →
        1 - δ ≤ roundsProb n r (fun Ti => ∀ π : Fin r → ℕ → List (Fin n),
          (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
          ((twoStepPlacement 𝒢 univ r Ti π).2 : ℝ) ≤ C * r * (n : ℝ) ^ ((5 : ℝ) / 2 + ε) * k) := by
  obtain ⟨C, N, hCN⟩ := twoStepPlacement_cost hε hδ r
  refine ⟨max C 0, max N 1, fun n hn k 𝒢 Sstar hG hS h6 => ?_⟩
  refine (hCN n (le_of_max_le_left hn) k 𝒢 Sstar hG hS h6).trans (roundsProb_mono n r ?_)
  intro Ti h π hπ
  refine (h π hπ).trans ?_
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_of_max_le_right hn)
  have hS : ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) ≤ k * n := by
    have : ∀ g, (treeHeight (𝒢 g).tree : ℝ) + 1 ≤ n := fun g => by
      have h1 := treeHeight_lt_card_leafSet (hG g)
      have h2 := card_finset_fin_le (𝒢 g).leafSet
      exact_mod_cast (by omega : treeHeight (𝒢 g).tree + 1 ≤ n)
    have := sum_le_sum fun g (_ : g ∈ univ) => this g
    rwa [sum_const, Finset.card_fin, nsmul_eq_mul] at this
  have hS0 : 0 ≤ ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) := sum_nonneg fun g _ => by positivity
  have hpow : (n : ℝ) ^ ((5 : ℝ) / 2 + ε) = (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * n := by
    rw [show (5 : ℝ) / 2 + ε = (3 / 2 + ε) + 1 by ring, Real.rpow_add hn0, Real.rpow_one]
  rw [hpow]
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have hp0 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2 + ε) := Real.rpow_nonneg hn0.le _
  calc C * r * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1)
      ≤ max C 0 * r * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * ∑ g, ((treeHeight (𝒢 g).tree : ℝ) + 1) := by
        gcongr
        exact le_max_left _ _
    _ ≤ max C 0 * r * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * (k * n) := by
        have : 0 ≤ max C 0 := le_max_right _ _
        gcongr
    _ = max C 0 * r * ((n : ℝ) ^ ((3 : ℝ) / 2 + ε) * n) * k := by ring

end Wastral
