module

public import Wastral.Algorithm.DP
public import Wastral.Basic.Data.List.Foldl

/-!
# The placement algorithm `Place` (Algorithm S1; Proposition 6, Theorem 3)

Zhang, Mirarab 2022, Supplementary Algorithm S1 (procedures `Place` and `ColorNode`), Methods
"Placement Algorithm" (Theorem 3), and the proof of Theorem 3 in the supplement (Propositions 5, 6).

## Species trees

A species tree `S` on the species `L_S` is a rooted binary tree given by its clusters, a family `R`
with `IsBinaryClusterTree univ L_S R` (the collection's vocabulary); its nodes are its clusters, the
root is `L_S`, and `childClusters R w` are the children of `w`. Its quartet trees are those of its
unrooted tree: `Phylogenetics.Displays R s`, some cluster meets the four taxa in a cherry.
`place R U i` is `R` with the species `i` placed above its node `U`, and `placements R i` the set
`𝒮` of all of them (the definitions of the ASTRAL-Pro 2 formalization, word for word). The score of
a tree `R` on the species `L` against the gene trees is `treeScore 𝒢 L R`, equation (1) for the
hybrid weights restricted to the quartets on `L`.

## The procedures

* `colorNode`: `ColorNode(w, i, S, 𝒢, W)` (lines 12-24), recursion on the clusters of `S`; `u` and
  `v` are the larger and the smaller child of `w` by number of leaves, ties broken by a fixed choice
  (`childPair`). The new species is given as a set `I`, `{i}` for `Place(i, ·)`; Algorithm S3 (line
  25) calls `Place(∅, S'_i, 𝒢)`, which is `I = ∅`.
* `placeState`: lines 2-5 from the initial state (counters `0`, no species colored; the caption of
  Algorithm S1: "A global counter `Q` and a set of per-node counters ... are all initialized to 0"),
  `placeProc`: lines 6-7, with the dynamic program `optimalTreeDP` on `L_S ∪ I`; the node of `S`
  above which `i` is placed in the output `O` (`attachNode`, the sibling of `{i}` in `O`); the
  running time `PlaceOutput.cost` (nodes visited by `UpdateCounters`, entries examined by the
  dynamic program).
* `placeEntries R L_S I`: the tripartitions that `ColorNode` records: for each node `w` with larger
  child `u` and smaller child `v`, `L_u|I ∪ L_v|L_S - L_w` (line 20), `I ∪ L_u|L_v|L_S - L_w` (line
  21), `L_u|L_v|I ∪ (L_S - L_w)` (line 22) and `L_w|I|L_S - L_w` (line 24); for a leaf `w`,
  `L_w|I|L_S - L_w` (line 14).

## The claims

* Proposition 6 (`placeState_W_isSome_of_mem_placements`): before line 6, the table contains a
  tripartition of every internal node of every placement; its values are right (`placeState_W_eq`,
  from Proposition 5).
* The search space of the dynamic program on Place's table is exactly the set of placements
  (`isTableTree_iff_mem_placements`, `placementTrees_eq`). The proof of Theorem 3 uses this without
  stating it: the dynamic program maximizes over the trees whose node tripartitions are all in the
  table, and these are the placements.
* Theorem 3 (`placeSpecies_optimal`): the output of `Place` is a placement of largest score; the
  generic version (`optimalTreeDP_optimal_of_placeEntries`) holds for any quartet weights and any
  table holding their true tripartition weights on the entries of `placeEntries`.
* `ColorLeafSet` records `W[T]` only when its species meet some gene tree (Proposition 5). If a
  species of `L_S ∪ {i}` is a leaf of no gene tree, entries of `placeEntries` can be missing: when
  `i` is in no gene tree and `|L_S| ≥ 3`, the dynamic program has no tree at all
  (`placeState_dpScore_eq_bot`), and `Place` returns nothing. Theorem 3 holds when every species of
  `L_S ∪ {i}` is a leaf of some gene tree (`hcov`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Placements -/

/-- The tree `R` with the species `i` placed above its node `U`: the clusters containing `U` gain
`i`, and `U` and `{i}` are the children of the new node `insert i U`. -/
def place (R : Finset (Finset X)) (U : Finset X) (i : X) : Finset (Finset X) :=
  insert {i} (insert U (R.image fun V => if U ⊆ V then insert i V else V))

/-- The placements `𝒮` of the species `i` on `R`, one above each node. -/
def placements (R : Finset (Finset X)) (i : X) : Finset (Finset (Finset X)) :=
  R.image fun U => place R U i

/-- Equation (1) for a rooted tree `R` on the species `L`: `W(R, 𝒢) = Σ_G Σ_{Q ∈ Q(R)} w_G(R↾Q)`
with the hybrid weights, the quartets being those on `L`. -/
def treeScore {k : ℕ} (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (R : Finset (Finset X)) : ℝ :=
  ∑ g, quartetSupport (restrictWeight L (𝒢 g).weightHybrid) R

/-! ### `ColorNode` -/

/-- `u` and `v` are the two children of `w` in `R`, `u` the larger one (by number of leaves). -/
def IsChildPair (R : Finset (Finset X)) (w u v : Finset X) : Prop :=
  u ∈ childClusters R w ∧ v ∈ childClusters R w ∧ u ≠ v ∧ v.card ≤ u.card

/-- `w` is an internal node of `R`: it has two children. -/
def HasChildPair (R : Finset (Finset X)) (w : Finset X) : Prop := ∃ u v, IsChildPair R w u v

/-- `(u, v) :=` (the larger child of `w`, the smaller child of `w`) (line 16), ties broken by a
fixed choice; `(∅, ∅)` for a leaf. -/
def childPair (R : Finset (Finset X)) (w : Finset X) : Finset X × Finset X :=
  if h : HasChildPair R w then (h.choose, h.choose_spec.choose) else (∅, ∅)

theorem childPair_fst_ssubset {R : Finset (Finset X)} {w : Finset X} (h : HasChildPair R w) :
    (childPair R w).1 ⊂ w := by
  rw [childPair, dite_eq_left h]
  exact (mem_filter.1 h.choose_spec.choose_spec.1).2.1

theorem childPair_snd_ssubset {R : Finset (Finset X)} {w : Finset X} (h : HasChildPair R w) :
    (childPair R w).2 ⊂ w := by
  rw [childPair, dite_eq_left h]
  exact (mem_filter.1 h.choose_spec.choose_spec.2.1).2.1

section ColorNode

variable {k : ℕ}

/-- `ColorNode(w, i, S, 𝒢, W)` (Algorithm S1, lines 12-24) for the tree `R` on the species `L_S`,
the new species being the set `I` (`{i}`). On start `I` is colored `B` and the species of `L_S` are
colored `C`; on exit the species under `w` are colored `A`, the others as on start. -/
def colorNode (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X)) (LS I : Finset X)
    (w : Finset X) (σ : State X k) : State X k :=
  if _h : HasChildPair R w then
    -- line 17
    let σ₁ := colorNode 𝒢 R LS I (childPair R w).2 σ
    -- line 18
    let σ₂ := colorLeafSet 𝒢 (childPair R w).2 2 none σ₁
    -- line 19
    let σ₃ := colorNode 𝒢 R LS I (childPair R w).1 σ₂
    -- line 20: the tripartition of `w` when adding `i` above `v`
    let σ₄ := colorLeafSet 𝒢 (childPair R w).2 1
      (some ((childPair R w).1, I ∪ (childPair R w).2, LS \ w)) σ₃
    -- line 21: the tripartition of `w` when adding `i` above `u`
    let σ₅ := colorLeafSet 𝒢 I 0 (some (I ∪ (childPair R w).1, (childPair R w).2, LS \ w)) σ₄
    -- line 22: the tripartition of `w` when adding `i` above `w`
    let σ₆ := colorLeafSet 𝒢 I 2 (some ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w))) σ₅
    -- line 23
    let σ₇ := colorLeafSet 𝒢 I 1 none σ₆
    -- line 24: the tripartition of the new parent of `i` and `w`
    colorLeafSet 𝒢 (childPair R w).2 0 (some (w, I, LS \ w)) σ₇
  else
    -- line 14
    colorLeafSet 𝒢 w 0 (some (w, I, LS \ w)) σ
termination_by w.card
decreasing_by
  · exact card_lt_card (childPair_snd_ssubset _h)
  · exact card_lt_card (childPair_fst_ssubset _h)

end ColorNode

/-! ### `Place` -/

section Place

variable {k : ℕ}

/-- Lines 2-5 of `Place(I, S, 𝒢)` from the initial state: `ColorLeafSet(L_S, C, ∅)`,
`ColorLeafSet(I, B, ∅)`, `ColorNode(the root of S)`. -/
def placeState (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X)) (LS I : Finset X) :
    State X k :=
  colorNode 𝒢 R LS I LS (colorLeafSet 𝒢 I 1 none (colorLeafSet 𝒢 LS 2 none State.init))

/-- The node of `S` above which the species `I` hangs in the tree `O`: the sibling of `I` (the
smallest cluster of `O` strictly containing `I`, without `I`). -/
def attachNode (O : Finset (Finset X)) (I : Finset X) : Finset X :=
  ((O.filter fun V => I ⊂ V).inf id) \ I

/-- The output of `Place`: the table `W`, the tree `O`, the node of `S` above which `i` is added to
get `O` (line 7), and the running time. -/
structure PlaceOutput (X : Type*) where
  /-- The lookup table `W`. -/
  table : Table X
  /-- The tree `O` of line 6. -/
  tree : Finset (Finset X)
  /-- The node of `S` above which the new species is placed in `O`. -/
  node : Finset X
  /-- The number of gene tree nodes visited by `UpdateCounters`, plus the number of table entries
  the dynamic program can examine. -/
  cost : ℕ

/-- **Algorithm S1** (`alg:S1`): `Place(I, S, 𝒢)` (lines 1-7) for the tree `R` on the species
`L_S`. -/
def placeProc (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X)) (LS I : Finset X) :
    PlaceOutput X :=
  let σ := placeState 𝒢 R LS I
  let O := optimalTreeDP σ.W (LS ∪ I) (LS ∪ I)
  ⟨σ.W, O, attachNode O I, σ.visits + dpCost σ.W (LS ∪ I)⟩

/-- `Place(i, S, 𝒢)`: placing the species `i` on the tree `R` on the species `L_S`. -/
def placeSpecies (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X)) (LS : Finset X) (i : X) :
    PlaceOutput X :=
  placeProc 𝒢 R LS {i}

/-- The tripartitions that `ColorNode` records in `Place(I, S, 𝒢)`: for each node `w` of `R` with
larger child `u` and smaller child `v`, those of lines 20, 21, 22 and 24; for a leaf, that of
line 14. -/
def placeEntries (R : Finset (Finset X)) (LS I : Finset X) : Finset (Tripartition X) :=
  R.biUnion fun w =>
    if HasChildPair R w then
      {((childPair R w).1, I ∪ (childPair R w).2, LS \ w),
        (I ∪ (childPair R w).1, (childPair R w).2, LS \ w),
        ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)),
        (w, I, LS \ w)}
    else {(w, I, LS \ w)}

end Place

/-! ### The structure of a species tree -/

section Structure

variable {R : Finset (Finset X)} {LS : Finset X}

/-- `childPair` picks the larger and the smaller child of a node with two children. -/
theorem childPair_spec {w : Finset X} (h : HasChildPair R w) :
    IsChildPair R w (childPair R w).1 (childPair R w).2 := by
  rw [childPair, dite_eq_left h]
  exact h.choose_spec.choose_spec

/-- The two children of a node of a species tree are disjoint clusters of the tree covering it. -/
theorem isChildPair_union (hR : IsBinaryClusterTree univ LS R) {w u v : Finset X} (hw : w ∈ R)
    (h : IsChildPair R w u v) : u ∈ R ∧ v ∈ R ∧ Disjoint u v ∧ u ∪ v = w := by
  obtain ⟨hu, hv, huv, -⟩ := h
  have hc : 2 ≤ w.card := by
    by_contra hc
    have h1 : w.card = 1 := by
      have := card_pos.2 (hR.nonempty w hw)
      omega
    obtain ⟨x, rfl⟩ := card_eq_one.1 h1
    rw [childClusters_singleton_eq_empty hR.nonempty] at hu
    simp at hu
  obtain ⟨B, hB, D, hD, hBD, rfl⟩ := IsBinaryClusterTree.exists_split hR w hw hc
  rw [childClusters_eq_pair_of_laminar hR.laminar hR.nonempty hB hD hBD] at hu hv
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact ⟨hB, hD, hBD, rfl⟩
  · exact ⟨hD, hB, hBD.symm, union_comm _ _⟩
  · exact absurd rfl huv

/-- A node of a species tree with at least two species has two children. -/
theorem hasChildPair_of_two_le_card (hR : IsBinaryClusterTree univ LS R) {w : Finset X}
    (hw : w ∈ R) (hc : 2 ≤ w.card) : HasChildPair R w := by
  obtain ⟨B, hB, D, hD, hBD, rfl⟩ := IsBinaryClusterTree.exists_split hR w hw hc
  have hch := childClusters_eq_pair_of_laminar hR.laminar hR.nonempty hB hD hBD
  have hne : B ≠ D := by
    rintro rfl
    obtain ⟨x, hx⟩ := hR.nonempty B hB
    exact disjoint_left.1 hBD hx hx
  rcases le_total D.card B.card with h | h
  · exact ⟨B, D, by rw [hch]; simp, by rw [hch]; simp, hne, h⟩
  · exact ⟨D, B, by rw [hch]; simp, by rw [hch]; simp, hne.symm, h⟩

/-- A node of a species tree without two children is a leaf. -/
theorem eq_singleton_of_not_hasChildPair (hR : IsBinaryClusterTree univ LS R) {w : Finset X}
    (hw : w ∈ R) (h : ¬ HasChildPair R w) : ∃ x, w = {x} := by
  have : w.card = 1 := by
    have := card_pos.2 (hR.nonempty w hw)
    by_contra h1
    exact h (hasChildPair_of_two_le_card hR hw (by omega))
  exact card_eq_one.1 this

/-- The subtree of a node with children `u` and `v` is the node with the subtrees of `u` and `v`. -/
theorem filter_subset_eq_of_isChildPair (hR : IsBinaryClusterTree univ LS R) {w u v : Finset X}
    (hw : w ∈ R) (h : IsChildPair R w u v) :
    R.filter (· ⊆ w) = insert w (R.filter (· ⊆ u) ∪ R.filter (· ⊆ v)) := by
  obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw h
  ext E
  simp only [mem_filter, mem_insert, mem_union]
  constructor
  · rintro ⟨hE, hEw⟩
    by_cases hEq : E = w
    · exact Or.inl hEq
    · right
      have hs : E ⊂ u ∪ v := by
        rw [hw']
        exact ssubset_of_subset_of_ne hEw hEq
      rcases subset_or_subset_of_ssubset_union hR.laminar hu hv hE huv hs with h | h
      · exact Or.inl ⟨hE, h⟩
      · exact Or.inr ⟨hE, h⟩
  · rintro (rfl | ⟨hE, hEu⟩ | ⟨hE, hEv⟩)
    · exact ⟨hw, Subset.rfl⟩
    · exact ⟨hE, hEu.trans (by rw [← hw']; exact subset_union_left)⟩
    · exact ⟨hE, hEv.trans (by rw [← hw']; exact subset_union_right)⟩

/-- The subtree of a leaf is the leaf. -/
theorem filter_subset_singleton (hR : IsBinaryClusterTree univ LS R) {x : X} (hx : {x} ∈ R) :
    R.filter (· ⊆ {x}) = {{x}} := by
  ext E
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hE, hEx⟩
    exact (subset_singleton_iff.1 hEx).resolve_left (hR.nonempty E hE).ne_empty
  · rintro rfl
    exact ⟨hx, Subset.rfl⟩

/-- The subtree of the root is the tree. -/
theorem filter_subset_root (hR : IsBinaryClusterTree univ LS R) : R.filter (· ⊆ LS) = R :=
  filter_true_of_mem fun U hU => hR.subset U hU

end Structure

/-! ### Placements, recursively -/

section Placements

variable {R : Finset (Finset X)} {LS : Finset X} {i : X}

omit [Fintype X] in
/-- The clusters of the tree with `i` placed above `U`. -/
theorem mem_place {U E : Finset X} :
    E ∈ place R U i ↔ E = {i} ∨ E = U ∨ ∃ V ∈ R, (if U ⊆ V then insert i V else V) = E := by
  simp [place]

/-- Placing `i` above a node under the larger child `u` of `w`. -/
theorem place_filter_of_subset_fst (hR : IsBinaryClusterTree univ LS R) {w u v : Finset X}
    (hw : w ∈ R) (h : IsChildPair R w u v) {U : Finset X} (hU : U ∈ R) (hUu : U ⊆ u) :
    place (R.filter (· ⊆ w)) U i =
      insert (insert i w) (place (R.filter (· ⊆ u)) U i ∪ R.filter (· ⊆ v)) := by
  obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw h
  have hdec := filter_subset_eq_of_isChildPair hR hw h
  have huw : u ⊆ w := by rw [← hw']; exact subset_union_left
  have hvw : v ⊆ w := by rw [← hw']; exact subset_union_right
  have hnot : ∀ V ⊆ v, ¬ U ⊆ V := by
    intro V hVv hUV
    obtain ⟨x, hx⟩ := hR.nonempty U hU
    exact disjoint_left.1 huv (hUu hx) (hVv (hUV hx))
  ext E
  rw [mem_insert, mem_union, mem_place, mem_place]
  constructor
  · rintro (h | h | ⟨V, hV, rfl⟩)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · rw [hdec] at hV
      rcases mem_insert.1 hV with rfl | hV
      · left
        rw [ite_eq_left (hUu.trans huw)]
      · rcases mem_union.1 hV with hV | hV
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨V, hV, rfl⟩)))
        · right; right
          rw [ite_eq_right (hnot V (mem_filter.1 hV).2)]
          exact hV
  · rintro (rfl | (h | h | ⟨V, hV, rfl⟩) | hE)
    · exact Or.inr (Or.inr ⟨w, mem_filter.2 ⟨hw, Subset.rfl⟩, by rw [ite_eq_left (hUu.trans huw)]⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨V, mem_filter.2 ⟨(mem_filter.1 hV).1, (mem_filter.1 hV).2.trans huw⟩,
        rfl⟩)
    · refine Or.inr (Or.inr ⟨E, mem_filter.2 ⟨(mem_filter.1 hE).1, (mem_filter.1 hE).2.trans hvw⟩,
        ?_⟩)
      rw [ite_eq_right (hnot E (mem_filter.1 hE).2)]

/-- Placing `i` above a node under the smaller child `v` of `w`. -/
theorem place_filter_of_subset_snd (hR : IsBinaryClusterTree univ LS R) {w u v : Finset X}
    (hw : w ∈ R) (h : IsChildPair R w u v) {U : Finset X} (hU : U ∈ R) (hUv : U ⊆ v) :
    place (R.filter (· ⊆ w)) U i =
      insert (insert i w) (R.filter (· ⊆ u) ∪ place (R.filter (· ⊆ v)) U i) := by
  obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw h
  have hdec := filter_subset_eq_of_isChildPair hR hw h
  have huw : u ⊆ w := by rw [← hw']; exact subset_union_left
  have hvw : v ⊆ w := by rw [← hw']; exact subset_union_right
  have hnot : ∀ V ⊆ u, ¬ U ⊆ V := by
    intro V hVu hUV
    obtain ⟨x, hx⟩ := hR.nonempty U hU
    exact disjoint_left.1 huv (hVu (hUV hx)) (hUv hx)
  ext E
  rw [mem_insert, mem_union, mem_place, mem_place]
  constructor
  · rintro (h | h | ⟨V, hV, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rw [hdec] at hV
      rcases mem_insert.1 hV with rfl | hV
      · left
        rw [ite_eq_left (hUv.trans hvw)]
      · rcases mem_union.1 hV with hV | hV
        · right; left
          rw [ite_eq_right (hnot V (mem_filter.1 hV).2)]
          exact hV
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨V, hV, rfl⟩)))
  · rintro (rfl | hE | (h | h | ⟨V, hV, rfl⟩))
    · exact Or.inr (Or.inr ⟨w, mem_filter.2 ⟨hw, Subset.rfl⟩, by rw [ite_eq_left (hUv.trans hvw)]⟩)
    · refine Or.inr (Or.inr ⟨E, mem_filter.2 ⟨(mem_filter.1 hE).1, (mem_filter.1 hE).2.trans huw⟩,
        ?_⟩)
      rw [ite_eq_right (hnot E (mem_filter.1 hE).2)]
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨V, mem_filter.2 ⟨(mem_filter.1 hV).1, (mem_filter.1 hV).2.trans hvw⟩,
        rfl⟩)

omit [Fintype X] in
/-- Placing `i` above the root `w` of a subtree. -/
theorem place_filter_self {w : Finset X} (hw : w ∈ R) :
    place (R.filter (· ⊆ w)) w i = insert (insert i w) (R.filter (· ⊆ w) ∪ {{i}}) := by
  ext E
  rw [mem_insert, mem_union, mem_singleton, mem_place]
  constructor
  · rintro (h | rfl | ⟨V, hV, rfl⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (mem_filter.2 ⟨hw, Subset.rfl⟩))
    · by_cases hwV : w ⊆ V
      · have : V = w := Subset.antisymm (mem_filter.1 hV).2 hwV
        subst this
        left
        rw [ite_eq_left hwV]
      · right; left
        rw [ite_eq_right hwV]
        exact hV
  · rintro (rfl | hE | h)
    · exact Or.inr (Or.inr ⟨w, mem_filter.2 ⟨hw, Subset.rfl⟩, by rw [ite_eq_left Subset.rfl]⟩)
    · by_cases hEw : E = w
      · exact Or.inr (Or.inl hEw)
      · refine Or.inr (Or.inr ⟨E, hE, ?_⟩)
        rw [ite_eq_right fun h => hEw (Subset.antisymm (mem_filter.1 hE).2 h)]
    · exact Or.inl h

end Placements

/-! ### The trees of a table -/

section TableTrees

variable {W : Table X} {L : Finset X}

omit [Fintype X] in
/-- A node of the search space built from two disjoint nonempty parts with a table entry. -/
theorem IsTableTree.node_of {P A B : Finset X} {R₁ R₂ : Finset (Finset X)} {v₁ v₂ : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B) (hP : A ∪ B = P)
    (hc : (W (A, B, L \ P)).isSome) (h₁ : IsTableTree W L A R₁ v₁)
    (h₂ : IsTableTree W L B R₂ v₂) : ∃ v, IsTableTree W L P (insert P (R₁ ∪ R₂)) v := by
  subst hP
  have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
  have hAP : A ⊂ A ∪ B := by
    obtain ⟨x, hx⟩ := hB
    exact (ssubset_iff_of_subset subset_union_left).2
      ⟨x, mem_union_right _ hx, fun h => disjoint_left.1 hAB h hx⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
  rw [← hsd] at h₂
  have hc' : W (A, (A ∪ B) \ A, L \ (A ∪ B)) = some c := by rw [hsd]; exact hc
  exact ⟨_, .node hA hAP hc' h₁ h₂⟩

/-- At every internal node of a tree of the search space, with children `A` and `U - A`, the table
holds `A|U - A|L - U` or `U - A|A|L - U`. -/
theorem IsTableTree.isSome_of_mem_childClusters {P : Finset X} {Q : Finset (Finset X)} {v : ℝ}
    (h : IsTableTree W L P Q v) : ∀ U ∈ Q, ∀ A ∈ childClusters Q U,
      (W (A, U \ A, L \ U)).isSome ∨ (W (U \ A, A, L \ U)).isSome := by
  induction h with
  | leaf x =>
    intro U hU A hA
    rw [mem_singleton] at hU
    rw [hU, childClusters_singleton_eq_empty (fun V hV => by
      rw [mem_singleton] at hV; rw [hV]; exact singleton_nonempty x)] at hA
    simp at hA
  | @node P A R₁ R₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    intro U hU A' hA'
    have hQ := (IsTableTree.node hA hAP hc h₁ h₂).isBinaryClusterTree
    have hQ₁ := h₁.isBinaryClusterTree
    have hQ₂ := h₂.isBinaryClusterTree
    have hsub₁ : R₁ ⊆ insert P (R₁ ∪ R₂) := fun V hV => mem_insert_of_mem (mem_union_left _ hV)
    have hsub₂ : R₂ ⊆ insert P (R₁ ∪ R₂) := fun V hV => mem_insert_of_mem (mem_union_right _ hV)
    rcases mem_insert.1 hU with hUP | hU
    · rw [hUP] at hA' ⊢
      have hch := childClusters_eq_pair_of_laminar hQ.laminar hQ.nonempty
        (hsub₁ hQ₁.self_mem) (hsub₂ hQ₂.self_mem) (disjoint_sdiff (s := A) (t := P))
      rw [union_sdiff_of_subset hAP.subset] at hch
      rw [hch, mem_insert, mem_singleton] at hA'
      rcases hA' with rfl | rfl
      · left
        rw [hc]
        rfl
      · right
        rw [Finset.sdiff_sdiff_eq_self hAP.subset, hc]
        rfl
    · rcases mem_union.1 hU with hU | hU
      · rw [IsBinaryClusterTree.childClusters_eq_of_subset hQ₁ hsub₁ hQ.laminar hQ.nonempty hU]
          at hA'
        exact ih₁ U hU A' hA'
      · rw [IsBinaryClusterTree.childClusters_eq_of_subset hQ₂ hsub₂ hQ.laminar hQ.nonempty hU]
          at hA'
        exact ih₂ U hU A' hA'

end TableTrees

/-! ### The search space of the dynamic program in `Place` -/

section SearchSpace

variable {R : Finset (Finset X)} {LS : Finset X} {i : X}

omit [Fintype X] in
/-- The third part `L - (w ∪ {i})` of a tripartition of `Place`. -/
theorem union_singleton_sdiff_insert (hi : i ∉ LS) (w : Finset X) :
    (LS ∪ {i}) \ insert i w = LS \ w := by
  ext x
  simp only [mem_sdiff, mem_union, mem_singleton, mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · exact absurd (Or.inl h1) h2
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inl h1, ?_⟩
    rintro (rfl | h)
    · exact hi h1
    · exact h2 h

omit [Fintype X] in
/-- The third part `L - w` of a tripartition of `Place`, for `i ∉ w`. -/
theorem union_singleton_sdiff_of_notMem {w : Finset X} (hiw : i ∉ w) :
    (LS ∪ {i}) \ w = {i} ∪ (LS \ w) := by
  ext x
  simp only [mem_sdiff, mem_union, mem_singleton]
  constructor
  · rintro ⟨h1 | rfl, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨Or.inr rfl, hiw⟩
    · exact ⟨Or.inl h1, h2⟩

omit [Fintype X] in
/-- `w ∪ {i}` is `insert i w`. -/
theorem union_singleton_eq_insert (w : Finset X) : w ∪ {i} = insert i w := by
  rw [insert_eq, union_comm]

/-- The tripartition of line 24 (line 14 at a leaf) is an entry of `placeEntries`. -/
theorem mem_placeEntries_self {I w : Finset X} (hw : w ∈ R) :
    (w, I, LS \ w) ∈ placeEntries R LS I := by
  refine mem_biUnion.2 ⟨w, hw, ?_⟩
  split_ifs <;> simp

/-- The tripartitions of lines 20, 21, 22 are entries of `placeEntries`. -/
theorem mem_placeEntries_of_hasChildPair {I w : Finset X} (hw : w ∈ R) (h : HasChildPair R w) :
    ((childPair R w).1, I ∪ (childPair R w).2, LS \ w) ∈ placeEntries R LS I ∧
      (I ∪ (childPair R w).1, (childPair R w).2, LS \ w) ∈ placeEntries R LS I ∧
      ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)) ∈ placeEntries R LS I := by
  refine ⟨mem_biUnion.2 ⟨w, hw, ?_⟩, mem_biUnion.2 ⟨w, hw, ?_⟩, mem_biUnion.2 ⟨w, hw, ?_⟩⟩ <;>
    rw [ite_eq_left h] <;> simp

/-- The placements on the subtrees of `S` are trees of the search space, the subtrees too. -/
theorem isTableTree_place_aux (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS) {W : Table X}
    (hdom : ∀ t ∈ placeEntries R LS {i}, (W t).isSome) :
    ∀ n, ∀ w ∈ R, w.card = n → (∃ v, IsTableTree W (LS ∪ {i}) w (R.filter (· ⊆ w)) v) ∧
      ∀ U ∈ R, U ⊆ w → ∃ v,
        IsTableTree W (LS ∪ {i}) (insert i w) (place (R.filter (· ⊆ w)) U i) v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn
  have hiw : i ∉ w := fun h => hi (hR.subset w hw h)
  have hwne := hR.nonempty w hw
  -- the new node above `w` (line 24, or line 14 at a leaf)
  have hnew : (∃ v, IsTableTree W (LS ∪ {i}) w (R.filter (· ⊆ w)) v) →
      ∃ v, IsTableTree W (LS ∪ {i}) (insert i w) (place (R.filter (· ⊆ w)) w i) v := by
    rintro ⟨v, hv⟩
    rw [place_filter_self hw]
    refine IsTableTree.node_of hwne (singleton_nonempty i) (disjoint_singleton_right.2 hiw)
      (union_singleton_eq_insert w) ?_ hv (.leaf i)
    rw [union_singleton_sdiff_insert hi]
    exact hdom _ (mem_placeEntries_self hw)
  by_cases hch : HasChildPair R w
  · obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw (childPair_spec hch)
    have hdec := filter_subset_eq_of_isChildPair hR hw (childPair_spec hch)
    have hent := mem_placeEntries_of_hasChildPair (I := {i}) (LS := LS) hw hch
    set u := (childPair R w).1 with hu_def
    set v := (childPair R w).2 with hv_def
    have hcu : u.card < n := hn ▸ card_lt_card (childPair_fst_ssubset hch)
    have hcv : v.card < n := hn ▸ card_lt_card (childPair_snd_ssubset hch)
    obtain ⟨⟨vu, htu⟩, hpu⟩ := ih _ hcu u hu rfl
    obtain ⟨⟨vv, htv⟩, hpv⟩ := ih _ hcv v hv rfl
    have hiu : i ∉ u := fun h => hiw (hw' ▸ mem_union_left _ h)
    have hiv : i ∉ v := fun h => hiw (hw' ▸ mem_union_right _ h)
    have hune := hR.nonempty u hu
    have hvne := hR.nonempty v hv
    -- the node `w` itself (line 22)
    have hself : ∃ v, IsTableTree W (LS ∪ {i}) w (R.filter (· ⊆ w)) v := by
      rw [hdec]
      refine IsTableTree.node_of hune hvne huv hw' ?_ htu htv
      rw [union_singleton_sdiff_of_notMem hiw]
      exact hdom _ hent.2.2
    refine ⟨hself, fun U hU hUw => ?_⟩
    by_cases hUe : U = w
    · subst hUe
      exact hnew hself
    have hs : U ⊂ u ∪ v := by
      rw [hw']
      exact ssubset_of_subset_of_ne hUw hUe
    rcases subset_or_subset_of_ssubset_union hR.laminar hu hv hU huv hs with hUu | hUv
    · -- `i` under `u` (line 21)
      obtain ⟨v₁, ht₁⟩ := hpu U hU hUu
      rw [place_filter_of_subset_fst hR hw (childPair_spec hch) hU hUu]
      refine IsTableTree.node_of (insert_nonempty i u) hvne ?_ ?_ ?_ ht₁ htv
      · exact disjoint_insert_left.2 ⟨fun h => hiv h, huv⟩
      · rw [insert_union, hw']
      · rw [union_singleton_sdiff_insert hi, insert_eq]
        exact hdom _ hent.2.1
    · -- `i` under `v` (line 20)
      obtain ⟨v₂, ht₂⟩ := hpv U hU hUv
      rw [place_filter_of_subset_snd hR hw (childPair_spec hch) hU hUv]
      refine IsTableTree.node_of hune (insert_nonempty i v) ?_ ?_ ?_ htu ht₂
      · exact disjoint_insert_right.2 ⟨hiu, huv⟩
      · rw [union_insert, hw']
      · rw [union_singleton_sdiff_insert hi, insert_eq]
        exact hdom _ hent.1
  · obtain ⟨x, rfl⟩ := eq_singleton_of_not_hasChildPair hR hw hch
    have hself : ∃ v, IsTableTree W (LS ∪ {i}) {x} (R.filter (· ⊆ {x})) v := by
      rw [filter_subset_singleton hR hw]
      exact ⟨0, .leaf x⟩
    refine ⟨hself, fun U hU hUw => ?_⟩
    have hUe : U = {x} :=
      (subset_singleton_iff.1 hUw).resolve_left (hR.nonempty U hU).ne_empty
    subst hUe
    exact hnew hself

/-- The trees of the search space on subsets of `L_S ∪ {i}`: the subtrees of `S` when they avoid
`i`, and `{i}` or the placements of `i` on subtrees of `S` otherwise. -/
theorem mem_placements_aux (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS) {W : Table X}
    (hdom : ∀ t, (W t).isSome → t ∈ placeEntries R LS {i}) {P : Finset X}
    {Q : Finset (Finset X)} {v : ℝ} (h : IsTableTree W (LS ∪ {i}) P Q v) :
    P ⊆ LS ∪ {i} → (i ∉ P → P ∈ R ∧ Q = R.filter (· ⊆ P)) ∧
      (i ∈ P → (P = {i} ∧ Q = {{i}}) ∨
        ∃ w ∈ R, P = insert i w ∧ ∃ U ∈ R, U ⊆ w ∧ Q = place (R.filter (· ⊆ w)) U i) := by
  induction h with
  | leaf x =>
    intro hP
    have hx : x ∈ LS ∪ {i} := hP (mem_singleton_self x)
    refine ⟨fun hix => ?_, fun hix => ?_⟩
    · have hxi : x ≠ i := fun h => hix (h ▸ mem_singleton_self x)
      have hxL : x ∈ LS := by
        rcases mem_union.1 hx with h | h
        · exact h
        · exact absurd (mem_singleton.1 h) hxi
      have hxR := hR.singleton_mem x hxL
      exact ⟨hxR, (filter_subset_singleton hR hxR).symm⟩
    · rw [mem_singleton] at hix
      subst hix
      exact Or.inl ⟨rfl, rfl⟩
  | @node P A Q₁ Q₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    intro hP
    have hent := hdom _ (by rw [hc]; rfl)
    obtain ⟨w, hw, hmem⟩ := mem_biUnion.1 hent
    have IH₁ := ih₁ (hAP.subset.trans hP)
    have IH₂ := ih₂ (sdiff_subset.trans hP)
    have hPeq : A ∪ (P \ A) = P := union_sdiff_of_subset hAP.subset
    have hiw : i ∉ w := fun h => hi (hR.subset w hw h)
    have hwne := hR.nonempty w hw
    -- `{i}` is not `insert i w'` for a cluster `w'` of `S`
    have hnot : ∀ w' ∈ R, {i} ≠ insert i w' := by
      intro w' hw' he
      obtain ⟨y, hy⟩ := hR.nonempty w' hw'
      have : y ∈ ({i} : Finset X) := he ▸ mem_insert_of_mem hy
      rw [mem_singleton] at this
      subst this
      exact hi (hR.subset w' hw' hy)
    -- the new node above `w`: `A = w`, `P - A = {i}`
    have hcase24 : A = w → P \ A = {i} →
        (i ∉ P → P ∈ R ∧ insert P (Q₁ ∪ Q₂) = R.filter (· ⊆ P)) ∧
        (i ∈ P → (P = {i} ∧ insert P (Q₁ ∪ Q₂) = {{i}}) ∨
          ∃ w ∈ R, P = insert i w ∧ ∃ U ∈ R, U ⊆ w ∧
            insert P (Q₁ ∪ Q₂) = place (R.filter (· ⊆ w)) U i) := by
      intro hAw hBi
      have hPw : P = insert i w := by
        rw [← hPeq, hBi, hAw, union_singleton_eq_insert]
      have hQ₁ := (IH₁.1 (hAw ▸ hiw)).2
      have hQ₂ : Q₂ = {{i}} := by
        rcases IH₂.2 (hBi ▸ mem_singleton_self i) with ⟨-, h⟩ | ⟨w', hw', he, -⟩
        · exact h
        · exact absurd (hBi ▸ he) (hnot w' hw')
      refine ⟨fun h => absurd (hPw ▸ mem_insert_self i w) h, fun _ => Or.inr ⟨w, hw, hPw, w, hw,
        Subset.rfl, ?_⟩⟩
      rw [hQ₁, hQ₂, hAw, place_filter_self hw, hPw]
    split_ifs at hmem with hch
    · obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw (childPair_spec hch)
      have hdec := filter_subset_eq_of_isChildPair hR hw (childPair_spec hch)
      set u := (childPair R w).1 with hu_def
      set v := (childPair R w).2 with hv_def
      have hiu : i ∉ u := fun h => hiw (hw' ▸ mem_union_left _ h)
      have hiv : i ∉ v := fun h => hiw (hw' ▸ mem_union_right _ h)
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hAu, hBv, -⟩ | ⟨hAu, hBv, -⟩ | ⟨hAu, hBv, -⟩ | ⟨hAw, hBi, -⟩
      · -- line 20: `i` under `v`
        have hPw : P = insert i w := by
          rw [← hPeq, hBv, hAu, ← hw', ← insert_eq, union_insert]
        have hQ₁ := (IH₁.1 (hAu ▸ hiu)).2
        obtain ⟨w', hw'R, he, U, hU, hUw', hQ₂⟩ :
            ∃ w ∈ R, P \ A = insert i w ∧ ∃ U ∈ R, U ⊆ w ∧ Q₂ = place (R.filter (· ⊆ w)) U i := by
          rcases IH₂.2 (by rw [hBv]; exact mem_union_left _ (mem_singleton_self i)) with
            ⟨he, -⟩ | h
          · exfalso
            obtain ⟨y, hy⟩ := hR.nonempty v hv
            have : y ∈ P \ A := by rw [hBv]; exact mem_union_right _ hy
            rw [he, mem_singleton] at this
            subst this
            exact hiv hy
          · exact h
        have hw'v : w' = v := by
          rw [hBv, ← insert_eq] at he
          have hiw' : i ∉ w' := fun h => hi (hR.subset w' hw'R h)
          rw [← erase_insert hiw', ← he, erase_insert hiv]
        subst hw'v
        refine ⟨fun h => absurd (hPw ▸ mem_insert_self i w) h, fun _ => Or.inr ⟨w, hw, hPw, U, hU,
          hUw'.trans (hw' ▸ subset_union_right), ?_⟩⟩
        rw [place_filter_of_subset_snd hR hw (childPair_spec hch) hU hUw', hQ₁, hQ₂, hAu, hPw]
      · -- line 21: `i` under `u`
        have hPw : P = insert i w := by
          rw [← hPeq, hBv, hAu, ← hw', ← insert_eq, insert_union]
        have hQ₂ := (IH₂.1 (hBv ▸ hiv)).2
        obtain ⟨w', hw'R, he, U, hU, hUw', hQ₁⟩ :
            ∃ w ∈ R, A = insert i w ∧ ∃ U ∈ R, U ⊆ w ∧ Q₁ = place (R.filter (· ⊆ w)) U i := by
          rcases IH₁.2 (by rw [hAu]; exact mem_union_left _ (mem_singleton_self i)) with
            ⟨he, -⟩ | h
          · exfalso
            obtain ⟨y, hy⟩ := hR.nonempty u hu
            have : y ∈ A := by rw [hAu]; exact mem_union_right _ hy
            rw [he, mem_singleton] at this
            subst this
            exact hiu hy
          · exact h
        have hw'u : w' = u := by
          rw [hAu, ← insert_eq] at he
          have hiw' : i ∉ w' := fun h => hi (hR.subset w' hw'R h)
          rw [← erase_insert hiw', ← he, erase_insert hiu]
        subst hw'u
        refine ⟨fun h => absurd (hPw ▸ mem_insert_self i w) h, fun _ => Or.inr ⟨w, hw, hPw, U, hU,
          hUw'.trans (hw' ▸ subset_union_left), ?_⟩⟩
        rw [place_filter_of_subset_fst hR hw (childPair_spec hch) hU hUw', hQ₁, hQ₂, hBv, hPw]
      · -- line 22: the node `w` with `i` elsewhere
        have hPw : P = w := by rw [← hPeq, hBv, hAu, hw']
        have hQ₁ := (IH₁.1 (hAu ▸ hiu)).2
        have hQ₂ := (IH₂.1 (hBv ▸ hiv)).2
        refine ⟨fun _ => ⟨hPw ▸ hw, ?_⟩, fun h => absurd (hPw ▸ h) hiw⟩
        rw [hPw, hdec, hQ₁, hQ₂, hBv, hAu]
      · exact hcase24 hAw hBi
    · simp only [mem_singleton, Prod.mk.injEq] at hmem
      exact hcase24 hmem.1 hmem.2.1

end SearchSpace

/-! ### The table of `Place` -/

section Invariant

variable {k : ℕ} {𝒢 : Fin k → GeneTreeData X} {R : Finset (Finset X)} {LS : Finset X} {i : X}

/-- The calls `ColorLeafSet(L*, X, T)` with `T ≠ ∅` that `ColorNode` makes at the node `w` itself,
as pairs `(L*, T)`: those of lines 20, 21, 22 and 24, or of line 14 at a leaf. -/
def nodeCalls (R : Finset (Finset X)) (LS I w : Finset X) : Finset (Finset X × Tripartition X) :=
  if HasChildPair R w then
    {((childPair R w).2, ((childPair R w).1, I ∪ (childPair R w).2, LS \ w)),
      (I, (I ∪ (childPair R w).1, (childPair R w).2, LS \ w)),
      (I, ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w))),
      ((childPair R w).2, (w, I, LS \ w))}
  else {(w, (w, I, LS \ w))}

/-- `ColorNode(w)` records the tripartition `t`: one of its calls at a node under `w` has the
tripartition `t`, and its species meet the leaves of some gene tree. -/
def IsRecorded (𝒢 : Fin k → GeneTreeData X) (R : Finset (Finset X)) (LS I w : Finset X)
    (t : Tripartition X) : Prop :=
  ∃ w' ∈ R.filter (· ⊆ w), ∃ c ∈ nodeCalls R LS I w', c.2 = t ∧
    ∃ g, (c.1 ∩ (𝒢 g).leafSet).Nonempty

/-- The leaves of the gene trees have the colors that `κ` gives their species. -/
def ColoredAs (𝒢 : Fin k → GeneTreeData X) (σ : State X k) (κ : X → Option Color) : Prop :=
  ∀ g, ∀ j ∈ (𝒢 g).leafSet, σ.color g j = κ j

/-- The coloring on start of `ColorNode`: `I` colored `B`, `L_S` colored `C`, the other species
not colored. -/
def startColor (LS I : Finset X) : X → Option Color := recolor (recolor (fun _ => none) LS 2) I 1

/-- The calls of `ColorNode` at an internal node: lines 20, 21, 22 and 24. -/
theorem nodeCalls_of_hasChildPair {I w : Finset X} (h : HasChildPair R w) :
    nodeCalls R LS I w =
      {((childPair R w).2, ((childPair R w).1, I ∪ (childPair R w).2, LS \ w)),
        (I, (I ∪ (childPair R w).1, (childPair R w).2, LS \ w)),
        (I, ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w))),
        ((childPair R w).2, (w, I, LS \ w))} := by
  rw [nodeCalls, ite_eq_left h]

/-- The call of `ColorNode` at a leaf: line 14. -/
theorem nodeCalls_of_not_hasChildPair {I w : Finset X} (h : ¬ HasChildPair R w) :
    nodeCalls R LS I w = {(w, (w, I, LS \ w))} := by
  rw [nodeCalls, ite_eq_right h]

/-- The tripartitions of the calls of `ColorNode` at `w` are the entries of `placeEntries` at
`w`. -/
theorem mem_placeEntries_iff {I : Finset X} {t : Tripartition X} :
    t ∈ placeEntries R LS I ↔ ∃ w ∈ R, ∃ c ∈ nodeCalls R LS I w, c.2 = t := by
  unfold placeEntries
  rw [mem_biUnion]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  by_cases h : HasChildPair R w
  · rw [nodeCalls_of_hasChildPair h, ite_eq_left h]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
    tauto
  · rw [nodeCalls_of_not_hasChildPair h, ite_eq_right h]
    simp only [mem_singleton, exists_eq_left]
    exact eq_comm

/-- The sets `L*` of the calls of `ColorNode` at a node of `S` are nonempty subsets of
`L_S ∪ {i}`, and the parts of their tripartitions lie in `L_S ∪ {i}`. -/
theorem nodeCalls_subset (hR : IsBinaryClusterTree univ LS R) {w : Finset X} (hw : w ∈ R)
    {c : Finset X × Tripartition X} (hc : c ∈ nodeCalls R LS {i} w) :
    c.1.Nonempty ∧ c.1 ⊆ LS ∪ {i} ∧ c.2.1 ∪ c.2.2.1 ∪ c.2.2.2 ⊆ LS ∪ {i} := by
  have hwL := hR.subset w hw
  have hwne := hR.nonempty w hw
  have hS : ∀ {S : Finset X}, S ⊆ LS → S ⊆ LS ∪ {i} := fun h => h.trans subset_union_left
  have hI : ({i} : Finset X) ⊆ LS ∪ {i} := subset_union_right
  by_cases h : HasChildPair R w
  · obtain ⟨hu, hv, -, -⟩ := isChildPair_union hR hw (childPair_spec h)
    have huL : (childPair R w).1 ⊆ LS := hR.subset _ hu
    have hvL : (childPair R w).2 ⊆ LS := hR.subset _ hv
    have hvne := hR.nonempty _ hv
    rw [nodeCalls_of_hasChildPair h] at hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨hvne, hS hvL,
        union_subset (union_subset (hS huL) (union_subset hI (hS hvL))) (hS sdiff_subset)⟩
    · exact ⟨singleton_nonempty i, hI,
        union_subset (union_subset (union_subset hI (hS huL)) (hS hvL)) (hS sdiff_subset)⟩
    · exact ⟨singleton_nonempty i, hI,
        union_subset (union_subset (hS huL) (hS hvL)) (union_subset hI (hS sdiff_subset))⟩
    · exact ⟨hvne, hS hvL, union_subset (union_subset (hS hwL) hI) (hS sdiff_subset)⟩
  · rw [nodeCalls_of_not_hasChildPair h, mem_singleton] at hc
    subst hc
    exact ⟨hwne, hS hwL, union_subset (union_subset (hS hwL) hI) (hS sdiff_subset)⟩

/-- One call `ColorLeafSet(L*, X, T)` under its precondition keeps the invariant, colors `L*` with
`X`, and assigns `W[T] = W(T, 𝒢)` exactly when `L*` meets some gene tree (Proposition 5). -/
theorem colorLeafSet_step (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {σ : State X k} (hσ : Inv 𝒢 σ)
    {κ : X → Option Color} (hκ : ColoredAs 𝒢 σ κ) (L : Finset X) (x : Color)
    (T : Option (Tripartition X))
    (hpre : ∀ t, T = some t → ∀ j c, recolor κ L x j = some c ↔ j ∈ t.part c) :
    Inv 𝒢 (colorLeafSet 𝒢 L x T σ) ∧ ColoredAs 𝒢 (colorLeafSet 𝒢 L x T σ) (recolor κ L x) ∧
      ∀ t, (colorLeafSet 𝒢 L x T σ).W t =
        if T = some t ∧ ∃ g, (L ∩ (𝒢 g).leafSet).Nonempty then some (tripartitionScore 𝒢 t)
        else σ.W t := by
  refine ⟨Inv.colorLeafSet hG hσ L x T, fun g j hj => ?_, fun t => ?_⟩
  · rw [colorLeafSet_color]
    by_cases hjL : j ∈ L
    · simp [recolor, hjL, hj]
    · simp [recolor, hjL, hκ g j hj]
  · by_cases hT : T = some t
    · subst hT
      by_cases hm : ∃ g, (L ∩ (𝒢 g).leafSet).Nonempty
      · rw [ite_eq_left ⟨rfl, hm⟩]
        refine colorLeafSet_W_eq hG hσ (fun g j hj c => ?_) hm
        have : recolor (σ.color g) L x j = recolor κ L x j := by
          by_cases hjL : j ∈ L
          · simp [recolor, hjL]
          · simp [recolor, hjL, hκ g j hj]
        rw [this]
        exact hpre t rfl j c
      · rw [ite_eq_right (fun h => hm h.2)]
        have hd : ∀ g, Disjoint L (𝒢 g).leafSet := fun g =>
          disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => hm ⟨g, h⟩)
        rw [colorLeafSet_W_of_forall_disjoint 𝒢 hd]
    · rw [ite_eq_right (fun h => hT h.1)]
      exact colorLeafSet_W_of_ne 𝒢 L x T σ hT

omit [Fintype X] in
/-- The five kinds of species at a node `w` with children `u`, `v`: under `u`, under `v`, the new
species, the other species of `S`, and the species of neither. -/
theorem classify_species {u v : Finset X} (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v)
    (hi : i ∉ LS) (j : X) :
    (j ∈ u ∧ j ∉ v ∧ j ≠ i ∧ j ∈ LS) ∨ (j ∉ u ∧ j ∈ v ∧ j ≠ i ∧ j ∈ LS) ∨
      (j = i ∧ i ∉ u ∧ i ∉ v ∧ i ∉ LS) ∨ (j ∉ u ∧ j ∉ v ∧ j ≠ i ∧ j ∈ LS) ∨
      (j ∉ u ∧ j ∉ v ∧ j ≠ i ∧ j ∉ LS) := by
  by_cases hju : j ∈ u
  · exact Or.inl ⟨hju, fun h => disjoint_left.1 huv hju h, fun h => hi (h ▸ hu hju), hu hju⟩
  by_cases hjv : j ∈ v
  · exact Or.inr (Or.inl ⟨hju, hjv, fun h => hi (h ▸ hv hjv), hv hjv⟩)
  by_cases hji : j = i
  · subst hji
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hju, hjv, hi⟩))
  by_cases hjL : j ∈ LS
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hju, hjv, hji, hjL⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hju, hjv, hji, hjL⟩)))

/-- The precondition of a call `ColorLeafSet(L*, X, T)` for the coloring `κ` before it: coloring
`L*` with `X` makes the coloring match `T`. -/
def PreMatches (κ : X → Option Color) (L : Finset X) (x : Color) (t : Tripartition X) : Prop :=
  ∀ j c, recolor κ L x j = some c ↔ j ∈ t.part c

section Colorings

variable {u v : Finset X}

omit [Fintype X] in
/-- Line 18 restores the coloring on start. -/
theorem recolor_line18 (hv : v ⊆ LS) (hi : i ∉ LS) :
    recolor (recolor (startColor LS {i}) v 0) v 2 = startColor LS {i} := by
  funext j
  by_cases hjv : j ∈ v
  · have hji : j ≠ i := fun h => hi (h ▸ hv hjv)
    simp [recolor, startColor, hjv, hji, hv hjv]
  · simp [recolor, hjv]

omit [Fintype X] in
/-- The precondition of line 20. -/
theorem preMatches_line20 (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) (hi : i ∉ LS) :
    PreMatches (recolor (startColor LS {i}) u 0) v 1 (u, {i} ∪ v, LS \ (u ∪ v)) := by
  intro j c
  rcases classify_species hu hv huv hi j with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> fin_cases c <;>
    simp [recolor, startColor, Tripartition.part, h1, h2, h3, h4]

omit [Fintype X] in
/-- The precondition of line 21. -/
theorem preMatches_line21 (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) (hi : i ∉ LS) :
    PreMatches (recolor (recolor (startColor LS {i}) u 0) v 1) {i} 0
      ({i} ∪ u, v, LS \ (u ∪ v)) := by
  intro j c
  rcases classify_species hu hv huv hi j with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> fin_cases c <;>
    simp [recolor, startColor, Tripartition.part, h1, h2, h3, h4]

omit [Fintype X] in
/-- The precondition of line 22. -/
theorem preMatches_line22 (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) (hi : i ∉ LS) :
    PreMatches (recolor (recolor (recolor (startColor LS {i}) u 0) v 1) {i} 0) {i} 2
      (u, v, {i} ∪ (LS \ (u ∪ v))) := by
  intro j c
  rcases classify_species hu hv huv hi j with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> fin_cases c <;>
    simp [recolor, startColor, Tripartition.part, h1, h2, h3, h4]

omit [Fintype X] in
/-- The precondition of line 24. -/
theorem preMatches_line24 (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) (hi : i ∉ LS) :
    PreMatches (recolor (recolor (recolor (recolor (recolor (startColor LS {i}) u 0) v 1) {i} 0)
      {i} 2) {i} 1) v 0 (u ∪ v, {i}, LS \ (u ∪ v)) := by
  intro j c
  rcases classify_species hu hv huv hi j with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> fin_cases c <;>
    simp [recolor, startColor, Tripartition.part, h1, h2, h3, h4]

omit [Fintype X] in
/-- On exit from `ColorNode(w)`, the species under `w` are colored `A`, the others as on start. -/
theorem recolor_line24 (hu : u ⊆ LS) (hv : v ⊆ LS) (huv : Disjoint u v) (hi : i ∉ LS) :
    recolor (recolor (recolor (recolor (recolor (recolor (startColor LS {i}) u 0) v 1) {i} 0)
      {i} 2) {i} 1) v 0 = recolor (startColor LS {i}) (u ∪ v) 0 := by
  funext j
  rcases classify_species hu hv huv hi j with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp [recolor, startColor, h1, h2, h3, h4]

omit [Fintype X] in
/-- The precondition of line 14. -/
theorem preMatches_line14 {x : X} (hx : x ∈ LS) (hi : i ∉ LS) :
    PreMatches (startColor LS {i}) {x} 0 ({x}, {i}, LS \ {x}) := by
  have hxi : x ≠ i := fun h => hi (h ▸ hx)
  intro j c
  by_cases hjx : j = x
  · subst hjx
    fin_cases c <;> simp [recolor, Tripartition.part, hxi, hx]
  · by_cases hji : j = i
    · subst hji
      fin_cases c <;> simp [recolor, startColor, Tripartition.part, hi, hjx]
    · fin_cases c <;> simp [recolor, startColor, Tripartition.part, hji, hjx]

end Colorings

/-- Eight nested conditionals with the same value in each branch, two of their conditions false. -/
private theorem ite_chain {α : Type*} {p8 p7 p6 p5 p4 p3 p2 p1 q : Prop} {_ : Decidable p8}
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


/-- The recorded tripartitions under an internal node: those of its own calls, and those under its
children. -/
theorem isRecorded_iff_of_hasChildPair (hR : IsBinaryClusterTree univ LS R) {I w : Finset X}
    (hw : w ∈ R) (hch : HasChildPair R w) (t : Tripartition X) :
    IsRecorded 𝒢 R LS I w t ↔
      ((((childPair R w).1, I ∪ (childPair R w).2, LS \ w) = t ∧
          ∃ g, ((childPair R w).2 ∩ (𝒢 g).leafSet).Nonempty) ∨
        ((I ∪ (childPair R w).1, (childPair R w).2, LS \ w) = t ∧
          ∃ g, (I ∩ (𝒢 g).leafSet).Nonempty) ∨
        (((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)) = t ∧
          ∃ g, (I ∩ (𝒢 g).leafSet).Nonempty) ∨
        ((w, I, LS \ w) = t ∧ ∃ g, ((childPair R w).2 ∩ (𝒢 g).leafSet).Nonempty)) ∨
        IsRecorded 𝒢 R LS I (childPair R w).1 t ∨ IsRecorded 𝒢 R LS I (childPair R w).2 t := by
  have hown : (∃ c ∈ nodeCalls R LS I w, c.2 = t ∧ ∃ g, (c.1 ∩ (𝒢 g).leafSet).Nonempty) ↔
      (((childPair R w).1, I ∪ (childPair R w).2, LS \ w) = t ∧
          ∃ g, ((childPair R w).2 ∩ (𝒢 g).leafSet).Nonempty) ∨
        ((I ∪ (childPair R w).1, (childPair R w).2, LS \ w) = t ∧
          ∃ g, (I ∩ (𝒢 g).leafSet).Nonempty) ∨
        (((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)) = t ∧
          ∃ g, (I ∩ (𝒢 g).leafSet).Nonempty) ∨
        ((w, I, LS \ w) = t ∧ ∃ g, ((childPair R w).2 ∩ (𝒢 g).leafSet).Nonempty) := by
    rw [nodeCalls_of_hasChildPair hch]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  unfold IsRecorded
  rw [filter_subset_eq_of_isChildPair hR hw (childPair_spec hch), ← hown]
  constructor
  · rintro ⟨w', hw', hc⟩
    rcases mem_insert.1 hw' with rfl | hw'
    · exact Or.inl hc
    · rcases mem_union.1 hw' with hw' | hw'
      · exact Or.inr (Or.inl ⟨w', hw', hc⟩)
      · exact Or.inr (Or.inr ⟨w', hw', hc⟩)
  · rintro (hc | ⟨w', hw', hc⟩ | ⟨w', hw', hc⟩)
    · exact ⟨w, mem_insert_self _ _, hc⟩
    · exact ⟨w', mem_insert_of_mem (mem_union_left _ hw'), hc⟩
    · exact ⟨w', mem_insert_of_mem (mem_union_right _ hw'), hc⟩

/-- The recorded tripartitions under a leaf: that of line 14. -/
theorem isRecorded_iff_of_not_hasChildPair (hR : IsBinaryClusterTree univ LS R) {I w : Finset X}
    (hw : w ∈ R) (hch : ¬ HasChildPair R w) (t : Tripartition X) :
    IsRecorded 𝒢 R LS I w t ↔ ((w, I, LS \ w) = t ∧ ∃ g, (w ∩ (𝒢 g).leafSet).Nonempty) := by
  obtain ⟨x, rfl⟩ := eq_singleton_of_not_hasChildPair hR hw hch
  unfold IsRecorded
  rw [filter_subset_singleton hR hw]
  simp only [mem_singleton, exists_eq_left]
  rw [nodeCalls_of_not_hasChildPair hch]
  simp

/-- `ColorNode(w)` from the coloring on start keeps the invariant, colors the species under `w`
with `A`, and assigns the table exactly at the recorded tripartitions, with their true scores. -/
theorem colorNode_spec (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hR : IsBinaryClusterTree univ LS R)
    (hi : i ∉ LS) : ∀ n, ∀ w ∈ R, w.card = n → ∀ σ : State X k, Inv 𝒢 σ →
      ColoredAs 𝒢 σ (startColor LS {i}) →
        Inv 𝒢 (colorNode 𝒢 R LS {i} w σ) ∧
        ColoredAs 𝒢 (colorNode 𝒢 R LS {i} w σ) (recolor (startColor LS {i}) w 0) ∧
        ∀ t, (colorNode 𝒢 R LS {i} w σ).W t =
          if IsRecorded 𝒢 R LS {i} w t then some (tripartitionScore 𝒢 t) else σ.W t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn σ hσ hκ
  have hwL : w ⊆ LS := hR.subset w hw
  by_cases hch : HasChildPair R w
  · obtain ⟨hu, hv, huv, hw'⟩ := isChildPair_union hR hw (childPair_spec hch)
    have hrec := isRecorded_iff_of_hasChildPair (𝒢 := 𝒢) (I := {i}) hR hw hch
    have hunf : colorNode 𝒢 R LS {i} w σ =
        colorLeafSet 𝒢 (childPair R w).2 0 (some (w, {i}, LS \ w))
          (colorLeafSet 𝒢 {i} 1 none
            (colorLeafSet 𝒢 {i} 2
              (some ((childPair R w).1, (childPair R w).2, {i} ∪ (LS \ w)))
              (colorLeafSet 𝒢 {i} 0 (some ({i} ∪ (childPair R w).1, (childPair R w).2, LS \ w))
                (colorLeafSet 𝒢 (childPair R w).2 1
                  (some ((childPair R w).1, {i} ∪ (childPair R w).2, LS \ w))
                  (colorNode 𝒢 R LS {i} (childPair R w).1
                    (colorLeafSet 𝒢 (childPair R w).2 2 none
                      (colorNode 𝒢 R LS {i} (childPair R w).2 σ))))))) := by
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
    have hκ₂ := recolor_line18 (i := i) hvL hi ▸ s₂.2.1
    -- line 19
    obtain ⟨h₃i, h₃c, h₃w⟩ := ih _ hcu u hu rfl _ s₂.1 hκ₂
    -- lines 20-24
    have s₄ := colorLeafSet_step hG h₃i h₃c v 1 (some (u, {i} ∪ v, LS \ w)) (by
      rintro t ht
      cases ht
      rw [← hw']
      exact preMatches_line20 huL hvL huv hi)
    have s₅ := colorLeafSet_step hG s₄.1 s₄.2.1 {i} 0 (some ({i} ∪ u, v, LS \ w)) (by
      rintro t ht
      cases ht
      rw [← hw']
      exact preMatches_line21 huL hvL huv hi)
    have s₆ := colorLeafSet_step hG s₅.1 s₅.2.1 {i} 2 (some (u, v, {i} ∪ (LS \ w))) (by
      rintro t ht
      cases ht
      rw [← hw']
      exact preMatches_line22 huL hvL huv hi)
    have s₇ := colorLeafSet_step hG s₆.1 s₆.2.1 {i} 1 none (by simp)
    have s₈ := colorLeafSet_step hG s₇.1 s₇.2.1 v 0 (some (w, {i}, LS \ w)) (by
      rintro t ht
      cases ht
      rw [← hw']
      exact preMatches_line24 huL hvL huv hi)
    refine ⟨s₈.1, ?_, fun t => ?_⟩
    · have e := recolor_line24 huL hvL huv hi
      rw [hw'] at e
      rw [← e]
      exact s₈.2.1
    · rw [s₈.2.2, s₇.2.2, s₆.2.2, s₅.2.2, s₄.2.2, h₃w, s₂.2.2, h₁w]
      refine ite_chain (by simp) (by simp) ?_ _ _
      rw [hrec]
      simp only [Option.some.injEq]
  · obtain ⟨x, rfl⟩ := eq_singleton_of_not_hasChildPair hR hw hch
    have hx : x ∈ LS := hwL (mem_singleton_self x)
    have hunf : colorNode 𝒢 R LS {i} {x} σ =
        colorLeafSet 𝒢 {x} 0 (some ({x}, {i}, LS \ {x})) σ := by
      rw [colorNode, dite_eq_right hch]
    rw [hunf]
    have s := colorLeafSet_step hG hσ hκ {x} 0 (some ({x}, {i}, LS \ {x})) (by
      rintro t ht
      cases ht
      exact preMatches_line14 hx hi)
    refine ⟨s.1, s.2.1, fun t => ?_⟩
    rw [s.2.2, isRecorded_iff_of_not_hasChildPair hR hw hch]
    by_cases hc : ({x}, {i}, LS \ {x}) = t ∧ ∃ g, ({x} ∩ (𝒢 g).leafSet).Nonempty
    · rw [ite_eq_left hc, ite_eq_left ⟨congrArg some hc.1, hc.2⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨Option.some.inj h.1, h.2⟩)]

/-- **The table of `Place`** before line 6: it holds the true scores exactly at the recorded
tripartitions. -/
theorem placeState_W (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hR : IsBinaryClusterTree univ LS R)
    (hi : i ∉ LS) (t : Tripartition X) :
    (placeState 𝒢 R LS {i}).W t =
      if IsRecorded 𝒢 R LS {i} LS t then some (tripartitionScore 𝒢 t) else none := by
  have s₁ := colorLeafSet_step (κ := fun _ => none) hG (Inv.init 𝒢) (fun _ _ _ => rfl) LS 2 none
    (by simp)
  have s₂ := colorLeafSet_step hG s₁.1 s₁.2.1 {i} 1 none (by simp)
  obtain ⟨-, -, hW⟩ := colorNode_spec hG hR hi _ LS hR.self_mem rfl _ s₂.1 s₂.2.1
  rw [placeState, hW, s₂.2.2, s₁.2.2]
  simp [State.init]

end Invariant

/-! ### The domain of the table of `Place` -/

section Domain

variable {k : ℕ} {𝒢 : Fin k → GeneTreeData X} {R : Finset (Finset X)} {LS : Finset X} {i : X}

omit [Fintype X] in
/-- `ColorLeafSet(L*, X, t)` assigns `W[t]` when `L*` meets the leaves of some gene tree, and keeps
it assigned. -/
theorem colorLeafSet_W_isSome_of (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (t : Tripartition X) (σ : State X k)
    (h : (∃ g, (L ∩ (𝒢 g).leafSet).Nonempty) ∨ (σ.W t).isSome) :
    ((colorLeafSet 𝒢 L x (some t) σ).W t).isSome := by
  let step : Fin k → State X k → X → State X k := fun g σ j =>
    { updateCounters (𝒢 g) g j x σ with
      W := Function.update (updateCounters (𝒢 g) g j x σ).W t
        (some (updateCounters (𝒢 g) g j x σ).Q) }
  have hstep : ∀ g σ j, ((step g σ j).W t).isSome := fun g σ j => by simp [step]
  let inner : State X k → Fin k → State X k := fun σ g =>
    (L ∩ (𝒢 g).leafSet).toList.foldl (step g) σ
  have hinner : ∀ σ g, (σ.W t).isSome ∨ (L ∩ (𝒢 g).leafSet).Nonempty →
      ((inner σ g).W t).isSome := by
    intro σ g h
    rcases h with h | ⟨j, hj⟩
    · exact List.foldlRecOn (motive := fun σ => ((σ.W t).isSome : Prop)) _ (step g) h
        fun b _ a _ => hstep g b a
    · exact List.foldl_property_of_mem (step g) (fun σ => (σ.W t).isSome)
        (fun b a _ => hstep g b a) (fun b => hstep g b j) (mem_toList.2 hj) σ
  have hcl : colorLeafSet 𝒢 L x (some t) σ = (List.finRange k).foldl inner σ := rfl
  rw [hcl]
  rcases h with ⟨g₀, hg₀⟩ | h
  · exact List.foldl_property_of_mem inner (fun σ => (σ.W t).isSome)
      (fun b a hb => hinner b a (Or.inl hb)) (fun b => hinner b g₀ (Or.inr hg₀))
      (List.mem_finRange g₀) σ
  · exact List.foldlRecOn (motive := fun σ => ((σ.W t).isSome : Prop)) _ inner h
      fun b hb a _ => hinner b a (Or.inl hb)

/-- The entries assigned after `ColorLeafSet(L*, X, T)`: those assigned before, and `T` when `L*`
meets the leaves of some gene tree. -/
theorem colorLeafSet_W_isSome_iff (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) (t : Tripartition X) :
    ((colorLeafSet 𝒢 L x T σ).W t).isSome ↔
      (σ.W t).isSome ∨ (T = some t ∧ ∃ g, (L ∩ (𝒢 g).leafSet).Nonempty) := by
  by_cases hT : T = some t
  · subst hT
    by_cases hm : ∃ g, (L ∩ (𝒢 g).leafSet).Nonempty
    · exact ⟨fun _ => Or.inr ⟨rfl, hm⟩, fun _ => colorLeafSet_W_isSome_of 𝒢 L x t σ (Or.inl hm)⟩
    · have hd : ∀ g, Disjoint L (𝒢 g).leafSet := fun g =>
        disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => hm ⟨g, h⟩)
      rw [colorLeafSet_W_of_forall_disjoint 𝒢 hd]
      simp [hm]
  · rw [colorLeafSet_W_of_ne 𝒢 L x T σ hT]
    simp [hT]

/-- Nine disjunctions, two of them false. -/
private theorem or_chain {p0 p1 p2 p3 p4 p5 p6 p7 p8 q : Prop} (h7 : ¬ p7) (h2 : ¬ p2)
    (hq : q ↔ (p4 ∨ p5 ∨ p6 ∨ p8) ∨ p3 ∨ p1) :
    ((((((((p0 ∨ p1) ∨ p2) ∨ p3) ∨ p4) ∨ p5) ∨ p6) ∨ p7) ∨ p8) ↔ p0 ∨ q := by
  rw [hq]
  tauto

/-- **The domain of the table of `ColorNode`** (Proposition 6, with the case of species in no gene
tree). `ColorNode(w)` assigns exactly the recorded tripartitions. -/
theorem colorNode_W_isSome_iff (hR : IsBinaryClusterTree univ LS R) (I : Finset X) :
    ∀ n, ∀ w ∈ R, w.card = n → ∀ (σ : State X k) (t : Tripartition X),
      ((colorNode 𝒢 R LS I w σ).W t).isSome ↔ (σ.W t).isSome ∨ IsRecorded 𝒢 R LS I w t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hw hn σ t
  by_cases hch : HasChildPair R w
  · obtain ⟨hu, hv, -, -⟩ := isChildPair_union hR hw (childPair_spec hch)
    have hrec := isRecorded_iff_of_hasChildPair (𝒢 := 𝒢) (I := I) hR hw hch t
    have hcu : (childPair R w).1.card < n := hn ▸ card_lt_card (childPair_fst_ssubset hch)
    have hcv : (childPair R w).2.card < n := hn ▸ card_lt_card (childPair_snd_ssubset hch)
    have hunf : colorNode 𝒢 R LS I w σ =
        colorLeafSet 𝒢 (childPair R w).2 0 (some (w, I, LS \ w))
          (colorLeafSet 𝒢 I 1 none
            (colorLeafSet 𝒢 I 2
              (some ((childPair R w).1, (childPair R w).2, I ∪ (LS \ w)))
              (colorLeafSet 𝒢 I 0 (some (I ∪ (childPair R w).1, (childPair R w).2, LS \ w))
                (colorLeafSet 𝒢 (childPair R w).2 1
                  (some ((childPair R w).1, I ∪ (childPair R w).2, LS \ w))
                  (colorNode 𝒢 R LS I (childPair R w).1
                    (colorLeafSet 𝒢 (childPair R w).2 2 none
                      (colorNode 𝒢 R LS I (childPair R w).2 σ))))))) := by
      rw [colorNode, dite_eq_left hch]
    rw [hunf, colorLeafSet_W_isSome_iff, colorLeafSet_W_isSome_iff, colorLeafSet_W_isSome_iff,
      colorLeafSet_W_isSome_iff, colorLeafSet_W_isSome_iff, ih _ hcu _ hu rfl,
      colorLeafSet_W_isSome_iff, ih _ hcv _ hv rfl]
    refine or_chain (by simp) (by simp) ?_
    rw [hrec]
    simp only [Option.some.injEq]
  · obtain ⟨x, rfl⟩ := eq_singleton_of_not_hasChildPair hR hw hch
    have hunf : colorNode 𝒢 R LS I {x} σ =
        colorLeafSet 𝒢 {x} 0 (some ({x}, I, LS \ {x})) σ := by
      rw [colorNode, dite_eq_right hch]
    rw [hunf, colorLeafSet_W_isSome_iff, isRecorded_iff_of_not_hasChildPair hR hw hch]
    simp only [Option.some.injEq]

/-- **The domain of the table of `Place`** before line 6: the recorded tripartitions. -/
theorem placeState_W_isSome_iff_isRecorded (hR : IsBinaryClusterTree univ LS R) (I : Finset X)
    (t : Tripartition X) :
    ((placeState 𝒢 R LS I).W t).isSome ↔ IsRecorded 𝒢 R LS I LS t := by
  rw [placeState, colorNode_W_isSome_iff hR I _ LS hR.self_mem rfl, colorLeafSet_W_isSome_iff,
    colorLeafSet_W_isSome_iff]
  simp [State.init]

end Domain

/-! ### Lemmas for the claims -/

section ClaimLemmas

variable {k : ℕ} {𝒢 : Fin k → GeneTreeData X} {R : Finset (Finset X)} {LS : Finset X} {i : X}

/-- Under `hcov`, the recorded tripartitions of `Place` are the entries of `placeEntries`. -/
theorem isRecorded_iff_mem_placeEntries (hR : IsBinaryClusterTree univ LS R)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) (t : Tripartition X) :
    IsRecorded 𝒢 R LS {i} LS t ↔ t ∈ placeEntries R LS {i} := by
  rw [mem_placeEntries_iff]
  unfold IsRecorded
  rw [filter_subset_root hR]
  constructor
  · rintro ⟨w, hw, c, hc, hct, -⟩
    exact ⟨w, hw, c, hc, hct⟩
  · rintro ⟨w, hw, c, hc, hct⟩
    obtain ⟨⟨y, hy⟩, hsub, -⟩ := nodeCalls_subset hR hw hc
    obtain ⟨g, hg⟩ := hcov y (hsub hy)
    exact ⟨w, hw, c, hc, hct, g, y, mem_inter.2 ⟨hy, hg⟩⟩

/-- The trees of the search space are placements, for a table with entries among `placeEntries`. -/
theorem mem_placements_of_isTableTree (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    {W : Table X} (hdom : ∀ t, (W t).isSome → t ∈ placeEntries R LS {i})
    {P : Finset (Finset X)} {v : ℝ} (h : IsTableTree W (LS ∪ {i}) (LS ∪ {i}) P v) :
    P ∈ placements R i := by
  rcases (mem_placements_aux hR hi hdom h Subset.rfl).2
      (mem_union_right _ (mem_singleton_self i)) with ⟨he, -⟩ | ⟨w, hw, he, U, hU, -, rfl⟩
  · exfalso
    obtain ⟨y, hy⟩ := hR.nonempty LS hR.self_mem
    have : y ∈ LS ∪ {i} := mem_union_left _ hy
    rw [he, mem_singleton] at this
    subst this
    exact hi hy
  · have hiw : i ∉ w := fun h => hi (hR.subset w hw h)
    have hwL : w = LS := by
      rw [← erase_insert hiw, ← he, union_singleton_eq_insert, erase_insert hi]
    subst hwL
    rw [filter_subset_root hR]
    exact mem_image.2 ⟨U, hU, rfl⟩

/-- **Proposition 6** (`supp:prop6`), in the form that the dynamic program uses, for any table
containing the entries that `Place` records (`placeEntries`): the tripartitions of the internal
nodes of every placement of `i` onto `S` are in the table, so every placement is a tree of the
search space of `OptimalTreeDP`. -/
theorem isTableTree_of_mem_placements (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    {W : Table X} (hdom : ∀ t ∈ placeEntries R LS {i}, (W t).isSome) {P : Finset (Finset X)}
    (hP : P ∈ placements R i) : ∃ v, IsTableTree W (LS ∪ {i}) (LS ∪ {i}) P v := by
  obtain ⟨U, hU, rfl⟩ := mem_image.1 hP
  obtain ⟨-, h⟩ := isTableTree_place_aux hR hi hdom _ LS hR.self_mem rfl
  obtain ⟨v, hv⟩ := h U hU (hR.subset U hU)
  rw [filter_subset_root hR, ← union_singleton_eq_insert] at hv
  exact ⟨v, hv⟩

/-- `Place` reads the node above which `i` is placed from the output: the sibling of `i`. -/
theorem attachNode_place (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS) {U : Finset X}
    (hU : U ∈ R) : attachNode (place R U i) {i} = U := by
  have hiU : i ∉ U := fun h => hi (hR.subset U hU h)
  have hmem : insert i U ∈ (place R U i).filter fun V => {i} ⊂ V := by
    refine mem_filter.2 ⟨mem_place.2 (Or.inr (Or.inr ⟨U, hU, by rw [ite_eq_left Subset.rfl]⟩)),
      ?_⟩
    obtain ⟨y, hy⟩ := hR.nonempty U hU
    refine (ssubset_iff_of_subset (by simp)).2 ⟨y, mem_insert_of_mem hy, ?_⟩
    rw [mem_singleton]
    rintro rfl
    exact hiU hy
  have hinf : ((place R U i).filter fun V => {i} ⊂ V).inf id = insert i U := by
    refine le_antisymm (Finset.inf_le (f := id) hmem) (Finset.le_inf fun V hV => ?_)
    obtain ⟨hV, hiV⟩ := mem_filter.1 hV
    show insert i U ⊆ V
    rcases mem_place.1 hV with rfl | rfl | ⟨V', hV', rfl⟩
    · exact absurd hiV (ssubset_irrefl _)
    · exact absurd (hiV.subset (mem_singleton_self i)) hiU
    · by_cases hUV : U ⊆ V'
      · rw [ite_eq_left hUV]
        exact insert_subset_insert i hUV
      · rw [ite_eq_right hUV] at hiV
        exact absurd (hR.subset V' hV' (hiV.subset (mem_singleton_self i))) hi
  unfold attachNode
  rw [hinf]
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact absurd h hx
    · exact h
  · intro h
    exact ⟨Or.inr h, fun e => hiU (e ▸ h)⟩

/-- With weights vanishing off `M`, the weight of the tripartition of the parts' taxa in `M` is the
weight of the tripartition for the weights restricted to `L`, when the parts lie in `L`. -/
theorem tripartitionWeight_inter_eq (w : QuartetTree X → ℝ) {M L A B C : Finset X}
    (hw : ∀ s : QuartetTree X, ¬ s.taxa ⊆ M → w s = 0) (hABC : A ∪ B ∪ C ⊆ L) :
    tripartitionWeight w (A ∩ M) (B ∩ M) (C ∩ M) =
      tripartitionWeight (restrictWeight L w) A B C := by
  unfold tripartitionWeight
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s.taxa ⊆ M
  · have hiff : IsAnchoredAt (A ∩ M) (B ∩ M) (C ∩ M) s ↔ IsAnchoredAt A B C s :=
      isAnchoredAt_congr (fun x hx => by simp [hs hx]) (fun x hx => by simp [hs hx])
        (fun x hx => by simp [hs hx])
    by_cases ha : IsAnchoredAt A B C s
    · rw [ite_eq_left (hiff.2 ha), ite_eq_left ha, restrictWeight,
        ite_eq_left ((IsAnchoredAt.taxa_subset ha).trans hABC)]
    · rw [ite_eq_right (fun h => ha (hiff.1 h)), ite_eq_right ha]
  · simp [restrictWeight, hw s hs]

/-- The tripartition weight of a sum of weights is the sum of the tripartition weights. -/
theorem tripartitionWeight_restrictWeight_sum (f : Fin k → QuartetTree X → ℝ)
    (L A B C : Finset X) :
    tripartitionWeight (restrictWeight L fun s => ∑ g, f g s) A B C =
      ∑ g, tripartitionWeight (restrictWeight L (f g)) A B C := by
  unfold tripartitionWeight restrictWeight
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- The score of a tree on `L` is the quartet score for the total hybrid weights restricted to the
quartet trees on `L`. -/
theorem treeScore_eq_quartetSupport (𝒢 : Fin k → GeneTreeData X) (L : Finset X)
    (P : Finset (Finset X)) :
    treeScore 𝒢 L P = quartetSupport (restrictWeight L fun s => ∑ g, (𝒢 g).weightHybrid s) P := by
  unfold treeScore quartetSupport restrictWeight
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

/-- When the table of `Place` holds only the entries of lines 20, 24 and 14, the trees of its
search space have at most three species. -/
theorem card_le_three_of_isTableTree (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    {W : Table X} (hdom : ∀ t, (W t).isSome → ∃ w ∈ R, t = (w, {i}, LS \ w) ∨
      (HasChildPair R w ∧ t = ((childPair R w).1, {i} ∪ (childPair R w).2, LS \ w)))
    {P : Finset X} {Q : Finset (Finset X)} {v : ℝ} (h : IsTableTree W (LS ∪ {i}) P Q v) :
    (i ∉ P → P.card = 1) ∧ P.card ≤ 3 := by
  induction h with
  | leaf x => exact ⟨fun _ => card_singleton x, by simp⟩
  | @node P A Q₁ Q₂ v₁ v₂ c hA hAP hc h₁ h₂ ih₁ ih₂ =>
    obtain ⟨w, hw, he⟩ := hdom _ (by rw [hc]; rfl)
    have hcard := card_sdiff_add_card_eq_card hAP.subset
    have hiw : i ∉ w := fun h => hi (hR.subset w hw h)
    rcases he with he | ⟨hch, he⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨hAw, hBi, -⟩ := he
      have h1 := ih₁.1 (hAw ▸ hiw)
      have hiP : i ∈ P := (mem_sdiff.1 (hBi ▸ mem_singleton_self i : i ∈ P \ A)).1
      refine ⟨fun h => absurd hiP h, ?_⟩
      rw [hBi, card_singleton] at hcard
      omega
    · simp only [Prod.mk.injEq] at he
      obtain ⟨hAu, hBv, -⟩ := he
      obtain ⟨-, -, -, hvu⟩ := childPair_spec hch
      obtain ⟨hu, -, -, hw'⟩ := isChildPair_union hR hw (childPair_spec hch)
      have hiu : i ∉ (childPair R w).1 := fun h => hiw (hw' ▸ mem_union_left _ h)
      have h1 := ih₁.1 (hAu ▸ hiu)
      have hiP : i ∈ P :=
        (mem_sdiff.1 (hBv ▸ mem_union_left _ (mem_singleton_self i) : i ∈ P \ A)).1
      refine ⟨fun h => absurd hiP h, ?_⟩
      have h2 : (P \ A).card ≤ 1 + (childPair R w).2.card := by
        rw [hBv]
        exact (card_union_le _ _).trans (by rw [card_singleton])
      have h3 : (childPair R w).2.card ≤ A.card := by rw [hAu]; exact hvu
      omega

end ClaimLemmas

/-! ### Propositions 5 and 6, the search space, Theorem 3 -/

section Claims

variable {k : ℕ} {𝒢 : Fin k → GeneTreeData X} {R : Finset (Finset X)} {LS : Finset X} {i : X}

/-- The values that `Place` records are right (Proposition 5, `supp:prop5`, in every call to
`ColorLeafSet` made by `Place`): `W[A|B|C] = W(A|B|C, 𝒢)`. -/
theorem placeState_W_eq (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hR : IsBinaryClusterTree univ LS R)
    (hi : i ∉ LS) {t : Tripartition X} {c : ℝ} (h : (placeState 𝒢 R LS {i}).W t = some c) :
    c = tripartitionScore 𝒢 t := by
  rw [placeState_W hG hR hi] at h
  by_cases hr : IsRecorded 𝒢 R LS {i} LS t
  · rw [ite_eq_left hr] at h
    exact (Option.some.inj h).symm
  · rw [ite_eq_right hr] at h
    exact absurd h (by simp)

/-- The table of `Place` has its entries among `placeEntries`, and all of them when every species
of `L_S ∪ {i}` is a leaf of some gene tree. -/
theorem placeState_W_isSome_iff (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) (t : Tripartition X) :
    ((placeState 𝒢 R LS {i}).W t).isSome ↔ t ∈ placeEntries R LS {i} := by
  have _ : i ∉ LS := hi
  rw [placeState_W_isSome_iff_isRecorded hR, isRecorded_iff_mem_placeEntries hR hcov]

/-- **Proposition 6** (`supp:prop6`). Before line 6 of Algorithm S1, the table contains the
tripartition of every internal node of every placement `Ŝ ∈ 𝒮` of `i` onto `S`: for the node `U`
of `Ŝ` with children `A` and `U - A`, `A|U - A|L - U` or `U - A|A|L - U`, `L = L_S ∪ {i}`. The table
records an entry only when the recolored species meet some gene tree (Proposition 5), so every
species of `L_S ∪ {i}` is assumed to be a leaf of some gene tree (`hcov`). -/
theorem placeState_W_isSome_of_mem_placements (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) {P : Finset (Finset X)}
    (hP : P ∈ placements R i) {U A : Finset X} (hU : U ∈ P) (hA : A ∈ childClusters P U) :
    ((placeState 𝒢 R LS {i}).W (A, U \ A, (LS ∪ {i}) \ U)).isSome ∨
      ((placeState 𝒢 R LS {i}).W (U \ A, A, (LS ∪ {i}) \ U)).isSome := by
  obtain ⟨v, h⟩ := isTableTree_of_mem_placements hR hi
    (fun t ht => (placeState_W_isSome_iff hR hi hcov t).2 ht) hP
  exact h.isSome_of_mem_childClusters U hU A hA

/-- **The search space of the dynamic program in `Place`** (generic in the table). For a table whose
entries are those of `placeEntries`, the rooted binary trees on `L_S ∪ {i}` whose node tripartitions
are all in the table are exactly the placements of `i` onto `S`. -/
theorem isTableTree_iff_mem_placements (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    {W : Table X} (hdom : ∀ t, (W t).isSome ↔ t ∈ placeEntries R LS {i}) (P : Finset (Finset X)) :
    (∃ v, IsTableTree W (LS ∪ {i}) (LS ∪ {i}) P v) ↔ P ∈ placements R i := by
  exact ⟨fun ⟨_, h⟩ => mem_placements_of_isTableTree hR hi (fun t ht => (hdom t).1 ht) h,
    fun hP => isTableTree_of_mem_placements hR hi (fun t ht => (hdom t).2 ht) hP⟩

/-- **The search space of the dynamic program in `Place`.** The rooted binary trees on `L_S ∪ {i}`
whose node tripartitions are all in the table of `Place` are exactly the placements of `i` onto
`S`. The proof of Theorem 3 uses this without stating it. -/
theorem placementTrees_eq (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) (P : Finset (Finset X)) :
    (∃ v, IsTableTree (placeState 𝒢 R LS {i}).W (LS ∪ {i}) (LS ∪ {i}) P v) ↔
      P ∈ placements R i := by
  exact isTableTree_iff_mem_placements hR hi (placeState_W_isSome_iff hR hi hcov) P

/-- **Theorem 3, for any quartet weights** (`thm:3`). For a rooted binary tree `R` on `L_S`, a
species `i ∉ L_S`, and a table whose entries are those of `placeEntries` holding the true
tripartition weights of `w` on `L = L_S ∪ {i}`, `OptimalTreeDP(L, L, W)` is a placement of `i` onto
`R` of largest quartet score for the weights `w` restricted to `L`. -/
theorem optimalTreeDP_optimal_of_placeEntries (w : QuartetTree X → ℝ)
    (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS) {W : Table X}
    (hdom : ∀ t, (W t).isSome ↔ t ∈ placeEntries R LS {i})
    (hW : IsWeightTable w (LS ∪ {i}) W) :
    optimalTreeDP W (LS ∪ {i}) (LS ∪ {i}) ∈ placements R i ∧
      ∀ P ∈ placements R i, quartetSupport (restrictWeight (LS ∪ {i}) w) P ≤
        quartetSupport (restrictWeight (LS ∪ {i}) w) (optimalTreeDP W (LS ∪ {i}) (LS ∪ {i})) := by
  have hex : ∃ Q v, IsTableTree W (LS ∪ {i}) (LS ∪ {i}) Q v := by
    obtain ⟨v, h⟩ := isTableTree_of_mem_placements hR hi (fun t ht => (hdom t).2 ht)
      (mem_image.2 ⟨LS, hR.self_mem, rfl⟩)
    exact ⟨_, v, h⟩
  obtain ⟨v, hT, -, hmax⟩ := optimalTreeDP_spec W (LS ∪ {i}) hex
  refine ⟨mem_placements_of_isTableTree hR hi (fun t ht => (hdom t).1 ht) hT, fun P hP => ?_⟩
  obtain ⟨v', hP'⟩ := isTableTree_of_mem_placements hR hi (fun t ht => (hdom t).2 ht) hP
  have h1 := hP'.value_eq hW
  have h2 := hT.value_eq hW
  have h3 := hmax P v' hP'
  linarith

/-- The table of `Place` holds the true tripartition weights of the total hybrid weights
`Σ_G w_G` on `L_S ∪ {i}`. -/
theorem isWeightTable_placeState (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS) :
    IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) (LS ∪ {i}) (placeState 𝒢 R LS {i}).W := by
  intro t c h
  have hc := placeState_W_eq hG hR hi h
  have hrec : IsRecorded 𝒢 R LS {i} LS t := by
    have : ((placeState 𝒢 R LS {i}).W t).isSome := by rw [h]; rfl
    exact (placeState_W_isSome_iff_isRecorded hR {i} t).1 this
  obtain ⟨w, hw, c', hc', rfl, -⟩ := hrec
  have hsub := (nodeCalls_subset hR (mem_filter.1 hw).1 hc').2.2
  rw [hc, tripartitionScore, tripartitionWeight_restrictWeight_sum]
  refine sum_congr rfl fun g _ => tripartitionWeight_inter_eq _ (fun s hs => ?_) hsub
  simp [GeneTreeData.weightHybrid, GeneTreeData.delta, GeneTreeData.Displays, hs]

/-- **Theorem 3** (`thm:3`). Let `S` be a rooted binary species tree on `L_S`, `i ∉ L_S` a species,
`𝒮` the trees obtained by placing `i` onto `S`, and `S'` the output of Algorithm S1 (`Place`) for
the hybrid weights of gene trees with distinct leaf labels (they may hold other species). Then `S'`
is in `𝒮`, it is `S` with `i` placed above the node that `Place` returns, and
`W(S', 𝒢) = max_{Ŝ ∈ 𝒮} W(Ŝ, 𝒢)`. Every species of `L_S ∪ {i}` is assumed to be a leaf of some gene
tree (`hcov`): otherwise the table of `Place` can miss entries, and `Place` can return no tree
(`placeState_dpScore_eq_bot`). -/
theorem placeSpecies_optimal (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) :
    (placeSpecies 𝒢 R LS i).tree ∈ placements R i ∧
      (placeSpecies 𝒢 R LS i).tree = place R (placeSpecies 𝒢 R LS i).node i ∧
      ∀ P ∈ placements R i,
        treeScore 𝒢 (LS ∪ {i}) P ≤ treeScore 𝒢 (LS ∪ {i}) (placeSpecies 𝒢 R LS i).tree := by
  have hdom := placeState_W_isSome_iff hR hi hcov
  have hW := isWeightTable_placeState hG hR hi
  obtain ⟨hmem, hopt⟩ := optimalTreeDP_optimal_of_placeEntries _ hR hi hdom hW
  have htree : (placeSpecies 𝒢 R LS i).tree =
      optimalTreeDP (placeState 𝒢 R LS {i}).W (LS ∪ {i}) (LS ∪ {i}) := rfl
  have hnode : (placeSpecies 𝒢 R LS i).node = attachNode (placeSpecies 𝒢 R LS i).tree {i} := rfl
  rw [hnode, htree]
  refine ⟨hmem, ?_, fun P hP => ?_⟩
  · obtain ⟨U, hU, he⟩ := mem_image.1 hmem
    rw [← he, attachNode_place hR hi hU]
  · rw [treeScore_eq_quartetSupport, treeScore_eq_quartetSupport]
    exact hopt P hP

/-- **A species in no gene tree.** If the new species `i` is a leaf of no gene tree and `S` has at
least three species, the calls of lines 21 and 22 record nothing, and the dynamic program of line 6
has no tree: `DPScore(L_S ∪ {i}) = -∞`, `DPTree` is never assigned, and `Place` returns no tree.
Theorem 3 needs its hypothesis `hcov`. -/
theorem placeState_dpScore_eq_bot (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hLS : 3 ≤ LS.card) (hmiss : ∀ g, i ∉ (𝒢 g).leafSet) :
    dpScore (placeState 𝒢 R LS {i}).W (LS ∪ {i}) (LS ∪ {i}) = ⊥ := by
  by_contra hne
  obtain ⟨Q, v, hT⟩ := dpScore_ne_bot_iff.1 hne
  have hdom : ∀ t, ((placeState 𝒢 R LS {i}).W t).isSome → ∃ w ∈ R, t = (w, {i}, LS \ w) ∨
      (HasChildPair R w ∧ t = ((childPair R w).1, {i} ∪ (childPair R w).2, LS \ w)) := by
    intro t ht
    obtain ⟨w, hw, c, hc, rfl, g, hg⟩ := (placeState_W_isSome_iff_isRecorded hR {i} t).1 ht
    have hI : c.1 ≠ {i} := by
      rintro he
      rw [he] at hg
      obtain ⟨y, hy⟩ := hg
      rw [mem_inter, mem_singleton] at hy
      exact hmiss g (hy.1 ▸ hy.2)
    refine ⟨w, (mem_filter.1 hw).1, ?_⟩
    by_cases hch : HasChildPair R w
    · rw [nodeCalls_of_hasChildPair hch] at hc
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨hch, rfl⟩
      · exact absurd rfl hI
      · exact absurd rfl hI
      · exact Or.inl rfl
    · rw [nodeCalls_of_not_hasChildPair hch, mem_singleton] at hc
      subst hc
      exact Or.inl rfl
  have := (card_le_three_of_isTableTree hR hi hdom hT).2
  rw [card_union_of_disjoint (disjoint_singleton_right.2 hi), card_singleton] at this
  omega

end Claims

end Wastral
