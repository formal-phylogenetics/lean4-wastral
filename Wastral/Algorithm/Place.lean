module

public import Wastral.Algorithm.DP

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

/-- `Place(I, S, 𝒢)` (Algorithm S1, lines 1-7) for the tree `R` on the species `L_S`. -/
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

/-! ### Propositions 5 and 6, the search space, Theorem 3 -/

section Claims

variable {k : ℕ} {𝒢 : Fin k → GeneTreeData X} {R : Finset (Finset X)} {LS : Finset X} {i : X}

/-- The values that `Place` records are right (Proposition 5, `supp:prop5`, in every call to
`ColorLeafSet` made by `Place`): `W[A|B|C] = W(A|B|C, 𝒢)`. -/
theorem placeState_W_eq (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hR : IsBinaryClusterTree univ LS R)
    (hi : i ∉ LS) {t : Tripartition X} {c : ℝ} (h : (placeState 𝒢 R LS {i}).W t = some c) :
    c = tripartitionScore 𝒢 t := by
  sorry

/-- The table of `Place` has its entries among `placeEntries`, and all of them when every species
of `L_S ∪ {i}` is a leaf of some gene tree. -/
theorem placeState_W_isSome_iff (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) (t : Tripartition X) :
    ((placeState 𝒢 R LS {i}).W t).isSome ↔ t ∈ placeEntries R LS {i} := by
  sorry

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
  sorry

/-- **The search space of the dynamic program in `Place`** (generic in the table). For a table whose
entries are those of `placeEntries`, the rooted binary trees on `L_S ∪ {i}` whose node tripartitions
are all in the table are exactly the placements of `i` onto `S`. -/
theorem isTableTree_iff_mem_placements (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    {W : Table X} (hdom : ∀ t, (W t).isSome ↔ t ∈ placeEntries R LS {i}) (P : Finset (Finset X)) :
    (∃ v, IsTableTree W (LS ∪ {i}) (LS ∪ {i}) P v) ↔ P ∈ placements R i := by
  sorry

/-- **The search space of the dynamic program in `Place`.** The rooted binary trees on `L_S ∪ {i}`
whose node tripartitions are all in the table of `Place` are exactly the placements of `i` onto
`S`. The proof of Theorem 3 uses this without stating it. -/
theorem placementTrees_eq (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) (P : Finset (Finset X)) :
    (∃ v, IsTableTree (placeState 𝒢 R LS {i}).W (LS ∪ {i}) (LS ∪ {i}) P v) ↔
      P ∈ placements R i := by
  sorry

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
  sorry

/-- The table of `Place` holds the true tripartition weights of the total hybrid weights
`Σ_G w_G` on `L_S ∪ {i}`. -/
theorem isWeightTable_placeState (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS) :
    IsWeightTable (fun s => ∑ g, (𝒢 g).weightHybrid s) (LS ∪ {i}) (placeState 𝒢 R LS {i}).W := by
  sorry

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
  sorry

/-- **A species in no gene tree.** If the new species `i` is a leaf of no gene tree and `S` has at
least three species, the calls of lines 21 and 22 record nothing, and the dynamic program of line 6
has no tree: `DPScore(L_S ∪ {i}) = -∞`, `DPTree` is never assigned, and `Place` returns no tree.
Theorem 3 needs its hypothesis `hcov`. -/
theorem placeState_dpScore_eq_bot (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hLS : 3 ≤ LS.card) (hmiss : ∀ g, i ∉ (𝒢 g).leafSet) :
    dpScore (placeState 𝒢 R LS {i}).W (LS ∪ {i}) (LS ∪ {i}) = ⊥ := by
  sorry

end Claims

end Wastral
