module

public import Wastral.Score.Bridge
public import Wastral.Algorithm.GeneTreeClusters
public import Wastral.Basic.Algebra.BigOperators.PowersetCard
public import Wastral.Basic.Data.List.Foldl

/-!
# The counters of Algorithm S1 (Table S1, Proposition 5)

Zhang, Mirarab 2022, Supplementary Algorithm S1 (procedures `UpdateCounters`, `RecursiveUpdate` and
`ColorLeafSet`), Supplementary Table S1 and Proposition 5 with its proof.

## The state of the algorithm

The species are colored `A`, `B`, `C` (here `0`, `1`, `2`; `none` for a species not yet colored).
Every node `w` of every gene tree carries the counters of Table S1 (`Counters`): `w_X`, `w⁺_{XY}`,
`w⁻_{XY}`, `w_{XY|Z}` and `w_{XX|YZ}` for colors `X`, `Y`, `Z`; a global counter `Q`; and a lookup
table `W` from tripartitions to reals. All start at `0` (`State.init`). A node is identified by its
cluster, which determines it in a gene tree with distinct labels. The state also records the color
of each leaf of each gene tree (`State.color g`): the color of a species is held at its leaves, and
`ColorLeafSet` updates the gene trees one after the other. It records the number of calls to
`UpdateCounters` on each gene tree and the number of gene tree nodes visited, for the running times
(`Wastral.Algorithm.Cost`).

## The procedures

* `lineStep`: lines 28-40 at an internal node `w` for one triple `(X, Y, Z)` of line 27; lines 33-40
  are skipped at the root.
* `nodeStep`: lines 27-40 at `w`, for `(X, Y, Z) = (A, B, C), (B, C, A), (C, A, B)` in turn.
* `recursiveUpdate`: `RecursiveUpdate(the parent of the leaf j)`, the walk of lines 25-41 from the
  parent of the leaf `j` up to the root, applying `nodeStep` at each node. It is written as a
  recursion down the tree towards `j` that performs the node steps on the way back up, in the order
  of the walk. The pseudo-code prints line 41 (`RecursiveUpdate(the parent of w)`) inside the loop
  of line 27, which would walk up three times from every node (the same final counters, at a cost
  exponential in the height); it is read here as after the loop, once per node, as the running time
  analysis (Proposition 7: `UpdateCounters` takes `O(H_G)` time) requires.
* `updateCounters`: `UpdateCounters(w, X)` (lines 42-47) for the leaf of `j` in a gene tree:
  `(w_A, w_B, w_C) ← (0, 0, 0)`, `w_X ← e^{-l(e)}`, then `recursiveUpdate`; the returned `Q` is the
  field `Q` of the new state.
* `colorLeafSet`: `ColorLeafSet(L*, X, T, 𝒢, W)` (lines 8-11): for each gene tree `G`, for each
  `j ∈ L* ∩ L_G`, `W[T] ← UpdateCounters(leaf of j, X)`. The tripartition `T` is `none` for the
  calls with `T = ∅`, which record nothing. Sets are traversed in a fixed order (`Finset.toList`).

## Table S1 and Proposition 5

The non-recursive definitions of the counters (the bottom row of each row of Table S1) are
`counterOne`, `counterPlus`, `counterMinus`, `counterThree`, `counterFour` and `counterQ`, as
functions of a coloring and a node; the recursive equations (the top rows, the assignments of lines
29-40) hold for them (`counterOne_node`, ...). `Inv` is the invariant of the algorithm: the counters
it maintains equal their definitions for the current coloring, and `Q` is the sum of the counters
`w_{XX|YZ}`. Proposition 5 (`colorLeafSet_W_eq`): after `ColorLeafSet(L*, X, T, 𝒢, W)` with `T ≠ ∅`,
when coloring `L*` with `X` makes the coloring match `T` on every gene tree, `W[T] = Σ_G W(T, G)`.
When `L*` meets the leaves of no gene tree the loop body never runs and `W[T]` is not assigned
(`colorLeafSet_W_of_forall_disjoint`); the statement holds when `L*` meets some gene tree.

## Proofs

The proofs follow the supplement's proof of Proposition 5. At an internal node with children `u`,
`v` of clusters `L`, `R` (`IsChildPair`), a pair of colored leaves lies below `u`, below `v`, or has
one leaf below each (`sum_colorPairs_union_self`, `sum_colorPairs_union_of_ne`), and the path
factors carried by the counters split at the node: `e^{-l}` on the paths
(`lenAbove_union_left`, `pairLength_cross`), `1 - s` above a most recent common ancestor
(`suppProdAbove_union_left`, `suppProdAbove_cross`) and `s` between two of them
(`suppProdBetween_of_right`). This gives the recursive equations of the first four rows. For
`w_{XX|YZ}`, a quartet tree `hi|jk` with `h, i` colored `X`, `j` colored `Y` and `k` colored `Z` is
the pair of its cherries (`counterFour_eq_sum_pairs`), whose hybrid weight is `pairWeight`. Split by
where its cherries lie, its weight is one of the six products and two differences of lines 29-30
(`sum_fourTerm_left_cross`, `sum_fourTerm_left_right`, ...), so that each quartet with most recent
common ancestor the node is counted once; the others are not displayed (`pairWeight_cross_cross`) or
have their most recent common ancestor below a child. `Q` sums the counters `w_{XX|YZ}` over the
nodes since each displayed quartet has one most recent common ancestor.

For the invariant, `RecursiveUpdate` from a recolored leaf makes the counters of its ancestors
correct from those of their children (`nodeStep_correct`, `recursiveUpdate_correct`), the counters
of the other nodes depend only on the colors of the leaves below them (`nodeCorrect_congr`), and
`Q - Σ_G Σ_w (w_{AA|BC} + w_{BB|CA} + w_{CC|AB})` is kept by every step (`fourSum`,
`lineStep_Q_sub`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*}

/-- The colors `A`, `B`, `C` of Algorithm S1, as `0`, `1`, `2`. -/
abbrev Color := Fin 3

/-- A tripartition `A|B|C` of species, as the triple of its parts. -/
abbrev Tripartition (X : Type*) := Finset X × Finset X × Finset X

/-- The part of a tripartition of the color `c`: `A`, `B`, `C` for `0`, `1`, `2`. -/
def Tripartition.part (t : Tripartition X) : Color → Finset X := ![t.1, t.2.1, t.2.2]

/-- A lookup table from tripartitions to reals: `W t = none` when `W[t]` has not been assigned. -/
abbrev Table (X : Type*) := Tripartition X → Option ℝ

/-- The counters of Table S1 at a node `w` of a gene tree: `one X = w_X`, `plus X Y = w⁺_{XY}`,
`minus X Y = w⁻_{XY}`, `three X Y Z = w_{XY|Z}` (also `w_{XX|Y}` as `three X X Y`), and
`four X = w_{XX|YZ}` for `{Y, Z}` the other two colors. The algorithm writes `plus` and `minus` at
`(X, X)` and `(X, X + 1)`, `three` at `(X, X, Y)` for `Y ≠ X` and at `(X + 1, X + 2, X)`; the other
entries stay `0`. -/
structure Counters where
  /-- `w_X`. -/
  one : Color → ℝ
  /-- `w⁺_{XY}`. -/
  plus : Color → Color → ℝ
  /-- `w⁻_{XY}`. -/
  minus : Color → Color → ℝ
  /-- `w_{XY|Z}`. -/
  three : Color → Color → Color → ℝ
  /-- `w_{XX|YZ}`. -/
  four : Color → ℝ

/-- All counters `0`. -/
def Counters.zero : Counters := ⟨0, 0, 0, 0, 0⟩

/-- The state of Algorithm S1 with `k` gene trees. -/
structure State (X : Type*) (k : ℕ) where
  /-- The color of the leaf of each species in each gene tree (`none`: not colored). -/
  color : Fin k → X → Option Color
  /-- The counters of each node, given by its cluster, of each gene tree. -/
  ctr : Fin k → Finset X → Counters
  /-- The global counter `Q`. -/
  Q : ℝ
  /-- The lookup table `W`. -/
  W : Table X
  /-- The number of calls to `UpdateCounters` on each gene tree so far. -/
  calls : Fin k → ℕ
  /-- The number of gene tree nodes visited by `UpdateCounters` and `RecursiveUpdate` so far. -/
  visits : ℕ

/-- The initial state: no species colored, all counters and `Q` at `0`, the table empty. -/
def State.init {k : ℕ} : State X k :=
  ⟨fun _ _ => none, fun _ _ => Counters.zero, 0, fun _ => none, fun _ => 0, 0⟩

/-! ### The procedures -/

section Procedures

variable [DecidableEq X] {k : ℕ}

/-- Lines 28-40 of Algorithm S1 for `(X, Y, Z) = (x, x + 1, x + 2)` at the internal node `w` of the
gene tree `G` (index `g`) whose left and right subtrees are `l` and `r` (its children `u`, `v`). The
counters of `w`, `u`, `v` are those of the clusters `l.leafSet ∪ r.leafSet`, `l.leafSet`,
`r.leafSet`; the parent branch `e` of `w` is the edge above `w`, with length `G.len` and support
`G.supp` of `w`'s cluster. When `isRoot`, lines 33-40 are skipped. -/
def lineStep (G : GeneTreeData X) (g : Fin k) (isRoot : Bool) (l r : GeneTree X) (σ : State X k)
    (x : Color) : State X k :=
  let y := x + 1
  let z := x + 2
  let cw := l.leafSet ∪ r.leafSet
  let u := σ.ctr g l.leafSet
  let v := σ.ctr g r.leafSet
  let c := σ.ctr g cw
  -- lines 29-30
  let f := v.one x * u.three y z x + u.one x * v.three y z x + u.three x x z * v.one y +
    v.three x x z * u.one y + u.three x x y * v.one z + v.three x x y * u.one z +
    (u.plus y z * v.plus x x - u.minus y z * v.minus x x) +
    (u.plus x x * v.plus y z - u.minus x x * v.minus y z)
  let c₁ : Counters := { c with four := Function.update c.four x f }
  -- lines 32-40
  let el := Real.exp (-G.len cw)
  let se := 1 - G.supp cw
  let c₂ : Counters := if isRoot then c₁ else
    { one := fun t => (u.one t + v.one t) * el
      plus := fun a b =>
        if a = x ∧ b = x then u.plus x x + v.plus x x + u.one x * v.one x
        else if a = y ∧ b = z then u.plus y z + v.plus y z + u.one y * v.one z + u.one z * v.one y
        else c₁.plus a b
      minus := fun a b =>
        if a = x ∧ b = x then (u.minus x x + v.minus x x + u.one x * v.one x) * se
        else if a = y ∧ b = z then
          (u.minus y z + v.minus y z + u.one y * v.one z + u.one z * v.one y) * se
        else c₁.minus a b
      three := fun a b d =>
        if a = y ∧ b = z ∧ d = x then
          (u.three y z x + v.three y z x + (u.plus y z - u.minus y z) * v.one x +
            u.one x * (v.plus y z - v.minus y z)) * el
        else if a = x ∧ b = x ∧ d = y then
          (u.three x x y + v.three x x y + (u.plus x x - u.minus x x) * v.one y +
            u.one y * (v.plus x x - v.minus x x)) * el
        else if a = x ∧ b = x ∧ d = z then
          (u.three x x z + v.three x x z + (u.plus x x - u.minus x x) * v.one z +
            u.one z * (v.plus x x - v.minus x x)) * el
        else c₁.three a b d
      four := c₁.four }
  { σ with
    ctr := Function.update σ.ctr g (Function.update (σ.ctr g) cw c₂)
    -- lines 28 and 31
    Q := σ.Q - c.four x + f }

/-- Lines 27-40 of Algorithm S1 at the internal node with subtrees `l`, `r`: `lineStep` for
`(X, Y, Z) = (A, B, C), (B, C, A), (C, A, B)`; one node visited. -/
def nodeStep (G : GeneTreeData X) (g : Fin k) (isRoot : Bool) (l r : GeneTree X)
    (σ : State X k) : State X k :=
  let σ' := [(0 : Color), 1, 2].foldl (lineStep G g isRoot l r) σ
  { σ' with visits := σ'.visits + 1 }

/-- `RecursiveUpdate(the parent of the leaf j)` (lines 25-41) in the subtree `t` of the gene tree
`G`: the node steps at the ancestors of the leaf `j` in `t`, from the parent of `j` up to the root
of `t`, which is the root of `G` when `isRoot`. -/
def recursiveUpdate (G : GeneTreeData X) (g : Fin k) (j : X) (isRoot : Bool) :
    GeneTree X → State X k → State X k
  | .leaf _, σ => σ
  | .node l r, σ =>
    if j ∈ l.leafSet then nodeStep G g isRoot l r (recursiveUpdate G g j false l σ)
    else if j ∈ r.leafSet then nodeStep G g isRoot l r (recursiveUpdate G g j false r σ)
    else σ

/-- `UpdateCounters(w, X)` (lines 42-47) for the leaf `w` of the species `j` in the gene tree `G`
(index `g`): `(w_A, w_B, w_C) ← (0, 0, 0)`, `w_X ← e^{-l(e)}` for the parent branch `e` of the leaf,
then `RecursiveUpdate(the parent of w)`. The leaf is colored `X`; one call and one node visited are
counted. The returned `Q` is the field `Q` of the result. -/
def updateCounters (G : GeneTreeData X) (g : Fin k) (j : X) (x : Color) (σ : State X k) :
    State X k :=
  let c := σ.ctr g {j}
  let σ₁ : State X k :=
    { σ with
      ctr := Function.update σ.ctr g (Function.update (σ.ctr g) {j}
        { c with one := fun t => if t = x then Real.exp (-G.len {j}) else 0 })
      color := Function.update σ.color g (Function.update (σ.color g) j (some x))
      calls := Function.update σ.calls g (σ.calls g + 1)
      visits := σ.visits + 1 }
  recursiveUpdate G g j true G.tree σ₁

/-- `ColorLeafSet(L*, X, T, 𝒢, W)` (lines 8-11): for each gene tree `G` (in the order of `Fin k`),
for each `j ∈ L* ∩ L_G`, `W[T] ← UpdateCounters(leaf of j in G, X)`. `T = none` stands for the
calls with `T = ∅`, which record nothing. -/
def colorLeafSet (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) : State X k :=
  (List.finRange k).foldl (fun σ g =>
    (L ∩ (𝒢 g).leafSet).toList.foldl (fun σ j =>
      let σ' := updateCounters (𝒢 g) g j x σ
      match T with
      | some t => { σ' with W := Function.update σ'.W t (some σ'.Q) }
      | none => σ') σ) σ

end Procedures

/-! ### The non-recursive definitions of the counters (Table S1) -/

section Definitions

variable [DecidableEq X]

/-- `L_w^X`: the leaves in `U` colored `x`. -/
def coloredIn (col : X → Option Color) (U : Finset X) (x : Color) : Finset X :=
  U.filter fun i => col i = some x

/-- The pairs `{i, j}` of leaves in `U` with `i` colored `x` and `j` colored `y` (for `x = y`, the
unordered pairs of distinct leaves colored `x`). -/
def colorPairs (col : X → Option Color) (U : Finset X) (x y : Color) : Finset (Finset X) :=
  (U.powersetCard 2).filter fun P => ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ col i = some x ∧ col j = some y

namespace GeneTreeData

variable (G : GeneTreeData X)

/-- `l(P_{m(S), p})` for `S ⊆ U`: the total length of the edges from the most recent common ancestor
of `S` up to and including the edge above `U` (`p` the parent of the node `U`). -/
def lenAbove (S U : Finset X) : ℝ :=
  ∑ V ∈ G.edges.filter (fun V => S ⊆ V ∧ V ⊆ U), G.len V

/-- `∏_{ê ∈ P_{m(S), p}} (1 - s(ê)) = 1 - s(P_{m(S), p})`, over the same edges as `lenAbove`. -/
def suppProdAbove (S U : Finset X) : ℝ :=
  ∏ V ∈ G.edges.filter (fun V => S ⊆ V ∧ V ⊆ U), (1 - G.supp V)

/-- `1 - s(P_{m(P), m(P ∪ {k})})`: the product of `1 - s` over the edges containing `P` but not `k`,
those between the most recent common ancestor of `P` and that of `P ∪ {k}`. -/
def suppProdBetween (P : Finset X) (k : X) : ℝ :=
  ∏ V ∈ G.edges.filter (fun V => P ⊆ V ∧ k ∉ V), (1 - G.supp V)

/-- `U` is the cluster of the most recent common ancestor of `S`: the least cluster containing
`S`. -/
def IsMRCA (U S : Finset X) : Prop :=
  U ∈ G.tree.clusters ∧ S ⊆ U ∧ ∀ V ∈ G.tree.clusters, S ⊆ V → U ⊆ V

end GeneTreeData

/-- The quartet tree `s` has a cherry of two leaves colored `x` and a cherry with one leaf colored
`x + 1` and one colored `x + 2`. -/
def IsColoredQuartet (col : X → Option Color) (x : Color) (s : QuartetTree X) : Prop :=
  ∃ P ∈ s.val, (∀ a ∈ P, col a = some x) ∧ (∃ b ∈ s.taxa \ P, col b = some (x + 1)) ∧
    ∃ c ∈ s.taxa \ P, col c = some (x + 2)

variable (G : GeneTreeData X) (col : X → Option Color)

/-- Table S1, `w_X`: `Σ_i e^{-l(P_{i,p})}` over the leaves `i` under `w` colored `X`. -/
def counterOne (U : Finset X) (x : Color) : ℝ :=
  ∑ i ∈ coloredIn col U x, Real.exp (-G.lenAbove {i} U)

/-- Table S1, `w⁺_{XY}`: `Σ_{i,j} e^{-l(P_{i,j})}` over the leaves `i` colored `X` and `j` colored
`Y` under `w`. -/
def counterPlus (U : Finset X) (x y : Color) : ℝ :=
  ∑ P ∈ colorPairs col U x y, Real.exp (-G.pairLength P)

/-- Table S1, `w⁻_{XY}`: `Σ_{i,j} e^{-l(P_{i,j})} (1 - s(P_{m(i,j), p}))`. -/
def counterMinus (U : Finset X) (x y : Color) : ℝ :=
  ∑ P ∈ colorPairs col U x y, Real.exp (-G.pairLength P) * G.suppProdAbove P U

/-- Table S1, `w_{XY|Z}`: `Σ_{i,j,k} e^{-l(P_{i,j}) - l(P_{k,p})} s(P_{m(i,j), m(i,k)})` over the
leaves `i` colored `X`, `j` colored `Y`, `k` colored `Z` under `w` with `m(i, j)` strictly under
`m(i, k)`. -/
def counterThree (U : Finset X) (x y z : Color) : ℝ :=
  ∑ P ∈ colorPairs col U x y,
    ∑ k ∈ (coloredIn col U z).filter (fun k => ∃ V ∈ G.tree.clusters, P ⊆ V ∧ k ∉ V),
      Real.exp (-(G.pairLength P + G.lenAbove {k} U)) * (1 - G.suppProdBetween P k)

/-- Table S1, `w_{XX|YZ}`: `Σ_{h,i,j,k} w_G(hi|jk)` (the hybrid weight) over the leaves `h, i`
colored `X`, `j` colored `Y`, `k` colored `Z` with most recent common ancestor `w`. -/
def counterFour [Fintype X] (U : Finset X) (x : Color) : ℝ :=
  ∑ s, if IsColoredQuartet col x s ∧ G.IsMRCA U s.taxa then G.weightHybrid s else 0

/-- Table S1, `Q` for one gene tree: `Σ_{h,i,j,k} w_G(hi|jk)` over the leaves of `G` with `h, i` of
one color and `i, j, k` of three different colors. -/
def counterQ [Fintype X] : ℝ :=
  ∑ x : Color, ∑ s, if IsColoredQuartet col x s then G.weightHybrid s else 0

end Definitions

namespace AlgorithmS1

open GeneTreeClusters

section Helpers

variable [DecidableEq X]

omit [DecidableEq X] in
/-- Membership in `L_w^X`. -/
theorem mem_coloredIn {col : X → Option Color} {U : Finset X} {x : Color} {i : X} :
    i ∈ coloredIn col U x ↔ i ∈ U ∧ col i = some x := mem_filter

/-- The leaves colored `x` below a node are those below its two children. -/
theorem coloredIn_union (col : X → Option Color) (L R : Finset X) (x : Color) :
    coloredIn col (L ∪ R) x = coloredIn col L x ∪ coloredIn col R x := filter_union _ _ _

omit [DecidableEq X] in
/-- Leaves below disjoint sets of leaves form disjoint sets. -/
theorem disjoint_coloredIn {col : X → Option Color} {L R : Finset X} (h : Disjoint L R)
    (x y : Color) : Disjoint (coloredIn col L x) (coloredIn col R y) :=
  disjoint_filter_filter h

/-- Membership in the pairs of leaves colored `x` and `y`. -/
theorem mem_colorPairs {col : X → Option Color} {U : Finset X} {x y : Color} {P : Finset X} :
    P ∈ colorPairs col U x y ↔ P ⊆ U ∧ P.card = 2 ∧
      ∃ i ∈ P, ∃ j ∈ P, i ≠ j ∧ col i = some x ∧ col j = some y := by
  simp [colorPairs, mem_filter, mem_powersetCard, and_assoc]

/-- The pairs of leaves of one color `x` are the two-element sets of leaves colored `x`. -/
theorem colorPairs_self (col : X → Option Color) (U : Finset X) (x : Color) :
    colorPairs col U x x = (coloredIn col U x).powersetCard 2 := by
  ext P
  rw [mem_colorPairs, mem_powersetCard]
  constructor
  · rintro ⟨hPU, hP2, i, hi, j, hj, hij, hci, hcj⟩
    refine ⟨fun a ha => mem_coloredIn.2 ⟨hPU ha, ?_⟩, hP2⟩
    have hP : P = {i, j} := (eq_of_subset_of_card_le
      (insert_subset hi (singleton_subset_iff.2 hj)) (by rw [hP2, card_pair hij])).symm
    rw [hP, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hci
    · exact hcj
  · rintro ⟨hP, hP2⟩
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hP2
    have hi := mem_coloredIn.1 (hP (mem_insert_self i _))
    have hj := mem_coloredIn.1 (hP (mem_insert_of_mem (mem_singleton_self j)))
    exact ⟨insert_subset hi.1 (singleton_subset_iff.2 hj.1), hP2, i, mem_insert_self i _, j,
      mem_insert_of_mem (mem_singleton_self j), hij, hi.2, hj.2⟩

/-- For two colors `x ≠ y`, a sum over the pairs of a leaf colored `x` and a leaf colored `y` is a
double sum over the leaves. -/
theorem sum_colorPairs_of_ne (col : X → Option Color) (U : Finset X) {x y : Color} (hxy : x ≠ y)
    (F : Finset X → ℝ) :
    ∑ P ∈ colorPairs col U x y, F P =
      ∑ i ∈ coloredIn col U x, ∑ j ∈ coloredIn col U y, F {i, j} := by
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ hij
    rw [mem_product, mem_coloredIn, mem_coloredIn] at hij
    have hne : i ≠ j := fun e => hxy (Option.some.inj (hij.1.2.symm.trans (e ▸ hij.2.2)))
    exact mem_colorPairs.2 ⟨insert_subset hij.1.1 (singleton_subset_iff.2 hij.2.1),
      card_pair hne, i, mem_insert_self i _, j, mem_insert_of_mem (mem_singleton_self j), hne,
      hij.1.2, hij.2.2⟩
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' e
    simp only [mem_product, mem_coloredIn] at hij hij'
    have hi : i ∈ ({i', j'} : Finset X) := e ▸ mem_insert_self i _
    have hj : j ∈ ({i', j'} : Finset X) := e ▸ mem_insert_of_mem (mem_singleton_self j)
    simp only [mem_insert, mem_singleton] at hi hj
    have hxy' : ∀ a, col a = some x → col a = some y → False :=
      fun a ha hb => hxy (Option.some.inj (ha.symm.trans hb))
    rcases hi with rfl | rfl
    · rcases hj with rfl | rfl
      · exact absurd hij.2.2 (fun hb => hxy' _ hij.1.2 hb)
      · rfl
    · exact absurd hij'.2.2 (fun hb => hxy' _ hij.1.2 hb)
  · intro P hP
    obtain ⟨hPU, hP2, i, hi, j, hj, hij, hci, hcj⟩ := mem_colorPairs.1 hP
    have hP' : P = {i, j} := (eq_of_subset_of_card_le
      (insert_subset hi (singleton_subset_iff.2 hj)) (by rw [hP2, card_pair hij])).symm
    exact ⟨(i, j), mem_product.2 ⟨mem_coloredIn.2 ⟨hPU hi, hci⟩, mem_coloredIn.2 ⟨hPU hj, hcj⟩⟩,
      hP'.symm⟩

/-- The pairs of leaves of one color below a node: those below the left child, those below the
right child, and those with one leaf below each. -/
theorem sum_colorPairs_union_self (col : X → Option Color) {L R : Finset X} (hLR : Disjoint L R)
    (x : Color) (F : Finset X → ℝ) :
    ∑ P ∈ colorPairs col (L ∪ R) x x, F P =
      ∑ P ∈ colorPairs col L x x, F P + ∑ P ∈ colorPairs col R x x, F P +
        ∑ i ∈ coloredIn col L x, ∑ j ∈ coloredIn col R x, F {i, j} := by
  rw [colorPairs_self, colorPairs_self, colorPairs_self, coloredIn_union]
  exact sum_powersetCard_two_union (disjoint_coloredIn hLR x x) F

/-- The pairs of a leaf colored `x` and a leaf colored `y ≠ x` below a node: those below the left
child, those below the right child, and those with one leaf below each. -/
theorem sum_colorPairs_union_of_ne (col : X → Option Color) {L R : Finset X} (hLR : Disjoint L R)
    {x y : Color} (hxy : x ≠ y) (F : Finset X → ℝ) :
    ∑ P ∈ colorPairs col (L ∪ R) x y, F P =
      ∑ P ∈ colorPairs col L x y, F P + ∑ P ∈ colorPairs col R x y, F P +
        ∑ i ∈ coloredIn col L x, ∑ j ∈ coloredIn col R y, F {i, j} +
        ∑ i ∈ coloredIn col L y, ∑ j ∈ coloredIn col R x, F {i, j} := by
  rw [sum_colorPairs_of_ne _ _ hxy, sum_colorPairs_of_ne _ _ hxy, sum_colorPairs_of_ne _ _ hxy,
    coloredIn_union, coloredIn_union, sum_union (disjoint_coloredIn hLR x x)]
  simp_rw [sum_union (disjoint_coloredIn hLR y y), sum_add_distrib]
  rw [sum_comm (s := coloredIn col R x)]
  simp_rw [pair_comm _ (_ : X)]
  ring

/-- A pair of leaves below `U` lies in `U`. -/
theorem subset_of_mem_colorPairs {col : X → Option Color} {U : Finset X} {x y : Color}
    {P : Finset X} (hP : P ∈ colorPairs col U x y) : P ⊆ U :=
  (mem_colorPairs.1 hP).1

/-- A pair of leaves has two elements. -/
theorem card_of_mem_colorPairs {col : X → Option Color} {U : Finset X} {x y : Color}
    {P : Finset X} (hP : P ∈ colorPairs col U x y) : P.card = 2 :=
  (mem_colorPairs.1 hP).2.1

/-- A pair of leaves is nonempty. -/
theorem nonempty_of_mem_colorPairs {col : X → Option Color} {U : Finset X} {x y : Color}
    {P : Finset X} (hP : P ∈ colorPairs col U x y) : P.Nonempty :=
  card_pos.1 (by rw [card_of_mem_colorPairs hP]; norm_num)

/-- A leaf of a pair of leaves colored `x` and `y` is colored `x` or `y`. -/
theorem color_of_mem_colorPairs {col : X → Option Color} {U : Finset X} {x y : Color}
    {P : Finset X} (hP : P ∈ colorPairs col U x y) {a : X} (ha : a ∈ P) :
    col a = some x ∨ col a = some y := by
  obtain ⟨-, hP2, i, hi, j, hj, hij, hci, hcj⟩ := mem_colorPairs.1 hP
  have hP' : P = {i, j} := (eq_of_subset_of_card_le
    (insert_subset hi (singleton_subset_iff.2 hj)) (by rw [hP2, card_pair hij])).symm
  rw [hP', mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact Or.inl hci
  · exact Or.inr hcj

end Helpers

/-! ### The edges around a node -/

section Geometry

variable [DecidableEq X] {G : GeneTreeData X} {L R : Finset X}

/-- The edges from a nonempty `S ⊆ L` up to the node `L ∪ R` (an edge): those up to `L`, and
`L ∪ R`. -/
theorem filter_edges_union_left (h : IsChildPair G L R) (he : L ∪ R ∈ G.edges) {S : Finset X}
    (hS : S.Nonempty) (hSL : S ⊆ L) :
    G.edges.filter (fun V => S ⊆ V ∧ V ⊆ L ∪ R) =
      insert (L ∪ R) (G.edges.filter (fun V => S ⊆ V ∧ V ⊆ L)) := by
  ext V
  simp only [mem_filter, mem_insert]
  constructor
  · rintro ⟨hV, hSV, hVU⟩
    obtain ⟨s, hs⟩ := hS
    by_cases hU : L ∪ R ⊆ V
    · exact Or.inl (subset_antisymm hVU hU)
    · exact Or.inr ⟨hV, hSV,
        h.subset_left (mem_clusters_of_mem_edges hV) (hSV hs) (hSL hs) hU⟩
  · rintro (rfl | ⟨hV, hSV, hVL⟩)
    · exact ⟨he, hSL.trans subset_union_left, subset_rfl⟩
    · exact ⟨hV, hSV, hVL.trans subset_union_left⟩

/-- The node `L ∪ R` is not an edge below its left child. -/
theorem union_notMem_filter_left (h : IsChildPair G L R) (S : Finset X) :
    L ∪ R ∉ G.edges.filter (fun V => S ⊆ V ∧ V ⊆ L) :=
  fun hm => h.not_union_subset_left (mem_filter.1 hm).2.2

/-- `l(P_{S, p}) = l(P_{S, w}) + l(e)` for `S` below the left child of `w`. -/
theorem lenAbove_union_left (h : IsChildPair G L R) (he : L ∪ R ∈ G.edges) {S : Finset X}
    (hS : S.Nonempty) (hSL : S ⊆ L) :
    G.lenAbove S (L ∪ R) = G.lenAbove S L + G.len (L ∪ R) := by
  rw [GeneTreeData.lenAbove, filter_edges_union_left h he hS hSL,
    sum_insert (union_notMem_filter_left h S), add_comm]
  rfl

/-- `l(P_{S, p}) = l(P_{S, w}) + l(e)` for `S` below the right child of `w`. -/
theorem lenAbove_union_right (h : IsChildPair G L R) (he : L ∪ R ∈ G.edges) {S : Finset X}
    (hS : S.Nonempty) (hSR : S ⊆ R) :
    G.lenAbove S (L ∪ R) = G.lenAbove S R + G.len (L ∪ R) := by
  rw [union_comm] at he ⊢
  exact lenAbove_union_left h.symm he hS hSR

/-- `1 - s(P_{S, p}) = (1 - s(P_{S, w}))(1 - s(e))` for `S` below the left child of `w`. -/
theorem suppProdAbove_union_left (h : IsChildPair G L R) (he : L ∪ R ∈ G.edges) {S : Finset X}
    (hS : S.Nonempty) (hSL : S ⊆ L) :
    G.suppProdAbove S (L ∪ R) = G.suppProdAbove S L * (1 - G.supp (L ∪ R)) := by
  rw [GeneTreeData.suppProdAbove, filter_edges_union_left h he hS hSL,
    prod_insert (union_notMem_filter_left h S), mul_comm]
  rfl

/-- `1 - s(P_{S, p}) = (1 - s(P_{S, w}))(1 - s(e))` for `S` below the right child of `w`. -/
theorem suppProdAbove_union_right (h : IsChildPair G L R) (he : L ∪ R ∈ G.edges) {S : Finset X}
    (hS : S.Nonempty) (hSR : S ⊆ R) :
    G.suppProdAbove S (L ∪ R) = G.suppProdAbove S R * (1 - G.supp (L ∪ R)) := by
  rw [union_comm] at he ⊢
  exact suppProdAbove_union_left h.symm he hS hSR

/-- A set meets `{i, j}` in one element when it contains exactly one of `i ≠ j`. -/
theorem card_inter_pair_eq_one {C : Finset X} {i j : X} (hij : i ≠ j) :
    (C ∩ {i, j}).card = 1 ↔ (i ∈ C ∧ j ∉ C) ∨ (j ∈ C ∧ i ∉ C) := by
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C <;>
    simp [inter_insert_of_mem, inter_insert_of_notMem, inter_singleton_of_notMem, hi, hj, hij]

/-- The edges on the path between a leaf `i` below the left child and a leaf `j` below the right
child of a node: those up to the left child above `i` and those up to the right child above `j`. -/
theorem filter_edges_cross (h : IsChildPair G L R) {i j : X} (hi : i ∈ L) (hj : j ∈ R) :
    G.edges.filter (fun C => (C ∩ {i, j}).card = 1) =
      G.edges.filter (fun V => {i} ⊆ V ∧ V ⊆ L) ∪ G.edges.filter (fun V => {j} ⊆ V ∧ V ⊆ R) := by
  have hij : i ≠ j := fun e => disjoint_left.1 h.disjoint hi (e ▸ hj)
  ext C
  simp only [mem_filter, mem_union, card_inter_pair_eq_one hij, singleton_subset_iff]
  constructor
  · rintro ⟨hC, (⟨hiC, hjC⟩ | ⟨hjC, hiC⟩)⟩
    · exact Or.inl ⟨hC, hiC, h.subset_left (mem_clusters_of_mem_edges hC) hiC hi
        (fun hU => hjC (hU (mem_union_right _ hj)))⟩
    · exact Or.inr ⟨hC, hjC, h.symm.subset_left (mem_clusters_of_mem_edges hC) hjC hj
        (fun hU => hiC (hU (mem_union_right _ hi)))⟩
  · rintro (⟨hC, hiC, hCL⟩ | ⟨hC, hjC, hCR⟩)
    · exact ⟨hC, Or.inl ⟨hiC, fun hjC => disjoint_left.1 h.disjoint (hCL hjC) hj⟩⟩
    · exact ⟨hC, Or.inr ⟨hjC, fun hiC => disjoint_left.1 h.disjoint hi (hCR hiC)⟩⟩

/-- `l(P_{i, j}) = l(P_{i, w}) + l(P_{j, w})` for leaves `i`, `j` below the two children of `w`. -/
theorem pairLength_cross (h : IsChildPair G L R) {i j : X} (hi : i ∈ L) (hj : j ∈ R) :
    G.pairLength {i, j} = G.lenAbove {i} L + G.lenAbove {j} R := by
  rw [GeneTreeData.pairLength, filter_edges_cross h hi hj, sum_union]
  · rfl
  · rw [disjoint_left]
    intro C h1 h2
    simp only [mem_filter, singleton_subset_iff] at h1 h2
    exact disjoint_left.1 h.disjoint (h1.2.2 h1.2.1) (h2.2.2 h1.2.1)

/-- `1 - s(P_{m(i, j), p}) = 1 - s(e)` for leaves `i`, `j` below the two children of `w`. -/
theorem suppProdAbove_cross (h : IsChildPair G L R) (he : L ∪ R ∈ G.edges) {i j : X}
    (hi : i ∈ L) (hj : j ∈ R) : G.suppProdAbove {i, j} (L ∪ R) = 1 - G.supp (L ∪ R) := by
  have hf : G.edges.filter (fun V => {i, j} ⊆ V ∧ V ⊆ L ∪ R) = {L ∪ R} := by
    ext V
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hV, hijV, hVU⟩
      exact subset_antisymm hVU (h.union_subset_of_mem (mem_clusters_of_mem_edges hV)
        (hijV (mem_insert_self _ _)) hi (hijV (mem_insert_of_mem (mem_singleton_self _))) hj)
    · rintro rfl
      exact ⟨he, insert_subset (mem_union_left _ hi) (singleton_subset_iff.2
        (mem_union_right _ hj)), subset_rfl⟩
  rw [GeneTreeData.suppProdAbove, hf, prod_singleton]

/-- No cluster contains leaves `i`, `j` below the two children of `w` but not a leaf `k` below
`w`. -/
theorem not_exists_sep_cross (h : IsChildPair G L R) {i j : X} (hi : i ∈ L) (hj : j ∈ R) {k : X}
    (hk : k ∈ L ∪ R) : ¬ ∃ V ∈ G.tree.clusters, {i, j} ⊆ V ∧ k ∉ V := by
  rintro ⟨V, hV, hijV, hkV⟩
  exact hkV (h.union_subset_of_mem hV (hijV (mem_insert_self _ _)) hi
    (hijV (mem_insert_of_mem (mem_singleton_self _))) hj hk)

/-- The left child separates a set below it from a leaf below the right child. -/
theorem exists_sep_of_right (h : IsChildPair G L R) {P : Finset X} (hPL : P ⊆ L) {k : X}
    (hk : k ∈ R) : ∃ V ∈ G.tree.clusters, P ⊆ V ∧ k ∉ V :=
  ⟨L, mem_clusters_of_mem_edges h.left_mem, hPL, fun hkL => disjoint_left.1 h.disjoint hkL hk⟩

/-- `s(P_{m(P), m(P ∪ {k})}) = s(P_{m(P), w})` for `P` below the left child and `k` below the right
child of `w`. -/
theorem suppProdBetween_of_right (h : IsChildPair G L R) {P : Finset X} (hP : P.Nonempty)
    (hPL : P ⊆ L) {k : X} (hk : k ∈ R) : G.suppProdBetween P k = G.suppProdAbove P L := by
  have hf : G.edges.filter (fun V => P ⊆ V ∧ k ∉ V) =
      G.edges.filter (fun V => P ⊆ V ∧ V ⊆ L) := by
    ext V
    simp only [mem_filter]
    constructor
    · rintro ⟨hV, hPV, hkV⟩
      obtain ⟨p, hp⟩ := hP
      exact ⟨hV, hPV, h.subset_left (mem_clusters_of_mem_edges hV) (hPV hp) (hPL hp)
        (fun hU => hkV (hU (mem_union_right _ hk)))⟩
    · rintro ⟨hV, hPV, hVL⟩
      exact ⟨hV, hPV, fun hkV => disjoint_left.1 h.disjoint (hVL hkV) hk⟩
  rw [GeneTreeData.suppProdBetween, GeneTreeData.suppProdAbove, hf]

end Geometry

section ThreeHelpers

variable [DecidableEq X] {G : GeneTreeData X} (col : X → Option Color)

/-- The inner sum of `w_{XY|Z}` at the node `L ∪ R` for a pair `P` below the left child: the leaves
`k` below the left child give `u_{XY|Z}`'s inner sum times `e^{-l(e)}`, and those below the right
child give `e^{-l(P)} s(P_{m(P), u}) v_Z e^{-l(e)}`. -/
theorem counterThree_inner_left {L R : Finset X} (h : IsChildPair G L R) (he : L ∪ R ∈ G.edges)
    {P : Finset X} (hP : P.Nonempty) (hPL : P ⊆ L) (z : Color) :
    ∑ k ∈ (coloredIn col (L ∪ R) z).filter (fun k => ∃ V ∈ G.tree.clusters, P ⊆ V ∧ k ∉ V),
      Real.exp (-(G.pairLength P + G.lenAbove {k} (L ∪ R))) * (1 - G.suppProdBetween P k) =
    (∑ k ∈ (coloredIn col L z).filter (fun k => ∃ V ∈ G.tree.clusters, P ⊆ V ∧ k ∉ V),
      Real.exp (-(G.pairLength P + G.lenAbove {k} L)) * (1 - G.suppProdBetween P k)) *
        Real.exp (-G.len (L ∪ R)) +
    Real.exp (-G.pairLength P) * (1 - G.suppProdAbove P L) *
      (counterOne G col R z * Real.exp (-G.len (L ∪ R))) := by
  rw [coloredIn_union, filter_union,
    sum_union (disjoint_filter_filter (disjoint_coloredIn h.disjoint z z)), sum_mul]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have hkL := (mem_coloredIn.1 (mem_filter.1 hk).1).1
    rw [lenAbove_union_left h he (singleton_nonempty k) (singleton_subset_iff.2 hkL), ← add_assoc,
      neg_add, Real.exp_add]
    ring
  · rw [filter_true_of_mem (fun k hk => exists_sep_of_right h hPL (mem_coloredIn.1 hk).1),
      counterOne, sum_mul, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkR := (mem_coloredIn.1 hk).1
    rw [lenAbove_union_right h he (singleton_nonempty k) (singleton_subset_iff.2 hkR),
      suppProdBetween_of_right h hP hPL hkR, neg_add, neg_add, Real.exp_add, Real.exp_add]
    ring

/-- The inner sum of `w_{XY|Z}` at the node `L ∪ R` for a pair `P` below the right child. -/
theorem counterThree_inner_right {L R : Finset X} (h : IsChildPair G L R) (he : L ∪ R ∈ G.edges)
    {P : Finset X} (hP : P.Nonempty) (hPR : P ⊆ R) (z : Color) :
    ∑ k ∈ (coloredIn col (L ∪ R) z).filter (fun k => ∃ V ∈ G.tree.clusters, P ⊆ V ∧ k ∉ V),
      Real.exp (-(G.pairLength P + G.lenAbove {k} (L ∪ R))) * (1 - G.suppProdBetween P k) =
    (∑ k ∈ (coloredIn col R z).filter (fun k => ∃ V ∈ G.tree.clusters, P ⊆ V ∧ k ∉ V),
      Real.exp (-(G.pairLength P + G.lenAbove {k} R)) * (1 - G.suppProdBetween P k)) *
        Real.exp (-G.len (L ∪ R)) +
    Real.exp (-G.pairLength P) * (1 - G.suppProdAbove P R) *
      (counterOne G col L z * Real.exp (-G.len (L ∪ R))) := by
  have := counterThree_inner_left col h.symm (union_comm L R ▸ he) hP hPR z
  rw [union_comm R L] at this
  exact this

/-- The inner sum of `w_{XY|Z}` at the node `L ∪ R` for a pair with one leaf below each child is
empty. -/
theorem counterThree_inner_cross {L R : Finset X} (h : IsChildPair G L R) {i j : X} (hi : i ∈ L)
    (hj : j ∈ R) (z : Color) :
    (coloredIn col (L ∪ R) z).filter (fun k => ∃ V ∈ G.tree.clusters, {i, j} ⊆ V ∧ k ∉ V) = ∅ :=
  filter_false_of_mem fun _ hk => not_exists_sep_cross h hi hj (mem_coloredIn.1 hk).1

/-- The pairs with one leaf below each child contribute nothing to `w_{XY|Z}` at the node. -/
theorem sum_counterThree_cross {L R : Finset X} (h : IsChildPair G L R) (a b z : Color)
    (f : Finset X → X → ℝ) :
    ∑ i ∈ coloredIn col L a, ∑ j ∈ coloredIn col R b,
      ∑ k ∈ (coloredIn col (L ∪ R) z).filter
        (fun k => ∃ V ∈ G.tree.clusters, {i, j} ⊆ V ∧ k ∉ V), f {i, j} k = 0 :=
  sum_eq_zero fun i hi => sum_eq_zero fun j hj => by
    rw [counterThree_inner_cross col h (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1 z, sum_empty]

/-- `u⁺_{XY} - u⁻_{XY} = Σ_{i,j} e^{-l(P_{i,j})} s(P_{m(i,j), u})`. -/
theorem counterPlus_sub_counterMinus (U : Finset X) (x y : Color) :
    counterPlus G col U x y - counterMinus G col U x y =
      ∑ P ∈ colorPairs col U x y, Real.exp (-G.pairLength P) * (1 - G.suppProdAbove P U) := by
  simp only [counterPlus, counterMinus, ← sum_sub_distrib, mul_sub, mul_one]

/-- A leaf carries no pair of leaves. -/
theorem colorPairs_singleton (j : X) (x y : Color) : colorPairs col {j} x y = ∅ := by
  rw [colorPairs, powersetCard_eq_empty.2 (by rw [card_singleton]; norm_num), filter_empty]

end ThreeHelpers

/-! ### Quartets as pairs of cherries -/

section Pairs

variable [DecidableEq X] (G : GeneTreeData X)

/-- The hybrid weight `w_G(P|Q)` of the quartet tree with cherries `P` and `Q`, in terms of the two
cherries. -/
def pairWeight (P Q : Finset X) : ℝ :=
  (1 - ∏ C ∈ G.edges.filter (fun C => C ∩ (P ∪ Q) = P ∨ C ∩ (P ∪ Q) = Q), (1 - G.supp C)) *
    Real.exp (-(G.pairLength P + G.pairLength Q)) *
    (if P ∪ Q ⊆ G.leafSet ∧ ∃ C ∈ G.tree.clusters, (C ∩ (P ∪ Q) = P ∨ C ∩ (P ∪ Q) = Q)
      then 1 else 0)

/-- The term of the quartet tree `P|Q` in `w_{XX|YZ}` at the node `U`: its weight when `U` is the
most recent common ancestor of its taxa. -/
def fourTerm (U P Q : Finset X) : ℝ := if G.IsMRCA U (P ∪ Q) then pairWeight G P Q else 0

variable {G}

/-- `pairWeight` is symmetric in the two cherries. -/
theorem pairWeight_comm (P Q : Finset X) : pairWeight G P Q = pairWeight G Q P := by
  have : ∀ C : Finset X, (C ∩ (P ∪ Q) = Q ∨ C ∩ (P ∪ Q) = P) ↔
      (C ∩ (P ∪ Q) = P ∨ C ∩ (P ∪ Q) = Q) := fun _ => or_comm
  simp only [pairWeight, union_comm Q P, this, add_comm (G.pairLength Q)]

/-- `fourTerm` is symmetric in the two cherries. -/
theorem fourTerm_comm (U P Q : Finset X) : fourTerm G U P Q = fourTerm G U Q P := by
  rw [fourTerm, fourTerm, union_comm, pairWeight_comm]

/-- The taxa of the quartet tree with cherries `P`, `Q` are `P ∪ Q`. -/
theorem QuartetTree.taxa_of_val_eq {s : QuartetTree X} {P Q : Finset X} (hs : s.val = {P, Q}) :
    s.taxa = P ∪ Q := by
  rw [QuartetTree.taxa, hs, sup_insert, sup_singleton]
  rfl

/-- The hybrid weight of the quartet tree with cherries `P`, `Q` is `pairWeight G P Q`. -/
theorem weightHybrid_eq_pairWeight {s : QuartetTree X} {P Q : Finset X} (hs : s.val = {P, Q})
    (hPQ : P ≠ Q) : G.weightHybrid s = pairWeight G P Q := by
  simp only [GeneTreeData.weightHybrid, GeneTreeData.quartetSupportValue,
    GeneTreeData.anchorPath, GeneTreeData.cherryLength, GeneTreeData.delta,
    GeneTreeData.Displays, QuartetTree.taxa_of_val_eq hs, hs, mem_insert, mem_singleton,
    sum_pair hPQ, pairWeight]

/-- `X ≠ X + 1` for the colors. -/
theorem Color.ne_add_one (x : Color) : x ≠ x + 1 := by fin_cases x <;> decide

/-- `X ≠ X + 2` for the colors. -/
theorem Color.ne_add_two (x : Color) : x ≠ x + 2 := by fin_cases x <;> decide

/-- `X + 1 ≠ X + 2` for the colors. -/
theorem Color.add_one_ne_add_two (x : Color) : x + 1 ≠ x + 2 := by fin_cases x <;> decide

/-- `X + 1 + 1 = X + 2` for the colors. -/
theorem Color.add_one_add_one (x : Color) : x + 1 + 1 = x + 2 := by fin_cases x <;> decide

variable (col : X → Option Color)

/-- Two pairs of leaves, one colored `x, x` and one colored `x + 1, x + 2`, are disjoint. -/
theorem disjoint_of_mem_colorPairs {U : Finset X} {x : Color} {P Q : Finset X}
    (hP : P ∈ colorPairs col U x x) (hQ : Q ∈ colorPairs col U (x + 1) (x + 2)) : Disjoint P Q := by
  rw [disjoint_left]
  intro a haP haQ
  have h1 := color_of_mem_colorPairs hP haP
  rcases color_of_mem_colorPairs hQ haQ with h2 | h2 <;> rcases h1 with h1 | h1 <;>
    [exact Color.ne_add_one x (Option.some.inj (h1.symm.trans h2));
     exact Color.ne_add_one x (Option.some.inj (h1.symm.trans h2));
     exact Color.ne_add_two x (Option.some.inj (h1.symm.trans h2));
     exact Color.ne_add_two x (Option.some.inj (h1.symm.trans h2))]

/-- Two disjoint pairs are the cherries of a quartet tree. -/
theorem isQuartetTree_pair {P Q : Finset X} (hP : P.card = 2) (hQ : Q.card = 2)
    (hPQ : Disjoint P Q) : IsQuartetTree ({P, Q} : Finset (Finset X)) := by
  have hne : P ≠ Q := by
    rintro rfl
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < P.card)
    exact disjoint_left.1 hPQ ha ha
  refine ⟨card_pair hne, ?_, ?_⟩
  · intro B hB
    rw [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact hP
    · exact hQ
  · intro B hB C hC hBC
    rw [mem_insert, mem_singleton] at hB hC
    rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
    · exact absurd rfl hBC
    · exact hPQ
    · exact hPQ.symm
    · exact absurd rfl hBC

/-- `w_{XX|YZ}` as a sum over the pairs `P` of leaves colored `X` and `Q` of leaves colored `Y`, `Z`
below the node. -/
theorem counterFour_eq_sum_pairs [Fintype X] (G : GeneTreeData X) (U : Finset X) (x : Color) :
    counterFour G col U x = ∑ P ∈ colorPairs col U x x, ∑ Q ∈ colorPairs col U (x + 1) (x + 2),
      fourTerm G U P Q := by
  have step : counterFour G col U x = ∑ s ∈ univ.filter
      (fun s : QuartetTree X => IsColoredQuartet col x s ∧ s.taxa ⊆ U),
      (if G.IsMRCA U s.taxa then G.weightHybrid s else 0) := by
    rw [counterFour, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hc : IsColoredQuartet col x s
    · by_cases hm : G.IsMRCA U s.taxa
      · simp only [hc, hm, hm.2.1, and_self, ite_true]
      · simp only [hc, hm, and_false, ite_false, true_and]
        split_ifs <;> rfl
    · simp only [hc, false_and, ite_false]
  rw [step, ← sum_product']
  symm
  refine sum_bij (fun p hp => ⟨{p.1, p.2}, isQuartetTree_pair
    (card_of_mem_colorPairs (mem_product.1 hp).1) (card_of_mem_colorPairs (mem_product.1 hp).2)
    (disjoint_of_mem_colorPairs col (mem_product.1 hp).1 (mem_product.1 hp).2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨P, Q⟩ hp
    obtain ⟨hP, hQ⟩ := mem_product.1 hp
    have hd := disjoint_of_mem_colorPairs col hP hQ
    obtain ⟨hQU, -, j, hj, k, hk, -, hcj, hck⟩ := mem_colorPairs.1 hQ
    rw [mem_filter]
    refine ⟨mem_univ _, ⟨P, mem_insert_self _ _, fun a ha => ?_, ⟨j, ?_, hcj⟩, ⟨k, ?_, hck⟩⟩, ?_⟩
    · rcases color_of_mem_colorPairs hP ha with h | h <;> exact h
    · rw [QuartetTree.taxa_of_val_eq rfl, mem_sdiff]
      exact ⟨mem_union_right _ hj, disjoint_right.1 hd hj⟩
    · rw [QuartetTree.taxa_of_val_eq rfl, mem_sdiff]
      exact ⟨mem_union_right _ hk, disjoint_right.1 hd hk⟩
    · rw [QuartetTree.taxa_of_val_eq rfl]
      exact union_subset (subset_of_mem_colorPairs hP) hQU
  · rintro ⟨P, Q⟩ hp ⟨P', Q'⟩ hp' e
    obtain ⟨hP, hQ⟩ := mem_product.1 hp
    obtain ⟨hP', hQ'⟩ := mem_product.1 hp'
    have e' : ({P, Q} : Finset (Finset X)) = {P', Q'} := congrArg Subtype.val e
    have h1 : P ∈ ({P', Q'} : Finset (Finset X)) := e' ▸ mem_insert_self _ _
    have h2 : Q ∈ ({P', Q'} : Finset (Finset X)) := e' ▸ mem_insert_of_mem (mem_singleton_self _)
    rw [mem_insert, mem_singleton] at h1 h2
    have hPQ' : P ≠ Q' := by
      rintro rfl
      obtain ⟨a, ha⟩ := nonempty_of_mem_colorPairs hP
      exact disjoint_left.1 (disjoint_of_mem_colorPairs col hP hQ') ha ha
    have hQP' : Q ≠ P' := by
      rintro rfl
      obtain ⟨a, ha⟩ := nonempty_of_mem_colorPairs hQ
      exact disjoint_left.1 (disjoint_of_mem_colorPairs col hP' hQ) ha ha
    rcases h1 with rfl | h1
    · rcases h2 with h2 | rfl
      · exact absurd h2 hQP'
      · rfl
    · exact absurd h1 hPQ'
  · intro s hs
    obtain ⟨-, ⟨P, hP, hPx, ⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩, hsU⟩ := mem_filter.1 hs
    have hPt := s.subset_taxa hP
    have hQ := s.sdiff_mem hP
    have hbc : b ≠ c := by
      rintro rfl
      exact Color.add_one_ne_add_two x (Option.some.inj (hcb.symm.trans hcc))
    refine ⟨(P, s.taxa \ P), mem_product.2 ⟨mem_colorPairs.2 ⟨hPt.trans hsU, s.card_of_mem hP, ?_⟩,
      mem_colorPairs.2 ⟨sdiff_subset.trans hsU, s.card_of_mem hQ, b, hb, c, hc, hbc, hcb, hcc⟩⟩,
      Subtype.ext (s.eq_pair_of_mem hP).symm⟩
    obtain ⟨i, j, hij, hPij⟩ := card_eq_two.1 (s.card_of_mem hP)
    refine ⟨i, ?_, j, ?_, hij, hPx i ?_, hPx j ?_⟩ <;> rw [hPij] <;> simp
  · rintro ⟨P, Q⟩ hp
    obtain ⟨hP, hQ⟩ := mem_product.1 hp
    have hne : P ≠ Q := by
      rintro rfl
      obtain ⟨a, ha⟩ := nonempty_of_mem_colorPairs hP
      exact disjoint_left.1 (disjoint_of_mem_colorPairs col hP hQ) ha ha
    rw [fourTerm, QuartetTree.taxa_of_val_eq (s := ⟨{P, Q}, _⟩) rfl,
      weightHybrid_eq_pairWeight (s := ⟨{P, Q}, _⟩) rfl hne]

end Pairs

/-! ### The quartets with most recent common ancestor a node -/

section Node

variable [DecidableEq X] {G : GeneTreeData X} {L R : Finset X}

/-- A set of leaves below a node with leaves below both children has the node as most recent common
ancestor. -/
theorem isMRCA_union (h : IsChildPair G L R) {S : Finset X} (hS : S ⊆ L ∪ R) {a b : X}
    (ha : a ∈ S) (haL : a ∈ L) (hb : b ∈ S) (hbR : b ∈ R) : G.IsMRCA (L ∪ R) S :=
  ⟨h.union_mem, hS, fun _ hV hSV => h.union_subset_of_mem hV (hSV ha) haL (hSV hb) hbR⟩

/-- A set of leaves below the left child does not have the node as most recent common ancestor. -/
theorem not_isMRCA_of_subset_left (h : IsChildPair G L R) {S : Finset X} (hS : S ⊆ L) :
    ¬ G.IsMRCA (L ∪ R) S :=
  fun hm => h.not_union_subset_left (hm.2.2 L (mem_clusters_of_mem_edges h.left_mem) hS)

/-- A set of leaves below the right child does not have the node as most recent common ancestor. -/
theorem not_isMRCA_of_subset_right (h : IsChildPair G L R) {S : Finset X} (hS : S ⊆ R) :
    ¬ G.IsMRCA (L ∪ R) S := by
  rw [union_comm]
  exact not_isMRCA_of_subset_left h.symm hS

/-- For disjoint `P`, `Q`, `C` meets `P ∪ Q` in `P` when it contains `P` and misses `Q`. -/
theorem inter_union_eq_left_iff {C P Q : Finset X} (hPQ : Disjoint P Q) :
    C ∩ (P ∪ Q) = P ↔ P ⊆ C ∧ Disjoint C Q := by
  constructor
  · intro e
    refine ⟨e ▸ inter_subset_left, disjoint_left.2 fun a haC haQ => ?_⟩
    have : a ∈ C ∩ (P ∪ Q) := mem_inter.2 ⟨haC, mem_union_right _ haQ⟩
    rw [e] at this
    exact disjoint_left.1 hPQ this haQ
  · rintro ⟨hPC, hCQ⟩
    ext a
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨haC, haP | haQ⟩
      · exact haP
      · exact absurd haQ (disjoint_left.1 hCQ haC)
    · intro haP
      exact ⟨hPC haP, Or.inl haP⟩

/-- The leaves below a node are leaves of the gene tree. -/
theorem union_subset_leafSet (h : IsChildPair G L R) : L ∪ R ⊆ G.leafSet :=
  GeneTree.subset_leafSet_of_mem_clusters h.union_mem

/-- The weight of a quartet tree `P|Q` with `P` below the left child and `Q` below the right child
of a node: `e^{-l(P)} e^{-l(Q)} (1 - (1 - s(P_{m(P), u}))(1 - s(P_{m(Q), v})))`. -/
theorem pairWeight_left_right (h : IsChildPair G L R) {P Q : Finset X} (hP : P.Nonempty)
    (hPL : P ⊆ L) (hQ : Q.Nonempty) (hQR : Q ⊆ R) :
    pairWeight G P Q = Real.exp (-G.pairLength P) * Real.exp (-G.pairLength Q) -
      (Real.exp (-G.pairLength P) * G.suppProdAbove P L) *
        (Real.exp (-G.pairLength Q) * G.suppProdAbove Q R) := by
  have hd : Disjoint P Q := h.disjoint.mono hPL hQR
  have key : ∀ {L R P Q : Finset X}, IsChildPair G L R → P.Nonempty → P ⊆ L → Q.Nonempty →
      Q ⊆ R → ∀ C ∈ G.tree.clusters, (C ∩ (P ∪ Q) = P ↔ P ⊆ C ∧ C ⊆ L) := by
    intro L R P Q h hP hPL hQ hQR C hC
    rw [inter_union_eq_left_iff (h.disjoint.mono hPL hQR)]
    constructor
    · rintro ⟨hPC, hCQ⟩
      obtain ⟨p, hp⟩ := hP
      obtain ⟨q, hq⟩ := hQ
      exact ⟨hPC, h.subset_left hC (hPC hp) (hPL hp)
        (fun hU => disjoint_left.1 hCQ (hU (mem_union_right _ (hQR hq))) hq)⟩
    · rintro ⟨hPC, hCL⟩
      exact ⟨hPC, h.disjoint.mono hCL hQR⟩
  have keyQ : ∀ C ∈ G.tree.clusters, (C ∩ (P ∪ Q) = Q ↔ Q ⊆ C ∧ C ⊆ R) := by
    intro C hC
    rw [union_comm]
    exact key h.symm hQ hQR hP hPL C hC
  have hf : G.edges.filter (fun C => C ∩ (P ∪ Q) = P ∨ C ∩ (P ∪ Q) = Q) =
      G.edges.filter (fun C => P ⊆ C ∧ C ⊆ L) ∪ G.edges.filter (fun C => Q ⊆ C ∧ C ⊆ R) := by
    ext C
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hC, h1 | h1⟩
      · exact Or.inl ⟨hC, (key h hP hPL hQ hQR C (mem_clusters_of_mem_edges hC)).1 h1⟩
      · exact Or.inr ⟨hC, (keyQ C (mem_clusters_of_mem_edges hC)).1 h1⟩
    · rintro (⟨hC, h1⟩ | ⟨hC, h1⟩)
      · exact ⟨hC, Or.inl ((key h hP hPL hQ hQR C (mem_clusters_of_mem_edges hC)).2 h1)⟩
      · exact ⟨hC, Or.inr ((keyQ C (mem_clusters_of_mem_edges hC)).2 h1)⟩
  have hdisj : Disjoint (G.edges.filter (fun C => P ⊆ C ∧ C ⊆ L))
      (G.edges.filter (fun C => Q ⊆ C ∧ C ⊆ R)) := by
    rw [disjoint_left]
    intro C h1 h2
    obtain ⟨p, hp⟩ := hP
    exact disjoint_left.1 h.disjoint ((mem_filter.1 h1).2.2 ((mem_filter.1 h1).2.1 hp))
      ((mem_filter.1 h2).2.2 ((mem_filter.1 h1).2.1 hp))
  have hdisp : P ∪ Q ⊆ G.leafSet ∧ ∃ C ∈ G.tree.clusters,
      (C ∩ (P ∪ Q) = P ∨ C ∩ (P ∪ Q) = Q) :=
    ⟨(union_subset_union hPL hQR).trans (union_subset_leafSet h),
      L, mem_clusters_of_mem_edges h.left_mem,
      Or.inl ((key h hP hPL hQ hQR L (mem_clusters_of_mem_edges h.left_mem)).2 ⟨hPL, subset_rfl⟩)⟩
  rw [pairWeight, ite_eq_left hdisp, hf, prod_union hdisj, neg_add, Real.exp_add]
  simp only [GeneTreeData.suppProdAbove]
  ring

/-- The weight of a quartet tree `A|jk` with `A` and `j` below the left child and `k` below the
right child of a node: `e^{-l(A) - l(P_{j, u}) - l(P_{k, v})} s(P_{m(A), m(A ∪ {j})})` when `j`
lies outside the cluster of `m(A)`, and `0` otherwise. -/
theorem pairWeight_left_cross (h : IsChildPair G L R) {A : Finset X} (hA : A.Nonempty)
    (hAL : A ⊆ L) {j k : X} (hj : j ∈ L) (hk : k ∈ R) (hjA : j ∉ A) :
    pairWeight G A {j, k} = if ∃ V ∈ G.tree.clusters, A ⊆ V ∧ j ∉ V then
      Real.exp (-(G.pairLength A + G.lenAbove {j} L)) * (1 - G.suppProdBetween A j) *
        Real.exp (-G.lenAbove {k} R) else 0 := by
  have hkA : k ∉ A := fun hkA => disjoint_left.1 h.disjoint (hAL hkA) hk
  have hd : Disjoint A {j, k} := by
    rw [disjoint_left]
    intro a haA hajk
    rw [mem_insert, mem_singleton] at hajk
    rcases hajk with rfl | rfl
    · exact hjA haA
    · exact hkA haA
  have keyA : ∀ C ∈ G.tree.clusters, (C ∩ (A ∪ {j, k}) = A ↔ A ⊆ C ∧ j ∉ C) := by
    intro C hC
    rw [inter_union_eq_left_iff hd]
    constructor
    · rintro ⟨hAC, hCjk⟩
      exact ⟨hAC, fun hjC => disjoint_left.1 hCjk hjC (mem_insert_self _ _)⟩
    · rintro ⟨hAC, hjC⟩
      obtain ⟨a, ha⟩ := hA
      have hCL := h.subset_left hC (hAC ha) (hAL ha) (fun hU => hjC (hU (mem_union_left _ hj)))
      refine ⟨hAC, ?_⟩
      rw [disjoint_left]
      intro b hbC hbjk
      rw [mem_insert, mem_singleton] at hbjk
      rcases hbjk with rfl | rfl
      · exact hjC hbC
      · exact disjoint_left.1 h.disjoint (hCL hbC) hk
  have keyB : ∀ C ∈ G.tree.clusters, C ∩ (A ∪ {j, k}) ≠ {j, k} := by
    intro C hC e
    have hjC : j ∈ C := (mem_inter.1 (by rw [e]; exact mem_insert_self j {k} :
      j ∈ C ∩ (A ∪ {j, k}))).1
    have hkC : k ∈ C := (mem_inter.1 (by rw [e]; exact mem_insert_of_mem (mem_singleton_self k) :
      k ∈ C ∩ (A ∪ {j, k}))).1
    have hU := h.union_subset_of_mem hC hjC hj hkC hk
    obtain ⟨a, ha⟩ := hA
    have : a ∈ C ∩ (A ∪ {j, k}) := mem_inter.2 ⟨hU (mem_union_left _ (hAL ha)), mem_union_left _ ha⟩
    rw [e] at this
    exact disjoint_left.1 hd ha this
  have hf : G.edges.filter (fun C => C ∩ (A ∪ {j, k}) = A ∨ C ∩ (A ∪ {j, k}) = {j, k}) =
      G.edges.filter (fun V => A ⊆ V ∧ j ∉ V) := by
    ext C
    simp only [mem_filter]
    constructor
    · rintro ⟨hC, h1 | h1⟩
      · exact ⟨hC, (keyA C (mem_clusters_of_mem_edges hC)).1 h1⟩
      · exact absurd h1 (keyB C (mem_clusters_of_mem_edges hC))
    · rintro ⟨hC, h1⟩
      exact ⟨hC, Or.inl ((keyA C (mem_clusters_of_mem_edges hC)).2 h1)⟩
  have hdisp : (A ∪ {j, k} ⊆ G.leafSet ∧ ∃ C ∈ G.tree.clusters,
      (C ∩ (A ∪ {j, k}) = A ∨ C ∩ (A ∪ {j, k}) = {j, k})) ↔
      ∃ V ∈ G.tree.clusters, A ⊆ V ∧ j ∉ V := by
    constructor
    · rintro ⟨-, C, hC, h1 | h1⟩
      · exact ⟨C, hC, (keyA C hC).1 h1⟩
      · exact absurd h1 (keyB C hC)
    · rintro ⟨C, hC, h1⟩
      refine ⟨?_, C, hC, Or.inl ((keyA C hC).2 h1)⟩
      refine union_subset (hAL.trans subset_union_left |>.trans (union_subset_leafSet h)) ?_
      exact insert_subset (union_subset_leafSet h (mem_union_left _ hj))
        (singleton_subset_iff.2 (union_subset_leafSet h (mem_union_right _ hk)))
  rw [pairWeight, hf, pairLength_cross h hj hk]
  by_cases hs : ∃ V ∈ G.tree.clusters, A ⊆ V ∧ j ∉ V
  · rw [ite_eq_left (hdisp.2 hs), ite_eq_left hs, GeneTreeData.suppProdBetween, ← add_assoc,
      neg_add, Real.exp_add]
    ring
  · rw [ite_eq_right (fun h' => hs (hdisp.1 h')), ite_eq_right hs, mul_zero]

/-- A quartet tree `ih|jk` whose two cherries each have a leaf below each child of a node is not
displayed. -/
theorem pairWeight_cross_cross (h : IsChildPair G L R) {i i' j j' : X} (hi : i ∈ L) (hi' : i' ∈ R)
    (hj : j ∈ L) (hj' : j' ∈ R) (hij : i ≠ j) : pairWeight G {i, i'} {j, j'} = 0 := by
  have hji' : j ≠ i' := fun e => disjoint_left.1 h.disjoint hj (e ▸ hi')
  have hij' : i ≠ j' := fun e => disjoint_left.1 h.disjoint hi (e ▸ hj')
  rw [pairWeight, ite_eq_right, mul_zero]
  rintro ⟨-, C, hC, h1 | h1⟩
  · have hiC : i ∈ C := (mem_inter.1 (by rw [h1]; exact mem_insert_self i {i'} :
      i ∈ C ∩ ({i, i'} ∪ {j, j'}))).1
    have hi'C : i' ∈ C := (mem_inter.1
      (by rw [h1]; exact mem_insert_of_mem (mem_singleton_self i') :
        i' ∈ C ∩ ({i, i'} ∪ {j, j'}))).1
    have hU := h.union_subset_of_mem hC hiC hi hi'C hi'
    have : j ∈ C ∩ ({i, i'} ∪ {j, j'}) :=
      mem_inter.2 ⟨hU (mem_union_left _ hj), mem_union_right _ (mem_insert_self _ _)⟩
    rw [h1, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact hij e.symm
    · exact hji' e
  · have hjC : j ∈ C := (mem_inter.1 (by rw [h1]; exact mem_insert_self j {j'} :
      j ∈ C ∩ ({i, i'} ∪ {j, j'}))).1
    have hj'C : j' ∈ C := (mem_inter.1
      (by rw [h1]; exact mem_insert_of_mem (mem_singleton_self j') :
        j' ∈ C ∩ ({i, i'} ∪ {j, j'}))).1
    have hU := h.union_subset_of_mem hC hjC hj hj'C hj'
    have : i ∈ C ∩ ({i, i'} ∪ {j, j'}) :=
      mem_inter.2 ⟨hU (mem_union_left _ hi), mem_union_left _ (mem_insert_self _ _)⟩
    rw [h1, mem_insert, mem_singleton] at this
    rcases this with e | e
    · exact hij e
    · exact hij' e

variable (col : X → Option Color)

/-- The quartets with all four leaves below the left child have their most recent common ancestor
below the node. -/
theorem sum_fourTerm_left_left (h : IsChildPair G L R) (a b c d : Color) :
    ∑ P ∈ colorPairs col L a b, ∑ Q ∈ colorPairs col L c d, fourTerm G (L ∪ R) P Q = 0 :=
  sum_eq_zero fun _ hP => sum_eq_zero fun _ hQ => ite_eq_right (not_isMRCA_of_subset_left h
    (union_subset (subset_of_mem_colorPairs hP) (subset_of_mem_colorPairs hQ)))

/-- The quartets with all four leaves below the right child have their most recent common ancestor
below the node. -/
theorem sum_fourTerm_right_right (h : IsChildPair G L R) (a b c d : Color) :
    ∑ P ∈ colorPairs col R a b, ∑ Q ∈ colorPairs col R c d, fourTerm G (L ∪ R) P Q = 0 :=
  sum_eq_zero fun _ hP => sum_eq_zero fun _ hQ => ite_eq_right (not_isMRCA_of_subset_right h
    (union_subset (subset_of_mem_colorPairs hP) (subset_of_mem_colorPairs hQ)))

/-- The quartets `P|Q` with `P` below the left child and `Q` below the right child: the term
`u⁺_{XY} v⁺_{ZW} - u⁻_{XY} v⁻_{ZW}`. -/
theorem sum_fourTerm_left_right (h : IsChildPair G L R) (a b c d : Color) :
    ∑ P ∈ colorPairs col L a b, ∑ Q ∈ colorPairs col R c d, fourTerm G (L ∪ R) P Q =
      counterPlus G col L a b * counterPlus G col R c d -
        counterMinus G col L a b * counterMinus G col R c d := by
  simp only [counterPlus, counterMinus, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun P hP => sum_congr rfl fun Q hQ => ?_
  obtain ⟨p, hp⟩ := nonempty_of_mem_colorPairs hP
  obtain ⟨q, hq⟩ := nonempty_of_mem_colorPairs hQ
  have hPL := subset_of_mem_colorPairs hP
  have hQR := subset_of_mem_colorPairs hQ
  rw [fourTerm, ite_eq_left (isMRCA_union h (union_subset_union hPL hQR) (mem_union_left _ hp)
    (hPL hp) (mem_union_right _ hq) (hQR hq)), pairWeight_left_right h ⟨p, hp⟩ hPL ⟨q, hq⟩ hQR]

/-- The quartets `P|Q` with `P` below the right child and `Q` below the left child. -/
theorem sum_fourTerm_right_left (h : IsChildPair G L R) (a b c d : Color) :
    ∑ P ∈ colorPairs col R a b, ∑ Q ∈ colorPairs col L c d, fourTerm G (L ∪ R) P Q =
      counterPlus G col L c d * counterPlus G col R a b -
        counterMinus G col L c d * counterMinus G col R a b := by
  rw [sum_comm, ← sum_fourTerm_left_right col h c d a b]
  exact sum_congr rfl fun Q _ => sum_congr rfl fun P _ => fourTerm_comm _ _ _

/-- The quartets `P|jk` with `P` and `j` below the left child and `k` below the right child: the
term `u_{XY|Z} v_W`. -/
theorem sum_fourTerm_left_cross (h : IsChildPair G L R) (a b c d : Color) (hca : c ≠ a)
    (hcb : c ≠ b) :
    ∑ P ∈ colorPairs col L a b, ∑ j ∈ coloredIn col L c, ∑ k ∈ coloredIn col R d,
      fourTerm G (L ∪ R) P {j, k} = counterThree G col L a b c * counterOne G col R d := by
  rw [counterThree, sum_mul]
  refine sum_congr rfl fun P hP => ?_
  rw [sum_filter, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hPL := subset_of_mem_colorPairs hP
  obtain ⟨p, hp⟩ := nonempty_of_mem_colorPairs hP
  have hjL := (mem_coloredIn.1 hj).1
  have hjP : j ∉ P := fun hjP => by
    rcases color_of_mem_colorPairs hP hjP with e | e
    · exact hca (Option.some.inj ((mem_coloredIn.1 hj).2.symm.trans e))
    · exact hcb (Option.some.inj ((mem_coloredIn.1 hj).2.symm.trans e))
  have key : ∀ k ∈ coloredIn col R d, fourTerm G (L ∪ R) P {j, k} =
      if ∃ V ∈ G.tree.clusters, P ⊆ V ∧ j ∉ V then
        Real.exp (-(G.pairLength P + G.lenAbove {j} L)) * (1 - G.suppProdBetween P j) *
          Real.exp (-G.lenAbove {k} R) else 0 := by
    intro k hk
    have hkR := (mem_coloredIn.1 hk).1
    rw [fourTerm, ite_eq_left (isMRCA_union h (union_subset (hPL.trans subset_union_left)
      (insert_subset (mem_union_left _ hjL) (singleton_subset_iff.2 (mem_union_right _ hkR))))
      (mem_union_left _ hp) (hPL hp) (mem_union_right _ (mem_insert_of_mem (mem_singleton_self k)))
      hkR), pairWeight_left_cross h ⟨p, hp⟩ hPL hjL hkR hjP]
  rw [sum_congr rfl key]
  by_cases hs : ∃ V ∈ G.tree.clusters, P ⊆ V ∧ j ∉ V
  · simp only [hs, ite_true, counterOne, mul_sum]
  · simp only [hs, ite_false, sum_const_zero, zero_mul]

/-- The quartets `P|jk` with `P` and `k` below the right child and `j` below the left child: the
term `v_{XY|W} u_Z`. -/
theorem sum_fourTerm_right_cross (h : IsChildPair G L R) (a b c d : Color) (hda : d ≠ a)
    (hdb : d ≠ b) :
    ∑ P ∈ colorPairs col R a b, ∑ j ∈ coloredIn col L c, ∑ k ∈ coloredIn col R d,
      fourTerm G (L ∪ R) P {j, k} = counterThree G col R a b d * counterOne G col L c := by
  rw [← sum_fourTerm_left_cross col h.symm a b d c hda hdb, union_comm R L]
  refine sum_congr rfl fun P _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by rw [pair_comm]

/-- The quartets `ii'|Q` with `i` below the left child, `i'` below the right child and `Q` below the
left child: the term `v_X u_{YZ|X}`. -/
theorem sum_fourTerm_cross_left (h : IsChildPair G L R) (a b c d : Color) (hac : a ≠ c)
    (had : a ≠ d) :
    ∑ i ∈ coloredIn col L a, ∑ i' ∈ coloredIn col R b, ∑ Q ∈ colorPairs col L c d,
      fourTerm G (L ∪ R) {i, i'} Q = counterOne G col R b * counterThree G col L c d a := by
  rw [mul_comm, ← sum_fourTerm_left_cross col h c d a b hac had]
  calc _ = ∑ i ∈ coloredIn col L a, ∑ Q ∈ colorPairs col L c d, ∑ i' ∈ coloredIn col R b,
        fourTerm G (L ∪ R) Q {i, i'} := sum_congr rfl fun i _ => by
          rw [sum_comm]
          exact sum_congr rfl fun Q _ => sum_congr rfl fun i' _ => fourTerm_comm _ _ _
    _ = _ := sum_comm

/-- The quartets `ii'|Q` with `i` below the left child, `i'` below the right child and `Q` below the
right child: the term `u_X v_{YZ|X}`. -/
theorem sum_fourTerm_cross_right (h : IsChildPair G L R) (a b c d : Color) (hbc : b ≠ c)
    (hbd : b ≠ d) :
    ∑ i ∈ coloredIn col L a, ∑ i' ∈ coloredIn col R b, ∑ Q ∈ colorPairs col R c d,
      fourTerm G (L ∪ R) {i, i'} Q = counterOne G col L a * counterThree G col R c d b := by
  rw [mul_comm, ← sum_fourTerm_left_cross col h.symm c d b a hbc hbd, union_comm R L]
  calc _ = ∑ i ∈ coloredIn col L a, ∑ Q ∈ colorPairs col R c d, ∑ i' ∈ coloredIn col R b,
        fourTerm G (L ∪ R) Q {i', i} := sum_congr rfl fun i _ => by
          rw [sum_comm]
          exact sum_congr rfl fun Q _ => sum_congr rfl fun i' _ => by
            rw [fourTerm_comm, pair_comm]
    _ = ∑ Q ∈ colorPairs col R c d, ∑ i ∈ coloredIn col L a, ∑ i' ∈ coloredIn col R b,
        fourTerm G (L ∪ R) Q {i', i} := sum_comm
    _ = _ := sum_congr rfl fun Q _ => sum_comm

/-- The quartets whose two cherries both have a leaf below each child contribute nothing. -/
theorem sum_fourTerm_cross_cross (h : IsChildPair G L R) (a b c d : Color) (hac : a ≠ c) :
    ∑ i ∈ coloredIn col L a, ∑ i' ∈ coloredIn col R b, ∑ j ∈ coloredIn col L c,
      ∑ k ∈ coloredIn col R d, fourTerm G (L ∪ R) {i, i'} {j, k} = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun i' hi' => sum_eq_zero fun j hj =>
    sum_eq_zero fun k hk => ?_
  have hij : i ≠ j := by
    rintro rfl
    exact hac (Option.some.inj ((mem_coloredIn.1 hi).2.symm.trans (mem_coloredIn.1 hj).2))
  rw [fourTerm, pairWeight_cross_cross h (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hi').1
    (mem_coloredIn.1 hj).1 (mem_coloredIn.1 hk).1 hij, ite_self]

end Node

namespace GeneTreeData

variable [DecidableEq X] {G : GeneTreeData X}

/-- A set of taxa has at most one most recent common ancestor. -/
theorem IsMRCA.eq {U V S : Finset X} (hU : G.IsMRCA U S) (hV : G.IsMRCA V S) : U = V :=
  subset_antisymm (hU.2.2 V hV.1 hV.2.1) (hV.2.2 U hU.1 hU.2.1)

/-- A nonempty set of leaves of a gene tree with distinct leaf labels has a most recent common
ancestor. -/
theorem exists_isMRCA (hG : G.tree.leaves.Nodup) {S : Finset X} (hS : S.Nonempty)
    (hSL : S ⊆ G.leafSet) : ∃ U, G.IsMRCA U S := by
  have hne : (G.tree.clusters.filter (S ⊆ ·)).Nonempty :=
    ⟨G.tree.leafSet, mem_filter.2 ⟨GeneTree.leafSet_mem_clusters _, hSL⟩⟩
  obtain ⟨U, hU, hmin⟩ := exists_min_image _ card hne
  rw [mem_filter] at hU
  refine ⟨U, hU.1, hU.2, fun V hV hSV => ?_⟩
  rcases clusters_laminar hG hU.1 hV with h | h | h
  · exact h
  · exact (eq_of_subset_of_card_le h (hmin V (mem_filter.2 ⟨hV, hSV⟩))) ▸ subset_rfl
  · obtain ⟨x, hx⟩ := hS
    exact absurd (hSV hx) (disjoint_left.1 h (hU.2 hx))

/-- The hybrid weight of a quartet tree vanishes when the gene tree does not display it. -/
theorem weightHybrid_eq_zero_of_not_displays {s : QuartetTree X} (hs : ¬ G.Displays s) :
    G.weightHybrid s = 0 := by
  rw [Wastral.GeneTreeData.weightHybrid, Wastral.GeneTreeData.delta, ite_eq_right hs, mul_zero]

/-- Summing the weight of a quartet tree over the nodes, at its most recent common ancestor, gives
its weight. -/
theorem sum_ite_isMRCA [Fintype X] (hG : G.tree.leaves.Nodup) (s : QuartetTree X) :
    ∑ U ∈ G.tree.clusters, (if G.IsMRCA U s.taxa then G.weightHybrid s else 0) =
      G.weightHybrid s := by
  by_cases hd : G.Displays s
  · have hne : s.taxa.Nonempty := card_pos.1 (by rw [s.card_taxa]; norm_num)
    obtain ⟨U, hU⟩ := exists_isMRCA hG hne hd.1
    rw [sum_eq_single_of_mem U hU.1 (fun V _ hne => ite_eq_right (fun hV => hne (IsMRCA.eq hV hU))),
      ite_eq_left hU]
  · rw [weightHybrid_eq_zero_of_not_displays hd]
    exact sum_eq_zero fun _ _ => ite_self _

end GeneTreeData

/-- A quartet tree is colored with at most one color as its cherry color. -/
theorem IsColoredQuartet.eq [DecidableEq X] {col : X → Option Color} {s : QuartetTree X}
    {x x' : Color} (hx : IsColoredQuartet col x s) (hx' : IsColoredQuartet col x' s) : x = x' := by
  obtain ⟨P, hP, hPx, ⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩ := hx
  obtain ⟨P', hP', hPx', -⟩ := hx'
  have hs := s.eq_pair_of_mem hP
  obtain ⟨p, hp⟩ := card_pos.1 (by rw [s.card_of_mem hP]; norm_num : 0 < P.card)
  rw [hs, mem_insert, mem_singleton] at hP'
  rcases hP' with e | e <;> rw [e] at hPx'
  · exact Option.some.inj ((hPx p hp).symm.trans (hPx' p hp))
  · exact absurd (Option.some.inj ((hcb.symm.trans (hPx' b hb)).trans
      (hPx' c hc).symm |>.trans hcc)) (Color.add_one_ne_add_two x)

end AlgorithmS1

open AlgorithmS1 GeneTreeClusters

/-! ### The recursive equations of Table S1 -/

section TableS1

variable [DecidableEq X] {G : GeneTreeData X} (col : X → Option Color)

/-- **Table S1, `w_X` at a leaf** (`tab:S1`): `e^{-l(e)}` for a leaf colored `X`, `0` otherwise. -/
theorem counterOne_leaf {j : X} (hj : {j} ∈ G.edges) (x : Color) :
    counterOne G col {j} x = if col j = some x then Real.exp (-G.len {j}) else 0 := by
  have hf : G.edges.filter (fun V => {j} ⊆ V ∧ V ⊆ {j}) = {{j}} := by
    ext V
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact subset_antisymm h2 h1
    · rintro rfl
      exact ⟨hj, subset_rfl, subset_rfl⟩
  have hc : coloredIn col {j} x = if col j = some x then {j} else ∅ := by
    ext i
    simp only [mem_coloredIn, mem_singleton]
    split_ifs with h <;> simp only [mem_singleton, notMem_empty]
    · constructor
      · exact fun h' => h'.1
      · rintro rfl
        exact ⟨rfl, h⟩
    · simp only [iff_false, not_and]
      rintro rfl
      exact h
  rw [counterOne, hc]
  split_ifs
  · rw [sum_singleton, GeneTreeData.lenAbove, hf, sum_singleton]
  · rw [sum_empty]

/-- **Table S1, `w_X`** (`tab:S1`): `w_X = (u_X + v_X) e^{-l(e)}` at an internal node other than the
root. -/
theorem counterOne_node (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) (x : Color) :
    counterOne G col (l.leafSet ∪ r.leafSet) x =
      (counterOne G col l.leafSet x + counterOne G col r.leafSet x) *
        Real.exp (-G.len (l.leafSet ∪ r.leafSet)) := by
  have h := isChildPair_of_mem_internalNodes hG hn
  simp only [counterOne]
  rw [coloredIn_union, sum_union (disjoint_coloredIn h.disjoint x x), add_mul, sum_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [lenAbove_union_left h he (singleton_nonempty i)
      (singleton_subset_iff.2 (mem_coloredIn.1 hi).1), neg_add, Real.exp_add]
  · refine sum_congr rfl fun i hi => ?_
    rw [lenAbove_union_right h he (singleton_nonempty i)
      (singleton_subset_iff.2 (mem_coloredIn.1 hi).1), neg_add, Real.exp_add]

/-- **Table S1, `w⁺_{XX}`** (`tab:S1`): `w⁺_{XX} = u⁺_{XX} + v⁺_{XX} + u_X v_X`. -/
theorem counterPlus_node_self (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) (x : Color) :
    counterPlus G col (l.leafSet ∪ r.leafSet) x x =
      counterPlus G col l.leafSet x x + counterPlus G col r.leafSet x x +
        counterOne G col l.leafSet x * counterOne G col r.leafSet x := by
  have _ := he
  have h := isChildPair_of_mem_internalNodes hG hn
  simp only [counterPlus, counterOne]
  rw [sum_colorPairs_union_self col h.disjoint x, sum_mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [pairLength_cross h (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1, neg_add, Real.exp_add]

/-- **Table S1, `w⁺_{XY}`** (`tab:S1`): `w⁺_{XY} = u⁺_{XY} + v⁺_{XY} + u_X v_Y + u_Y v_X` for
`X ≠ Y`. -/
theorem counterPlus_node_ne (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) {x y : Color}
    (hxy : x ≠ y) :
    counterPlus G col (l.leafSet ∪ r.leafSet) x y =
      counterPlus G col l.leafSet x y + counterPlus G col r.leafSet x y +
        counterOne G col l.leafSet x * counterOne G col r.leafSet y +
        counterOne G col l.leafSet y * counterOne G col r.leafSet x := by
  have _ := he
  have h := isChildPair_of_mem_internalNodes hG hn
  simp only [counterPlus, counterOne]
  rw [sum_colorPairs_union_of_ne col h.disjoint hxy, sum_mul_sum, sum_mul_sum]
  have key : ∀ a b : Color, ∑ i ∈ coloredIn col l.leafSet a, ∑ j ∈ coloredIn col r.leafSet b,
      Real.exp (-G.pairLength {i, j}) = ∑ i ∈ coloredIn col l.leafSet a,
        ∑ j ∈ coloredIn col r.leafSet b, Real.exp (-G.lenAbove {i} l.leafSet) *
          Real.exp (-G.lenAbove {j} r.leafSet) := fun a b =>
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [pairLength_cross h (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1, neg_add,
        Real.exp_add]
  rw [key, key]

/-- **Table S1, `w⁻_{XX}`** (`tab:S1`): `w⁻_{XX} = (u⁻_{XX} + v⁻_{XX} + u_X v_X)(1 - s(e))`. -/
theorem counterMinus_node_self (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) (x : Color) :
    counterMinus G col (l.leafSet ∪ r.leafSet) x x =
      (counterMinus G col l.leafSet x x + counterMinus G col r.leafSet x x +
        counterOne G col l.leafSet x * counterOne G col r.leafSet x) *
        (1 - G.supp (l.leafSet ∪ r.leafSet)) := by
  have h := isChildPair_of_mem_internalNodes hG hn
  simp only [counterMinus, counterOne]
  rw [sum_colorPairs_union_self col h.disjoint x, add_mul, add_mul, sum_mul, sum_mul, sum_mul_sum,
    sum_mul]
  congr 1
  · congr 1
    · refine sum_congr rfl fun P hP => ?_
      rw [suppProdAbove_union_left h he (nonempty_of_mem_colorPairs hP)
        (subset_of_mem_colorPairs hP), mul_assoc]
    · refine sum_congr rfl fun P hP => ?_
      rw [suppProdAbove_union_right h he (nonempty_of_mem_colorPairs hP)
        (subset_of_mem_colorPairs hP), mul_assoc]
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [pairLength_cross h (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1,
      suppProdAbove_cross h he (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1, neg_add,
      Real.exp_add]

/-- **Table S1, `w⁻_{XY}`** (`tab:S1`):
`w⁻_{XY} = (u⁻_{XY} + v⁻_{XY} + u_X v_Y + u_Y v_X)(1 - s(e))` for `X ≠ Y`. -/
theorem counterMinus_node_ne (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) {x y : Color}
    (hxy : x ≠ y) :
    counterMinus G col (l.leafSet ∪ r.leafSet) x y =
      (counterMinus G col l.leafSet x y + counterMinus G col r.leafSet x y +
        counterOne G col l.leafSet x * counterOne G col r.leafSet y +
        counterOne G col l.leafSet y * counterOne G col r.leafSet x) *
        (1 - G.supp (l.leafSet ∪ r.leafSet)) := by
  have h := isChildPair_of_mem_internalNodes hG hn
  simp only [counterMinus, counterOne]
  rw [sum_colorPairs_union_of_ne col h.disjoint hxy, add_mul, add_mul, add_mul, sum_mul, sum_mul,
    sum_mul_sum, sum_mul_sum, sum_mul, sum_mul]
  congr 1
  · congr 1
    · congr 1
      · refine sum_congr rfl fun P hP => ?_
        rw [suppProdAbove_union_left h he (nonempty_of_mem_colorPairs hP)
          (subset_of_mem_colorPairs hP), mul_assoc]
      · refine sum_congr rfl fun P hP => ?_
        rw [suppProdAbove_union_right h he (nonempty_of_mem_colorPairs hP)
          (subset_of_mem_colorPairs hP), mul_assoc]
    · refine sum_congr rfl fun i hi => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [pairLength_cross h (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1,
        suppProdAbove_cross h he (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1, neg_add,
        Real.exp_add]
  · refine sum_congr rfl fun i hi => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [pairLength_cross h (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1,
      suppProdAbove_cross h he (mem_coloredIn.1 hi).1 (mem_coloredIn.1 hj).1, neg_add,
      Real.exp_add]

/-- **Table S1, `w_{XX|Y}`** (`tab:S1`):
`w_{XX|Y} = (u_{XX|Y} + v_{XX|Y} + (u⁺_{XX} - u⁻_{XX}) v_Y + u_Y (v⁺_{XX} - v⁻_{XX})) e^{-l(e)}` for
`X ≠ Y`. -/
theorem counterThree_node_self (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) {x y : Color}
    (hxy : x ≠ y) :
    counterThree G col (l.leafSet ∪ r.leafSet) x x y =
      (counterThree G col l.leafSet x x y + counterThree G col r.leafSet x x y +
        (counterPlus G col l.leafSet x x - counterMinus G col l.leafSet x x) *
          counterOne G col r.leafSet y +
        counterOne G col l.leafSet y *
          (counterPlus G col r.leafSet x x - counterMinus G col r.leafSet x x)) *
        Real.exp (-G.len (l.leafSet ∪ r.leafSet)) := by
  have _ := hxy
  have h := isChildPair_of_mem_internalNodes hG hn
  rw [counterPlus_sub_counterMinus, counterPlus_sub_counterMinus]
  conv_lhs => rw [counterThree, sum_colorPairs_union_self col h.disjoint x]
  rw [sum_congr rfl fun P hP => counterThree_inner_left col h he (nonempty_of_mem_colorPairs hP)
      (subset_of_mem_colorPairs hP) y,
    sum_congr rfl fun P hP => counterThree_inner_right col h he (nonempty_of_mem_colorPairs hP)
      (subset_of_mem_colorPairs hP) y]
  rw [sum_counterThree_cross col h x x y (fun P k => Real.exp (-(G.pairLength P +
    G.lenAbove {k} (l.leafSet ∪ r.leafSet))) * (1 - G.suppProdBetween P k))]
  simp only [add_zero, sum_add_distrib, ← sum_mul]
  simp only [counterThree]
  ring

/-- **Table S1, `w_{XY|Z}`** (`tab:S1`):
`w_{XY|Z} = (u_{XY|Z} + v_{XY|Z} + (u⁺_{XY} - u⁻_{XY}) v_Z + u_Z (v⁺_{XY} - v⁻_{XY})) e^{-l(e)}` for
distinct `X`, `Y`, `Z`. -/
theorem counterThree_node_ne (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) {x y z : Color}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    counterThree G col (l.leafSet ∪ r.leafSet) x y z =
      (counterThree G col l.leafSet x y z + counterThree G col r.leafSet x y z +
        (counterPlus G col l.leafSet x y - counterMinus G col l.leafSet x y) *
          counterOne G col r.leafSet z +
        counterOne G col l.leafSet z *
          (counterPlus G col r.leafSet x y - counterMinus G col r.leafSet x y)) *
        Real.exp (-G.len (l.leafSet ∪ r.leafSet)) := by
  have _ := hxz
  have _ := hyz
  have h := isChildPair_of_mem_internalNodes hG hn
  rw [counterPlus_sub_counterMinus, counterPlus_sub_counterMinus]
  conv_lhs => rw [counterThree, sum_colorPairs_union_of_ne col h.disjoint hxy]
  rw [sum_congr rfl fun P hP => counterThree_inner_left col h he (nonempty_of_mem_colorPairs hP)
      (subset_of_mem_colorPairs hP) z,
    sum_congr rfl fun P hP => counterThree_inner_right col h he (nonempty_of_mem_colorPairs hP)
      (subset_of_mem_colorPairs hP) z]
  rw [sum_counterThree_cross col h x y z (fun P k => Real.exp (-(G.pairLength P +
    G.lenAbove {k} (l.leafSet ∪ r.leafSet))) * (1 - G.suppProdBetween P k)),
    sum_counterThree_cross col h y x z (fun P k => Real.exp (-(G.pairLength P +
    G.lenAbove {k} (l.leafSet ∪ r.leafSet))) * (1 - G.suppProdBetween P k))]
  simp only [add_zero, sum_add_distrib, ← sum_mul]
  simp only [counterThree]
  ring

/-- **Table S1, `w_{XX|YZ}`** (`tab:S1`), at every internal node, the root included: for
`(X, Y, Z) = (x, x + 1, x + 2)`, `w_{XX|YZ}` is
`v_X u_{YZ|X} + u_X v_{YZ|X} + u_{XX|Z} v_Y + v_{XX|Z} u_Y + u_{XX|Y} v_Z + v_{XX|Y} u_Z`
plus `(u⁺_{YZ} v⁺_{XX} - u⁻_{YZ} v⁻_{XX}) + (u⁺_{XX} v⁺_{YZ} - u⁻_{XX} v⁻_{YZ})` (lines 29-30). -/
theorem counterFour_node [Fintype X] (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (x : Color) :
    let L := l.leafSet
    let R := r.leafSet
    let y := x + 1
    let z := x + 2
    counterFour G col (L ∪ R) x =
      counterOne G col R x * counterThree G col L y z x +
        counterOne G col L x * counterThree G col R y z x +
        counterThree G col L x x z * counterOne G col R y +
        counterThree G col R x x z * counterOne G col L y +
        counterThree G col L x x y * counterOne G col R z +
        counterThree G col R x x y * counterOne G col L z +
        (counterPlus G col L y z * counterPlus G col R x x -
          counterMinus G col L y z * counterMinus G col R x x) +
        (counterPlus G col L x x * counterPlus G col R y z -
          counterMinus G col L x x * counterMinus G col R y z) := by
  dsimp only
  have h := isChildPair_of_mem_internalNodes hG hn
  have hxy := Color.ne_add_one x
  have hxz := Color.ne_add_two x
  have hyz := Color.add_one_ne_add_two x
  rw [counterFour_eq_sum_pairs, sum_colorPairs_union_self col h.disjoint x]
  simp only [sum_colorPairs_union_of_ne col h.disjoint hyz, sum_add_distrib]
  rw [sum_fourTerm_left_left col h, sum_fourTerm_left_right col h,
    sum_fourTerm_left_cross col h x x (x + 1) (x + 2) hxy.symm hxy.symm,
    sum_fourTerm_left_cross col h x x (x + 2) (x + 1) hxz.symm hxz.symm,
    sum_fourTerm_right_left col h, sum_fourTerm_right_right col h,
    sum_fourTerm_right_cross col h x x (x + 1) (x + 2) hxz.symm hxz.symm,
    sum_fourTerm_right_cross col h x x (x + 2) (x + 1) hxy.symm hxy.symm,
    sum_fourTerm_cross_left col h x x (x + 1) (x + 2) hxy hxz,
    sum_fourTerm_cross_right col h x x (x + 1) (x + 2) hxy hxz,
    sum_fourTerm_cross_cross col h x x (x + 1) (x + 2) hxy,
    sum_fourTerm_cross_cross col h x x (x + 2) (x + 1) hxz]
  ring

/-- Table S1: the counters `w⁺`, `w⁻`, `w_{XY|Z}`, `w_{XX|YZ}` of a leaf are `0`. -/
theorem counter_leaf_eq_zero [Fintype X] (j : X) (x y z : Color) :
    counterPlus G col {j} x y = 0 ∧ counterMinus G col {j} x y = 0 ∧
      counterThree G col {j} x y z = 0 ∧ counterFour G col {j} x = 0 := by
  refine ⟨by rw [counterPlus, colorPairs_singleton, sum_empty],
    by rw [counterMinus, colorPairs_singleton, sum_empty],
    by rw [counterThree, colorPairs_singleton, sum_empty],
    sum_eq_zero fun s _ => ite_eq_right_iff.2 fun h => absurd h ?_⟩
  rintro ⟨-, -, hs, -⟩
  have := card_le_card hs
  rw [s.card_taxa, card_singleton] at this
  omega

/-- **Table S1, `Q`** (`tab:S1`): `Q = Σ_w (w_{AA|BC} + w_{BB|CA} + w_{CC|AB})` over the nodes of
the gene tree (each quartet has one most recent common ancestor). -/
theorem counterQ_eq_sum_counterFour [Fintype X] (hG : G.tree.leaves.Nodup) :
    counterQ G col = ∑ U ∈ G.tree.clusters, ∑ x : Color, counterFour G col U x := by
  rw [counterQ]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [counterFour]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hc : IsColoredQuartet col x s
  · simp only [hc, true_and, ite_true]
    exact (GeneTreeData.sum_ite_isMRCA hG s).symm
  · simp only [hc, false_and, ite_false, sum_const_zero]

end TableS1

/-! ### Matching a tripartition, and Proposition 5 -/

section Proposition5

variable [Fintype X] [DecidableEq X] {k : ℕ}

/-- The coloring `col` matches the tripartition `t` on the gene tree `G`: the leaves of `G` colored
`A`, `B`, `C` are those in the parts `A ∩ L_G`, `B ∩ L_G`, `C ∩ L_G` (the others are not
colored). -/
def Matches (G : GeneTreeData X) (col : X → Option Color) (t : Tripartition X) : Prop :=
  ∀ j ∈ G.leafSet, ∀ c : Color, col j = some c ↔ j ∈ t.part c

/-- The coloring `col` with the species of `L` recolored `x`. -/
def recolor (col : X → Option Color) (L : Finset X) (x : Color) : X → Option Color :=
  fun j => if j ∈ L then some x else col j

/-- `W(A|B|C, 𝒢) = Σ_{G ∈ 𝒢} W(A ∩ L_G | B ∩ L_G | C ∩ L_G, G)` (caption of Algorithm S1), with
`W(·, G)` the tripartition weight for the hybrid weights of `G`. -/
def tripartitionScore (𝒢 : Fin k → GeneTreeData X) (t : Tripartition X) : ℝ :=
  ∑ g, tripartitionWeight (𝒢 g).weightHybrid (t.1 ∩ (𝒢 g).leafSet) (t.2.1 ∩ (𝒢 g).leafSet)
    (t.2.2 ∩ (𝒢 g).leafSet)

namespace AlgorithmS1

omit [Fintype X] in
/-- When the coloring matches `A|B|C`, a quartet of leaves with cherry color `X` is one split by the
parts of the colors `X + 1`, `X + 2` against the part of `X`. -/
theorem isColoredQuartet_iff_isSplitBy {G : GeneTreeData X}
    {col : X → Option Color} {t : Tripartition X} (h : Matches G col t) {s : QuartetTree X}
    (hs : s.taxa ⊆ G.leafSet) (x : Color) :
    IsColoredQuartet col x s ↔ IsSplitBy (t.part (x + 1) ∩ G.leafSet)
      (t.part (x + 2) ∩ G.leafSet) (t.part x ∩ G.leafSet) s := by
  have hm : ∀ a ∈ s.taxa, ∀ c : Color, col a = some c ↔ a ∈ t.part c ∩ G.leafSet := by
    intro a ha c
    rw [mem_inter, h a (hs ha) c]
    exact ⟨fun h' => ⟨h', hs ha⟩, fun h' => h'.1⟩
  constructor
  · rintro ⟨P, hP, hPx, ⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩
    have hQ := s.sdiff_mem hP
    have hbc : b ≠ c := by
      rintro rfl
      exact Color.add_one_ne_add_two x (Option.some.inj (hcb.symm.trans hcc))
    have hQe : s.taxa \ P = {b, c} := (eq_of_subset_of_card_le
      (insert_subset hb (singleton_subset_iff.2 hc))
      (by rw [s.card_of_mem hQ, card_pair hbc])).symm
    refine ⟨b, (hm b (sdiff_subset hb) _).1 hcb, c, (hm c (sdiff_subset hc) _).1 hcc, hQe ▸ hQ,
      ?_⟩
    rw [← hQe, Finset.sdiff_sdiff_eq_self (s.subset_taxa hP)]
    intro p hp
    exact (hm p (s.subset_taxa hP hp) x).1 (hPx p hp)
  · rintro ⟨a, ha, b, hb, hab, hsd⟩
    have hat : a ∈ s.taxa := s.subset_taxa hab (mem_insert_self _ _)
    have hbt : b ∈ s.taxa := s.subset_taxa hab (mem_insert_of_mem (mem_singleton_self _))
    refine ⟨s.taxa \ {a, b}, s.sdiff_mem hab, fun p hp => (hm p (sdiff_subset hp) x).2 (hsd hp),
      ⟨a, ?_, (hm a hat _).2 ha⟩, ⟨b, ?_, (hm b hbt _).2 hb⟩⟩
    · rw [Finset.sdiff_sdiff_eq_self (s.subset_taxa hab)]
      exact mem_insert_self _ _
    · rw [Finset.sdiff_sdiff_eq_self (s.subset_taxa hab)]
      exact mem_insert_of_mem (mem_singleton_self _)

end AlgorithmS1

/-- **The meaning of `Q`** (Table S1, last row): when the coloring matches the tripartition `t` on
`G`, `Σ_{h,i,j,k} w_G(hi|jk) = W(A ∩ L_G | B ∩ L_G | C ∩ L_G, G)`. -/
theorem counterQ_eq_tripartitionWeight {G : GeneTreeData X} {col : X → Option Color}
    {t : Tripartition X} (h : Matches G col t) :
    counterQ G col = tripartitionWeight G.weightHybrid (t.1 ∩ G.leafSet) (t.2.1 ∩ G.leafSet)
      (t.2.2 ∩ G.leafSet) := by
  rw [counterQ, tripartitionWeight, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hsub : s.taxa ⊆ G.leafSet
  swap
  · have hw : G.weightHybrid s = 0 :=
      GeneTreeData.weightHybrid_eq_zero_of_not_displays (fun hd => hsub hd.1)
    simp only [hw, ite_self, sum_const_zero]
  have h0 := isColoredQuartet_iff_isSplitBy h hsub 0
  have h1 := isColoredQuartet_iff_isSplitBy h hsub 1
  have h2 := isColoredQuartet_iff_isSplitBy h hsub 2
  simp only [Tripartition.part] at h0 h1 h2
  simp at h0 h1 h2
  have hanch : IsAnchoredAt (t.1 ∩ G.leafSet) (t.2.1 ∩ G.leafSet) (t.2.2 ∩ G.leafSet) s ↔
      ∃ x, IsColoredQuartet col x s := by
    rw [IsAnchoredAt, ← h0, ← h1, ← h2]
    constructor
    · rintro (h' | h' | h')
      · exact ⟨2, h'⟩
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    · rintro ⟨x, hx⟩
      fin_cases x
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
      · exact Or.inl hx
  by_cases hex : ∃ x, IsColoredQuartet col x s
  · obtain ⟨x₀, hx₀⟩ := hex
    rw [sum_eq_single x₀ (fun x _ hne => ite_eq_right (fun hx => hne (IsColoredQuartet.eq hx hx₀)))
      (fun h' => absurd (mem_univ x₀) h'), ite_eq_left hx₀, ite_eq_left (hanch.2 ⟨x₀, hx₀⟩)]
  · rw [ite_eq_right (fun ha => hex (hanch.1 ha))]
    exact sum_eq_zero fun x _ => ite_eq_right (fun hx => hex ⟨x, hx⟩)

/-- The counters that Algorithm S1 maintains at the node `U` of the gene tree `G` for the coloring
`col` equal their definitions of Table S1: `w_X` for every `X`; `w⁺` and `w⁻` at `(X, X)` and at
`(X, X + 1)`; `w_{XY|Z}` at `(X, X, Y)` for `Y ≠ X` and at `(X + 1, X + 2, X)`. -/
structure CountersCorrect (G : GeneTreeData X) (col : X → Option Color) (U : Finset X)
    (c : Counters) : Prop where
  one : ∀ x, c.one x = counterOne G col U x
  plus_self : ∀ x, c.plus x x = counterPlus G col U x x
  plus_succ : ∀ x, c.plus x (x + 1) = counterPlus G col U x (x + 1)
  minus_self : ∀ x, c.minus x x = counterMinus G col U x x
  minus_succ : ∀ x, c.minus x (x + 1) = counterMinus G col U x (x + 1)
  three_self : ∀ x y, x ≠ y → c.three x x y = counterThree G col U x x y
  three_succ : ∀ x, c.three (x + 1) (x + 2) x = counterThree G col U (x + 1) (x + 2) x

/-- **The invariant of Algorithm S1** (proof of Proposition 5): for each gene tree, the counters of
the nodes other than the root are correct for the coloring of its leaves, `w_{XX|YZ}` is correct at
every node, and `Q = Σ_G Σ_w (w_{AA|BC} + w_{BB|CA} + w_{CC|AB})`. -/
structure Inv (𝒢 : Fin k → GeneTreeData X) (σ : State X k) : Prop where
  edges : ∀ g, ∀ U ∈ (𝒢 g).edges, CountersCorrect (𝒢 g) (σ.color g) U (σ.ctr g U)
  four : ∀ g, ∀ U ∈ (𝒢 g).tree.clusters, ∀ x,
    (σ.ctr g U).four x = counterFour (𝒢 g) (σ.color g) U x
  Q_eq : σ.Q = ∑ g, ∑ U ∈ (𝒢 g).tree.clusters, ∑ x : Color, (σ.ctr g U).four x

end Proposition5

/-! ### The node steps and `RecursiveUpdate` -/

section NodeSteps

variable [DecidableEq X] {k : ℕ}

namespace CountersCorrect

variable {G : GeneTreeData X} {col : X → Option Color} {U : Finset X} {c : Counters}

/-- `w⁺_{(X+1)(X+2)}` is correct. -/
theorem plus_add (hc : CountersCorrect G col U c) (x : Color) :
    c.plus (x + 1) (x + 2) = counterPlus G col U (x + 1) (x + 2) := by
  have := hc.plus_succ (x + 1)
  rwa [Color.add_one_add_one] at this

/-- `w⁻_{(X+1)(X+2)}` is correct. -/
theorem minus_add (hc : CountersCorrect G col U c) (x : Color) :
    c.minus (x + 1) (x + 2) = counterMinus G col U (x + 1) (x + 2) := by
  have := hc.minus_succ (x + 1)
  rwa [Color.add_one_add_one] at this

/-- `w_{XX|(X+1)}` is correct. -/
theorem three_add_one (hc : CountersCorrect G col U c) (x : Color) :
    c.three x x (x + 1) = counterThree G col U x x (x + 1) :=
  hc.three_self x (x + 1) (Color.ne_add_one x)

/-- `w_{XX|(X+2)}` is correct. -/
theorem three_add_two (hc : CountersCorrect G col U c) (x : Color) :
    c.three x x (x + 2) = counterThree G col U x x (x + 2) :=
  hc.three_self x (x + 2) (Color.ne_add_two x)

end CountersCorrect

namespace AlgorithmS1

/-- `lineStep` changes only the counters of its node. -/
theorem lineStep_ctr_of_ne (G : GeneTreeData X) (g : Fin k) (isRoot : Bool) (l r : GeneTree X)
    (σ : State X k) (x : Color) {g' : Fin k} {U : Finset X}
    (h : g' ≠ g ∨ U ≠ l.leafSet ∪ r.leafSet) :
    (lineStep G g isRoot l r σ x).ctr g' U = σ.ctr g' U := by
  rcases h with h | h
  · simp only [lineStep, Function.update_of_ne h]
  · by_cases hg : g' = g
    · subst hg
      simp only [lineStep, Function.update_self, Function.update_of_ne h]
    · simp only [lineStep, Function.update_of_ne hg]

variable {G : GeneTreeData X} {g : Fin k} {l r : GeneTree X} {σ : State X k}

/-- `lineStep` keeps the coloring. -/
theorem lineStep_color (isRoot : Bool) (x : Color) :
    (lineStep G g isRoot l r σ x).color = σ.color := rfl

/-- Lines 33-40 of Algorithm S1 make `w_X` correct at a node other than the root. -/
theorem lineStep_one (hG : G.tree.leaves.Nodup) (hn : (l, r) ∈ G.tree.internalNodes)
    (he : l.leafSet ∪ r.leafSet ∈ G.edges)
    (hu : CountersCorrect G (σ.color g) l.leafSet (σ.ctr g l.leafSet))
    (hv : CountersCorrect G (σ.color g) r.leafSet (σ.ctr g r.leafSet)) (x t : Color) :
    ((lineStep G g false l r σ x).ctr g (l.leafSet ∪ r.leafSet)).one t =
      counterOne G (σ.color g) (l.leafSet ∪ r.leafSet) t := by
  simp only [lineStep, Function.update_self, Bool.false_eq_true, ite_false, hu.one, hv.one]
  rw [counterOne_node _ hG hn he]

/-- Lines 34 and 36 of Algorithm S1 make `w⁺_{XX}` and `w⁺_{YZ}` correct at a node other than the
root, and leave the other entries. -/
theorem lineStep_plus (hG : G.tree.leaves.Nodup) (hn : (l, r) ∈ G.tree.internalNodes)
    (he : l.leafSet ∪ r.leafSet ∈ G.edges)
    (hu : CountersCorrect G (σ.color g) l.leafSet (σ.ctr g l.leafSet))
    (hv : CountersCorrect G (σ.color g) r.leafSet (σ.ctr g r.leafSet)) (x a b : Color) :
    ((lineStep G g false l r σ x).ctr g (l.leafSet ∪ r.leafSet)).plus a b =
      if (a = x ∧ b = x) ∨ (a = x + 1 ∧ b = x + 2) then
        counterPlus G (σ.color g) (l.leafSet ∪ r.leafSet) a b
      else (σ.ctr g (l.leafSet ∪ r.leafSet)).plus a b := by
  simp only [lineStep, Function.update_self, Bool.false_eq_true, ite_false]
  by_cases h1 : a = x ∧ b = x
  · obtain ⟨rfl, rfl⟩ := h1
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left (Or.inl ⟨rfl, rfl⟩), counterPlus_node_self _ hG hn he,
      hu.plus_self, hv.plus_self, hu.one, hv.one]
  · by_cases h2 : a = x + 1 ∧ b = x + 2
    · obtain ⟨rfl, rfl⟩ := h2
      rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left (Or.inr ⟨rfl, rfl⟩),
        counterPlus_node_ne _ hG hn he (Color.add_one_ne_add_two x), hu.plus_add, hv.plus_add,
        hu.one, hv.one, hu.one, hv.one]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h.elim h1 h2)]

/-- Lines 35 and 37 of Algorithm S1 make `w⁻_{XX}` and `w⁻_{YZ}` correct at a node other than the
root, and leave the other entries. -/
theorem lineStep_minus (hG : G.tree.leaves.Nodup) (hn : (l, r) ∈ G.tree.internalNodes)
    (he : l.leafSet ∪ r.leafSet ∈ G.edges)
    (hu : CountersCorrect G (σ.color g) l.leafSet (σ.ctr g l.leafSet))
    (hv : CountersCorrect G (σ.color g) r.leafSet (σ.ctr g r.leafSet)) (x a b : Color) :
    ((lineStep G g false l r σ x).ctr g (l.leafSet ∪ r.leafSet)).minus a b =
      if (a = x ∧ b = x) ∨ (a = x + 1 ∧ b = x + 2) then
        counterMinus G (σ.color g) (l.leafSet ∪ r.leafSet) a b
      else (σ.ctr g (l.leafSet ∪ r.leafSet)).minus a b := by
  simp only [lineStep, Function.update_self, Bool.false_eq_true, ite_false]
  by_cases h1 : a = x ∧ b = x
  · obtain ⟨rfl, rfl⟩ := h1
    rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left (Or.inl ⟨rfl, rfl⟩), counterMinus_node_self _ hG hn he,
      hu.minus_self, hv.minus_self, hu.one, hv.one]
  · by_cases h2 : a = x + 1 ∧ b = x + 2
    · obtain ⟨rfl, rfl⟩ := h2
      rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left (Or.inr ⟨rfl, rfl⟩),
        counterMinus_node_ne _ hG hn he (Color.add_one_ne_add_two x), hu.minus_add, hv.minus_add,
        hu.one, hv.one, hu.one, hv.one]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h.elim h1 h2)]

/-- Lines 38-40 of Algorithm S1 make `w_{YZ|X}`, `w_{XX|Y}` and `w_{XX|Z}` correct at a node other
than the root, and leave the other entries. -/
theorem lineStep_three (hG : G.tree.leaves.Nodup) (hn : (l, r) ∈ G.tree.internalNodes)
    (he : l.leafSet ∪ r.leafSet ∈ G.edges)
    (hu : CountersCorrect G (σ.color g) l.leafSet (σ.ctr g l.leafSet))
    (hv : CountersCorrect G (σ.color g) r.leafSet (σ.ctr g r.leafSet)) (x a b d : Color) :
    ((lineStep G g false l r σ x).ctr g (l.leafSet ∪ r.leafSet)).three a b d =
      if (a = x + 1 ∧ b = x + 2 ∧ d = x) ∨ (a = x ∧ b = x ∧ d = x + 1) ∨
          (a = x ∧ b = x ∧ d = x + 2) then
        counterThree G (σ.color g) (l.leafSet ∪ r.leafSet) a b d
      else (σ.ctr g (l.leafSet ∪ r.leafSet)).three a b d := by
  simp only [lineStep, Function.update_self, Bool.false_eq_true, ite_false]
  by_cases h1 : a = x + 1 ∧ b = x + 2 ∧ d = x
  · obtain ⟨rfl, rfl, rfl⟩ := h1
    rw [ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_left (Or.inl ⟨rfl, rfl, rfl⟩),
      counterThree_node_ne _ hG hn he (Color.add_one_ne_add_two d) (Color.ne_add_one d).symm
        (Color.ne_add_two d).symm, hu.three_succ, hv.three_succ, hu.plus_add, hv.plus_add,
      hu.minus_add, hv.minus_add, hu.one, hv.one]
  · by_cases h2 : a = x ∧ b = x ∧ d = x + 1
    · obtain ⟨rfl, rfl, rfl⟩ := h2
      rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl, rfl⟩,
        ite_eq_left (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
        counterThree_node_self _ hG hn he (Color.ne_add_one _), hu.three_add_one, hv.three_add_one,
        hu.plus_self, hv.plus_self, hu.minus_self, hv.minus_self, hu.one, hv.one]
    · by_cases h3 : a = x ∧ b = x ∧ d = x + 2
      · obtain ⟨rfl, rfl, rfl⟩ := h3
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨rfl, rfl, rfl⟩,
          ite_eq_left (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)),
          counterThree_node_self _ hG hn he (Color.ne_add_two _), hu.three_add_two,
          hv.three_add_two, hu.plus_self, hv.plus_self, hu.minus_self, hv.minus_self, hu.one,
          hv.one]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          ite_eq_right (fun h => h.elim h1 (fun h' => h'.elim h2 h3))]

/-- Lines 29-30 of Algorithm S1 make `w_{XX|YZ}` correct at the node, the root included, and leave
the counters `w_{YY|ZX}`, `w_{ZZ|XY}`. -/
theorem lineStep_four [Fintype X] (hG : G.tree.leaves.Nodup) (hn : (l, r) ∈ G.tree.internalNodes)
    (hu : CountersCorrect G (σ.color g) l.leafSet (σ.ctr g l.leafSet))
    (hv : CountersCorrect G (σ.color g) r.leafSet (σ.ctr g r.leafSet)) (isRoot : Bool)
    (x : Color) :
    ((lineStep G g isRoot l r σ x).ctr g (l.leafSet ∪ r.leafSet)).four =
      Function.update (σ.ctr g (l.leafSet ∪ r.leafSet)).four x
        (counterFour G (σ.color g) (l.leafSet ∪ r.leafSet) x) := by
  have hf := counterFour_node (σ.color g) hG hn x
  simp only at hf
  rw [hf]
  cases isRoot <;>
  simp only [lineStep, Function.update_self, Bool.false_eq_true, ite_true, ite_false, hu.one,
    hu.plus_self, hu.plus_add, hu.minus_self, hu.minus_add, hu.three_succ, hu.three_add_one,
    hu.three_add_two, hv.one, hv.plus_self, hv.plus_add, hv.minus_self, hv.minus_add,
    hv.three_succ, hv.three_add_one, hv.three_add_two]

/-- Line 31 of Algorithm S1: `Q` changes by the change of `w_{XX|YZ}`. -/
theorem lineStep_Q (isRoot : Bool) (x : Color) :
    (lineStep G g isRoot l r σ x).Q = σ.Q - (σ.ctr g (l.leafSet ∪ r.leafSet)).four x +
      ((lineStep G g isRoot l r σ x).ctr g (l.leafSet ∪ r.leafSet)).four x := by
  cases isRoot <;> simp [lineStep, Function.update_self]

/-- `lineStep` for `X` leaves `w_{YY|ZX}` for `Y ≠ X`. -/
theorem lineStep_four_of_ne (isRoot : Bool) {x x' : Color} (h : x' ≠ x) :
    ((lineStep G g isRoot l r σ x).ctr g (l.leafSet ∪ r.leafSet)).four x' =
      (σ.ctr g (l.leafSet ∪ r.leafSet)).four x' := by
  cases isRoot <;> simp [lineStep, Function.update_self, Function.update_of_ne h]

/-- `Σ_G Σ_w (w_{AA|BC} + w_{BB|CA} + w_{CC|AB})` for the counters of a state. -/
def fourSum (𝒢 : Fin k → GeneTreeData X) (σ : State X k) : ℝ :=
  ∑ g, ∑ U ∈ (𝒢 g).tree.clusters, ∑ x : Color, (σ.ctr g U).four x

/-- Changing the counters of one node changes `fourSum` by the change of its counters
`w_{XX|YZ}`. -/
theorem fourSum_of_eq (𝒢 : Fin k → GeneTreeData X) {σ σ' : State X k} {V : Finset X}
    (hV : V ∈ (𝒢 g).tree.clusters) (h : ∀ g' U, g' ≠ g ∨ U ≠ V → σ'.ctr g' U = σ.ctr g' U) :
    fourSum 𝒢 σ' = fourSum 𝒢 σ +
      (∑ x : Color, (σ'.ctr g V).four x - ∑ x : Color, (σ.ctr g V).four x) := by
  have key : ∀ g', ∑ U ∈ (𝒢 g').tree.clusters, ∑ x : Color, (σ'.ctr g' U).four x =
      ∑ U ∈ (𝒢 g').tree.clusters, ∑ x : Color, (σ.ctr g' U).four x +
        if g' = g then (∑ x : Color, (σ'.ctr g V).four x - ∑ x : Color, (σ.ctr g V).four x)
        else 0 := by
    intro g'
    by_cases hg : g' = g
    · subst hg
      rw [ite_eq_left rfl, ← sum_erase_add _ _ hV, ← sum_erase_add _ _ hV,
        sum_congr rfl fun U hU => by rw [h g' U (Or.inr (ne_of_mem_erase hU))]]
      ring
    · rw [ite_eq_right hg, add_zero]
      exact sum_congr rfl fun U _ => by rw [h g' U (Or.inl hg)]
  rw [fourSum, fourSum, sum_congr rfl fun g' _ => key g', sum_add_distrib, sum_ite_eq']
  simp

/-- `lineStep` keeps `Q - fourSum`. -/
theorem lineStep_Q_sub (𝒢 : Fin k → GeneTreeData X)
    (hcw : l.leafSet ∪ r.leafSet ∈ (𝒢 g).tree.clusters) (isRoot : Bool) (x : Color) :
    (lineStep G g isRoot l r σ x).Q - fourSum 𝒢 (lineStep G g isRoot l r σ x) =
      σ.Q - fourSum 𝒢 σ := by
  rw [fourSum_of_eq 𝒢 hcw (fun g' U h => lineStep_ctr_of_ne G g isRoot l r σ x h), lineStep_Q,
    ← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ _ (mem_univ x),
    sum_congr rfl fun x' hx' => lineStep_four_of_ne isRoot (ne_of_mem_erase hx')]
  ring

/-- The counters after `nodeStep`: those after the three `lineStep`s. -/
theorem nodeStep_ctr (isRoot : Bool) :
    (nodeStep G g isRoot l r σ).ctr = (lineStep G g isRoot l r (lineStep G g isRoot l r
      (lineStep G g isRoot l r σ 0) 1) 2).ctr := by
  simp only [nodeStep, List.foldl_cons, List.foldl_nil]

/-- `Q` after `nodeStep`: that after the three `lineStep`s. -/
theorem nodeStep_Q (isRoot : Bool) :
    (nodeStep G g isRoot l r σ).Q = (lineStep G g isRoot l r (lineStep G g isRoot l r
      (lineStep G g isRoot l r σ 0) 1) 2).Q := by
  simp only [nodeStep, List.foldl_cons, List.foldl_nil]

/-- `nodeStep` changes only the counters of its node. -/
theorem nodeStep_ctr_of_ne (isRoot : Bool) {g' : Fin k} {U : Finset X}
    (h : g' ≠ g ∨ U ≠ l.leafSet ∪ r.leafSet) :
    (nodeStep G g isRoot l r σ).ctr g' U = σ.ctr g' U := by
  rw [nodeStep_ctr]
  simp only [lineStep_ctr_of_ne _ _ _ _ _ _ _ h]

/-- `nodeStep` keeps the coloring. -/
theorem nodeStep_color (isRoot : Bool) : (nodeStep G g isRoot l r σ).color = σ.color := by
  simp only [nodeStep, List.foldl_cons, List.foldl_nil, lineStep_color]

/-- `nodeStep` keeps `Q - fourSum`. -/
theorem nodeStep_Q_sub (𝒢 : Fin k → GeneTreeData X)
    (hcw : l.leafSet ∪ r.leafSet ∈ (𝒢 g).tree.clusters) (isRoot : Bool) :
    (nodeStep G g isRoot l r σ).Q - fourSum 𝒢 (nodeStep G g isRoot l r σ) =
      σ.Q - fourSum 𝒢 σ := by
  have e : fourSum 𝒢 (nodeStep G g isRoot l r σ) = fourSum 𝒢 (lineStep G g isRoot l r
      (lineStep G g isRoot l r (lineStep G g isRoot l r σ 0) 1) 2) := by
    rw [fourSum, fourSum, nodeStep_ctr]
  rw [nodeStep_Q, e]
  exact (lineStep_Q_sub 𝒢 hcw isRoot 2).trans ((lineStep_Q_sub 𝒢 hcw isRoot 1).trans
    (lineStep_Q_sub 𝒢 hcw isRoot 0))

/-- The counters of the node `U` are those of Table S1 for the coloring `col`: all of them when `U`
is not the root, and `w_{XX|YZ}` in any case. -/
def NodeCorrect [Fintype X] (G : GeneTreeData X) (col : X → Option Color) (U : Finset X)
    (c : Counters) : Prop :=
  (U ∈ G.edges → CountersCorrect G col U c) ∧ ∀ x, c.four x = counterFour G col U x

/-- Lines 27-40 of Algorithm S1 at a node whose children have correct counters make its counters
correct. -/
theorem nodeStep_correct [Fintype X] (hG : G.tree.leaves.Nodup)
    (hn : (l, r) ∈ G.tree.internalNodes)
    (hu : CountersCorrect G (σ.color g) l.leafSet (σ.ctr g l.leafSet))
    (hv : CountersCorrect G (σ.color g) r.leafSet (σ.ctr g r.leafSet)) (isRoot : Bool)
    (hroot : l.leafSet ∪ r.leafSet ∈ G.edges ↔ isRoot = false) :
    NodeCorrect G (σ.color g) (l.leafSet ∪ r.leafSet)
      ((nodeStep G g isRoot l r σ).ctr g (l.leafSet ∪ r.leafSet)) := by
  have h := isChildPair_of_mem_internalNodes hG hn
  have hL : l.leafSet ≠ l.leafSet ∪ r.leafSet := fun e => h.not_union_subset_left (e ▸ subset_rfl)
  have hR : r.leafSet ≠ l.leafSet ∪ r.leafSet := fun e =>
    h.symm.not_union_subset_left (union_comm l.leafSet r.leafSet ▸ e ▸ subset_rfl)
  have hu1 : CountersCorrect G ((lineStep G g isRoot l r σ 0).color g) l.leafSet
      ((lineStep G g isRoot l r σ 0).ctr g l.leafSet) := by
    rw [lineStep_ctr_of_ne _ _ _ _ _ _ _ (Or.inr hL)]
    exact hu
  have hv1 : CountersCorrect G ((lineStep G g isRoot l r σ 0).color g) r.leafSet
      ((lineStep G g isRoot l r σ 0).ctr g r.leafSet) := by
    rw [lineStep_ctr_of_ne _ _ _ _ _ _ _ (Or.inr hR)]
    exact hv
  have hu2 : CountersCorrect G ((lineStep G g isRoot l r (lineStep G g isRoot l r σ 0) 1).color g)
      l.leafSet ((lineStep G g isRoot l r (lineStep G g isRoot l r σ 0) 1).ctr g l.leafSet) := by
    rw [lineStep_ctr_of_ne _ _ _ _ _ _ _ (Or.inr hL)]
    exact hu1
  have hv2 : CountersCorrect G ((lineStep G g isRoot l r (lineStep G g isRoot l r σ 0) 1).color g)
      r.leafSet ((lineStep G g isRoot l r (lineStep G g isRoot l r σ 0) 1).ctr g r.leafSet) := by
    rw [lineStep_ctr_of_ne _ _ _ _ _ _ _ (Or.inr hR)]
    exact hv1
  rw [nodeStep_ctr]
  refine ⟨fun he => ?_, fun x => ?_⟩
  · have hr : isRoot = false := hroot.1 he
    subst hr
    have p0 := lineStep_plus hG hn he hu hv 0
    have p1 := lineStep_plus hG hn he hu1 hv1 1
    have p2 := lineStep_plus hG hn he hu2 hv2 2
    have m0 := lineStep_minus hG hn he hu hv 0
    have m1 := lineStep_minus hG hn he hu1 hv1 1
    have m2 := lineStep_minus hG hn he hu2 hv2 2
    have t0 := lineStep_three hG hn he hu hv 0
    have t1 := lineStep_three hG hn he hu1 hv1 1
    have t2 := lineStep_three hG hn he hu2 hv2 2
    simp only [lineStep_color] at p1 p2 m1 m2 t1 t2
    refine ⟨fun t => lineStep_one hG hn he hu2 hv2 2 t, fun x => ?_, fun x => ?_, fun x => ?_,
      fun x => ?_, fun x y hxy => ?_, fun x => ?_⟩
    · simp only [p2, p1, p0]
      fin_cases x <;> simp
    · simp only [p2, p1, p0]
      fin_cases x <;> simp
    · simp only [m2, m1, m0]
      fin_cases x <;> simp
    · simp only [m2, m1, m0]
      fin_cases x <;> simp
    · simp only [t2, t1, t0]
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢
    · simp only [t2, t1, t0]
      fin_cases x <;> simp
  · have f0 := lineStep_four hG hn hu hv isRoot 0
    have f1 := lineStep_four hG hn hu1 hv1 isRoot 1
    have f2 := lineStep_four hG hn hu2 hv2 isRoot 2
    simp only [lineStep_color] at f1 f2
    simp only [f2, f1, f0]
    fin_cases x <;> simp

/-- `lineStep` keeps the table. -/
theorem lineStep_W (isRoot : Bool) (x : Color) : (lineStep G g isRoot l r σ x).W = σ.W := rfl

/-- `lineStep` keeps the numbers of calls. -/
theorem lineStep_calls (isRoot : Bool) (x : Color) :
    (lineStep G g isRoot l r σ x).calls = σ.calls := rfl

/-- `nodeStep` keeps the table. -/
theorem nodeStep_W (isRoot : Bool) : (nodeStep G g isRoot l r σ).W = σ.W := by
  simp only [nodeStep, List.foldl_cons, List.foldl_nil, lineStep_W]

/-- `nodeStep` keeps the numbers of calls. -/
theorem nodeStep_calls (isRoot : Bool) : (nodeStep G g isRoot l r σ).calls = σ.calls := by
  simp only [nodeStep, List.foldl_cons, List.foldl_nil, lineStep_calls]

variable (G g) in
/-- `RecursiveUpdate` keeps the coloring, the table and the numbers of calls. -/
theorem recursiveUpdate_color_W_calls (j : X) (t : GeneTree X) (isRoot : Bool) (σ : State X k) :
    (recursiveUpdate G g j isRoot t σ).color = σ.color ∧
      (recursiveUpdate G g j isRoot t σ).W = σ.W ∧
      (recursiveUpdate G g j isRoot t σ).calls = σ.calls := by
  induction t generalizing isRoot σ with
  | leaf a => exact ⟨rfl, rfl, rfl⟩
  | node l r ihl ihr =>
    simp only [recursiveUpdate]
    split_ifs
    · rw [nodeStep_color, nodeStep_W, nodeStep_calls]
      exact ihl false σ
    · rw [nodeStep_color, nodeStep_W, nodeStep_calls]
      exact ihr false σ
    · exact ⟨rfl, rfl, rfl⟩

variable (G g) in
/-- `RecursiveUpdate` from the leaf `j` changes only the counters of the ancestors of `j`. -/
theorem recursiveUpdate_ctr_of_notMem (j : X) (t : GeneTree X) (isRoot : Bool) (σ : State X k)
    {g' : Fin k} {U : Finset X} (h : g' ≠ g ∨ j ∉ U) :
    (recursiveUpdate G g j isRoot t σ).ctr g' U = σ.ctr g' U := by
  induction t generalizing isRoot σ with
  | leaf a => rfl
  | node l r ihl ihr =>
    simp only [recursiveUpdate]
    split_ifs with hl hr
    · rw [nodeStep_ctr_of_ne isRoot
        (h.imp id fun hj e => hj (by rw [e]; exact mem_union_left _ hl))]
      exact ihl false σ
    · rw [nodeStep_ctr_of_ne isRoot
        (h.imp id fun hj e => hj (by rw [e]; exact mem_union_right _ hr))]
      exact ihr false σ
    · rfl

variable (G g) in
/-- `RecursiveUpdate` keeps `Q - fourSum`. -/
theorem recursiveUpdate_Q_sub (𝒢 : Fin k → GeneTreeData X) (j : X) (t : GeneTree X)
    (ht : t.clusters ⊆ (𝒢 g).tree.clusters) (isRoot : Bool) (σ : State X k) :
    (recursiveUpdate G g j isRoot t σ).Q - fourSum 𝒢 (recursiveUpdate G g j isRoot t σ) =
      σ.Q - fourSum 𝒢 σ := by
  induction t generalizing isRoot σ with
  | leaf a => rfl
  | node l r ihl ihr =>
    have hcw : l.leafSet ∪ r.leafSet ∈ (𝒢 g).tree.clusters :=
      ht (by rw [GeneTree.clusters]; exact mem_insert_self _ _)
    have hl : l.clusters ⊆ (𝒢 g).tree.clusters := fun U hU =>
      ht (by rw [GeneTree.clusters, mem_insert, mem_union]; exact Or.inr (Or.inl hU))
    have hr : r.clusters ⊆ (𝒢 g).tree.clusters := fun U hU =>
      ht (by rw [GeneTree.clusters, mem_insert, mem_union]; exact Or.inr (Or.inr hU))
    simp only [recursiveUpdate]
    split_ifs
    · rw [nodeStep_Q_sub 𝒢 hcw isRoot]
      exact ihl hl false σ
    · rw [nodeStep_Q_sub 𝒢 hcw isRoot]
      exact ihr hr false σ
    · rfl

/-- **`RecursiveUpdate` makes the counters correct** (proof of Proposition 5): when the counters
of the nodes of the subtree `t` that are not ancestors of the leaf `j` are correct for the coloring,
the walk from the parent of `j` to the root of `t` makes the counters of all nodes of `t`
correct. -/
theorem recursiveUpdate_correct [Fintype X] (hG : G.tree.leaves.Nodup) (j : X) (t : GeneTree X) :
    ∀ (isRoot : Bool) (σ : State X k), t.internalNodes ⊆ G.tree.internalNodes →
      t.clusters ⊆ G.tree.clusters → j ∈ t.leafSet → (t.leafSet ∈ G.edges ↔ isRoot = false) →
      (∀ U ∈ t.clusters, (j ∉ U ∨ U = {j}) → NodeCorrect G (σ.color g) U (σ.ctr g U)) →
      ∀ U ∈ t.clusters,
        NodeCorrect G (σ.color g) U ((recursiveUpdate G g j isRoot t σ).ctr g U) := by
  induction t with
  | leaf a =>
    intro isRoot σ _ _ hj _ hpre U hU
    rw [GeneTree.leafSet_leaf, mem_singleton] at hj
    rw [GeneTree.clusters, mem_singleton] at hU
    subst hj hU
    exact hpre _ (mem_singleton_self _) (Or.inr rfl)
  | node l r ihl ihr =>
    intro isRoot σ hsub hcl hj hroot hpre U hU
    have hn : (l, r) ∈ G.tree.internalNodes := hsub (by simp [GeneTree.internalNodes])
    have h := isChildPair_of_mem_internalNodes hG hn
    have hsubl : l.internalNodes ⊆ G.tree.internalNodes := fun v hv =>
      hsub (by simp only [GeneTree.internalNodes, List.mem_append]; exact Or.inl (Or.inl hv))
    have hsubr : r.internalNodes ⊆ G.tree.internalNodes := fun v hv =>
      hsub (by simp only [GeneTree.internalNodes, List.mem_append]; exact Or.inl (Or.inr hv))
    have hmeml : ∀ V ∈ l.clusters, V ∈ (GeneTree.node l r).clusters := fun V hV => by
      rw [GeneTree.clusters, mem_insert, mem_union]; exact Or.inr (Or.inl hV)
    have hmemr : ∀ V ∈ r.clusters, V ∈ (GeneTree.node l r).clusters := fun V hV => by
      rw [GeneTree.clusters, mem_insert, mem_union]; exact Or.inr (Or.inr hV)
    have hroot' : l.leafSet ∪ r.leafSet ∈ G.edges ↔ isRoot = false := by
      rw [← GeneTree.leafSet_node]; exact hroot
    have hneL : ∀ V ∈ l.clusters, V ≠ l.leafSet ∪ r.leafSet := fun V hV e =>
      h.not_union_subset_left (e ▸ GeneTree.subset_leafSet_of_mem_clusters hV)
    have hneR : ∀ V ∈ r.clusters, V ≠ l.leafSet ∪ r.leafSet := fun V hV e =>
      h.symm.not_union_subset_left
        (union_comm l.leafSet r.leafSet ▸ e ▸ GeneTree.subset_leafSet_of_mem_clusters hV)
    rw [GeneTree.clusters, mem_insert, mem_union] at hU
    simp only [recursiveUpdate]
    by_cases hjl : j ∈ l.leafSet
    · rw [ite_eq_left hjl]
      set σm := recursiveUpdate G g j false l σ with hσm
      have hcol : σm.color = σ.color := (recursiveUpdate_color_W_calls G g j l false σ).1
      have hl := ihl false σ hsubl (fun V hV => hcl (hmeml V hV)) hjl
        ⟨fun _ => rfl, fun _ => h.left_mem⟩ (fun V hV => hpre V (hmeml V hV))
      have hr : ∀ V ∈ r.clusters, NodeCorrect G (σ.color g) V (σm.ctr g V) := fun V hV => by
        have hjV : j ∉ V := fun hjV => disjoint_left.1 h.disjoint hjl
          (GeneTree.subset_leafSet_of_mem_clusters hV hjV)
        rw [hσm, recursiveUpdate_ctr_of_notMem G g j l false σ (Or.inr hjV)]
        exact hpre V (hmemr V hV) (Or.inl hjV)
      rcases hU with rfl | hU | hU
      · have := nodeStep_correct (σ := σm) hG hn
          (by rw [hcol]; exact (hl _ (GeneTree.leafSet_mem_clusters l)).1 h.left_mem)
          (by rw [hcol]; exact (hr _ (GeneTree.leafSet_mem_clusters r)).1 h.right_mem)
          isRoot hroot'
        rwa [hcol] at this
      · rw [nodeStep_ctr_of_ne isRoot (Or.inr (hneL U hU))]
        exact hl U hU
      · rw [nodeStep_ctr_of_ne isRoot (Or.inr (hneR U hU))]
        exact hr U hU
    · have hjr : j ∈ r.leafSet := by
        rw [GeneTree.leafSet_node, mem_union] at hj
        exact hj.resolve_left hjl
      rw [ite_eq_right hjl, ite_eq_left hjr]
      set σm := recursiveUpdate G g j false r σ with hσm
      have hcol : σm.color = σ.color := (recursiveUpdate_color_W_calls G g j r false σ).1
      have hr := ihr false σ hsubr (fun V hV => hcl (hmemr V hV)) hjr
        ⟨fun _ => rfl, fun _ => h.right_mem⟩ (fun V hV => hpre V (hmemr V hV))
      have hl : ∀ V ∈ l.clusters, NodeCorrect G (σ.color g) V (σm.ctr g V) := fun V hV => by
        have hjV : j ∉ V := fun hjV => disjoint_left.1 h.disjoint
          (GeneTree.subset_leafSet_of_mem_clusters hV hjV) hjr
        rw [hσm, recursiveUpdate_ctr_of_notMem G g j r false σ (Or.inr hjV)]
        exact hpre V (hmeml V hV) (Or.inl hjV)
      rcases hU with rfl | hU | hU
      · have := nodeStep_correct (σ := σm) hG hn
          (by rw [hcol]; exact (hl _ (GeneTree.leafSet_mem_clusters l)).1 h.left_mem)
          (by rw [hcol]; exact (hr _ (GeneTree.leafSet_mem_clusters r)).1 h.right_mem)
          isRoot hroot'
        rwa [hcol] at this
      · rw [nodeStep_ctr_of_ne isRoot (Or.inr (hneL U hU))]
        exact hl U hU
      · rw [nodeStep_ctr_of_ne isRoot (Or.inr (hneR U hU))]
        exact hr U hU

end AlgorithmS1

end NodeSteps

/-! ### The counters depend only on the colors of the leaves below the node -/

namespace AlgorithmS1

section Congr

variable [DecidableEq X] {G : GeneTreeData X} {col col' : X → Option Color} {U : Finset X}

omit [DecidableEq X] in
/-- `L_w^X` depends only on the colors of the leaves below `w`. -/
theorem coloredIn_congr (h : ∀ i ∈ U, col i = col' i) (x : Color) :
    coloredIn col U x = coloredIn col' U x :=
  filter_congr fun i hi => by rw [h i hi]

/-- The pairs of colored leaves below `w` depend only on their colors. -/
theorem colorPairs_congr (h : ∀ i ∈ U, col i = col' i) (x y : Color) :
    colorPairs col U x y = colorPairs col' U x y := by
  refine filter_congr fun P hP => ?_
  have hPU := (mem_powersetCard.1 hP).1
  constructor
  · rintro ⟨i, hi, j, hj, hij, h1, h2⟩
    exact ⟨i, hi, j, hj, hij, (h i (hPU hi)).symm.trans h1, (h j (hPU hj)).symm.trans h2⟩
  · rintro ⟨i, hi, j, hj, hij, h1, h2⟩
    exact ⟨i, hi, j, hj, hij, (h i (hPU hi)).trans h1, (h j (hPU hj)).trans h2⟩

/-- A quartet's coloring depends only on the colors of its taxa. -/
theorem isColoredQuartet_of_eqOn {s : QuartetTree X} (h : ∀ a ∈ s.taxa, col a = col' a)
    {x : Color} (hs : IsColoredQuartet col x s) : IsColoredQuartet col' x s := by
  obtain ⟨P, hP, hPx, ⟨b, hb, hcb⟩, ⟨c, hc, hcc⟩⟩ := hs
  exact ⟨P, hP, fun a ha => (h a (s.subset_taxa hP ha)).symm.trans (hPx a ha),
    ⟨b, hb, (h b (sdiff_subset hb)).symm.trans hcb⟩,
    ⟨c, hc, (h c (sdiff_subset hc)).symm.trans hcc⟩⟩

/-- The counters of Table S1 at `w` depend only on the colors of the leaves below `w`. -/
theorem nodeCorrect_congr [Fintype X] (h : ∀ i ∈ U, col i = col' i) {c : Counters}
    (hc : NodeCorrect G col U c) : NodeCorrect G col' U c := by
  have h1 : ∀ x, counterOne G col U x = counterOne G col' U x := fun x => by
    rw [counterOne, counterOne, coloredIn_congr h]
  have h2 : ∀ x y, counterPlus G col U x y = counterPlus G col' U x y := fun x y => by
    rw [counterPlus, counterPlus, colorPairs_congr h]
  have h3 : ∀ x y, counterMinus G col U x y = counterMinus G col' U x y := fun x y => by
    rw [counterMinus, counterMinus, colorPairs_congr h]
  have h4 : ∀ x y z, counterThree G col U x y z = counterThree G col' U x y z := fun x y z => by
    simp only [counterThree, colorPairs_congr h, coloredIn_congr h]
  have h5 : ∀ x, counterFour G col U x = counterFour G col' U x := fun x => by
    refine sum_congr rfl fun s _ => ?_
    by_cases hm : G.IsMRCA U s.taxa
    · have h' : ∀ a ∈ s.taxa, col a = col' a := fun a ha => h a (hm.2.1 ha)
      by_cases hs : IsColoredQuartet col x s
      · rw [ite_eq_left ⟨hs, hm⟩, ite_eq_left ⟨isColoredQuartet_of_eqOn h' hs, hm⟩]
      · rw [ite_eq_right (fun h'' => hs h''.1), ite_eq_right (fun h'' => hs
          (isColoredQuartet_of_eqOn (fun a ha => (h' a ha).symm) h''.1))]
    · rw [ite_eq_right (fun h'' => hm h''.2), ite_eq_right (fun h'' => hm h''.2)]
  refine ⟨fun he => ?_, fun x => (hc.2 x).trans (h5 x)⟩
  have hc' := hc.1 he
  exact ⟨fun x => (hc'.one x).trans (h1 x), fun x => (hc'.plus_self x).trans (h2 x x),
    fun x => (hc'.plus_succ x).trans (h2 x _), fun x => (hc'.minus_self x).trans (h3 x x),
    fun x => (hc'.minus_succ x).trans (h3 x _),
    fun x y hxy => (hc'.three_self x y hxy).trans (h4 x x y),
    fun x => (hc'.three_succ x).trans (h4 _ _ x)⟩

end Congr

end AlgorithmS1

/-! ### `UpdateCounters` and `ColorLeafSet` keep the invariant -/

section Invariant

variable [Fintype X] [DecidableEq X] {k : ℕ}

namespace AlgorithmS1

/-- Lines 43-45 of Algorithm S1: the state of `UpdateCounters(leaf of j, X)` before
`RecursiveUpdate`. -/
noncomputable def leafUpdate (G : GeneTreeData X) (g : Fin k) (j : X) (x : Color) (σ : State X k) :
    State X k :=
  { σ with
    ctr := Function.update σ.ctr g (Function.update (σ.ctr g) {j}
      { σ.ctr g {j} with one := fun t => if t = x then Real.exp (-G.len {j}) else 0 })
    color := Function.update σ.color g (Function.update (σ.color g) j (some x))
    calls := Function.update σ.calls g (σ.calls g + 1)
    visits := σ.visits + 1 }

omit [Fintype X] in
/-- `UpdateCounters` is `leafUpdate` followed by `RecursiveUpdate`. -/
theorem updateCounters_eq (G : GeneTreeData X) (g : Fin k) (j : X) (x : Color) (σ : State X k) :
    updateCounters G g j x σ = recursiveUpdate G g j true G.tree (leafUpdate G g j x σ) := rfl

omit [Fintype X] in
/-- `UpdateCounters` colors the leaf `j` of the gene tree `g` with `X`, and keeps the table; it
counts one call on `g`. -/
theorem updateCounters_color_W_calls (G : GeneTreeData X) (g : Fin k) (j : X) (x : Color)
    (σ : State X k) :
    (updateCounters G g j x σ).color =
        Function.update σ.color g (Function.update (σ.color g) j (some x)) ∧
      (updateCounters G g j x σ).W = σ.W ∧
      (updateCounters G g j x σ).calls = Function.update σ.calls g (σ.calls g + 1) := by
  rw [updateCounters_eq]
  obtain ⟨h1, h2, h3⟩ := recursiveUpdate_color_W_calls G g j G.tree true (leafUpdate G g j x σ)
  exact ⟨h1, h2, h3⟩

end AlgorithmS1

/-- The invariant gives the correctness of the counters of every node. -/
theorem Inv.nodeCorrect {𝒢 : Fin k → GeneTreeData X} {σ : State X k} (hσ : Inv 𝒢 σ) (g : Fin k)
    {U : Finset X} (hU : U ∈ (𝒢 g).tree.clusters) :
    NodeCorrect (𝒢 g) (σ.color g) U (σ.ctr g U) :=
  ⟨fun he => hσ.edges g U he, hσ.four g U hU⟩

/-- The invariant from the correctness of the counters of every node and `Q = fourSum`. -/
theorem Inv.of_nodeCorrect {𝒢 : Fin k → GeneTreeData X} {σ : State X k}
    (h : ∀ g, ∀ U ∈ (𝒢 g).tree.clusters, NodeCorrect (𝒢 g) (σ.color g) U (σ.ctr g U))
    (hQ : σ.Q = fourSum 𝒢 σ) : Inv 𝒢 σ :=
  ⟨fun g U hU => (h g U (mem_clusters_of_mem_edges hU)).1 hU,
    fun g U hU x => (h g U hU).2 x, hQ⟩

namespace AlgorithmS1

omit [Fintype X] in
/-- `fourSum` depends only on the counters `w_{XX|YZ}`. -/
theorem fourSum_congr (𝒢 : Fin k → GeneTreeData X) {σ σ' : State X k}
    (h : ∀ g U, (σ'.ctr g U).four = (σ.ctr g U).four) : fourSum 𝒢 σ' = fourSum 𝒢 σ := by
  simp only [fourSum, h]

end AlgorithmS1

end Invariant

section Proposition5

variable [Fintype X] [DecidableEq X] {k : ℕ}

/-- The initial state satisfies the invariant: no leaf is colored and every counter is `0`. -/
theorem Inv.init (𝒢 : Fin k → GeneTreeData X) : Inv 𝒢 (State.init : State X k) := by
  have hc : ∀ (U : Finset X) (x : Color), coloredIn (fun _ => none) U x = ∅ := fun U x =>
    filter_false_of_mem fun _ _ h => by simp at h
  have hp : ∀ (U : Finset X) (x y : Color), colorPairs (fun _ => none) U x y = ∅ := fun U x y =>
    filter_false_of_mem fun _ _ ⟨_, _, _, _, _, h, _⟩ => by simp at h
  have h4 : ∀ (G : GeneTreeData X) (U : Finset X) (x : Color),
      counterFour G (fun _ => none) U x = 0 := fun G U x =>
    sum_eq_zero fun s _ => ite_eq_right fun ⟨⟨_, _, _, _, ⟨c, _, hc⟩⟩, _⟩ => by simp at hc
  refine ⟨fun g U _ => ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x y _ => ?_, fun x => ?_⟩, fun g U _ x => ?_, ?_⟩ <;>
    simp [State.init, Counters.zero, counterOne, counterPlus, counterMinus, counterThree, hc, hp,
      h4]

/-- `UpdateCounters` keeps the invariant, for the coloring with the leaf `j` of `G` recolored. -/
theorem Inv.updateCounters {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {σ : State X k} (hσ : Inv 𝒢 σ) {g : Fin k} {j : X} (hj : j ∈ (𝒢 g).leafSet) (x : Color) :
    Inv 𝒢 (updateCounters (𝒢 g) g j x σ) := by
  rw [updateCounters_eq]
  set σ₁ := leafUpdate (𝒢 g) g j x σ with hσ₁
  have hcolg : σ₁.color g = Function.update (σ.color g) j (some x) := by
    simp [σ₁, leafUpdate]
  have hcolne : ∀ g' ≠ g, σ₁.color g' = σ.color g' := fun g' hg' => by
    simp [σ₁, leafUpdate, Function.update_of_ne hg']
  have hctrne : ∀ g' U, g' ≠ g ∨ U ≠ {j} → σ₁.ctr g' U = σ.ctr g' U := by
    rintro g' U (hg' | hU)
    · simp [σ₁, leafUpdate, Function.update_of_ne hg']
    · by_cases hg' : g' = g
      · subst hg'
        simp [σ₁, leafUpdate, Function.update_of_ne hU]
      · simp [σ₁, leafUpdate, Function.update_of_ne hg']
  have hctrj : σ₁.ctr g {j} = { σ.ctr g {j} with
      one := fun t => if t = x then Real.exp (-(𝒢 g).len {j}) else 0 } := by
    simp [σ₁, leafUpdate]
  have hfour : ∀ g' U, (σ₁.ctr g' U).four = (σ.ctr g' U).four := by
    intro g' U
    by_cases h : g' = g ∧ U = {j}
    · obtain ⟨rfl, rfl⟩ := h
      rw [hctrj]
    · rw [hctrne g' U (not_and_or.1 h)]
  have hjU : {j} ∈ (𝒢 g).tree.clusters := singleton_mem_clusters hj
  have hpre : ∀ U ∈ (𝒢 g).tree.clusters, (j ∉ U ∨ U = {j}) →
      NodeCorrect (𝒢 g) (σ₁.color g) U (σ₁.ctr g U) := by
    rintro U hU (hjU' | rfl)
    · rw [hctrne g U (Or.inr fun e => hjU' (e ▸ mem_singleton_self j)), hcolg]
      exact nodeCorrect_congr (fun i hi => (Function.update_of_ne
        (fun e : i = j => hjU' (e ▸ hi)) _ _).symm) (hσ.nodeCorrect g hU)
    · rw [hctrj, hcolg]
      have hz := fun a b d => counter_leaf_eq_zero (G := 𝒢 g) (σ.color g) j a b d
      have hz' := fun a b d =>
        counter_leaf_eq_zero (G := 𝒢 g) (Function.update (σ.color g) j (some x)) j a b d
      have hc := hσ.nodeCorrect g hU
      refine ⟨fun he => ?_, fun a => ?_⟩
      · have hc' := hc.1 he
        refine ⟨fun t => ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_,
          fun a b _ => ?_, fun a => ?_⟩
        · rw [counterOne_leaf _ he, Function.update_self]
          simp only [Option.some.injEq, eq_comm]
        · rw [hc'.plus_self, (hz a a a).1, (hz' a a a).1]
        · rw [hc'.plus_succ, (hz a (a + 1) a).1, (hz' a (a + 1) a).1]
        · rw [hc'.minus_self, (hz a a a).2.1, (hz' a a a).2.1]
        · rw [hc'.minus_succ, (hz a (a + 1) a).2.1, (hz' a (a + 1) a).2.1]
        · rw [hc'.three_self a b ‹_›, (hz a a b).2.2.1, (hz' a a b).2.2.1]
        · rw [hc'.three_succ, (hz (a + 1) (a + 2) a).2.2.1, (hz' (a + 1) (a + 2) a).2.2.1]
      · rw [hc.2 a, (hz a a a).2.2.2, (hz' a a a).2.2.2]
  have hroot : (𝒢 g).tree.leafSet ∈ (𝒢 g).edges ↔ true = false :=
    ⟨fun h => absurd h (by simp [GeneTreeData.edges]), fun h => absurd h (by decide)⟩
  have hcorr := recursiveUpdate_correct (G := 𝒢 g) (g := g) (hG g) j (𝒢 g).tree true σ₁
    (List.Subset.refl _) subset_rfl hj hroot hpre
  have hcol' := (recursiveUpdate_color_W_calls (𝒢 g) g j (𝒢 g).tree true σ₁).1
  refine Inv.of_nodeCorrect (fun g' U hU => ?_) ?_
  · by_cases hg : g' = g
    · subst hg
      rw [hcol']
      exact hcorr U hU
    · rw [recursiveUpdate_ctr_of_notMem _ _ _ _ _ _ (Or.inl hg), hcol', hctrne g' U (Or.inl hg),
        hcolne g' hg]
      exact hσ.nodeCorrect g' hU
  · have h1 := recursiveUpdate_Q_sub (𝒢 g) g 𝒢 j (𝒢 g).tree subset_rfl true σ₁
    have h2 : σ₁.Q = σ.Q := rfl
    have h3 := fourSum_congr 𝒢 hfour
    have h4 : σ.Q = fourSum 𝒢 σ := hσ.Q_eq
    linarith

namespace AlgorithmS1

/-- One step of `ColorLeafSet` (line 11): `W[T] ← UpdateCounters(leaf of j in G, X)`. -/
noncomputable def colorStep (𝒢 : Fin k → GeneTreeData X) (x : Color)
    (T : Option (Tripartition X)) (g : Fin k) (σ : State X k) (j : X) : State X k :=
  let σ' := updateCounters (𝒢 g) g j x σ
  match T with
  | some t => { σ' with W := Function.update σ'.W t (some σ'.Q) }
  | none => σ'

omit [Fintype X] in
/-- `ColorLeafSet` is a fold of `colorStep` over the gene trees and their leaves in `L*`. -/
theorem colorLeafSet_eq (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) :
    colorLeafSet 𝒢 L x T σ = (List.finRange k).foldl (fun σ g =>
      (L ∩ (𝒢 g).leafSet).toList.foldl (colorStep 𝒢 x T g) σ) σ := rfl

omit [Fintype X] in
/-- A step of `ColorLeafSet` changes the counters, the coloring, `Q` and the numbers of calls as
`UpdateCounters` does. -/
theorem colorStep_eq (𝒢 : Fin k → GeneTreeData X) (x : Color) (T : Option (Tripartition X))
    (g : Fin k) (σ : State X k) (j : X) :
    (colorStep 𝒢 x T g σ j).ctr = (updateCounters (𝒢 g) g j x σ).ctr ∧
      (colorStep 𝒢 x T g σ j).color = (updateCounters (𝒢 g) g j x σ).color ∧
      (colorStep 𝒢 x T g σ j).Q = (updateCounters (𝒢 g) g j x σ).Q ∧
      (colorStep 𝒢 x T g σ j).calls = (updateCounters (𝒢 g) g j x σ).calls := by
  cases T <;> exact ⟨rfl, rfl, rfl, rfl⟩

end AlgorithmS1

/-- A step of `ColorLeafSet` keeps the invariant. -/
theorem Inv.colorStep {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {σ : State X k} (hσ : Inv 𝒢 σ) (x : Color) (T : Option (Tripartition X)) {g : Fin k} {j : X}
    (hj : j ∈ (𝒢 g).leafSet) : Inv 𝒢 (colorStep 𝒢 x T g σ j) := by
  have h := hσ.updateCounters hG hj x
  obtain ⟨h1, h2, h3, -⟩ := colorStep_eq 𝒢 x T g σ j
  exact ⟨fun g U hU => h1 ▸ h2 ▸ h.edges g U hU, fun g U hU => h1 ▸ h2 ▸ h.four g U hU,
    h1 ▸ h3 ▸ h.Q_eq⟩

namespace AlgorithmS1

omit [Fintype X] in
/-- A step of `ColorLeafSet` colors the leaf `j` of `g` with `X`. -/
theorem colorStep_color (𝒢 : Fin k → GeneTreeData X) (x : Color) (T : Option (Tripartition X))
    (g : Fin k) (σ : State X k) (j : X) :
    (colorStep 𝒢 x T g σ j).color =
      Function.update σ.color g (Function.update (σ.color g) j (some x)) := by
  rw [(colorStep_eq 𝒢 x T g σ j).2.1, (updateCounters_color_W_calls (𝒢 g) g j x σ).1]

omit [Fintype X] in
/-- A step of `ColorLeafSet` counts one call of `UpdateCounters` on `g`. -/
theorem colorStep_calls (𝒢 : Fin k → GeneTreeData X) (x : Color) (T : Option (Tripartition X))
    (g : Fin k) (σ : State X k) (j : X) :
    (colorStep 𝒢 x T g σ j).calls = Function.update σ.calls g (σ.calls g + 1) := by
  rw [(colorStep_eq 𝒢 x T g σ j).2.2.2, (updateCounters_color_W_calls (𝒢 g) g j x σ).2.2]

omit [Fintype X] in
/-- A step of `ColorLeafSet` with the tripartition `T` assigns the table only at `T`. -/
theorem colorStep_W_of_ne (𝒢 : Fin k → GeneTreeData X) (x : Color) {T : Option (Tripartition X)}
    {t : Tripartition X} (ht : T ≠ some t) (g : Fin k) (σ : State X k) (j : X) :
    (colorStep 𝒢 x T g σ j).W t = σ.W t := by
  have hW := (updateCounters_color_W_calls (𝒢 g) g j x σ).2.1
  cases T with
  | none => exact congrFun hW t
  | some t' =>
    have : t ≠ t' := fun e => ht (e ▸ rfl)
    simp only [colorStep, Function.update_of_ne this, hW]

omit [Fintype X] in
/-- A step of `ColorLeafSet` with the tripartition `T` sets `W[T]` to the returned `Q`. -/
theorem colorStep_W_self (𝒢 : Fin k → GeneTreeData X) (x : Color) (t : Tripartition X)
    (g : Fin k) (σ : State X k) (j : X) :
    (colorStep 𝒢 x (some t) g σ j).W t = some (colorStep 𝒢 x (some t) g σ j).Q := by
  simp only [colorStep, Function.update_self]

omit [Fintype X] in
/-- The coloring after `ColorLeafSet`'s steps on the leaves `js` of `g`. -/
theorem foldl_colorStep_color (𝒢 : Fin k → GeneTreeData X) (x : Color)
    (T : Option (Tripartition X)) (g : Fin k) (js : List X) (σ : State X k) :
    (js.foldl (colorStep 𝒢 x T g) σ).color =
      Function.update σ.color g (fun i => if i ∈ js then some x else σ.color g i) := by
  induction js generalizing σ with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih, colorStep_color, Function.update_idem]
    congr 1
    funext i
    simp only [Function.update_self, List.mem_cons]
    by_cases hi : i ∈ js
    · simp [hi]
    · by_cases hij : i = j
      · subst hij
        simp
      · simp [hi, hij]

omit [Fintype X] in
/-- The numbers of calls after `ColorLeafSet`'s steps on the leaves `js` of `g`. -/
theorem foldl_colorStep_calls (𝒢 : Fin k → GeneTreeData X) (x : Color)
    (T : Option (Tripartition X)) (g : Fin k) (js : List X) (σ : State X k) :
    (js.foldl (colorStep 𝒢 x T g) σ).calls =
      Function.update σ.calls g (σ.calls g + js.length) := by
  induction js generalizing σ with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih, colorStep_calls, Function.update_idem, Function.update_self,
      List.length_cons, add_assoc, add_comm 1 js.length]

omit [Fintype X] in
/-- The coloring after `ColorLeafSet`'s steps on the gene trees `gs`. -/
theorem foldl_colorLeafSet_color (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (gs : List (Fin k)) (hgs : gs.Nodup) (σ : State X k)
    (g' : Fin k) :
    (gs.foldl (fun σ g => (L ∩ (𝒢 g).leafSet).toList.foldl (colorStep 𝒢 x T g) σ) σ).color g' =
      if g' ∈ gs then recolor (σ.color g') (L ∩ (𝒢 g').leafSet) x else σ.color g' := by
  induction gs generalizing σ with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih (List.nodup_cons.1 hgs).2, foldl_colorStep_color]
    by_cases hg : g' = g
    · subst hg
      have : g' ∉ gs := (List.nodup_cons.1 hgs).1
      simp only [this, ite_false, List.mem_cons, true_or, ite_true, Function.update_self]
      funext i
      simp [recolor]
    · simp [hg]

omit [Fintype X] in
/-- The numbers of calls after `ColorLeafSet`'s steps on the gene trees `gs`. -/
theorem foldl_colorLeafSet_calls (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (gs : List (Fin k)) (hgs : gs.Nodup) (σ : State X k)
    (g' : Fin k) :
    (gs.foldl (fun σ g => (L ∩ (𝒢 g).leafSet).toList.foldl (colorStep 𝒢 x T g) σ) σ).calls g' =
      if g' ∈ gs then σ.calls g' + (L ∩ (𝒢 g').leafSet).card else σ.calls g' := by
  induction gs generalizing σ with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih (List.nodup_cons.1 hgs).2, foldl_colorStep_calls]
    by_cases hg : g' = g
    · subst hg
      have : g' ∉ gs := (List.nodup_cons.1 hgs).1
      simp [this, Function.update_self, length_toList]
    · simp [hg]

omit [Fintype X] in
/-- When `L*` meets the leaves of some gene tree, `ColorLeafSet` with the tripartition `T` leaves
`W[T]` equal to the final `Q`. -/
theorem colorLeafSet_W_self (𝒢 : Fin k → GeneTreeData X) {L : Finset X} (x : Color)
    (t : Tripartition X) (σ : State X k) (hmeet : ∃ g, (L ∩ (𝒢 g).leafSet).Nonempty) :
    (Wastral.colorLeafSet 𝒢 L x (some t) σ).W t =
      some (Wastral.colorLeafSet 𝒢 L x (some t) σ).Q := by
  rw [colorLeafSet_eq]
  have hpres : ∀ (g : Fin k) (σ' : State X k), σ'.W t = some σ'.Q →
      ((L ∩ (𝒢 g).leafSet).toList.foldl (colorStep 𝒢 x (some t) g) σ').W t =
        some ((L ∩ (𝒢 g).leafSet).toList.foldl (colorStep 𝒢 x (some t) g) σ').Q :=
    fun g σ' hσ' => List.foldl_invariant (fun σ'' : State X k => σ''.W t = some σ''.Q) _ _ _ hσ'
      fun σ'' j _ _ => colorStep_W_self 𝒢 x t g σ'' j
  obtain ⟨g, hg⟩ := hmeet
  refine List.foldl_of_exists (fun σ' : State X k => σ'.W t = some σ'.Q) _ _ _
    ⟨g, List.mem_finRange g, fun σ' => ?_⟩ fun σ' g _ hσ' => hpres g σ' hσ'
  obtain ⟨j, hj⟩ := hg
  exact List.foldl_of_exists (fun σ'' : State X k => σ''.W t = some σ''.Q) _ _ _
    ⟨j, mem_toList.2 hj, fun σ'' => colorStep_W_self 𝒢 x t g σ'' j⟩
    fun σ'' j _ _ => colorStep_W_self 𝒢 x t g σ'' j

end AlgorithmS1

/-- `ColorLeafSet` keeps the invariant. -/
theorem Inv.colorLeafSet {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {σ : State X k} (hσ : Inv 𝒢 σ) (L : Finset X) (x : Color) (T : Option (Tripartition X)) :
    Inv 𝒢 (colorLeafSet 𝒢 L x T σ) := by
  rw [colorLeafSet_eq]
  refine List.foldl_invariant _ _ _ _ hσ fun σ' g _ hσ' => ?_
  refine List.foldl_invariant _ _ _ _ hσ' fun σ'' j hj hσ'' => ?_
  exact hσ''.colorStep hG x T (mem_inter.1 (mem_toList.1 hj)).2

/-- Under the invariant, `Q = Σ_G Σ_{h,i,j,k} w_G(hi|jk)` (Table S1) for the current coloring. -/
theorem Inv.Q_eq_counterQ {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {σ : State X k} (hσ : Inv 𝒢 σ) : σ.Q = ∑ g, counterQ (𝒢 g) (σ.color g) := by
  rw [hσ.Q_eq]
  refine sum_congr rfl fun g _ => ?_
  rw [counterQ_eq_sum_counterFour _ (hG g)]
  exact sum_congr rfl fun U hU => sum_congr rfl fun x _ => hσ.four g U hU x

set_option linter.unusedSectionVars false in
/-- `ColorLeafSet(L*, X, ·)` colors the leaves of the species of `L*` with `X` in every gene
tree. -/
theorem colorLeafSet_color (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) (g : Fin k) :
    (colorLeafSet 𝒢 L x T σ).color g = recolor (σ.color g) (L ∩ (𝒢 g).leafSet) x := by
  rw [colorLeafSet_eq, foldl_colorLeafSet_color _ _ _ _ _ (List.nodup_finRange k),
    ite_eq_left (List.mem_finRange g)]

set_option linter.unusedSectionVars false in
/-- `ColorLeafSet(L*, X, ·)` calls `UpdateCounters` once for each leaf of `L*` in each gene tree. -/
theorem colorLeafSet_calls (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) (g : Fin k) :
    (colorLeafSet 𝒢 L x T σ).calls g = σ.calls g + (L ∩ (𝒢 g).leafSet).card := by
  rw [colorLeafSet_eq, foldl_colorLeafSet_calls _ _ _ _ _ (List.nodup_finRange k),
    ite_eq_left (List.mem_finRange g)]

set_option linter.unusedSectionVars false in
/-- `ColorLeafSet` with the tripartition `T` assigns the table only at `T`. -/
theorem colorLeafSet_W_of_ne (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) {t : Tripartition X} (ht : T ≠ some t) :
    (colorLeafSet 𝒢 L x T σ).W t = σ.W t := by
  rw [colorLeafSet_eq]
  refine List.foldl_invariant (fun σ' : State X k => σ'.W t = σ.W t) _ _ _ rfl
    fun σ' g _ hσ' => ?_
  refine List.foldl_invariant (fun σ'' : State X k => σ''.W t = σ.W t) _ _ _ hσ'
    fun σ'' j _ hσ'' => ?_
  exact (colorStep_W_of_ne 𝒢 x ht g σ'' j).trans hσ''

set_option linter.unusedSectionVars false in
/-- When `L*` meets the leaves of no gene tree, `ColorLeafSet` makes no call to `UpdateCounters` and
assigns nothing: `W[T]` is unassigned if it was. This is the case that Proposition 5 has to
exclude. -/
theorem colorLeafSet_W_of_forall_disjoint (𝒢 : Fin k → GeneTreeData X) {L : Finset X}
    (hL : ∀ g, Disjoint L (𝒢 g).leafSet) (x : Color) (T : Option (Tripartition X))
    (σ : State X k) : (colorLeafSet 𝒢 L x T σ).W = σ.W := by
  rw [colorLeafSet_eq]
  refine List.foldl_invariant (fun σ' : State X k => σ'.W = σ.W) _ _ _ rfl
    fun σ' g _ hσ' => ?_
  rw [disjoint_iff_inter_eq_empty.1 (hL g), toList_empty, List.foldl_nil]
  exact hσ'

/-- **Proposition 5** (`supp:prop5`). After `ColorLeafSet(L*, X, T, 𝒢, W)` with a tripartition
`T ≠ ∅`, from a state satisfying the invariant, when coloring `L*` with `X` makes the coloring match
`T` on every gene tree (the condition of line 8), `W[T] = Σ_{G ∈ 𝒢} W(T, G)`. The printed statement
also covers the case where `L*` meets the leaves of no gene tree, in which `W[T]` is never assigned
(`colorLeafSet_W_of_forall_disjoint`); the hypothesis `hmeet` excludes it. -/
theorem colorLeafSet_W_eq {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {σ : State X k} (hσ : Inv 𝒢 σ) {L : Finset X} {x : Color} {t : Tripartition X}
    (hpre : ∀ g, Matches (𝒢 g) (recolor (σ.color g) L x) t)
    (hmeet : ∃ g, (L ∩ (𝒢 g).leafSet).Nonempty) :
    (colorLeafSet 𝒢 L x (some t) σ).W t = some (tripartitionScore 𝒢 t) := by
  rw [colorLeafSet_W_self 𝒢 x t σ hmeet, (hσ.colorLeafSet hG L x (some t)).Q_eq_counterQ hG]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [colorLeafSet_color]
  refine counterQ_eq_tripartitionWeight fun j hj c => ?_
  rw [← hpre g j hj c]
  simp only [recolor, mem_inter, hj, and_true]

end Proposition5

end Wastral
