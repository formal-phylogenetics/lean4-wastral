module

public import Wastral.Score.Bridge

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

/-! ### The recursive equations of Table S1 -/

section TableS1

variable [DecidableEq X] {G : GeneTreeData X} (col : X → Option Color)

/-- **Table S1, `w_X` at a leaf** (`tab:S1`): `e^{-l(e)}` for a leaf colored `X`, `0` otherwise. -/
theorem counterOne_leaf {j : X} (hj : {j} ∈ G.edges) (x : Color) :
    counterOne G col {j} x = if col j = some x then Real.exp (-G.len {j}) else 0 := by
  sorry

/-- **Table S1, `w_X`** (`tab:S1`): `w_X = (u_X + v_X) e^{-l(e)}` at an internal node other than the
root. -/
theorem counterOne_node (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) (x : Color) :
    counterOne G col (l.leafSet ∪ r.leafSet) x =
      (counterOne G col l.leafSet x + counterOne G col r.leafSet x) *
        Real.exp (-G.len (l.leafSet ∪ r.leafSet)) := by
  sorry

/-- **Table S1, `w⁺_{XX}`** (`tab:S1`): `w⁺_{XX} = u⁺_{XX} + v⁺_{XX} + u_X v_X`. -/
theorem counterPlus_node_self (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) (x : Color) :
    counterPlus G col (l.leafSet ∪ r.leafSet) x x =
      counterPlus G col l.leafSet x x + counterPlus G col r.leafSet x x +
        counterOne G col l.leafSet x * counterOne G col r.leafSet x := by
  sorry

/-- **Table S1, `w⁺_{XY}`** (`tab:S1`): `w⁺_{XY} = u⁺_{XY} + v⁺_{XY} + u_X v_Y + u_Y v_X` for
`X ≠ Y`. -/
theorem counterPlus_node_ne (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) {x y : Color}
    (hxy : x ≠ y) :
    counterPlus G col (l.leafSet ∪ r.leafSet) x y =
      counterPlus G col l.leafSet x y + counterPlus G col r.leafSet x y +
        counterOne G col l.leafSet x * counterOne G col r.leafSet y +
        counterOne G col l.leafSet y * counterOne G col r.leafSet x := by
  sorry

/-- **Table S1, `w⁻_{XX}`** (`tab:S1`): `w⁻_{XX} = (u⁻_{XX} + v⁻_{XX} + u_X v_X)(1 - s(e))`. -/
theorem counterMinus_node_self (hG : G.tree.leaves.Nodup) {l r : GeneTree X}
    (hn : (l, r) ∈ G.tree.internalNodes) (he : l.leafSet ∪ r.leafSet ∈ G.edges) (x : Color) :
    counterMinus G col (l.leafSet ∪ r.leafSet) x x =
      (counterMinus G col l.leafSet x x + counterMinus G col r.leafSet x x +
        counterOne G col l.leafSet x * counterOne G col r.leafSet x) *
        (1 - G.supp (l.leafSet ∪ r.leafSet)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Table S1: the counters `w⁺`, `w⁻`, `w_{XY|Z}`, `w_{XX|YZ}` of a leaf are `0`. -/
theorem counter_leaf_eq_zero [Fintype X] (j : X) (x y z : Color) :
    counterPlus G col {j} x y = 0 ∧ counterMinus G col {j} x y = 0 ∧
      counterThree G col {j} x y z = 0 ∧ counterFour G col {j} x = 0 := by
  sorry

/-- **Table S1, `Q`** (`tab:S1`): `Q = Σ_w (w_{AA|BC} + w_{BB|CA} + w_{CC|AB})` over the nodes of
the gene tree (each quartet has one most recent common ancestor). -/
theorem counterQ_eq_sum_counterFour [Fintype X] (hG : G.tree.leaves.Nodup) :
    counterQ G col = ∑ U ∈ G.tree.clusters, ∑ x : Color, counterFour G col U x := by
  sorry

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

/-- **The meaning of `Q`** (Table S1, last row): when the coloring matches the tripartition `t` on
`G`, `Σ_{h,i,j,k} w_G(hi|jk) = W(A ∩ L_G | B ∩ L_G | C ∩ L_G, G)`. -/
theorem counterQ_eq_tripartitionWeight {G : GeneTreeData X} {col : X → Option Color}
    {t : Tripartition X} (h : Matches G col t) :
    counterQ G col = tripartitionWeight G.weightHybrid (t.1 ∩ G.leafSet) (t.2.1 ∩ G.leafSet)
      (t.2.2 ∩ G.leafSet) := by
  sorry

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

/-- The initial state satisfies the invariant: no leaf is colored and every counter is `0`. -/
theorem Inv.init (𝒢 : Fin k → GeneTreeData X) : Inv 𝒢 (State.init : State X k) := by
  sorry

/-- `UpdateCounters` keeps the invariant, for the coloring with the leaf `j` of `G` recolored. -/
theorem Inv.updateCounters {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {σ : State X k} (hσ : Inv 𝒢 σ) {g : Fin k} {j : X} (hj : j ∈ (𝒢 g).leafSet) (x : Color) :
    Inv 𝒢 (updateCounters (𝒢 g) g j x σ) := by
  sorry

/-- `ColorLeafSet` keeps the invariant. -/
theorem Inv.colorLeafSet {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {σ : State X k} (hσ : Inv 𝒢 σ) (L : Finset X) (x : Color) (T : Option (Tripartition X)) :
    Inv 𝒢 (colorLeafSet 𝒢 L x T σ) := by
  sorry

/-- Under the invariant, `Q = Σ_G Σ_{h,i,j,k} w_G(hi|jk)` (Table S1) for the current coloring. -/
theorem Inv.Q_eq_counterQ {𝒢 : Fin k → GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {σ : State X k} (hσ : Inv 𝒢 σ) : σ.Q = ∑ g, counterQ (𝒢 g) (σ.color g) := by
  sorry

/-- `ColorLeafSet(L*, X, ·)` colors the leaves of the species of `L*` with `X` in every gene
tree. -/
theorem colorLeafSet_color (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) (g : Fin k) :
    (colorLeafSet 𝒢 L x T σ).color g = recolor (σ.color g) (L ∩ (𝒢 g).leafSet) x := by
  sorry

/-- `ColorLeafSet(L*, X, ·)` calls `UpdateCounters` once for each leaf of `L*` in each gene tree. -/
theorem colorLeafSet_calls (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) (g : Fin k) :
    (colorLeafSet 𝒢 L x T σ).calls g = σ.calls g + (L ∩ (𝒢 g).leafSet).card := by
  sorry

/-- `ColorLeafSet` with the tripartition `T` assigns the table only at `T`. -/
theorem colorLeafSet_W_of_ne (𝒢 : Fin k → GeneTreeData X) (L : Finset X) (x : Color)
    (T : Option (Tripartition X)) (σ : State X k) {t : Tripartition X} (ht : T ≠ some t) :
    (colorLeafSet 𝒢 L x T σ).W t = σ.W t := by
  sorry

/-- When `L*` meets the leaves of no gene tree, `ColorLeafSet` makes no call to `UpdateCounters` and
assigns nothing: `W[T]` is unassigned if it was. This is the case that Proposition 5 has to
exclude. -/
theorem colorLeafSet_W_of_forall_disjoint (𝒢 : Fin k → GeneTreeData X) {L : Finset X}
    (hL : ∀ g, Disjoint L (𝒢 g).leafSet) (x : Color) (T : Option (Tripartition X))
    (σ : State X k) : (colorLeafSet 𝒢 L x T σ).W = σ.W := by
  sorry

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
  sorry

end Proposition5

end Wastral
