module

public import Wastral.Score.Bridge
public import Wastral.Algorithm.GeneTreeClusters
public import Wastral.Basic.Algebra.BigOperators.PowersetCard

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
        h.subset_left (G.mem_clusters_of_mem_edges hV) (hSV hs) (hSL hs) hU⟩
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
    · exact Or.inl ⟨hC, hiC, h.subset_left (G.mem_clusters_of_mem_edges hC) hiC hi
        (fun hU => hjC (hU (mem_union_right _ hj)))⟩
    · exact Or.inr ⟨hC, hjC, h.symm.subset_left (G.mem_clusters_of_mem_edges hC) hjC hj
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
      exact subset_antisymm hVU (h.union_subset_of_mem (G.mem_clusters_of_mem_edges hV)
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
  ⟨L, G.mem_clusters_of_mem_edges h.left_mem, hPL, fun hkL => disjoint_left.1 h.disjoint hkL hk⟩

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
      exact ⟨hV, hPV, h.subset_left (G.mem_clusters_of_mem_edges hV) (hPV hp) (hPL hp)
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
  fun hm => h.not_union_subset_left (hm.2.2 L (G.mem_clusters_of_mem_edges h.left_mem) hS)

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
      · exact Or.inl ⟨hC, (key h hP hPL hQ hQR C (G.mem_clusters_of_mem_edges hC)).1 h1⟩
      · exact Or.inr ⟨hC, (keyQ C (G.mem_clusters_of_mem_edges hC)).1 h1⟩
    · rintro (⟨hC, h1⟩ | ⟨hC, h1⟩)
      · exact ⟨hC, Or.inl ((key h hP hPL hQ hQR C (G.mem_clusters_of_mem_edges hC)).2 h1)⟩
      · exact ⟨hC, Or.inr ((keyQ C (G.mem_clusters_of_mem_edges hC)).2 h1)⟩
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
      L, G.mem_clusters_of_mem_edges h.left_mem,
      Or.inl ((key h hP hPL hQ hQR L (G.mem_clusters_of_mem_edges h.left_mem)).2 ⟨hPL, subset_rfl⟩)⟩
  rw [pairWeight, ite_eq_left hdisp, hf, prod_union hdisj, neg_add, Real.exp_add]
  simp only [GeneTreeData.suppProdAbove]
  ring

/-- The weight of a quartet tree `A|jk` with `A` and `j` below the left child and `k` below the right
child of a node: `e^{-l(A) - l(P_{j, u}) - l(P_{k, v})} s(P_{m(A), m(A ∪ {j})})` when `j` lies outside
the cluster of `m(A)`, and `0` otherwise. -/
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
      · exact ⟨hC, (keyA C (G.mem_clusters_of_mem_edges hC)).1 h1⟩
      · exact absurd h1 (keyB C (G.mem_clusters_of_mem_edges hC))
    · rintro ⟨hC, h1⟩
      exact ⟨hC, Or.inl ((keyA C (G.mem_clusters_of_mem_edges hC)).2 h1)⟩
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
  · rw [ite_eq_left (hdisp.2 hs), ite_eq_left hs, GeneTreeData.suppProdBetween, ← add_assoc, neg_add,
      Real.exp_add]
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
    have hi'C : i' ∈ C := (mem_inter.1 (by rw [h1]; exact mem_insert_of_mem (mem_singleton_self i') :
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
    have hj'C : j' ∈ C := (mem_inter.1 (by rw [h1]; exact mem_insert_of_mem (mem_singleton_self j') :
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
  rw [weightHybrid, delta, ite_eq_right hs, mul_zero]

/-- Summing the weight of a quartet tree over the nodes, at its most recent common ancestor, gives
its weight. -/
theorem sum_ite_isMRCA [Fintype X] (hG : G.tree.leaves.Nodup) (s : QuartetTree X) :
    ∑ U ∈ G.tree.clusters, (if G.IsMRCA U s.taxa then G.weightHybrid s else 0) =
      G.weightHybrid s := by
  by_cases hd : G.Displays s
  · have hne : s.taxa.Nonempty := card_pos.1 (by rw [s.card_taxa]; norm_num)
    obtain ⟨U, hU⟩ := exists_isMRCA hG hne hd.1
    rw [sum_eq_single_of_mem U hU.1 (fun V _ hne => ite_eq_right (fun hV => hne (hV.eq hU))),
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
    by rw [counterThree, colorPairs_singleton, sum_empty], sum_eq_zero fun s _ => ite_eq_right_iff.2 fun h => absurd h ?_⟩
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
    rw [sum_eq_single x₀ (fun x _ hne => ite_eq_right (fun hx => hne (hx.eq hx₀)))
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
