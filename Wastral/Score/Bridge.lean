module

public import Wastral.Score.Defs
public import Phylogenetics.Tree.AstralDP

/-!
# The weights of a gene tree, its unrooted tree, and the tripartition weights

Zhang, Mirarab 2022, Material and Methods, "Theoretical Results" and "Optimization Algorithm";
Supplementary Algorithm S1 (its caption: "Each gene tree is rooted on an arbitrary branch `e` and
the support of `e` is kept for the branch on one side of the root and zero support is given to the
branch on the other side of root").

## Rooting independence

A `GeneTreeData` represents an unrooted gene tree by one of its rootings (`Wastral.Score.Defs`). Its
unrooted tree is the family of the splits `{C, L_G \ C}` of the clusters `C` other than the root's
(`splits`); the two clusters below the root give one split, the edge `e` of the unrooted tree on
which the root lies, whose length is the sum of their lengths and whose support is
`1 - (1 - s₁)(1 - s₂)` (`splitLength`, `splitSupport`; with the paper's convention `s₂ = 0` this is
`s₁ = s(e)`). `SameUnrooted G G'` says that two rootings have the same leaves, the same splits and
the same merged lengths and supports. Every weight then agrees (`weightHybrid_eq_of_sameUnrooted`
and its companions): the weights depend only on the unrooted gene tree with its lengths and
supports.

`anchorPath` is the internal path of the quartet: the edges between the two anchors of `G↾Q`, the
medians `m(a, b, c)` and `m(b, c, d)` of the paper's definition ("the only node on
`P_G(a, b) ∩ P_G(a, c) ∩ P_G(b, c)` and on `P_G(b, c) ∩ P_G(b, d) ∩ P_G(c, d)`"),
`anchorPath_eq_pathEdges`.

## The four weightings as hybrid weights (`hybrid:special`)

With all lengths `0` the hybrid weight (5) is the support weight (3); with all supports `1` it is
the length weight (4); with both it is the unweighted (2). So the algorithm, which computes hybrid
weights, computes all four.

## Tripartition weights (`eq:W-tri`)

For a node of a species tree with tripartition `A|B|C`, `W(A|B|C, G)` is the total weight of the
quartets anchored at the node, the collection's `Phylogenetics.tripartitionWeight`; the paper's
formula
`(1/2) Σ_{a, b, c} (Σ_{d ∈ A - a} w(ad|bc) + Σ_{d ∈ B - b} w(bd|ac) + Σ_{d ∈ C - c} w(cd|ab))` over
`a ∈ A ∩ L_G`, `b ∈ B ∩ L_G`, `c ∈ C ∩ L_G` equals it, and
`W(S, 𝒢) = (1/2) Σ_{A|B|C ∈ T_S} Σ_G W(A|B|C, G)`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*}

namespace GeneTreeData

section Unrooted

variable [DecidableEq X] (G : GeneTreeData X)

/-- The split of `L_G` given by the edge above the node with cluster `C`: `{C, L_G \ C}`. -/
def splitOf (C : Finset X) : Finset (Finset X) := {C, G.leafSet \ C}

/-- The splits of the unrooted gene tree: those of the edges of the rooted tree. The two edges below
the root give one split. -/
def splits : Finset (Finset (Finset X)) := G.edges.image G.splitOf

/-- The length of the edge of the unrooted tree with split `e`: the total length of the edges of the
rooted tree with that split (the two edges below the root, for the edge on which the root lies). -/
def splitLength (e : Finset (Finset X)) : ℝ :=
  ∑ C ∈ G.edges.filter (fun C => G.splitOf C = e), G.len C

/-- The support of the edge of the unrooted tree with split `e`: `1 - ∏ (1 - s)` over the edges of
the rooted tree with that split; `1 - (1 - s₁)(1 - s₂)` for the edge on which the root lies. -/
def splitSupport (e : Finset (Finset X)) : ℝ :=
  1 - ∏ C ∈ G.edges.filter (fun C => G.splitOf C = e), (1 - G.supp C)

/-- Two rootings of the same unrooted gene tree: the same leaves, the same splits, and on each split
the same merged length and support. -/
structure SameUnrooted (G' : GeneTreeData X) : Prop where
  leafSet_eq : G.leafSet = G'.leafSet
  splits_eq : G.splits = G'.splits
  splitLength_eq : ∀ e ∈ G.splits, G.splitLength e = G'.splitLength e
  splitSupport_eq : ∀ e ∈ G.splits, G.splitSupport e = G'.splitSupport e

variable {G}

/-- `δ_G` depends only on the unrooted gene tree. -/
theorem displays_iff_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G')
    (s : QuartetTree X) : G.Displays s ↔ G'.Displays s := by
  sorry

/-- The unweighted weight (2) depends only on the unrooted gene tree. -/
theorem weightUnweighted_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightUnweighted = G'.weightUnweighted := by
  sorry

/-- The support weight (3) depends only on the unrooted gene tree with its supports. -/
theorem weightSupport_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightSupport = G'.weightSupport := by
  sorry

/-- The length weight (4) depends only on the unrooted gene tree with its lengths. -/
theorem weightLength_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightLength = G'.weightLength := by
  sorry

/-- The hybrid weight (5) depends only on the unrooted gene tree with its lengths and supports. -/
theorem weightHybrid_eq_of_sameUnrooted {G' : GeneTreeData X} (h : G.SameUnrooted G') :
    G.weightHybrid = G'.weightHybrid := by
  sorry

/-- All the weights vanish on a quartet tree whose taxa are not all leaves of the gene tree. -/
theorem weightHybrid_eq_zero_of_not_subset {s : QuartetTree X} (hs : ¬ s.taxa ⊆ G.leafSet) :
    G.weightHybrid s = 0 := by
  sorry

end Unrooted

/-! ### The anchors of a quartet -/

section Anchors

variable [DecidableEq X] (G : GeneTreeData X)

/-- The node with cluster `U` lies on the path `P_G(x, y)` between the leaves `x` and `y`: it lies
above exactly one of them, or it is their most recent common ancestor (it contains both and none of
the clusters strictly inside it does). -/
def OnLeafPath (U : Finset X) (x y : X) : Prop :=
  U ∈ G.tree.clusters ∧ ((x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U) ∨
    (x ∈ U ∧ y ∈ U ∧ ∀ V ∈ G.tree.clusters, V ⊂ U → ¬ (x ∈ V ∧ y ∈ V)))

/-- The edges on the path between the nodes with clusters `U` and `V`: those above exactly one of
them. -/
def pathEdges (U V : Finset X) : Finset (Finset X) :=
  G.edges.filter fun C => (U ⊆ C ∧ ¬ V ⊆ C) ∨ (V ⊆ C ∧ ¬ U ⊆ C)

variable {G} [Fintype X]

/-- `P_G(Q)` is the path between the anchors: for `G↾{a, b, c, d} = ab|cd`, `anchorPath` is the set
of the edges between the node on `P_G(a, b) ∩ P_G(a, c) ∩ P_G(b, c)` and the node on
`P_G(b, c) ∩ P_G(b, d) ∩ P_G(c, d)`. -/
theorem anchorPath_eq_pathEdges (hG : G.tree.leaves.Nodup) {a b c d : X}
    (h : ({a, b, c, d} : Finset X).card = 4) (hs : G.Displays (quartetTree a b c d h))
    {U V : Finset X} (hU : G.OnLeafPath U a b ∧ G.OnLeafPath U a c ∧ G.OnLeafPath U b c)
    (hV : G.OnLeafPath V b c ∧ G.OnLeafPath V b d ∧ G.OnLeafPath V c d) :
    G.anchorPath (quartetTree a b c d h) = G.pathEdges U V := by
  sorry

end Anchors

/-! ### The four weightings as hybrid weights -/

section Special

variable [DecidableEq X] (G : GeneTreeData X)

/-- The gene tree with all lengths `0`. -/
def withLengthZero : GeneTreeData X := { G with len := fun _ => 0 }

/-- The gene tree with all supports `1`. -/
def withSupportOne : GeneTreeData X := { G with supp := fun _ => 1 }

/-- **The support weight is a hybrid weight** (`hybrid:special`): with all lengths `0`, the hybrid
weight (5) is the support weight (3). -/
theorem weightHybrid_withLengthZero : G.withLengthZero.weightHybrid = G.weightSupport := by
  sorry

/-- **The length weight is a hybrid weight** (`hybrid:special`): with all supports `1`, the hybrid
weight (5) is the length weight (4). A displayed quartet has a nonempty path between its anchors, so
`1 - ∏_{P_G(Q)} (1 - 1) = 1`. -/
theorem weightHybrid_withSupportOne : G.withSupportOne.weightHybrid = G.weightLength := by
  sorry

/-- **The unweighted weight is a hybrid weight** (`hybrid:special`): with all lengths `0` and all
supports `1`, the hybrid weight (5) is `δ_G`, the weight (2). -/
theorem weightHybrid_withLengthZero_withSupportOne :
    G.withLengthZero.withSupportOne.weightHybrid = G.weightUnweighted := by
  sorry

end Special

end GeneTreeData

/-! ### Tripartition weights -/

section Tripartition

variable [Fintype X] [DecidableEq X]

/-- `w(xy|zt)`, the weight of the quartet tree with cherries `{x, y}` and `{z, t}`; `0` when the
four taxa are not distinct. -/
def quartetWeight (w : QuartetTree X → ℝ) (x y z t : X) : ℝ :=
  if h : ({x, y, z, t} : Finset X).card = 4 then w (quartetTree x y z t h) else 0

/-- **The tripartition weight** (`eq:W-tri`). For a weighting `w` that vanishes on the quartet trees
whose taxa are not all in `L` (the leaves `L_G` of a gene tree,
`weightHybrid_eq_zero_of_not_subset`), and pairwise disjoint parts, the total weight
`tripartitionWeight w A B C` of the quartet trees anchored at the tripartition `A|B|C` is
`W(A|B|C, G) = (1/2) Σ_{a ∈ A ∩ L, b ∈ B ∩ L, c ∈ C ∩ L} (s_A + s_B + s_C)` with
`s_A = Σ_{d ∈ A ∩ L - a} w(ad|bc)`, `s_B = Σ_{d ∈ B ∩ L - b} w(bd|ac)` and
`s_C = Σ_{d ∈ C ∩ L - c} w(cd|ab)`. -/
theorem tripartitionWeight_eq_half_sum (w : QuartetTree X → ℝ) (L : Finset X)
    (hw : ∀ s : QuartetTree X, ¬ s.taxa ⊆ L → w s = 0) {A B C : Finset X} (hAB : Disjoint A B)
    (hBC : Disjoint B C) (hAC : Disjoint A C) :
    tripartitionWeight w A B C = (1 / 2) * ∑ a ∈ A ∩ L, ∑ b ∈ B ∩ L, ∑ c ∈ C ∩ L,
      (∑ d ∈ (A ∩ L).erase a, quartetWeight w a d b c +
        ∑ d ∈ (B ∩ L).erase b, quartetWeight w b d a c +
        ∑ d ∈ (C ∩ L).erase c, quartetWeight w c d a b) := by
  sorry

/-- **The score as a sum over the nodes** (`eq:W-tri`): for a binary rooted tree `H` with children
`l U`, `r U` at each internal node, `W(S, 𝒢) = (1/2) Σ_{A|B|C ∈ T_S} Σ_G W(A|B|C, G)`, the
tripartitions of the internal nodes of the unrooted tree `S` of `H` being `l U | r U | Uᶜ`. -/
theorem two_mul_score_eq_sum_tripartitionWeight (w : GeneTreeData X → QuartetTree X → ℝ) {k : ℕ}
    (𝒢 : Fin k → GeneTreeData X) {H : Finset (Finset X)} (hH : IsHierarchy H)
    {l r : Finset X → Finset X}
    (hlr : ∀ U ∈ H, 2 ≤ U.card → l U ≠ r U ∧ childClusters H U = {l U, r U}) :
    2 * score w 𝒢 (unroot H) =
      ∑ U ∈ H.filter (fun U => 2 ≤ U.card ∧ U ≠ univ),
        ∑ g, tripartitionWeight (w (𝒢 g)) (l U) (r U) Uᶜ := by
  sorry

end Tripartition

end Wastral
