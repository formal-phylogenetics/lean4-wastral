module

public import Phylogenetics.Tree.Defs
public import Phylogenetics.Tree.GeneTree.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Gene trees with branch lengths and supports, and the weighted quartet score

Zhang, Mirarab 2022, Material and Methods, "Common Notations and Background" and "Theoretical
Results", equations (1)-(5).

## The paper's objects

The input gene trees `G` are binary unrooted trees whose leaves carry distinct species of
`L_S = X`; a gene tree may miss species (its leaf set `L_G ⊆ L_S`). Each branch `e` has a length
`l_G(e)` and a support `s_G(e) ∈ [0, 1]`. For a set `Q = {a, b, c, d}` of four leaves,
`δ_G(ab|cd) = 1` when `G` restricted to `Q` has topology `ab|cd`; `P_G(u, v)` is the path between
two nodes and `l_G(u, v)` its length; `P_G(Q)` is the path between the two anchors of `G↾Q` (its
two internal nodes).

## Representation

An unrooted gene tree is represented by a rooting on one of its edges, as Algorithm S1 does
("each gene tree is rooted on an arbitrary branch `e` and the support of `e` is kept for the branch
on one side of the root and zero support is given to the branch on the other side"): a rooted
binary tree `tree` (the collection's `Phylogenetics.GeneTree`) with distinct leaf labels, and for
each node other than the root the length `len C` and the support `supp C` of the edge above it,
indexed by the node's cluster `C` (its set of leaves, which determines the node since labels are
distinct). The two edges below the root together are the edge `e` of the unrooted tree: a path
through the root crosses both, so their lengths add up to `l(e)` and the product `∏ (1 - s)` over
them is `1 - s(e)` when one of them carries `s(e)` and the other `0`. The values at the root's own
cluster are never used. `Wastral.Score.Bridge` proves that `δ_G` and the four weightings depend
only on the unrooted tree (its splits with their lengths and supports).

* `GeneTreeData.edges G`: the clusters of the nodes other than the root (the edges of the rooted
  tree).
* `pathLength G a b`: `l_G(a, b)`, the total length of the edges whose cluster contains exactly one
  of `a`, `b`.
* `displays G s`: `δ_G(s) = 1`, for a quartet tree `s = ab|cd` of the collection
  (`Phylogenetics.QuartetTree`): its four taxa are leaves of `G` and some cluster of `G` meets them
  in a cherry of `s`.
* `anchorPath G s`: `P_G(Q)` for `s = ab|cd`, the edges whose cluster meets `{a, b, c, d}` in `{a, b}`
  or in `{c, d}` (`Wastral.Score.Bridge` proves this is the path between the two anchors of `G↾Q`,
  the medians of `a, b, c` and of `b, c, d`).
* `cherryLength G s`: `l_G(a, b) + l_G(c, d)`.
* `weightUnweighted`, `weightSupport`, `weightLength`, `weightHybrid`: equations (2), (3), (4), (5).
* `score w 𝒢 S`: equation (1), `W(S, 𝒢) = ∑_{G ∈ 𝒢} ∑_{Q ∈ Q(S)} w_G(S↾Q)`, for an unrooted binary
  species tree `S` on `X` given by the sides of its splits; `∑_{Q ∈ Q(S)} w_G(S↾Q)` is the
  collection's `quartetSupport`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*}

/-- A gene tree of wASTRAL's input, represented by a rooting on one of its edges: a rooted binary
tree with leaves labelled by species, the length `len C` and the support `supp C` of the edge
above the node with cluster `C`. See the module docstring for the representation of the unrooted
tree. -/
structure GeneTreeData (X : Type*) where
  /-- The rooted binary tree. -/
  tree : GeneTree X
  /-- The length of the edge above the node with cluster `C`. -/
  len : Finset X → ℝ
  /-- The support of the edge above the node with cluster `C`. -/
  supp : Finset X → ℝ

namespace GeneTreeData

variable [DecidableEq X] (G : GeneTreeData X)

/-- The leaf set `L_G`. -/
def leafSet : Finset X := G.tree.leafSet

/-- The edges of the rooted tree, by the clusters of their lower nodes: every cluster but the
root's. -/
def edges : Finset (Finset X) := G.tree.clusters.erase G.tree.leafSet

/-- A valid gene tree: distinct leaf labels, nonnegative lengths and supports in `[0, 1]` on its
edges. -/
structure IsValid : Prop where
  nodup : G.tree.leaves.Nodup
  len_nonneg : ∀ C ∈ G.edges, 0 ≤ G.len C
  supp_nonneg : ∀ C ∈ G.edges, 0 ≤ G.supp C
  supp_le_one : ∀ C ∈ G.edges, G.supp C ≤ 1

/-- `l_G(a, b)`: the length of the path between the leaves `a` and `b`, the total length of the
edges whose cluster contains exactly one of them. -/
def pathLength (a b : X) : ℝ :=
  ∑ C ∈ G.edges.filter (fun C => (a ∈ C ∧ b ∉ C) ∨ (b ∈ C ∧ a ∉ C)), G.len C

/-- The length of the path between the two taxa of a pair `P = {a, b}`: the edges whose cluster
contains exactly one of them. -/
def pairLength (P : Finset X) : ℝ :=
  ∑ C ∈ G.edges.filter (fun C => (C ∩ P).card = 1), G.len C

/-- **`δ_G`** (`def:delta`). `δ_G(s) = 1`: the four taxa of the quartet tree `s` are leaves of `G`, and `G↾Q` has the
topology `s`, that is, some cluster of `G` meets the four taxa in a cherry of `s`. -/
def Displays (s : QuartetTree X) : Prop :=
  s.taxa ⊆ G.leafSet ∧ ∃ C ∈ G.tree.clusters, C ∩ s.taxa ∈ s.val

/-- `δ_G(s)`, as a number. -/
def delta (s : QuartetTree X) : ℝ := if G.Displays s then 1 else 0

/-- `P_G(Q)` for `s = ab|cd`: the edges between the two anchors of `G↾Q`, those whose cluster
meets `{a, b, c, d}` in `{a, b}` or in `{c, d}`. -/
def anchorPath (s : QuartetTree X) : Finset (Finset X) :=
  G.edges.filter fun C => C ∩ s.taxa ∈ s.val

/-- `l_G(a, b) + l_G(c, d)` for `s = ab|cd`: the total length of the paths within its two
cherries. -/
def cherryLength (s : QuartetTree X) : ℝ := ∑ P ∈ s.val, G.pairLength P

/-- The quartet support `1 - ∏_{e ∈ P_G(Q)} (1 - s_G(e))`. -/
def quartetSupportValue (s : QuartetTree X) : ℝ :=
  1 - ∏ C ∈ G.anchorPath s, (1 - G.supp C)

/-- **Equation (2)** (`eq:2`): unweighted ASTRAL, `w_G(ab|cd) = δ_G(ab|cd)`. -/
def weightUnweighted (s : QuartetTree X) : ℝ := G.delta s

/-- **Equation (3)** (`eq:3`): weighting by support,
`w_G(ab|cd) = (1 - ∏_{e ∈ P_G(Q)} (1 - s_G(e))) δ_G(ab|cd)`. -/
def weightSupport (s : QuartetTree X) : ℝ := G.quartetSupportValue s * G.delta s

/-- **Equation (4)** (`eq:4`): weighting by branch length,
`w_G(ab|cd) = e^{-(l_G(a, b) + l_G(c, d))} δ_G(ab|cd)`. -/
def weightLength (s : QuartetTree X) : ℝ := Real.exp (-G.cherryLength s) * G.delta s

/-- **Equation (5)** (`eq:5`): hybrid weighting,
`w_G(ab|cd) = (1 - ∏_{e ∈ P_G(Q)} (1 - s(e))) e^{-(l_G(a, b) + l_G(c, d))} δ_G(ab|cd)`. -/
def weightHybrid (s : QuartetTree X) : ℝ :=
  G.quartetSupportValue s * Real.exp (-G.cherryLength s) * G.delta s

/-- The gene tree with all lengths multiplied by `c` (the naive model of "Weighting by length"). -/
def scaleLength (c : ℝ) : GeneTreeData X where
  tree := G.tree
  len C := c * G.len C
  supp := G.supp

end GeneTreeData

variable [Fintype X] [DecidableEq X]

/-- **Equation (1)** (`eq:1`): the score `W(S, 𝒢) = ∑_{G ∈ 𝒢} ∑_{Q ∈ Q(S)} w_G(S↾Q)` of an
unrooted binary species tree on `X`, given by the sides of its splits, against the gene trees
`𝒢 : Fin k → GeneTreeData X`, for a weighting `w` (one of `weightUnweighted`, `weightSupport`,
`weightLength`, `weightHybrid`). On a binary tree each set `Q` of four species carries exactly one
displayed quartet tree `S↾Q`, so the inner sum is the collection's `quartetSupport`. -/
def score (w : GeneTreeData X → QuartetTree X → ℝ) {k : ℕ} (𝒢 : Fin k → GeneTreeData X)
    (S : Finset (Finset X)) : ℝ :=
  ∑ i, quartetSupport (w (𝒢 i)) S

end Wastral
