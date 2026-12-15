module

public import Wastral.Length.Coalescent
public import Phylogenetics.Tree.GeneTree.TimedPaths

/-!
# Telescoping sums along the paths of a built timed tree

For a timed tree built by joins (`TimedTree.Built`) and any function `F` of the height, the sum of
`F (parentHeight C) - F (height C)` over the edges on the path from a taxon `x` up to the root, or
up to the most recent common ancestor of `x` and another taxon `y`, telescopes
(`TimedTree.Built.sum_path_fun`, `TimedTree.Built.sum_side_fun`, in lean4-phylogenetics,
`Phylogenetics.Tree.GeneTree.TimedPaths`). With `F` the identity these are the path lengths of
`TimedTree.Built.sum_path`; with `F` an antiderivative of a rate, they are the substitution-unit
lengths of the variable-rate model.

* `TimedTree.Built.pairLength_eq`: the length of the path between two taxa, for edge lengths that
  are increments of `F_x` on the side of `x` and of `F_y` on the side of `y`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics

namespace Wastral

namespace TimedTree

open Phylogenetics.TimedTree

variable {X : Type*} [DecidableEq X]

/-- **The length of the path between two taxa, side by side.** In a gene tree on a built tree
`T` whose edge lengths are increments of `F_x` on the side of `x` and of `F_y` on the side of
`y` (below their most recent common ancestor), the length of the path between `x` and `y` is the
sum of the increments of `F_x` and `F_y` from the two taxa up to their most recent common
ancestor. -/
theorem Built.pairLength_eq {T : TimedTree X} (hT : T.Built) {x y : X} (hxy : x ≠ y)
    (hx : x ∈ T.tree.leafSet) (hy : y ∈ T.tree.leafSet) (G : GeneTreeData X)
    (hG : G.tree = T.tree) (Fx Fy : ℝ → ℝ)
    (hLx : ∀ C ∈ T.tree.clusters, C ≠ T.tree.leafSet → x ∈ C → y ∉ C →
      G.len C = Fx (T.parentHeight C) - Fx (T.height C))
    (hLy : ∀ C ∈ T.tree.clusters, C ≠ T.tree.leafSet → y ∈ C → x ∉ C →
      G.len C = Fy (T.parentHeight C) - Fy (T.height C)) :
    G.pairLength {x, y} = (Fx (T.mrcaHeight {x, y}) - Fx (T.height {x})) +
      (Fy (T.mrcaHeight {x, y}) - Fy (T.height {y})) := by
  have hsplit : (T.tree.clusters.erase T.tree.leafSet).filter
      (fun C => (C ∩ {x, y}).card = 1) =
      (T.tree.clusters.erase T.tree.leafSet).filter (fun C => x ∈ C ∧ y ∉ C) ∪
        (T.tree.clusters.erase T.tree.leafSet).filter (fun C => y ∈ C ∧ x ∉ C) := by
    rw [← filter_or]
    refine filter_congr fun C _ => ?_
    by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
    · have : C ∩ {x, y} = {x, y} := inter_eq_right.2 (insert_subset hxC
        (singleton_subset_iff.2 hyC))
      rw [this, card_pair hxy]
      simp [hxC, hyC]
    · rw [card_inter_pair_eq_one_iff_left hyC]
      simp [hxC, hyC]
    · rw [card_inter_pair_eq_one_iff_right hxC]
      simp [hxC, hyC]
    · have : C ∩ {x, y} = ∅ := by
        ext z
        simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro hz (rfl | rfl)
        · exact hxC hz
        · exact hyC hz
      simp [this, hxC, hyC]
  have hdisj : Disjoint ((T.tree.clusters.erase T.tree.leafSet).filter (fun C => x ∈ C ∧ y ∉ C))
      ((T.tree.clusters.erase T.tree.leafSet).filter (fun C => y ∈ C ∧ x ∉ C)) :=
    disjoint_filter.2 fun C _ h1 h2 => h2.2 h1.1
  unfold GeneTreeData.pairLength GeneTreeData.edges
  rw [hG, hsplit, sum_union hdisj, ← hT.sum_side_fun Fx hxy hx hy, pair_comm x y,
    ← hT.sum_side_fun Fy hxy.symm hy hx]
  congr 1
  · refine sum_congr rfl fun C hC => ?_
    rw [mem_filter, mem_erase] at hC
    exact hLx C hC.1.2 hC.1.1 hC.2.1 hC.2.2
  · refine sum_congr rfl fun C hC => ?_
    rw [mem_filter, mem_erase] at hC
    exact hLy C hC.1.2 hC.1.1 hC.2.1 hC.2.2

end TimedTree

/-! ### Deprecated aliases of declarations of `Phylogenetics` -/

@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.sum_path_fun :=
  Phylogenetics.TimedTree.Built.sum_path_fun
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.sum_side_fun :=
  Phylogenetics.TimedTree.Built.sum_side_fun

end Wastral
