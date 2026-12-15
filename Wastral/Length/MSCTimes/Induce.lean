module

public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.Coalescent
public import Phylogenetics.Tree.GeneTree.TimedInduce

/-!
# The timed tree induced on a quartet

`TimedTree.restrictQuartet` for trees built by joins at heights growing towards the root
(`TimedTree.Built`), such as the true gene tree of the coalescent (`mscGeneTree_spec`), from the
timed tree that such a tree induces on a set of taxa (lean4-phylogenetics,
`Phylogenetics.TimedTree.Built.induce_spec`). For `e : Fin 4 ↪ X`, write `pre C` for the set of
the `y` with `e y ∈ C` (Mathlib's `Finset.preimage C e e.injective.injOn`).

* `Built.restrictQuartet_spec`: the tree induced on the quartet `e 0, …, e 3` of a built tree on
  all the taxa, with heights measured from `c`, is built on the four taxa; its clusters are the
  nonempty `pre C` for the clusters `C` of `T`; and the most recent common ancestor of a set `D` of
  its taxa is at the height of that of `e(D)` in `T`, minus `c`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics

namespace Wastral

open TimedTree

section Quartet

variable {X : Type*} [DecidableEq X]

/-- The relabelling of a quartet is inverse to its embedding. -/
theorem quartetLabel_eq_some_iff (e : Fin 4 ↪ X) (x : X) (i : Fin 4) :
    quartetLabel e x = some i ↔ e i = x := by
  unfold quartetLabel
  constructor
  · intro h
    simpa using List.find?_some h
  · intro h
    rcases hf : (List.finRange 4).find? (fun j => decide (e j = x)) with _ | j
    · rw [List.find?_eq_none] at hf
      exact absurd (by simpa using h) (hf i (List.mem_finRange i))
    · have hj : e j = x := by simpa using List.find?_some hf
      rw [e.injective (hj.trans h.symm)]

/-- **The timed tree induced on a quartet.** For a built tree `T` on all the taxa, the timed tree
that it induces on the quartet `e 0, …, e 3`, with heights measured from `c`, is built on the four
taxa; its clusters are the nonempty sets of labels of the clusters of `T`, and the most recent
common ancestor of a nonempty set `D` of its taxa is at the height of that of `e(D)` in `T`,
minus `c`. -/
theorem TimedTree.Built.restrictQuartet_spec [Fintype X] {T : TimedTree X} (hT : T.Built)
    (hl : T.tree.leafSet = univ) (e : Fin 4 ↪ X) (c : ℝ) :
    (TimedTree.restrictQuartet T e c).Built ∧
      (TimedTree.restrictQuartet T e c).tree.leafSet = univ ∧
      (∀ D, D ∈ (TimedTree.restrictQuartet T e c).tree.clusters ↔
        D.Nonempty ∧ ∃ C ∈ T.tree.clusters, Finset.preimage C e e.injective.injOn = D) ∧
      ∀ D : Finset (Fin 4), D.Nonempty →
        (TimedTree.restrictQuartet T e c).mrcaHeight D = T.mrcaHeight (D.map e) - c := by
  have hpre : Finset.preimage (T.lower c).tree.leafSet e e.injective.injOn = univ := by
    ext y
    simp [hl]
  obtain ⟨hn, hs⟩ := (hT.lower c).induce_spec (quartetLabel_eq_some_iff e)
  rcases hR : (T.lower c).induce (quartetLabel e) with _ | R
  · rw [hn.1 hR] at hpre
    exact absurd hpre.symm (univ_nonempty.ne_empty)
  · have hRq : TimedTree.restrictQuartet T e c = R := by
      rw [TimedTree.restrictQuartet, hR]
      rfl
    obtain ⟨hRb, hRl, hRc, -, hRm⟩ := hs R hR
    rw [hRq]
    refine ⟨hRb, hRl.trans hpre, fun D => by rw [hRc D]; rfl, fun D hD => ?_⟩
    rw [hRm D hD (hRl.trans hpre ▸ subset_univ D), mrcaHeight_lower T c (hl ▸ subset_univ _)]

end Quartet

/-! ### Deprecated aliases of declarations of `Phylogenetics` and Mathlib -/

@[deprecated (since := "2026-12-14")] protected alias TimedTree.tree_lower :=
  Phylogenetics.TimedTree.tree_lower
@[deprecated (since := "2026-12-14")] protected alias TimedTree.height_lower :=
  Phylogenetics.TimedTree.height_lower
@[deprecated (since := "2026-12-14")] protected alias TimedTree.lower_leaf :=
  Phylogenetics.TimedTree.lower_leaf
@[deprecated (since := "2026-12-14")] protected alias TimedTree.lower_join :=
  Phylogenetics.TimedTree.lower_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.top_lower :=
  Phylogenetics.TimedTree.rootHeight_lower
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.lower :=
  Phylogenetics.TimedTree.Built.lower
@[deprecated (since := "2026-12-14")] protected alias TimedTree.mrcaHeight_lower :=
  Phylogenetics.TimedTree.mrcaHeight_lower
@[deprecated (since := "2026-12-14")] protected alias TimedTree.induceAux_congr :=
  Phylogenetics.TimedTree.induceAux_congr
@[deprecated (since := "2026-12-14")] protected alias TimedTree.induce_leaf :=
  Phylogenetics.TimedTree.induce_leaf
@[deprecated (since := "2026-12-14")] protected alias TimedTree.induce_join :=
  Phylogenetics.TimedTree.induce_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.induce_spec :=
  Phylogenetics.TimedTree.Built.induce_spec
@[deprecated (since := "2026-12-14")] protected alias mem_preimageEmb := Finset.mem_preimage
@[deprecated (since := "2026-12-14")] protected alias preimageEmb_union := Finset.preimage_union
@[deprecated (since := "2026-12-14")] protected alias preimageEmb_mono := Finset.monotone_preimage
@[deprecated (since := "2026-12-14")] protected alias map_subset_iff_subset_preimageEmb :=
  Finset.map_subset_iff_subset_preimage

end Wastral
