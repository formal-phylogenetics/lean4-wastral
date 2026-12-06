module

public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.TimedTree

/-!
# The timed tree induced on a set of taxa

Properties of `TimedTree.induce` and `TimedTree.restrictQuartet` for trees built by joins at
heights growing towards the root (`TimedTree.Built`), such as the true gene tree of the
coalescent (`mscGeneTree_spec`). Let `e : Y ↪ X` and let `g` be the partial relabelling with
`g x = some y` exactly when `e y = x`; write `pre C` for the set of the `y` with `e y ∈ C`.

* `Built.induce_spec`: the induced tree is built; its taxa are `pre` of the taxa of `T`; its
  clusters are the nonempty `pre C` for the clusters `C` of `T`; and the most recent common
  ancestor of a set `D` of its taxa is at the height of that of `e(D)` in `T`.
* `Built.restrictQuartet_spec`: the same for the quartet `e 0, …, e 3` of a tree on all the
  taxa, with heights measured from `c`.
-/

@[expose] public noncomputable section

open Finset Phylogenetics

namespace Wastral

namespace TimedTree

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

/-! ### Lowering the heights -/

omit [DecidableEq X] in
@[simp] theorem tree_lower (T : TimedTree X) (c : ℝ) : (T.lower c).tree = T.tree := rfl

omit [DecidableEq X] in
@[simp] theorem height_lower (T : TimedTree X) (c : ℝ) (C : Finset X) :
    (T.lower c).height C = T.height C - c := rfl

omit [DecidableEq X] in
theorem lower_leaf (x : X) (h c : ℝ) : (leaf x h).lower c = leaf x (h - c) := rfl

theorem lower_join (u v : TimedTree X) (t c : ℝ) :
    (u.join v t).lower c = (u.lower c).join (v.lower c) (t - c) := by
  simp only [lower, join]
  congr 1
  funext C
  split_ifs <;> simp_all

theorem top_lower (T : TimedTree X) (c : ℝ) : (T.lower c).top = T.top - c := rfl

/-- Lowering the heights of a built tree gives a built tree. -/
theorem Built.lower {T : TimedTree X} (hT : T.Built) (c : ℝ) : (T.lower c).Built := by
  induction hT with
  | leaf x h => rw [lower_leaf]; exact .leaf x _
  | @join u v t hu hv hd hut hvt ihu ihv =>
    rw [lower_join]
    exact .join ihu ihv hd (by rw [top_lower]; linarith) (by rw [top_lower]; linarith)

/-- The most recent common ancestors of a tree with lowered heights. -/
theorem mrcaHeight_lower (T : TimedTree X) (c : ℝ) {S : Finset X} (hS : S ⊆ T.tree.leafSet) :
    (T.lower c).mrcaHeight S = T.mrcaHeight S - c := by
  obtain ⟨⟨C₀, hC₀, hSC₀, hC₀eq⟩, hle⟩ := T.mrcaHeight_spec hS
  refine mrcaHeight_eq_of ⟨C₀, hC₀, hSC₀, by rw [height_lower, hC₀eq]⟩ fun C hC hSC => ?_
  rw [height_lower]
  linarith [hle C hC hSC]

/-! ### The induced tree -/

/-- `induceAux` reads the heights only on the clusters of the tree. -/
theorem induceAux_congr (g : X → Option Y) {h h' : Finset X → ℝ} :
    ∀ (t : GeneTree X), (∀ C ∈ t.clusters, h C = h' C) → induceAux g h t = induceAux g h' t
  | .leaf x, hh => by
    simp only [induceAux, hh {x} (by simp [GeneTree.clusters])]
  | .node l r, hh => by
    have hl := induceAux_congr g l fun C hC =>
      hh C (by rw [GeneTree.clusters]; exact mem_insert_of_mem (mem_union_left _ hC))
    have hr := induceAux_congr g r fun C hC =>
      hh C (by rw [GeneTree.clusters]; exact mem_insert_of_mem (mem_union_right _ hC))
    have hroot := hh (l.leafSet ∪ r.leafSet) (by rw [GeneTree.clusters]; exact mem_insert_self _ _)
    simp only [induceAux, hl, hr, hroot]

theorem induce_leaf (g : X → Option Y) (x : X) (h : ℝ) :
    (leaf x h).induce g = (g x).map fun y => leaf y h := rfl

/-- The tree induced by a join. -/
theorem induce_join (g : X → Option Y) {u v : TimedTree X}
    (hd : Disjoint u.tree.leafSet v.tree.leafSet) (t : ℝ) :
    (u.join v t).induce g =
      match u.induce g, v.induce g with
      | some l', some r' => some (l'.join r' t)
      | some l', none => some l'
      | none, r' => r' := by
  have hu : induceAux g (u.join v t).height u.tree = u.induce g :=
    induceAux_congr g u.tree fun C hC => height_join_of_mem_left t hd hC
  have hv : induceAux g (u.join v t).height v.tree = v.induce g :=
    induceAux_congr g v.tree fun C hC => height_join_of_mem_right t hd hC
  simp only [induce, tree_join, induceAux, hu, hv, height_join_union]
  rfl

end TimedTree

open TimedTree

section Spec

variable {X Y : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The set of the `y` whose image by `e` is in `C`. -/
def preimageEmb (e : Y ↪ X) (C : Finset X) : Finset Y := univ.filter fun y => e y ∈ C

omit [DecidableEq Y] in
@[simp] theorem mem_preimageEmb {e : Y ↪ X} {C : Finset X} {y : Y} :
    y ∈ preimageEmb e C ↔ e y ∈ C := by
  simp [preimageEmb]

theorem preimageEmb_union (e : Y ↪ X) (C C' : Finset X) :
    preimageEmb e (C ∪ C') = preimageEmb e C ∪ preimageEmb e C' := by
  ext y
  simp

omit [DecidableEq Y] in
theorem preimageEmb_mono (e : Y ↪ X) {C C' : Finset X} (h : C ⊆ C') :
    preimageEmb e C ⊆ preimageEmb e C' := fun y hy => by
  rw [mem_preimageEmb] at hy ⊢
  exact h hy

omit [DecidableEq Y] in
theorem map_subset_iff_subset_preimageEmb (e : Y ↪ X) {D : Finset Y} {C : Finset X} :
    D.map e ⊆ C ↔ D ⊆ preimageEmb e C := by
  constructor
  · intro h y hy
    rw [mem_preimageEmb]
    exact h (mem_map_of_mem e hy)
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    exact mem_preimageEmb.1 (h hy)

/-- **The timed tree induced by a built tree.** Let `g` be the partial relabelling inverse to the
embedding `e`. The tree that a built tree `T` induces on the taxa labelled by `g` is `none` exactly
when no taxon of `T` is labelled; otherwise it is built, its taxa are the labels of the taxa of
`T`, its clusters are the nonempty sets of labels of the clusters of `T`, its root is no higher
than that of `T`, and the most recent common ancestor of a set `D` of its taxa is at the height of
the most recent common ancestor of `e(D)` in `T`. -/
theorem TimedTree.Built.induce_spec {e : Y ↪ X} {g : X → Option Y}
    (hg : ∀ x y, g x = some y ↔ e y = x) {T : TimedTree X} (hT : T.Built) :
    (T.induce g = none ↔ preimageEmb e T.tree.leafSet = ∅) ∧
      ∀ R, T.induce g = some R → R.Built ∧ R.tree.leafSet = preimageEmb e T.tree.leafSet ∧
        (∀ D, D ∈ R.tree.clusters ↔ D.Nonempty ∧ ∃ C ∈ T.tree.clusters, preimageEmb e C = D) ∧
        R.top ≤ T.top ∧
        ∀ D : Finset Y, D.Nonempty → D ⊆ R.tree.leafSet →
          R.mrcaHeight D = T.mrcaHeight (D.map e) := by
  induction hT with
  | leaf x h =>
    have hpre : ∀ y, g x = some y → preimageEmb e {x} = {y} := by
      intro y hy
      ext y'
      rw [mem_preimageEmb, mem_singleton, mem_singleton, ← (hg x y).1 hy]
      exact e.injective.eq_iff
    rcases hgx : g x with _ | y
    · refine ⟨?_, fun R hR => ?_⟩
      · simp only [induce_leaf, hgx, Option.map_none, true_iff, tree_leaf,
          GeneTree.leafSet_leaf]
        refine eq_empty_of_forall_notMem fun y hy => ?_
        rw [mem_preimageEmb, mem_singleton] at hy
        rw [(hg x y).2 hy] at hgx
        simp at hgx
      · simp [induce_leaf, hgx] at hR
    · refine ⟨?_, fun R hR => ?_⟩
      · simp only [induce_leaf, hgx, Option.map_some, reduceCtorEq, false_iff, tree_leaf,
          GeneTree.leafSet_leaf, hpre y hgx]
        exact (singleton_nonempty y).ne_empty
      · simp only [induce_leaf, hgx, Option.map_some, Option.some.injEq] at hR
        subst hR
        simp only [tree_leaf, GeneTree.leafSet_leaf, hpre y hgx, top_leaf, le_refl, true_and]
        refine ⟨.leaf y h, ?_, fun D hD hDy => ?_⟩
        · intro D
          simp only [GeneTree.clusters, mem_singleton, exists_eq_left, hpre y hgx]
          constructor
          · rintro rfl
            exact ⟨singleton_nonempty y, rfl⟩
          · exact fun h => h.2.symm
        · have hDy' : D = {y} := Subset.antisymm hDy (singleton_subset_iff.2 (by
            obtain ⟨z, hz⟩ := hD
            rw [mem_singleton.1 (hDy hz)] at hz
            exact hz))
          subst hDy'
          rw [map_singleton, (hg x y).1 hgx]
          have h1 : (TimedTree.leaf y h).mrcaHeight {y} = h :=
            mrcaHeight_eq_of ⟨{y}, mem_singleton_self _, Subset.rfl, rfl⟩ fun C _ _ => le_rfl
          have h2 : (TimedTree.leaf x h).mrcaHeight {x} = h :=
            mrcaHeight_eq_of ⟨{x}, mem_singleton_self _, Subset.rfl, rfl⟩ fun C _ _ => le_rfl
          rw [h1, h2]
  | @join u v t hu hv hd hut hvt ihu ihv =>
    have hpre : preimageEmb e (u.join v t).tree.leafSet =
        preimageEmb e u.tree.leafSet ∪ preimageEmb e v.tree.leafSet := by
      rw [leafSet_join, preimageEmb_union]
    have hdpre : Disjoint (preimageEmb e u.tree.leafSet) (preimageEmb e v.tree.leafSet) :=
      disjoint_left.2 fun y hyu hyv =>
        disjoint_left.1 hd (mem_preimageEmb.1 hyu) (mem_preimageEmb.1 hyv)
    -- a cluster of a side with no labelled taxon has no labelled taxon
    have hempty : ∀ w : TimedTree X, preimageEmb e w.tree.leafSet = ∅ →
        ∀ C ∈ w.tree.clusters, preimageEmb e C = ∅ := fun w hw C hC =>
      subset_empty.1 (hw ▸ preimageEmb_mono e (GeneTree.subset_leafSet_of_mem_clusters hC))
    -- the most recent common ancestors of `T` on one side
    have hmL : ∀ D : Finset Y, D.Nonempty → D ⊆ preimageEmb e u.tree.leafSet →
        (u.join v t).mrcaHeight (D.map e) = u.mrcaHeight (D.map e) := by
      intro D hD hDu
      have hS := (map_subset_iff_subset_preimageEmb e).2 hDu
      rw [mrcaHeight_join_left t hd hS (hD.map), min_eq_right
        ((Built.mrcaHeight_le_top hS).trans hut)]
    have hmR : ∀ D : Finset Y, D.Nonempty → D ⊆ preimageEmb e v.tree.leafSet →
        (u.join v t).mrcaHeight (D.map e) = v.mrcaHeight (D.map e) := by
      intro D hD hDv
      have hS := (map_subset_iff_subset_preimageEmb e).2 hDv
      rw [mrcaHeight_join_right t hd hS (hD.map), min_eq_right
        ((Built.mrcaHeight_le_top hS).trans hvt)]
    obtain ⟨hun, hus⟩ := ihu
    obtain ⟨hvn, hvs⟩ := ihv
    rw [induce_join g hd t]
    rcases hu' : u.induce g with _ | Ru <;> rcases hv' : v.induce g with _ | Rv
    · -- no labelled taxon
      simp only [hpre, hun.1 hu', hvn.1 hv', union_empty, reduceCtorEq,
        IsEmpty.forall_iff, implies_true, and_true]
    · -- labelled taxa on the right only
      obtain ⟨hRb, hRl, hRc, hRt, hRm⟩ := hvs Rv hv'
      have hu0 := hun.1 hu'
      have hv0 : preimageEmb e v.tree.leafSet ≠ ∅ := fun h => by
        rw [hvn.2 h] at hv'
        exact absurd hv' (by simp)
      simp only [hpre, hu0, empty_union, reduceCtorEq, false_iff, Option.some.injEq]
      refine ⟨hv0, fun R hR => ?_⟩
      subst hR
      refine ⟨hRb, hRl, fun D => ?_, hRt.trans (by rw [top_join]; exact hvt), fun D hD hDR => ?_⟩
      · rw [hRc D, clusters_join]
        simp only [mem_insert, mem_union]
        constructor
        · rintro ⟨hD, C, hC, rfl⟩
          exact ⟨hD, C, Or.inr (Or.inr hC), rfl⟩
        · rintro ⟨hD, C, hC | hC | hC, rfl⟩
          · subst hC
            have h' : preimageEmb e (u.tree.leafSet ∪ v.tree.leafSet) =
                preimageEmb e v.tree.leafSet := by
              rw [preimageEmb_union, hu0, empty_union]
            rw [h'] at hD ⊢
            exact ⟨hD, v.tree.leafSet, v.tree.leafSet_mem_clusters, rfl⟩
          · rw [hempty u hu0 C hC] at hD
            exact absurd hD not_nonempty_empty
          · exact ⟨hD, C, hC, rfl⟩
      · rw [hRm D hD hDR, hmR D hD (hRl ▸ hDR)]
    · -- labelled taxa on the left only
      obtain ⟨hRb, hRl, hRc, hRt, hRm⟩ := hus Ru hu'
      have hv0 := hvn.1 hv'
      have hu0 : preimageEmb e u.tree.leafSet ≠ ∅ := fun h => by
        rw [hun.2 h] at hu'
        exact absurd hu' (by simp)
      simp only [hpre, hv0, union_empty, reduceCtorEq, false_iff, Option.some.injEq]
      refine ⟨hu0, fun R hR => ?_⟩
      subst hR
      refine ⟨hRb, hRl, fun D => ?_, hRt.trans (by rw [top_join]; exact hut), fun D hD hDR => ?_⟩
      · rw [hRc D, clusters_join]
        simp only [mem_insert, mem_union]
        constructor
        · rintro ⟨hD, C, hC, rfl⟩
          exact ⟨hD, C, Or.inr (Or.inl hC), rfl⟩
        · rintro ⟨hD, C, hC | hC | hC, rfl⟩
          · subst hC
            have h' : preimageEmb e (u.tree.leafSet ∪ v.tree.leafSet) =
                preimageEmb e u.tree.leafSet := by
              rw [preimageEmb_union, hv0, union_empty]
            rw [h'] at hD ⊢
            exact ⟨hD, u.tree.leafSet, u.tree.leafSet_mem_clusters, rfl⟩
          · exact ⟨hD, C, hC, rfl⟩
          · rw [hempty v hv0 C hC] at hD
            exact absurd hD not_nonempty_empty
      · rw [hRm D hD hDR, hmL D hD (hRl ▸ hDR)]
    · -- labelled taxa on both sides
      obtain ⟨hRb, hRl, hRc, hRt, hRm⟩ := hus Ru hu'
      obtain ⟨hSb, hSl, hSc, hSt, hSm⟩ := hvs Rv hv'
      have hu0 : preimageEmb e u.tree.leafSet ≠ ∅ := fun h => by
        rw [hun.2 h] at hu'
        exact absurd hu' (by simp)
      have hdR : Disjoint Ru.tree.leafSet Rv.tree.leafSet := hRl ▸ hSl ▸ hdpre
      simp only [reduceCtorEq, false_iff, Option.some.injEq]
      refine ⟨fun h => hu0 (subset_empty.1 (h ▸ hpre ▸ subset_union_left)), fun R hR => ?_⟩
      subst hR
      refine ⟨.join hRb hSb hdR (hRt.trans hut) (hSt.trans hvt), by rw [leafSet_join, hRl, hSl,
        hpre], fun D => ?_, by rw [top_join, top_join], fun D hD hDR => ?_⟩
      · rw [clusters_join, clusters_join, mem_insert, mem_union, hRc, hSc, hRl, hSl]
        simp only [mem_insert, mem_union]
        constructor
        · rintro (rfl | ⟨hD, C, hC, rfl⟩ | ⟨hD, C, hC, rfl⟩)
          · refine ⟨?_, _, Or.inl rfl, preimageEmb_union e _ _⟩
            obtain ⟨y, hy⟩ := ne_empty_iff_nonempty.1 hu0
            exact ⟨y, mem_union_left _ hy⟩
          · exact ⟨hD, C, Or.inr (Or.inl hC), rfl⟩
          · exact ⟨hD, C, Or.inr (Or.inr hC), rfl⟩
        · rintro ⟨hD, C, rfl | hC | hC, rfl⟩
          · exact Or.inl (preimageEmb_union e _ _)
          · exact Or.inr (Or.inl ⟨hD, C, hC, rfl⟩)
          · exact Or.inr (Or.inr ⟨hD, C, hC, rfl⟩)
      · rw [leafSet_join] at hDR
        by_cases hDu : D ⊆ Ru.tree.leafSet
        · rw [mrcaHeight_join_left t hdR hDu hD, hRm D hD hDu,
            mrcaHeight_join_left t hd ((map_subset_iff_subset_preimageEmb e).2 (hRl ▸ hDu))
              hD.map]
        · by_cases hDv : D ⊆ Rv.tree.leafSet
          · rw [mrcaHeight_join_right t hdR hDv hD, hSm D hD hDv,
              mrcaHeight_join_right t hd ((map_subset_iff_subset_preimageEmb e).2 (hSl ▸ hDv))
                hD.map]
          · rw [mrcaHeight_join_of_not_subset t hDR hDu hDv,
              mrcaHeight_join_of_not_subset t
                (by rw [map_subset_iff_subset_preimageEmb, preimageEmb_union, ← hRl, ← hSl]
                    exact hDR)
                (by rw [map_subset_iff_subset_preimageEmb, ← hRl]; exact hDu)
                (by rw [map_subset_iff_subset_preimageEmb, ← hSl]; exact hDv)]

end Spec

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
    (T.restrictQuartet e c).Built ∧ (T.restrictQuartet e c).tree.leafSet = univ ∧
      (∀ D, D ∈ (T.restrictQuartet e c).tree.clusters ↔
        D.Nonempty ∧ ∃ C ∈ T.tree.clusters, preimageEmb e C = D) ∧
      ∀ D : Finset (Fin 4), D.Nonempty →
        (T.restrictQuartet e c).mrcaHeight D = T.mrcaHeight (D.map e) - c := by
  have hpre : preimageEmb e (T.lower c).tree.leafSet = univ := by
    ext y
    simp [hl]
  obtain ⟨hn, hs⟩ := (hT.lower c).induce_spec (quartetLabel_eq_some_iff e)
  rcases hR : (T.lower c).induce (quartetLabel e) with _ | R
  · rw [hn.1 hR] at hpre
    exact absurd hpre.symm (univ_nonempty.ne_empty)
  · have hRq : T.restrictQuartet e c = R := by
      rw [TimedTree.restrictQuartet, hR]
      rfl
    obtain ⟨hRb, hRl, hRc, -, hRm⟩ := hs R hR
    rw [hRq]
    refine ⟨hRb, hRl.trans hpre, fun D => by rw [hRc D]; rfl, fun D hD => ?_⟩
    rw [hRm D hD (hRl.trans hpre ▸ subset_univ D), mrcaHeight_lower T c (hl ▸ subset_univ _)]

end Quartet

end Wastral
