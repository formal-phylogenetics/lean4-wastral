module

public import Wastral.Length.Proposition3.Weights

/-!
# The SU lengths of the cherry paths of a tree built by joins

For a timed tree `u.join v t` whose two subtrees have disjoint taxa and roots at most at height
`t`, the edges are those of `u` and of `v` and the two edges from their roots to the new root.
The SU length of the path between the two taxa of a pair `P` is then the sum of those in `u`
and `v` and of the SU lengths of the two new edges when they separate `P`
(`pairLength_suGeneTree_join`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory Phylogenetics
open scoped Classical

namespace Wastral

/-- The set of taxa of a gene tree is nonempty. -/
theorem GeneTree.leafSet_nonempty {X : Type*} [DecidableEq X] (t : GeneTree X) :
    t.leafSet.Nonempty := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ t.leaves_ne_nil
  exact ⟨x, GeneTree.mem_leafSet.2 hx⟩

/-- The clusters of a gene tree are nonempty. -/
theorem GeneTree.nonempty_of_mem_clusters {X : Type*} [DecidableEq X] {t : GeneTree X}
    {C : Finset X} (hC : C ∈ t.clusters) : C.Nonempty := by
  induction t generalizing C with
  | leaf x =>
    simp only [GeneTree.clusters, Finset.mem_singleton] at hC
    subst hC; simp
  | node l r ihl ihr =>
    simp only [GeneTree.clusters, Finset.mem_insert, Finset.mem_union] at hC
    rcases hC with rfl | hC | hC
    · exact (GeneTree.leafSet_nonempty l).mono Finset.subset_union_left
    · exact ihl hC
    · exact ihr hC

/-- A subset that is not equal is a strict subset. -/
theorem ssubset_of_subset_of_ne' {X : Type*} {A B : Finset X} (h : A ⊆ B) (hne : A ≠ B) :
    A ⊂ B :=
  Finset.ssubset_iff_subset_ne.2 ⟨h, hne⟩

namespace TimedTree

variable {X : Type*} [DecidableEq X]

/-- The height of the root of a timed tree. -/
def rootHeight (T : TimedTree X) : ℝ := T.height T.tree.leafSet

/-- The tree of a join. -/
@[simp] theorem tree_join (u v : TimedTree X) (t : ℝ) : (u.join v t).tree = .node u.tree v.tree :=
  rfl

omit [DecidableEq X] in
/-- The tree of a leaf. -/
@[simp] theorem tree_leaf (x : X) (h : ℝ) : (leaf x h).tree = .leaf x := rfl

omit [DecidableEq X] in
/-- The heights of a leaf. -/
@[simp] theorem height_leaf (x : X) (h : ℝ) (C : Finset X) : (leaf x h).height C = h := rfl

/-- The root of a join is at the height of the join. -/
theorem rootHeight_join (u v : TimedTree X) (t : ℝ) : (u.join v t).rootHeight = t := by
  simp [rootHeight, join, GeneTree.leafSet_node]

/-- The root of a leaf is at its height. -/
@[simp] theorem rootHeight_leaf (x : X) (h : ℝ) : (leaf x h).rootHeight = h := rfl

section Join

variable (u v : TimedTree X) (t : ℝ) (hd : Disjoint u.tree.leafSet v.tree.leafSet)
include hd

/-- The taxa of a join are not a cluster of its left subtree. -/
theorem union_notMem_clusters_left :
    u.tree.leafSet ∪ v.tree.leafSet ∉ u.tree.clusters := by
  intro h
  have h1 := GeneTree.subset_leafSet_of_mem_clusters h
  obtain ⟨x, hx⟩ := GeneTree.leafSet_nonempty v.tree
  have := h1 (Finset.mem_union_right _ hx)
  exact Finset.disjoint_left.1 hd this hx

/-- The taxa of a join are not a cluster of its right subtree. -/
theorem union_notMem_clusters_right :
    u.tree.leafSet ∪ v.tree.leafSet ∉ v.tree.clusters := by
  intro h
  have h1 := GeneTree.subset_leafSet_of_mem_clusters h
  obtain ⟨x, hx⟩ := GeneTree.leafSet_nonempty u.tree
  have := h1 (Finset.mem_union_left _ hx)
  exact Finset.disjoint_left.1 hd hx this

/-- A cluster of the left subtree is not one of the right subtree. -/
theorem notMem_clusters_right_of_mem_left {C : Finset X} (hC : C ∈ u.tree.clusters) :
    C ∉ v.tree.clusters := by
  intro h
  obtain ⟨x, hx⟩ := GeneTree.nonempty_of_mem_clusters hC
  exact Finset.disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC hx)
    (GeneTree.subset_leafSet_of_mem_clusters h hx)

/-- A join keeps the heights of the clusters of its left subtree. -/
theorem height_join_left {C : Finset X} (hC : C ∈ u.tree.clusters) :
    (u.join v t).height C = u.height C := by
  have : C ≠ u.tree.leafSet ∪ v.tree.leafSet := fun h =>
    union_notMem_clusters_left u v hd (h ▸ hC)
  simp [join, this, hC]

/-- A join keeps the heights of the clusters of its right subtree. -/
theorem height_join_right {C : Finset X} (hC : C ∈ v.tree.clusters) :
    (u.join v t).height C = v.height C := by
  have : C ≠ u.tree.leafSet ∪ v.tree.leafSet := fun h =>
    union_notMem_clusters_right u v hd (h ▸ hC)
  have h2 : C ∉ u.tree.clusters := fun h => notMem_clusters_right_of_mem_left u v hd h hC
  simp [join, this, h2]

/-- The parent of a node of `u` other than its root keeps its height in `u.join v t`. -/
theorem parentHeight_join_left (hu : u.rootHeight ≤ t) {C : Finset X}
    (hC : C ∈ u.tree.clusters) (hCu : C ≠ u.tree.leafSet) :
    (u.join v t).parentHeight C = u.parentHeight C := by
  unfold parentHeight
  have hCne := GeneTree.nonempty_of_mem_clusters hC
  have hset : {D | D ∈ (u.join v t).tree.clusters ∧ C ⊂ D} =
      insert (u.tree.leafSet ∪ v.tree.leafSet) {D | D ∈ u.tree.clusters ∧ C ⊂ D} := by
    ext D
    simp only [tree_join, GeneTree.clusters, Finset.mem_insert, Finset.mem_union,
      Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨hD | hD | hD, hCD⟩
      · exact Or.inl hD
      · exact Or.inr ⟨hD, hCD⟩
      · exfalso
        obtain ⟨x, hx⟩ := hCne
        exact Finset.disjoint_left.1 hd (GeneTree.subset_leafSet_of_mem_clusters hC hx)
          (GeneTree.subset_leafSet_of_mem_clusters hD (hCD.1 hx))
    · rintro (rfl | ⟨hD, hCD⟩)
      · refine ⟨Or.inl rfl, ?_⟩
        exact (ssubset_of_subset_of_ne' (GeneTree.subset_leafSet_of_mem_clusters hC)
          hCu).trans_subset Finset.subset_union_left
      · exact ⟨Or.inr (Or.inl hD), hCD⟩
  have himg : (u.join v t).height '' {D | D ∈ u.tree.clusters ∧ C ⊂ D} =
      u.height '' {D | D ∈ u.tree.clusters ∧ C ⊂ D} :=
    Set.image_congr fun D (hD : D ∈ u.tree.clusters ∧ C ⊂ D) => height_join_left u v t hd hD.1
  rw [hset, Set.image_insert_eq, himg]
  have hjoin : (u.join v t).height (u.tree.leafSet ∪ v.tree.leafSet) = t := by simp [join]
  rw [hjoin]
  -- the set of heights of the strict ancestors of `C` in `u` is finite and contains the root
  have hsub : {D | D ∈ u.tree.clusters ∧ C ⊂ D} ⊆ (u.tree.clusters : Set (Finset X)) :=
    fun D hD => hD.1
  have hfin : (u.height '' {D | D ∈ u.tree.clusters ∧ C ⊂ D}).Finite :=
    (u.tree.clusters.finite_toSet.subset hsub).image _
  have hmem : u.rootHeight ∈ u.height '' {D | D ∈ u.tree.clusters ∧ C ⊂ D} :=
    ⟨u.tree.leafSet, ⟨GeneTree.leafSet_mem_clusters _, ssubset_of_subset_of_ne'
      (GeneTree.subset_leafSet_of_mem_clusters hC) hCu⟩, rfl⟩
  rw [csInf_insert hfin.bddBelow ⟨_, hmem⟩]
  exact min_eq_right ((csInf_le hfin.bddBelow hmem).trans hu)

/-- The parent of the root of `u` in `u.join v t` is the new root. -/
theorem parentHeight_join_leafSet_left :
    (u.join v t).parentHeight u.tree.leafSet = t := by
  unfold parentHeight
  have hset : {D | D ∈ (u.join v t).tree.clusters ∧ u.tree.leafSet ⊂ D} =
      {u.tree.leafSet ∪ v.tree.leafSet} := by
    ext D
    simp only [tree_join, GeneTree.clusters, Finset.mem_insert, Finset.mem_union,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hD | hD | hD, hCD⟩
      · exact hD
      · exact absurd hCD (not_ssubset_of_subset (GeneTree.subset_leafSet_of_mem_clusters hD))
      · exfalso
        obtain ⟨x, hx⟩ := GeneTree.leafSet_nonempty u.tree
        exact Finset.disjoint_left.1 hd hx
          (GeneTree.subset_leafSet_of_mem_clusters hD (hCD.1 hx))
    · rintro rfl
      refine ⟨Or.inl rfl, ssubset_of_subset_of_ne' Finset.subset_union_left ?_⟩
      intro h
      obtain ⟨x, hx⟩ := GeneTree.leafSet_nonempty v.tree
      have : x ∈ u.tree.leafSet := h ▸ Finset.mem_union_right _ hx
      exact Finset.disjoint_left.1 hd this hx
  rw [hset, Set.image_singleton, csInf_singleton]
  simp [join]

omit hd in
/-- The order of a join does not change its clusters. -/
theorem clusters_join_comm : (v.join u t).tree.clusters = (u.join v t).tree.clusters := by
  simp only [tree_join, GeneTree.clusters, Finset.union_comm]

/-- The order of a join does not change the heights of its clusters. -/
theorem height_join_comm {C : Finset X} (hC : C ∈ (u.join v t).tree.clusters) :
    (v.join u t).height C = (u.join v t).height C := by
  simp only [tree_join, GeneTree.clusters, Finset.mem_insert, Finset.mem_union] at hC
  rcases hC with rfl | hC | hC
  · simp [join, Finset.union_comm]
  · rw [height_join_left u v t hd hC, height_join_right v u t hd.symm hC]
  · rw [height_join_right u v t hd hC, height_join_left v u t hd.symm hC]

/-- The order of a join does not change the heights of the parents. -/
theorem parentHeight_join_comm (C : Finset X) :
    (v.join u t).parentHeight C = (u.join v t).parentHeight C := by
  unfold parentHeight
  rw [clusters_join_comm u v t]
  exact congrArg sInf (Set.image_congr fun D (hD : D ∈ (u.join v t).tree.clusters ∧ C ⊂ D) =>
    height_join_comm u v t hd hD.1)

/-- The parent of a node of `v` other than its root keeps its height in `u.join v t`. -/
theorem parentHeight_join_right (hv : v.rootHeight ≤ t) {C : Finset X}
    (hC : C ∈ v.tree.clusters) (hCv : C ≠ v.tree.leafSet) :
    (u.join v t).parentHeight C = v.parentHeight C := by
  rw [← parentHeight_join_comm u v t hd]
  exact parentHeight_join_left v u t hd.symm hv hC hCv

/-- The parent of the root of `v` in `u.join v t` is the new root. -/
theorem parentHeight_join_leafSet_right :
    (u.join v t).parentHeight v.tree.leafSet = t := by
  rw [← parentHeight_join_comm u v t hd]
  exact parentHeight_join_leafSet_left v u t hd.symm

end Join

end TimedTree

namespace QuartetSpeciesTree

open TimedTree

variable (S : QuartetSpeciesTree) (r : RateField)

/-- The SU length of the path within a pair `P` of taxa in the input gene tree of the
variable-rate model built on `u.join v t`. -/
theorem pairLength_suGeneTree_join (u v : TimedTree (Fin 4)) (t : ℝ)
    (hd : Disjoint u.tree.leafSet v.tree.leafSet) (hu : u.rootHeight ≤ t)
    (hv : v.rootHeight ≤ t) (P : Finset (Fin 4)) :
    (S.suGeneTree r (u.join v t)).pairLength P =
      (S.suGeneTree r u).pairLength P + (S.suGeneTree r v).pairLength P +
        ((if (u.tree.leafSet ∩ P).card = 1 then
          ∫ h in u.rootHeight..t, r (S.branchAt u.tree.leafSet h) h else 0) +
        (if (v.tree.leafSet ∩ P).card = 1 then
          ∫ h in v.rootHeight..t, r (S.branchAt v.tree.leafSet h) h else 0)) := by
  unfold GeneTreeData.pairLength GeneTreeData.edges
  simp only [suGeneTree, tree_join]
  set p : Finset (Fin 4) → Prop := fun C => (C ∩ P).card = 1
  have hnot : u.tree.leafSet ∪ v.tree.leafSet ∉ u.tree.clusters ∪ v.tree.clusters := by
    rw [Finset.mem_union, not_or]
    exact ⟨union_notMem_clusters_left u v hd, union_notMem_clusters_right u v hd⟩
  have hedges : (GeneTree.node u.tree v.tree).clusters.erase
      (GeneTree.node u.tree v.tree).leafSet = u.tree.clusters ∪ v.tree.clusters := by
    rw [GeneTree.leafSet_node]
    simp only [GeneTree.clusters]
    exact Finset.erase_insert hnot
  rw [hedges, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter
    (Finset.disjoint_left.2 fun C hC => notMem_clusters_right_of_mem_left u v hd hC))]
  -- split off the roots of `u` and `v`
  have split : ∀ (w : TimedTree (Fin 4)) (g : Finset (Fin 4) → ℝ),
      ∑ C ∈ w.tree.clusters.filter p, g C =
        ∑ C ∈ (w.tree.clusters.erase w.tree.leafSet).filter p, g C +
          (if p w.tree.leafSet then g w.tree.leafSet else 0) := by
    intro w g
    conv_lhs => rw [← Finset.insert_erase (GeneTree.leafSet_mem_clusters w.tree)]
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp), add_comm]
    · simp
  rw [split u, split v]
  have hL : ∑ C ∈ (u.tree.clusters.erase u.tree.leafSet).filter p,
      S.suLength r (u.join v t) C =
        ∑ C ∈ (u.tree.clusters.erase u.tree.leafSet).filter p, S.suLength r u C := by
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨hC1, hC2⟩ := Finset.mem_erase.1 (Finset.mem_filter.1 hC).1
    unfold suLength
    rw [height_join_left u v t hd hC2, parentHeight_join_left u v t hd hu hC2 hC1]
  have hR : ∑ C ∈ (v.tree.clusters.erase v.tree.leafSet).filter p,
      S.suLength r (u.join v t) C =
        ∑ C ∈ (v.tree.clusters.erase v.tree.leafSet).filter p, S.suLength r v C := by
    refine Finset.sum_congr rfl fun C hC => ?_
    obtain ⟨hC1, hC2⟩ := Finset.mem_erase.1 (Finset.mem_filter.1 hC).1
    unfold suLength
    rw [height_join_right u v t hd hC2, parentHeight_join_right u v t hd hv hC2 hC1]
  have hLu : S.suLength r (u.join v t) u.tree.leafSet =
      ∫ h in u.rootHeight..t, r (S.branchAt u.tree.leafSet h) h := by
    unfold suLength
    rw [height_join_left u v t hd (GeneTree.leafSet_mem_clusters _),
      parentHeight_join_leafSet_left u v t hd]
    rfl
  have hLv : S.suLength r (u.join v t) v.tree.leafSet =
      ∫ h in v.rootHeight..t, r (S.branchAt v.tree.leafSet h) h := by
    unfold suLength
    rw [height_join_right u v t hd (GeneTree.leafSet_mem_clusters _),
      parentHeight_join_leafSet_right u v t hd]
    rfl
  rw [hL, hR, hLu, hLv]
  simp only [p]
  ring

/-- A leaf has no edge. -/
theorem pairLength_suGeneTree_leaf (x : Fin 4) (h : ℝ) (P : Finset (Fin 4)) :
    (S.suGeneTree r (leaf x h)).pairLength P = 0 := by
  unfold GeneTreeData.pairLength GeneTreeData.edges
  simp [suGeneTree, GeneTree.clusters, GeneTree.leafSet_leaf]

end QuartetSpeciesTree

end Wastral
