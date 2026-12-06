module

public import Wastral.Length.MSCTimes.QuartetSide

/-!
# The forests of the quartet under the coalescent on a species tree on `n` taxa

Under the multispecies coalescent on a species tree `σ` on `X`, the lineages of the quartet
`e 0, …, e 3` that leave the population of a cluster `A` of `σ`, restricted to the quartet,
relabelled `0, …, 3` and with heights measured from `c` (the most recent common ancestor of `e 0`
and `e 1`), form a forest with the law of the forest of the taxa `A ∩ e(univ)` on the quartet
species tree `S` that `σ` induces on the quartet, at the top of the population of `A`
(`map_forestObs_restrictForest_mscLineages`, `msc-times:marginal`, step 3). The proof is by
induction on the clusters of `σ`:

* in the population of a leaf of the quartet the lineage is a leaf of `S`;
* a population whose lineages from the quartet come from a single child of `A` continues the
  population of that child (`QuartetSpeciesTree.forestLaw_bind_kingmanLaw`);
* a population whose lineages from the quartet come from two children of `A` is the population of
  a node of `S`, the children of `A` with lineages from the quartet being the children of that
  node, independent (`QuartetSpeciesTree.forestLaw_node`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped ENNReal

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The relabelling of the quartet -/

section Label

omit [Fintype X] in
theorem quartetLabel_apply (e : Fin 4 ↪ X) (i : Fin 4) : quartetLabel e (e i) = some i := by
  unfold quartetLabel
  rcases h : (List.finRange 4).find? (fun j => decide (e j = e i)) with _ | j
  · exact absurd (List.find?_eq_none.1 h i (List.mem_finRange i)) (by simp)
  · have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [e.injective this]

omit [Fintype X] in
theorem quartetLabel_eq_some {e : Fin 4 ↪ X} {x : X} {i : Fin 4} :
    quartetLabel e x = some i ↔ e i = x := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · rintro rfl
    exact quartetLabel_apply e i

omit [Fintype X] in
theorem quartetLabel_eq_none {e : Fin 4 ↪ X} {x : X} (hx : ∀ i, e i ≠ x) :
    quartetLabel e x = none := by
  unfold quartetLabel
  rw [List.find?_eq_none]
  intro i _
  simpa using hx i

omit [Fintype X] in
theorem quartetLabel_inj (e : Fin 4 ↪ X) :
    ∀ x x' i, quartetLabel e x = some i → quartetLabel e x' = some i → x = x' := by
  intro x x' i hx hx'
  rw [quartetLabel_eq_some] at hx hx'
  rw [← hx, hx']

/-- The taxa of the quartet in `A`, as a set of labels. -/
def quartetTrace (e : Fin 4 ↪ X) (A : Finset X) : Finset (Fin 4) := univ.filter fun i => e i ∈ A

omit [Fintype X] in
theorem map_quartetTrace (e : Fin 4 ↪ X) (A : Finset X) :
    (quartetTrace e A).map e = A ∩ univ.map e := by
  ext x
  simp only [quartetTrace, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨hx, i, rfl⟩
    exact ⟨i, hx, rfl⟩

omit [Fintype X] in
theorem quartetTrace_mono (e : Fin 4 ↪ X) {A B : Finset X} (h : A ⊆ B) :
    quartetTrace e A ⊆ quartetTrace e B := by
  intro i
  simp only [quartetTrace, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hi => h hi

theorem quartetTrace_univ (e : Fin 4 ↪ X) : quartetTrace e univ = univ := by
  ext i
  simp [quartetTrace]

omit [Fintype X] in
theorem disjoint_quartetTrace (e : Fin 4 ↪ X) {A B : Finset X} (h : Disjoint A B) :
    Disjoint (quartetTrace e A) (quartetTrace e B) := by
  rw [Finset.disjoint_left]
  intro i hA hB
  simp only [quartetTrace, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
  exact Finset.disjoint_left.1 h hA hB

/-- The lineages leaving a population with no taxon of the quartet restrict to nothing. -/
theorem restrictForest_eq_nil_of_quartetTrace (e : Fin 4 ↪ X) (c : ℝ) (σ : SpeciesTree X)
    (ω : MSCSources X) {A : Finset X} (hA : A ∈ σ.clusters) (h : quartetTrace e A = ∅) :
    restrictForest (quartetLabel e) c (mscLineages σ ω A) = [] := by
  refine restrictForest_mscLineages_eq_nil c σ ω hA fun x hx => ?_
  rcases hq : quartetLabel e x with _ | i
  · rfl
  · rw [quartetLabel_eq_some] at hq
    subst hq
    have : i ∈ quartetTrace e A := by simp [quartetTrace, hx]
    rw [h] at this
    exact absurd this (Finset.notMem_empty i)

end Label

/-! ### The structure of the induced quartet species tree -/

section Induced

variable {σ : SpeciesTree X} {e : Fin 4 ↪ X} {S : QuartetSpeciesTree}

/-- The taxa of the quartet in a cluster of `σ` form a cluster of the induced quartet tree. -/
theorem QuartetSpeciesTree.IsInducedBy.quartetTrace_mem (hS : S.IsInducedBy σ e) {A : Finset X}
    (hA : A ∈ σ.clusters) (hne : (quartetTrace e A).Nonempty) : quartetTrace e A ∈ S.clusters :=
  (hS.mem_clusters _).2 ⟨hne, A, hA, (map_quartetTrace e A).symm⟩

/-- The trace on the quartet of a child of a cluster `A` with a nonempty trace that does not
contain all the quartet taxa of `A` is a maximal proper subcluster of the trace of `A`. -/
theorem QuartetSpeciesTree.IsInducedBy.maximal (hS : S.IsInducedBy σ e) {A B : Finset X}
    (hA : A ∈ σ.clusters) (hB : B ∈ childClusters σ.clusters A)
    (hBne : (quartetTrace e B).Nonempty) (hBA : quartetTrace e B ≠ quartetTrace e A)
    {D' : Finset (Fin 4)} (hD' : D' ∈ S.clusters) :
    ¬ (quartetTrace e B ⊂ D' ∧ D' ⊂ quartetTrace e A) := by
  rintro ⟨h1, h2⟩
  obtain ⟨hD'ne, A', hA', hA'D⟩ := (hS.mem_clusters D').1 hD'
  have hBc := mem_childClusters.1 hB
  -- `A'` meets `A`, so they are nested
  obtain ⟨i, hi⟩ := hD'ne
  have hiA' : e i ∈ A' := by
    have : e i ∈ D'.map e := Finset.mem_map_of_mem e hi
    rw [← hA'D] at this
    exact (Finset.mem_inter.1 this).1
  have hiA : e i ∈ A := by
    have := h2.subset hi
    simpa [quartetTrace] using this
  have htrA' : quartetTrace e A' = D' := by
    apply Finset.map_injective e
    rw [map_quartetTrace, hA'D]
  rcases σ.isHierarchy.subset_or_subset_of_mem hA' hA hiA' hiA with hsub | hsub
  · -- `A' ⊂ A`: it lies in a child of `A`
    have hne : A' ≠ A := by
      rintro rfl
      exact (ne_of_lt h2) htrA'.symm
    obtain ⟨B', hB', hA'B'⟩ := σ.isHierarchy.exists_mem_childClusters_superset hA'
      (ssubset_of_subset_of_ne hsub hne)
    have hD'B' : D' ⊆ quartetTrace e B' := htrA' ▸ quartetTrace_mono e hA'B'
    obtain ⟨j, hj⟩ := hBne
    by_cases hBB' : B = B'
    · subst hBB'
      exact absurd (h1.trans_le hD'B') (lt_irrefl _)
    · exact Finset.disjoint_left.1 (disjoint_quartetTrace e
        (σ.isHierarchy.disjoint_of_mem_childClusters hB hB' hBB')) hj (hD'B' (h1.subset hj))
  · -- `A ⊆ A'`: then the trace of `A` is in `D'`
    have := quartetTrace_mono e hsub
    rw [htrA'] at this
    exact absurd (h2.trans_le this) (lt_irrefl _)

theorem card_children_le_two_of_clusters (C : Finset (Finset (Fin 4)))
    (hC : C = {{0}, {1}, {2}, {3}, {0, 1}, {0, 1, 2}, univ} ∨
      C = {{0}, {1}, {2}, {3}, {0, 1}, {2, 3}, univ}) :
    ∀ D ∈ C, (C.filter fun T => T ⊂ D ∧ ∀ D' ∈ C, ¬ (T ⊂ D' ∧ D' ⊂ D)).card ≤ 2 := by
  rcases hC with rfl | rfl <;> decide

/-- A node of a quartet species tree has at most two children. -/
theorem QuartetSpeciesTree.card_children_le_two (S : QuartetSpeciesTree) {D : Finset (Fin 4)}
    (hD : D ∈ S.clusters) :
    (S.clusters.filter fun T => T ⊂ D ∧ ∀ D' ∈ S.clusters, ¬ (T ⊂ D' ∧ D' ⊂ D)).card ≤ 2 :=
  card_children_le_two_of_clusters S.clusters (by cases S <;> simp [QuartetSpeciesTree.clusters])
    D hD

end Induced

end Wastral
