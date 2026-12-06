module

public import Wastral.Length.MSCTimes.Kingman

/-!
# The lineages of the coalescent on a species tree: taxa, sources, measurability

Properties of `mscLineages σ ω A`, the lineages leaving the population of the cluster `A`:

* `mscLineages_eq`: the population of `A` runs `popRun` on the lineages entering it
  (`enteringLineages`), read from its own sources `popSources ω A`.
* `lineageTaxa_mscLineages_perm`: its lineages carry each taxon of `A` exactly once.
* `mscLineages_congr`: it depends only on the sources of the populations of the clusters
  contained in `A`.
* `measurePreserving_popSources`: under `mscSourcesLaw`, the sources of the populations are
  independent, each with law `popLaw`.
* `speciesHeight_add_length`: the population of a child of `A` ends where that of `A` starts.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped ENNReal

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The sources of each population -/

section Sources

/-- The sources of the population of `A`. -/
def popSources (ω : MSCSources X) (A : Finset X) : PopSources (Fintype.card X) :=
  fun k => (ω.1 A k, ω.2 A k)

/-- The sources of the coalescent from the sources of each population. -/
def ofPopSources (η : Finset X → PopSources (Fintype.card X)) : MSCSources X :=
  (fun A k => (η A k).1, fun A k => (η A k).2)

omit [DecidableEq X] in
/-- The sources of each population of `ofPopSources η` are those of `η`. -/
@[simp] theorem popSources_ofPopSources (η : Finset X → PopSources (Fintype.card X))
    (A : Finset X) : popSources (ofPopSources η) A = η A := rfl

omit [DecidableEq X] in
/-- The sources are recovered from the sources of each population. -/
theorem ofPopSources_popSources (ω : MSCSources X) :
    ofPopSources (fun A => popSources ω A) = ω := rfl

omit [DecidableEq X] in
/-- `ofPopSources` is measurable. -/
theorem measurable_ofPopSources : Measurable (ofPopSources (X := X)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun A => measurable_pi_iff.2 fun k => ?_)
    (measurable_pi_iff.2 fun A => measurable_pi_iff.2 fun k => ?_)
  · exact measurable_fst.comp ((measurable_pi_apply k).comp (measurable_pi_apply A))
  · exact measurable_snd.comp ((measurable_pi_apply k).comp (measurable_pi_apply A))

omit [DecidableEq X] in
/-- **The sources of the populations are independent**, each with law `popLaw`. -/
theorem measurePreserving_popSources :
    MeasurePreserving (fun ω A => popSources ω A) (mscSourcesLaw X)
      (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)) := by
  have h1 := measurePreserving_pi_prodMk (ι := Finset X)
    (fun _ => Measure.pi fun k : Fin (Fintype.card X) =>
      expMeasure (coalescenceRate ((k : ℕ) + 2)))
    (fun _ => Measure.pi fun k : Fin (Fintype.card X) =>
      uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))))
  have h2 : MeasurePreserving
      (fun x : Finset X → (Fin (Fintype.card X) → ℝ) ×
          ((k : Fin (Fintype.card X)) → Fin (((k : ℕ) + 2).choose 2)) =>
        fun A k => ((x A).1 k, (x A).2 k))
      (Measure.pi fun _ : Finset X => (Measure.pi fun k : Fin (Fintype.card X) =>
        expMeasure (coalescenceRate ((k : ℕ) + 2))).prod (Measure.pi fun k : Fin (Fintype.card X) =>
          uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2)))))
      (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)) := by
    have hm := fun _ : Finset X => measurePreserving_pi_prodMk
      (fun k : Fin (Fintype.card X) => expMeasure (coalescenceRate ((k : ℕ) + 2)))
      (fun k : Fin (Fintype.card X) => uniformOn (Set.univ : Set (Fin (((k : ℕ) + 2).choose 2))))
    refine ⟨measurable_pi_iff.2 fun A => (hm A).measurable.comp (measurable_pi_apply A), ?_⟩
    rw [Measure.pi_map_pi fun A => (hm A).measurable.aemeasurable]
    congr 1
    funext A
    exact (hm A).map_eq
  exact h2.comp h1

end Sources

/-! ### The lineages entering and leaving a population -/

/-- The lineages entering the population of the cluster `A`: the lineage of its taxon if `A` is a
singleton, the lineages leaving its children otherwise. -/
def enteringLineages (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) :
    List (TimedTree X) :=
  (if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A) else []) ++
    (childClusters σ.clusters A).toList.flatMap fun B => mscLineages σ ω B

/-- **The population of `A`** runs Kingman's coalescent on the lineages entering it, read from its
own sources. -/
theorem mscLineages_eq (σ : SpeciesTree X) (ω : MSCSources X) (A : Finset X) :
    mscLineages σ ω A =
      popRun (populationTop σ A) (speciesHeight σ A) (enteringLineages σ ω A) (popSources ω A) := by
  rw [mscLineages, List.flatMap_subtype (fun _ _ => rfl), List.unattach_attach]
  rfl

omit [Fintype X] in
/-- Kingman's coalescent keeps the taxa of the lineages. -/
theorem lineageTaxa_coalesceIn_perm (wait : ℕ → ℝ) (pick : ℕ → ℕ) (top : WithTop ℝ) :
    ∀ (steps : ℕ) (t : ℝ) (L : List (TimedTree X)),
      (lineageTaxa (coalesceIn wait pick top steps t L)).Perm (lineageTaxa L)
  | 0, _, _ => List.Perm.refl _
  | s + 1, t, L => by
    rw [coalesceIn]
    split_ifs with h
    · have hp := pairOf_lt pick h.1
      exact (lineageTaxa_coalesceIn_perm wait pick top s _ _).trans
        (lineageTaxa_mergeLineages_perm hp.1 hp.2 _)
    · exact List.Perm.refl _

omit [Fintype X] [DecidableEq X] in
/-- The taxa of a concatenation of forests. -/
theorem lineageTaxa_flatMap {α : Type*} (l : List α) (f : α → List (TimedTree X)) :
    lineageTaxa (l.flatMap f) = l.flatMap fun a => lineageTaxa (f a) := by
  simp only [lineageTaxa, List.flatMap_assoc]

/-- The lineages leaving the population of a cluster carry each of its taxa exactly once. -/
theorem lineageTaxa_mscLineages_perm (σ : SpeciesTree X) (ω : MSCSources X) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      (lineageTaxa (enteringLineages σ ω A)).Perm A.toList ∧
        (lineageTaxa (mscLineages σ ω A)).Perm A.toList := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  have hent : (lineageTaxa (enteringLineages σ ω A)).Perm A.toList := by
    by_cases h1 : A.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
      rw [enteringLineages, σ.isHierarchy.childClusters_singleton x]
      simp [lineageTaxa, TimedTree.leaf, GeneTree.leaves]
    · have h2 : 2 ≤ A.card := by
        have := (σ.nonempty_of_mem A hA).card_pos
        omega
      rw [enteringLineages, ite_eq_right h1, List.nil_append, lineageTaxa_flatMap]
      have hperm : ((childClusters σ.clusters A).toList.flatMap fun B =>
          lineageTaxa (mscLineages σ ω B)).Perm
          ((childClusters σ.clusters A).toList.flatMap fun B => B.toList) := by
        refine List.Perm.flatMap_left _ fun B hB => ?_
        have hB' := Finset.mem_toList.1 hB
        have hBc := mem_childClusters.1 hB'
        exact (ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1).2
      refine hperm.trans (List.perm_of_nodup_nodup_toFinset_eq ?_ (Finset.nodup_toList A) ?_)
      · refine List.nodup_flatMap.2 ⟨fun B _ => Finset.nodup_toList B, ?_⟩
        refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList _)
        intro B C hB hC hBC
        rw [Function.onFun, List.disjoint_iff_ne]
        intro x hx y hy hxy
        subst hxy
        exact Finset.disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters
          (Finset.mem_toList.1 hB) (Finset.mem_toList.1 hC) hBC) (Finset.mem_toList.1 hx)
          (Finset.mem_toList.1 hy)
      · ext x
        simp only [List.mem_toFinset, List.mem_flatMap, Finset.mem_toList]
        constructor
        · rintro ⟨B, hB, hx⟩
          exact (mem_childClusters.1 hB).2.1.subset hx
        · intro hx
          obtain ⟨B, hB, hxB⟩ := σ.isHierarchy.exists_mem_childClusters h2 hx
          exact ⟨B, hB, hxB⟩
  refine ⟨hent, ?_⟩
  rw [mscLineages_eq]
  exact (lineageTaxa_coalesceIn_perm _ _ _ _ _ _).trans hent

/-- The lineages entering a population have distinct taxa. -/
theorem validForest_enteringLineages (σ : SpeciesTree X) (ω : MSCSources X) {A : Finset X}
    (hA : A ∈ σ.clusters) : ValidForest (enteringLineages σ ω A) :=
  ((lineageTaxa_mscLineages_perm σ ω _ rfl hA).1.nodup_iff).2 (Finset.nodup_toList A)

/-- The lineages leaving a population have distinct taxa. -/
theorem validForest_mscLineages (σ : SpeciesTree X) (ω : MSCSources X) {A : Finset X}
    (hA : A ∈ σ.clusters) : ValidForest (mscLineages σ ω A) :=
  ((lineageTaxa_mscLineages_perm σ ω _ rfl hA).2.nodup_iff).2 (Finset.nodup_toList A)

omit [Fintype X] in
/-- A lineage without marked taxon restricts to nothing. -/
theorem restrictLineage_eq_none {Y : Type*} [DecidableEq Y] {g : X → Option Y} (c : ℝ)
    {T : TimedTree X} (h : ∀ x ∈ T.tree.leaves, g x = none) : restrictLineage g c T = none := by
  have hl := leaves_restrictLineage g c T
  rw [List.filterMap_eq_nil_iff.2 h] at hl
  rcases e : restrictLineage g c T with _ | T'
  · rfl
  · rw [e] at hl
    exact absurd hl T'.tree.leaves_ne_nil

/-- The lineages leaving the population of a cluster without marked taxon restrict to nothing. -/
theorem restrictForest_mscLineages_eq_nil {Y : Type*} [DecidableEq Y] {g : X → Option Y}
    (c : ℝ) (σ : SpeciesTree X) (ω : MSCSources X) {A : Finset X} (hA : A ∈ σ.clusters)
    (h : ∀ x ∈ A, g x = none) : restrictForest g c (mscLineages σ ω A) = [] := by
  rw [restrictForest, List.filterMap_eq_nil_iff]
  intro T hT
  refine restrictLineage_eq_none c fun x hx => h x ?_
  have := (lineageTaxa_mscLineages_perm σ ω _ rfl hA).2.mem_iff.1
    (List.mem_flatMap.2 ⟨T, hT, hx⟩)
  exact Finset.mem_toList.1 this

/-! ### Dependence on the sources -/

/-- The lineages leaving the population of `A` depend only on the sources of the populations of
the clusters contained in `A`. -/
theorem mscLineages_congr (σ : SpeciesTree X) {ω ω' : MSCSources X} :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      (∀ B ∈ σ.clusters, B ⊆ A → popSources ω B = popSources ω' B) →
      enteringLineages σ ω A = enteringLineages σ ω' A ∧
        mscLineages σ ω A = mscLineages σ ω' A := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA h
  have hent : enteringLineages σ ω A = enteringLineages σ ω' A := by
    unfold enteringLineages
    congr 1
    refine List.flatMap_congr fun B hB => ?_
    have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
    exact (ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1
      fun C hC hCB => h C hC (hCB.trans hBc.2.1.subset)).2
  refine ⟨hent, ?_⟩
  rw [mscLineages_eq, mscLineages_eq, hent, h A hA subset_rfl]

/-- The lineages entering the population of `A` do not depend on its sources. -/
theorem enteringLineages_congr (σ : SpeciesTree X) {ω ω' : MSCSources X} {A : Finset X}
    (h : ∀ B ∈ σ.clusters, B ⊂ A → popSources ω B = popSources ω' B) :
    enteringLineages σ ω A = enteringLineages σ ω' A := by
  unfold enteringLineages
  congr 1
  refine List.flatMap_congr fun B hB => ?_
  have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
  exact (mscLineages_congr σ _ rfl hBc.1
    fun C hC hCB => h C hC (lt_of_le_of_lt hCB hBc.2.1)).2

/-! ### Measurability -/

omit [Fintype X] [DecidableEq X] in
/-- A concatenation of finitely many good forests is good. -/
theorem GoodForest.flatMap {Ω α : Type*} [MeasurableSpace Ω] [Countable X] (l : List α)
    {F : α → Ω → List (TimedTree X)} (hF : ∀ a ∈ l, GoodForest (F a)) :
    GoodForest fun ω => l.flatMap fun a => F a ω := by
  induction l with
  | nil => simpa using GoodForest.const (Ω := Ω) ([] : List (TimedTree X))
  | cons a l ih =>
    simp only [List.flatMap_cons]
    exact (hF a List.mem_cons_self).append (ih fun b hb => hF b (List.mem_cons_of_mem a hb))

/-- The lineages entering and leaving a population are good functions of the sources of the
populations. -/
theorem goodForest_mscLineages (σ : SpeciesTree X) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      GoodForest (fun η : Finset X → PopSources (Fintype.card X) =>
        enteringLineages σ (ofPopSources η) A) ∧
      GoodForest (fun η : Finset X → PopSources (Fintype.card X) =>
        mscLineages σ (ofPopSources η) A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  obtain ⟨x, -⟩ := σ.nonempty_of_mem A hA
  have hent : GoodForest (fun η : Finset X → PopSources (Fintype.card X) =>
      enteringLineages σ (ofPopSources η) A) := by
    unfold enteringLineages
    refine (GoodForest.const _).append (GoodForest.flatMap _ fun B hB => ?_)
    have hBc := mem_childClusters.1 (Finset.mem_toList.1 hB)
    exact (ih B.card (by rw [← hn]; exact Finset.card_lt_card hBc.2.1) rfl hBc.1).2
  refine ⟨hent, ?_⟩
  simp_rw [mscLineages_eq]
  exact GoodForest.popRun (measurable_pi_apply A) _ x measurable_const hent

/-! ### Heights in the species tree -/

/-- The most recent common ancestor of a smaller set of taxa is no higher. -/
theorem speciesHeight_mono (σ : SpeciesTree X) {S T : Finset X} (hST : S ⊆ T) :
    speciesHeight σ S ≤ speciesHeight σ T := by
  unfold speciesHeight
  rw [neg_le_neg_iff]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun B hB _ => ?_
  · intro B hB
    simp only [Finset.mem_filter] at hB ⊢
    exact ⟨hB.1, hST.trans hB.2.1, hB.2.2⟩
  · simp only [Finset.mem_filter] at hB
    exact (σ.length_pos B hB.1 hB.2.2).le

/-- The height of a set of taxa is that of the smallest cluster containing it. -/
theorem speciesHeight_eq_of_forall_subset (σ : SpeciesTree X) {S A : Finset X}
    (hSA : S ⊆ A) (hmin : ∀ C ∈ σ.clusters, S ⊆ C → A ⊆ C) :
    speciesHeight σ S = speciesHeight σ A := by
  unfold speciesHeight
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hC, hSC, hCu⟩
    exact ⟨hC, hmin C hC hSC, hCu⟩
  · rintro ⟨hC, hAC, hCu⟩
    exact ⟨hC, hSA.trans hAC, hCu⟩

/-- The population of a child of `A` ends where that of `A` starts. -/
theorem speciesHeight_add_length (σ : SpeciesTree X) {A B : Finset X} (hA : A ∈ σ.clusters)
    (hB : B ∈ childClusters σ.clusters A) :
    speciesHeight σ B + σ.length B = speciesHeight σ A := by
  have hBc := mem_childClusters.1 hB
  have hBu : B ≠ univ := fun e => not_subset_of_ssubset hBc.2.1 (e ▸ subset_univ A)
  have hpar := σ.isHierarchy.parentCluster_eq_of_mem_childClusters hA hB
  have hset : σ.clusters.filter (fun C => B ⊆ C ∧ C ≠ univ) =
      insert B (σ.clusters.filter fun C => A ⊆ C ∧ C ≠ univ) := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hC, hBC, hCu⟩
      by_cases e : C = B
      · exact Or.inl e
      · exact Or.inr ⟨hC, hpar ▸ parentCluster_subset hC (ssubset_of_subset_of_ne hBC
          (Ne.symm e)), hCu⟩
    · rintro (rfl | ⟨hC, hAC, hCu⟩)
      · exact ⟨hBc.1, subset_rfl, hBu⟩
      · exact ⟨hC, hBc.2.1.subset.trans hAC, hCu⟩
  have hBnot : B ∉ σ.clusters.filter fun C => A ⊆ C ∧ C ≠ univ := by
    simp only [Finset.mem_filter, not_and]
    intro _ hAB
    exact absurd hAB (not_subset_of_ssubset hBc.2.1)
  unfold speciesHeight
  rw [hset, Finset.sum_insert hBnot]
  ring

/-- The top of the population of a child of `A` is the height of `A`. -/
theorem populationTop_of_mem_childClusters (σ : SpeciesTree X) {A B : Finset X}
    (hA : A ∈ σ.clusters) (hB : B ∈ childClusters σ.clusters A) :
    populationTop σ B = (speciesHeight σ A : WithTop ℝ) := by
  have hBc := mem_childClusters.1 hB
  have hBu : B ≠ univ := fun e => not_subset_of_ssubset hBc.2.1 (e ▸ subset_univ A)
  rw [populationTop, ite_eq_right hBu, speciesHeight_add_length σ hA hB]

end Wastral
