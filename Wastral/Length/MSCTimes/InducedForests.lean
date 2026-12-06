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
/-- The taxon `e i` is labelled `i`. -/
theorem quartetLabel_apply (e : Fin 4 ↪ X) (i : Fin 4) : quartetLabel e (e i) = some i := by
  unfold quartetLabel
  rcases h : (List.finRange 4).find? (fun j => decide (e j = e i)) with _ | j
  · exact absurd (List.find?_eq_none.1 h i (List.mem_finRange i)) (by simp)
  · have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [e.injective this]

omit [Fintype X] in
/-- The taxon labelled `i` is `e i`. -/
theorem quartetLabel_eq_some {e : Fin 4 ↪ X} {x : X} {i : Fin 4} :
    quartetLabel e x = some i ↔ e i = x := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · rintro rfl
    exact quartetLabel_apply e i

omit [Fintype X] in
/-- A taxon outside the quartet is not labelled. -/
theorem quartetLabel_eq_none {e : Fin 4 ↪ X} {x : X} (hx : ∀ i, e i ≠ x) :
    quartetLabel e x = none := by
  unfold quartetLabel
  rw [List.find?_eq_none]
  intro i _
  simpa using hx i

omit [Fintype X] in
/-- Distinct taxa get distinct labels. -/
theorem quartetLabel_inj (e : Fin 4 ↪ X) :
    ∀ x x' i, quartetLabel e x = some i → quartetLabel e x' = some i → x = x' := by
  intro x x' i hx hx'
  rw [quartetLabel_eq_some] at hx hx'
  rw [← hx, hx']

/-- The taxa of the quartet in `A`, as a set of labels. -/
def quartetTrace (e : Fin 4 ↪ X) (A : Finset X) : Finset (Fin 4) := univ.filter fun i => e i ∈ A

omit [Fintype X] in
/-- The quartet taxa of `A`, as taxa. -/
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
/-- A larger set of taxa has more quartet taxa. -/
theorem quartetTrace_mono (e : Fin 4 ↪ X) {A B : Finset X} (h : A ⊆ B) :
    quartetTrace e A ⊆ quartetTrace e B := by
  intro i
  simp only [quartetTrace, Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun hi => h hi

/-- All the taxa of the quartet are in `univ`. -/
theorem quartetTrace_univ (e : Fin 4 ↪ X) : quartetTrace e univ = univ := by
  ext i
  simp [quartetTrace]

omit [Fintype X] in
/-- Disjoint sets of taxa have disjoint quartet taxa. -/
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

/-- In a rooted binary tree on `0, 1, 2, 3`, a node has at most two children. -/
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

/-! ### The induction on the clusters of the species tree -/

section Lists

omit [Fintype X] in
/-- The restriction of a concatenation of forests. -/
theorem restrictForest_flatMap {Y α : Type*} [DecidableEq Y] (g : X → Option Y) (c : ℝ)
    (l : List α) (F : α → List (TimedTree X)) :
    restrictForest g c (l.flatMap F) = l.flatMap fun a => restrictForest g c (F a) := by
  simp only [restrictForest, List.filterMap_flatMap]

/-- In a list without repetition, a concatenation where only the entry of `b` is not empty is a
permutation of that entry. -/
theorem flatMap_perm_of_eq_nil {α β : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {F : α → List β} {b : α} (hb : b ∈ l) (h : ∀ a ∈ l, a ≠ b → F a = []) :
    (l.flatMap F).Perm (F b) := by
  refine ((List.perm_cons_erase hb).flatMap_right F).trans ?_
  rw [List.flatMap_cons, List.flatMap_eq_nil_iff.2 fun a ha => h a (List.mem_of_mem_erase ha)
    (fun e => (List.Nodup.not_mem_erase hl) (e ▸ ha)), List.append_nil]

/-- In a list without repetition, a concatenation where only the entries of `b₁` and `b₂` are
not empty is a permutation of these entries. -/
theorem flatMap_perm_of_eq_nil₂ {α β : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {F : α → List β} {b₁ b₂ : α} (hb₁ : b₁ ∈ l) (hb₂ : b₂ ∈ l) (hne : b₁ ≠ b₂)
    (h : ∀ a ∈ l, a ≠ b₁ → a ≠ b₂ → F a = []) : (l.flatMap F).Perm (F b₁ ++ F b₂) := by
  have hb₂' : b₂ ∈ l.erase b₁ := (List.mem_erase_of_ne (Ne.symm hne)).2 hb₂
  refine ((List.perm_cons_erase hb₁).flatMap_right F).trans ?_
  rw [List.flatMap_cons]
  refine List.Perm.append_left _ (((List.perm_cons_erase hb₂').flatMap_right F).trans ?_)
  rw [List.flatMap_cons, List.flatMap_eq_nil_iff.2 fun a ha => ?_, List.append_nil]
  have ha' := List.mem_of_mem_erase ha
  have ha'' := List.mem_of_mem_erase ha'
  refine h a ha'' ?_ ?_
  · rintro rfl
    exact (List.Nodup.not_mem_erase hl) ha'
  · rintro rfl
    exact (List.Nodup.not_mem_erase (hl.erase b₁)) ha

end Lists

variable (σ : SpeciesTree X) (e : Fin 4 ↪ X)

/-- The law of the forest of the lineages of the quartet leaving the population of `A`, relabelled
`0, 1, 2, 3`, heights measured from `c`. -/
def quartetForestLaw (c : ℝ) (A : Finset X) : Measure (ForestObs (Fin 4)) :=
  (Measure.pi fun _ : Finset X => popLaw (Fintype.card X)).map fun η =>
    forestObs (restrictForest (quartetLabel e) c (mscLineages σ (ofPopSources η) A))

omit [Fintype X] [DecidableEq X] in
/-- Measuring heights from `c` lowers a finite top by `c`. -/
theorem shiftTop_coe (x c : ℝ) : shiftTop (x : WithTop ℝ) c = ((x - c : ℝ) : WithTop ℝ) := rfl

/-- The population of a cluster starts below its top. -/
theorem coe_sub_le_shiftTop_populationTop {A : Finset X} (hA : A ∈ σ.clusters) (c : ℝ) :
    ((speciesHeight σ A - c : ℝ) : WithTop ℝ) ≤ shiftTop (populationTop σ A) c := by
  unfold populationTop
  split_ifs with h
  · exact le_top
  · rw [shiftTop_coe, WithTop.coe_le_coe]
    linarith [σ.length_pos A hA h]

/-- **The forest of the quartet leaving the population of a cluster** (`msc-times:marginal`,
step 3): it has the law of the forest of the taxa of the quartet in the cluster on the quartet
species tree that `σ` induces, at the top of the population. -/
theorem quartetForestLaw_eq {S : QuartetSpeciesTree} (hS : S.IsInducedBy σ e) :
    ∀ (n : ℕ) {A : Finset X}, A.card = n → A ∈ σ.clusters →
      quartetForestLaw σ e (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) A =
        S.forestLaw (quartetTrace e A)
          (shiftTop (populationTop σ A) (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))) := by
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e) with hc
  have : Nonempty X := ⟨e 0⟩
  have hg := quartetLabel_inj e
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn hA
  set μ := Measure.pi fun _ : Finset X => popLaw (Fintype.card X) with hμ
  by_cases h1 : A.card = 1
  · -- a leaf
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
    have hout : ∀ ω : MSCSources X, mscLineages σ ω {x} =
        [TimedTree.leaf x (speciesHeight σ {x})] := by
      intro ω
      rw [mscLineages_eq_popRun]
      have hent : enteringLineages σ ω {x} = [TimedTree.leaf x (speciesHeight σ {x})] := by
        simp [enteringLineages, σ.isHierarchy.childClusters_singleton x]
      rw [hent, popRun_of_length_le_one _ _ (by simp)]
    unfold quartetForestLaw
    simp_rw [hout]
    rw [Measure.map_const, measure_univ, one_smul]
    by_cases hx : ∃ i, e i = x
    · obtain ⟨i, rfl⟩ := hx
      have htr : quartetTrace e {e i} = {i} := by
        ext j
        simp [quartetTrace, e.injective.eq_iff]
      have hi : {i} ∈ S.clusters := by
        cases S <;> fin_cases i <;> simp (config := {decide := true}) [QuartetSpeciesTree.clusters]
      rw [htr, QuartetSpeciesTree.forestLaw_singleton, hS.nodeHeight {i} hi, Finset.map_singleton]
      congr 1
      simp only [restrictForest, List.filterMap_cons, List.filterMap_nil]
      have : restrictLineage (quartetLabel e) c (TimedTree.leaf (e i) (speciesHeight σ {e i})) =
          some (TimedTree.leaf i (speciesHeight σ {e i} - c)) := by
        show (quartetLabel e (e i)).map _ = _
        rw [quartetLabel_apply]
        rfl
      rw [this]
      rfl
    · simp only [not_exists] at hx
      have htr : quartetTrace e {x} = ∅ := by
        ext j
        simp [quartetTrace, hx j]
      rw [htr, QuartetSpeciesTree.forestLaw_empty]
      congr 1
      simp only [restrictForest, List.filterMap_cons, List.filterMap_nil]
      have : restrictLineage (quartetLabel e) c (TimedTree.leaf x (speciesHeight σ {x})) =
          none := by
        show (quartetLabel e x).map _ = _
        rw [quartetLabel_eq_none hx]
        rfl
      rw [this]
  · -- a cluster with at least two taxa
    have h2 : 2 ≤ A.card := by
      have := (σ.nonempty_of_mem A hA).card_pos
      omega
    set cs := childClusters σ.clusters A with hcs
    have hstep : quartetForestLaw σ e c A = (μ.map fun η => forestObs (restrictForest
        (quartetLabel e) c (enteringLineages σ (ofPopSources η) A))).bind
        (kingmanLaw (speciesHeight σ A - c) (shiftTop (populationTop σ A) c)) := by
      unfold quartetForestLaw
      simp_rw [mscLineages_eq_popRun σ _ A, popSources_ofPopSources]
      refine pi_map_forestObs_restrictForest_popRun A (goodForest_mscLineages σ _ rfl hA).1
        (fun η d => enteringLineages_congr σ fun B _ hBA => ?_)
        (fun η => validForest_enteringLineages σ _ hA)
        (fun η => (validForest_enteringLineages σ _ hA).length_le.trans (Nat.le_succ _)) hg c _ _
      simp only [popSources_ofPopSources]
      exact Function.update_of_ne (ne_of_lt hBA) _ _
    have hent : ∀ ω, restrictForest (quartetLabel e) c (enteringLineages σ ω A) =
        cs.toList.flatMap fun B => restrictForest (quartetLabel e) c (mscLineages σ ω B) := by
      intro ω
      rw [enteringLineages, ite_eq_right (by omega), List.nil_append, restrictForest_flatMap]
    have hnil : ∀ ω, ∀ B ∈ cs, quartetTrace e B = ∅ →
        restrictForest (quartetLabel e) c (mscLineages σ ω B) = [] := fun ω B hB h =>
      restrictForest_eq_nil_of_quartetTrace e c σ ω (mem_childClusters.1 hB).1 h
    set NE := cs.filter fun B => (quartetTrace e B).Nonempty with hNE
    have htrA : quartetTrace e A = NE.biUnion fun B => quartetTrace e B := by
      ext i
      constructor
      · intro hi
        have hiA : e i ∈ A := by simpa [quartetTrace] using hi
        obtain ⟨B, hB, hiB⟩ := σ.isHierarchy.exists_mem_childClusters h2 hiA
        have hiB' : i ∈ quartetTrace e B := by simpa [quartetTrace] using hiB
        exact Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨hB, ⟨i, hiB'⟩⟩, hiB'⟩
      · intro hi
        obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.1 hi
        exact quartetTrace_mono e (mem_childClusters.1 (Finset.mem_filter.1 hB).1).2.1.subset hiB
    have hIH : ∀ B ∈ cs, quartetForestLaw σ e c B =
        S.forestLaw (quartetTrace e B) ((speciesHeight σ A - c : ℝ) : WithTop ℝ) := by
      intro B hB
      have hBc := mem_childClusters.1 hB
      rw [ih B.card (hn ▸ Finset.card_lt_card hBc.2.1) rfl hBc.1,
        populationTop_of_mem_childClusters σ hA hB, shiftTop_coe]
    have hout : ∀ B ∈ cs, Measurable fun η : Finset X → PopSources (Fintype.card X) =>
        forestObs (restrictForest (quartetLabel e) c (mscLineages σ (ofPopSources η) B)) :=
      fun B hB => GoodForest.measurable_forestObs_restrictForest
        (goodForest_mscLineages σ _ rfl (mem_childClusters.1 hB).1).2 _ c
    rw [hstep]
    by_cases hNE0 : NE = ∅
    · -- no taxon of the quartet below `A`
      have hR : ∀ ω, restrictForest (quartetLabel e) c (enteringLineages σ ω A) = [] := by
        intro ω
        rw [hent, List.flatMap_eq_nil_iff]
        intro B hB
        refine hnil ω B (Finset.mem_toList.1 hB) ?_
        by_contra h
        have : B ∈ NE := Finset.mem_filter.2 ⟨Finset.mem_toList.1 hB,
          Finset.nonempty_of_ne_empty h⟩
        rw [hNE0] at this
        exact Finset.notMem_empty B this
      simp_rw [hR]
      rw [htrA, hNE0, Finset.biUnion_empty, QuartetSpeciesTree.forestLaw_empty, Measure.map_const,
        measure_univ, one_smul, Measure.dirac_bind (measurable_kingmanLaw _ _),
        kingmanLaw_of_card_le_one ⟨[], List.nodup_nil, rfl⟩ (by simp [forestObs])]
    by_cases hNE1 : NE.card = 1
    · -- the taxa of the quartet below `A` come from a single child
      obtain ⟨B, hNEB⟩ := Finset.card_eq_one.1 hNE1
      have hB : B ∈ NE := hNEB ▸ Finset.mem_singleton_self B
      have hBcs := (Finset.mem_filter.1 hB).1
      have hBne := (Finset.mem_filter.1 hB).2
      have hothers : ∀ B' ∈ cs, B' ≠ B → quartetTrace e B' = ∅ := by
        intro B' hB' hne
        by_contra h
        have : B' ∈ NE := Finset.mem_filter.2 ⟨hB', Finset.nonempty_of_ne_empty h⟩
        rw [hNEB, Finset.mem_singleton] at this
        exact hne this
      have hlaw : (μ.map fun η => forestObs (restrictForest (quartetLabel e) c
          (enteringLineages σ (ofPopSources η) A))) = quartetForestLaw σ e c B := by
        unfold quartetForestLaw
        congr 1
        funext η
        rw [hent]
        refine forestObs_perm (flatMap_perm_of_eq_nil (Finset.nodup_toList cs)
          (Finset.mem_toList.2 hBcs) fun B' hB' hne => ?_)
        exact hnil _ B' (Finset.mem_toList.1 hB') (hothers B' (Finset.mem_toList.1 hB') hne)
      have htr : quartetTrace e A = quartetTrace e B := by
        rw [htrA, hNEB, Finset.singleton_biUnion]
      have hD : quartetTrace e A ∈ S.clusters := hS.quartetTrace_mem hA (htr ▸ hBne)
      rw [hlaw, hIH B hBcs, ← htr]
      refine QuartetSpeciesTree.forestLaw_bind_kingmanLaw S hD ?_
        (coe_sub_le_shiftTop_populationTop σ hA c)
      rw [hS.nodeHeight _ hD, sub_le_sub_iff_right, map_quartetTrace]
      exact speciesHeight_mono σ Finset.inter_subset_left
    · -- the taxa of the quartet below `A` come from two children: a node of the quartet tree
      have hNE2 : 1 < NE.card := by
        have := Finset.card_pos.2 (Finset.nonempty_of_ne_empty hNE0)
        omega
      obtain ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩ := Finset.one_lt_card.1 hNE2
      have hB₁cs := (Finset.mem_filter.1 hB₁).1
      have hB₂cs := (Finset.mem_filter.1 hB₂).1
      have hDS : (quartetTrace e A) ∈ S.clusters := hS.quartetTrace_mem hA (by
        rw [htrA]
        exact ⟨_, Finset.mem_biUnion.2 ⟨B₁, hB₁, (Finset.mem_filter.1 hB₁).2.choose_spec⟩⟩)
      have hdisj : ∀ B ∈ cs, ∀ B' ∈ cs, B ≠ B' → Disjoint (quartetTrace e B) (quartetTrace e B') :=
        fun B hB B' hB' h => disjoint_quartetTrace e (σ.isHierarchy.disjoint_of_mem_childClusters
          hB hB' h)
      -- each child with taxa of the quartet carries a child of the node of `(quartetTrace e A)`
      have hchild : ∀ B ∈ NE, quartetTrace e B ∈ S.clusters.filter fun T =>
          T ⊂ (quartetTrace e A) ∧ ∀ D' ∈ S.clusters, ¬ (T ⊂ D' ∧ D' ⊂ (quartetTrace e A)) := by
        intro B hB
        have hBcs := (Finset.mem_filter.1 hB).1
        have hBne := (Finset.mem_filter.1 hB).2
        have hsub : quartetTrace e B ⊆ quartetTrace e A :=
          quartetTrace_mono e (mem_childClusters.1 hBcs).2.1.subset
        have hne : quartetTrace e B ≠ (quartetTrace e A) := by
          intro h
          obtain ⟨B', hB', hBB'⟩ : ∃ B' ∈ NE, B' ≠ B := by
            by_cases h1 : B₁ = B
            · exact ⟨B₂, hB₂, fun e => hB₁₂ (h1.trans e.symm)⟩
            · exact ⟨B₁, hB₁, h1⟩
          obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hB').2
          have hiD : i ∈ (quartetTrace e A) := quartetTrace_mono e (mem_childClusters.1
            (Finset.mem_filter.1 hB').1).2.1.subset hi
          rw [← h] at hiD
          exact Finset.disjoint_left.1 (hdisj B' (Finset.mem_filter.1 hB').1 B hBcs hBB') hi hiD
        refine Finset.mem_filter.2 ⟨hS.quartetTrace_mem (mem_childClusters.1 hBcs).1 hBne,
          ssubset_of_subset_of_ne hsub hne, fun D' hD' => ?_⟩
        exact hS.maximal hA hBcs hBne hne hD'
      have hcard : NE.card ≤ 2 := by
        refine (Finset.card_le_card_of_injOn (fun B => quartetTrace e B) (fun B hB => hchild B hB)
          fun B hB B' hB' h => ?_).trans (S.card_children_le_two hDS)
        by_contra hBB'
        obtain ⟨i, hi⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 hB)).2
        have h' : quartetTrace e B = quartetTrace e B' := h
        have hi' : i ∈ quartetTrace e B' := h' ▸ hi
        exact Finset.disjoint_left.1 (hdisj B (Finset.mem_filter.1 (Finset.mem_coe.1 hB)).1 B'
          (Finset.mem_filter.1 (Finset.mem_coe.1 hB')).1 hBB') hi hi'
      have hNE12 : NE = {B₁, B₂} := by
        symm
        refine Finset.eq_of_subset_of_card_le (fun B hB => ?_) ?_
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · exact hB₁
          · exact hB₂
        · rw [Finset.card_pair hB₁₂]
          exact hcard
      have hothers : ∀ B ∈ cs, B ≠ B₁ → B ≠ B₂ → quartetTrace e B = ∅ := by
        intro B hB h1 h2'
        by_contra h
        have : B ∈ NE := Finset.mem_filter.2 ⟨hB, Finset.nonempty_of_ne_empty h⟩
        rw [hNE12, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact h1 h'
        · exact h2' h'
      have hDunion : quartetTrace e B₁ ∪ quartetTrace e B₂ = (quartetTrace e A) := by
        rw [htrA, hNE12, Finset.biUnion_insert, Finset.singleton_biUnion]
      -- the height of the node of `(quartetTrace e A)` is the height of `A`
      have hheight : S.nodeHeight (quartetTrace e A) = speciesHeight σ A - c := by
        rw [hS.nodeHeight (quartetTrace e A) hDS]
        congr 1
        refine speciesHeight_eq_of_forall_subset σ (by
          rw [map_quartetTrace]; exact Finset.inter_subset_left) fun C hC hDC => ?_
        obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hB₁).2
        have hiD : i ∈ (quartetTrace e A) := hDunion ▸ Finset.mem_union_left _ hi
        have hiC : e i ∈ C := hDC (Finset.mem_map_of_mem e hiD)
        have hiA : e i ∈ A := by simpa [quartetTrace] using hiD
        rcases σ.isHierarchy.subset_or_subset_of_mem hC hA hiC hiA with hCA | hAC
        · by_contra hAC
          have hCA' : C ⊂ A := ssubset_of_subset_of_ne hCA fun h => hAC (h ▸ subset_rfl)
          obtain ⟨B, hB, hCB⟩ := σ.isHierarchy.exists_mem_childClusters_superset hC hCA'
          have hDB : (quartetTrace e A) ⊆ quartetTrace e B := fun j hj => by
            have := hDC (Finset.mem_map_of_mem e hj)
            simpa [quartetTrace] using hCB this
          obtain ⟨B', hB', hBB'⟩ : ∃ B' ∈ NE, B' ≠ B := by
            by_cases h1 : B₁ = B
            · exact ⟨B₂, hB₂, fun e => hB₁₂ (h1.trans e.symm)⟩
            · exact ⟨B₁, hB₁, h1⟩
          obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hB').2
          have hjD : j ∈ (quartetTrace e A) := quartetTrace_mono e (mem_childClusters.1
            (Finset.mem_filter.1 hB').1).2.1.subset hj
          exact Finset.disjoint_left.1 (hdisj B' (Finset.mem_filter.1 hB').1 B hB hBB') hj
            (hDB hjD)
        · exact hAC
      -- the two children are independent
      have hlaw : (μ.map fun η => forestObs (restrictForest (quartetLabel e) c
          (enteringLineages σ (ofPopSources η) A))) =
          ((quartetForestLaw σ e c B₁).prod (quartetForestLaw σ e c B₂)).map
            fun p => p.1.union p.2 := by
        have hpath : ∀ η : Finset X → PopSources (Fintype.card X),
            forestObs (restrictForest (quartetLabel e) c (enteringLineages σ (ofPopSources η) A)) =
            (forestObs (restrictForest (quartetLabel e) c
              (mscLineages σ (ofPopSources η) B₁))).union
              (forestObs (restrictForest (quartetLabel e) c
                (mscLineages σ (ofPopSources η) B₂))) := by
          intro η
          rw [hent, ← forestObs_append]
          refine forestObs_perm (flatMap_perm_of_eq_nil₂ (Finset.nodup_toList cs)
            (Finset.mem_toList.2 hB₁cs) (Finset.mem_toList.2 hB₂cs) hB₁₂ fun B hB h1 h2' => ?_)
          exact hnil _ B (Finset.mem_toList.1 hB) (hothers B (Finset.mem_toList.1 hB) h1 h2')
        simp_rw [hpath]
        refine pi_map_union (hout B₁ hB₁cs) (hout B₂ hB₂cs)
          (S := σ.clusters.filter (· ⊆ B₁)) (T := σ.clusters.filter (· ⊆ B₂)) ?_ ?_ ?_
        · rw [Finset.disjoint_left]
          intro C hC₁ hC₂
          obtain ⟨y, hy⟩ := σ.nonempty_of_mem C (Finset.mem_filter.1 hC₁).1
          exact Finset.disjoint_left.1 (σ.isHierarchy.disjoint_of_mem_childClusters hB₁cs hB₂cs
            hB₁₂) ((Finset.mem_filter.1 hC₁).2 hy) ((Finset.mem_filter.1 hC₂).2 hy)
        · intro x y h
          rw [(mscLineages_congr σ (ω := ofPopSources x) (ω' := ofPopSources y) _ rfl
            (mem_childClusters.1 hB₁cs).1 fun C hC hCB => by
            simp only [popSources_ofPopSources]
            exact h C (Finset.mem_filter.2 ⟨hC, hCB⟩)).2]
        · intro x y h
          rw [(mscLineages_congr σ (ω := ofPopSources x) (ω' := ofPopSources y) _ rfl
            (mem_childClusters.1 hB₂cs).1 fun C hC hCB => by
            simp only [popSources_ofPopSources]
            exact h C (Finset.mem_filter.2 ⟨hC, hCB⟩)).2]
      have hT₁ : quartetTrace e B₁ ∈ S.clusters :=
        hS.quartetTrace_mem (mem_childClusters.1 hB₁cs).1 (Finset.mem_filter.1 hB₁).2
      have hT₂ : quartetTrace e B₂ ∈ S.clusters :=
        hS.quartetTrace_mem (mem_childClusters.1 hB₂cs).1 (Finset.mem_filter.1 hB₂).2
      rw [hlaw, hIH B₁ hB₁cs, hIH B₂ hB₂cs,
        QuartetSpeciesTree.forestLaw_node S hDS hT₁ hT₂ (hdisj B₁ hB₁cs B₂ hB₂cs hB₁₂) hDunion,
        hheight]
      rfl

/-! ### The gene tree and its restriction to the quartet -/

/-- Above the root of the species tree, the lineages of all the taxa coalesce into one. -/
theorem mscLineages_univ_eq_singleton (σ : SpeciesTree X) [Nonempty X] (ω : MSCSources X) :
    ∃ T, mscLineages σ ω univ = [T] := by
  have hne : enteringLineages σ ω univ ≠ [] := by
    intro h
    have := (lineageTaxa_mscLineages_perm σ ω _ rfl σ.univ_mem).1
    rw [h] at this
    have hx := (Finset.mem_toList.2 (Finset.mem_univ (Classical.arbitrary X)))
    exact List.not_mem_nil (this.mem_iff.2 hx)
  have h1 : (mscLineages σ ω univ).length = 1 := by
    rw [mscLineages_eq_popRun, populationTop, ite_eq_left rfl]
    exact length_popRun_top _ hne _
  match e : mscLineages σ ω univ, h1 with
  | [T], _ => exact ⟨T, rfl⟩

/-- The clusters and heights of the timed tree that the true gene tree induces on the quartet,
from the restricted forest leaving the root population. -/
theorem profile_restrictQuartet_mscGeneTree (σ : SpeciesTree X) (e : Fin 4 ↪ X) (c : ℝ)
    (ω : MSCSources X) :
    ((mscGeneTree σ ω).restrictQuartet e c).profile =
      toProfile (forestObs (restrictForest (quartetLabel e) c (mscLineages σ ω univ))) := by
  have : Nonempty X := ⟨e 0⟩
  obtain ⟨T, hT⟩ := mscLineages_univ_eq_singleton σ ω
  have hgene : mscGeneTree σ ω = T := by
    rw [mscGeneTree, hT]
    rfl
  -- the lineage carries the taxon `e 0`, which is marked
  obtain ⟨T', hT'⟩ : ∃ T', restrictLineage (quartetLabel e) c T = some T' := by
    rcases h : restrictLineage (quartetLabel e) c T with _ | T'
    · have hl := leaves_restrictLineage (quartetLabel e) c T
      rw [h] at hl
      have hmem : e 0 ∈ T.tree.leaves := by
        have := (lineageTaxa_mscLineages_perm σ ω _ rfl σ.univ_mem).2
        rw [hT] at this
        have h0 := this.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ (e 0)))
        simpa [lineageTaxa] using h0
      have : (0 : Fin 4) ∈ T.tree.leaves.filterMap (quartetLabel e) :=
        List.mem_filterMap.2 ⟨e 0, hmem, quartetLabel_apply e 0⟩
      rw [← hl] at this
      exact absurd this (List.not_mem_nil)
    · exact ⟨T', rfl⟩
  have hres : (mscGeneTree σ ω).restrictQuartet e c = T' := by
    rw [hgene, TimedTree.restrictQuartet]
    rw [show (T.lower c).induce (quartetLabel e) = restrictLineage (quartetLabel e) c T from rfl,
      hT']
    rfl
  rw [hres, hT, restrictForest, List.filterMap_cons, hT', List.filterMap_nil,
    profile_eq_toProfile]

/-- The clusters and heights of the true gene tree of the coalescent on a quartet species tree are
a measurable function of the sources. -/
theorem QuartetSpeciesTree.measurable_profile_geneTree (S : QuartetSpeciesTree) :
    Measurable fun ω => (S.geneTree ω).profile :=
  S.goodTree_geneTree.measurable_comp (fun s hv => (s, fun C => if C ∈ s.2 then hv C else 0))
    fun s => measurable_const.prodMk (measurable_pi_iff.2 fun C => by
      split_ifs
      · exact measurable_pi_apply C
      · exact measurable_const)

end Wastral
