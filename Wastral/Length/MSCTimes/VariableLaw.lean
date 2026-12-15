module

public import Wastral.Length.MSCTimes.Variable
public import Wastral.Basic.MeasureTheory.IntervalIntegralParam

/-!
# The laws of the rate fields on `n` taxa and the expected length weights

Zhang, Mirarab 2022, Material and Methods, "Variable Rate Model", on a species tree `S*` on any
finite set `X` of taxa. For each gene, the rate field is drawn independently of the coalescent,
from a law `ν`: the product law `mscSourcesLaw X ⊗ ν`.

* `IsMSCRateLaw ν ρ λ ε`: the multiplier at each point of the species tree has mean `λ` and
  variance at most `ε²` (the values at different points may be dependent in any way);
  `IsMSCSegmentLaw`: the same for the paper's segment multipliers `Λ^I`, an instance
  (`IsMSCSegmentLaw.isMSCRateLaw`).
* `IsMSCRateLaw.inducedRate`: the rate field induced on a quartet species tree satisfies the
  four-taxon `IsRateLaw` with the same `λ` and `ε`: each of its multipliers is a multiplier of
  `ρ`.
* `IsMSCRateLaw.ae_intervalIntegrable`: almost surely, the rates are locally integrable (their
  means are `λ` and they are nonnegative).
* `integral_mscVariableWeight` (`rem:1`): the expected length weight of `e(q)` under the
  variable-rate model on `S*` is the expected length weight of `q` under the four-taxon
  variable-rate model on the induced quartet species tree with the induced rate field.
* `integral_mscVariableWeight_lt` (`rem:1`, by Proposition 3): every quartet tree displayed by
  `S*` has a larger expected length weight than each of its alternatives.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

open TimedTree

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The laws of the rate fields -/

/-- A law of random rate fields for the variable-rate model on `n` taxa with mean multiplier `λ`
and variance at most `ε²`: `ρ` is jointly measurable in the randomness and the height, its
multipliers are nonnegative almost surely and square integrable, and at every point of the species
tree the multiplier has mean `λ` and variance at most `ε²`. The values at different points may be
dependent in any way. -/
structure IsMSCRateLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (ρ : Ω' → MSCRateField X) (lam ε : ℝ) : Prop where
  measurable : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2
  nonneg : ∀ᵐ ω ∂ν, ∀ D h, 0 ≤ ρ ω D h
  memLp : ∀ D h, MemLp (fun ω => ρ ω D h) 2 ν
  mean : ∀ D h, ∫ ω, ρ ω D h ∂ν = lam
  variance_le : ∀ D h, variance (fun ω => ρ ω D h) ν ≤ ε ^ 2

/-- The paper's assumptions on the segment multipliers `Λ^I` of the variable-rate model on `n`
taxa: they are jointly drawn from any law under which each one is nonnegative, square integrable,
of mean `λ` and of variance at most `ε²`. -/
structure IsMSCSegmentLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (Λ : Ω' → Finset X → ℕ → ℝ) (lam ε : ℝ) : Prop where
  measurable : ∀ D n, Measurable fun ω => Λ ω D n
  nonneg : ∀ D n, ∀ᵐ ω ∂ν, 0 ≤ Λ ω D n
  memLp : ∀ D n, MemLp (fun ω => Λ ω D n) 2 ν
  mean : ∀ D n, ∫ ω, Λ ω D n ∂ν = lam
  variance_le : ∀ D n, variance (fun ω => Λ ω D n) ν ≤ ε ^ 2

omit [DecidableEq X] in
/-- The segment model on `n` taxa is an instance of the rate-field model. -/
theorem IsMSCSegmentLaw.isMSCRateLaw {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {Λ : Ω' → Finset X → ℕ → ℝ} {lam ε : ℝ} (h : IsMSCSegmentLaw ν Λ lam ε)
    (cuts : Finset X → Finset ℝ) :
    IsMSCRateLaw ν (fun ω => mscSegmentRate cuts (Λ ω)) lam ε where
  measurable D := by
    have hn : Measurable fun x : ℝ => ((cuts D).filter (· ≤ x)).card := by
      simp only [Finset.card_filter]
      refine Finset.measurable_sum _ fun y _ => ?_
      exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    have hΛ : Measurable fun q : Ω' × ℕ => Λ q.1 D q.2 :=
      measurable_from_prod_countable_left fun n => h.measurable D n
    exact hΛ.comp (measurable_fst.prodMk (hn.comp measurable_snd))
  nonneg := by
    have h' : ∀ᵐ ω ∂ν, ∀ D n, 0 ≤ Λ ω D n :=
      ae_all_iff.2 fun D => ae_all_iff.2 fun n => h.nonneg D n
    filter_upwards [h'] with ω hω D x using hω D _
  memLp D x := h.memLp D _
  mean D x := h.mean D _
  variance_le D x := h.variance_le D _

/-! ### Measurability of the rates along the lineages -/

/-- The branch of a lineage at height `h` takes each value on a measurable set of heights. -/
theorem measurableSet_mscBranchAt_eq (σ : SpeciesTree X) (C D : Finset X) :
    MeasurableSet {h : ℝ | mscBranchAt σ C h = D} := by
  have hF : ∀ G : Finset (Finset X), MeasurableSet
      {h : ℝ | σ.clusters.filter (fun D => C ⊆ D ∧ speciesHeight σ D ≤ h) = G} := by
    intro G
    have e : {h : ℝ | σ.clusters.filter (fun D => C ⊆ D ∧ speciesHeight σ D ≤ h) = G} =
        (⋂ D ∈ σ.clusters, {h : ℝ | (C ⊆ D ∧ speciesHeight σ D ≤ h) ↔ D ∈ G}) ∩
          {_h | G ⊆ σ.clusters} := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.ext_iff,
        Finset.mem_filter]
      constructor
      · intro H
        refine ⟨fun D hD => ?_, fun D hD => ((H D).2 hD).1⟩
        have := H D
        tauto
      · rintro ⟨H1, H2⟩ D
        constructor
        · rintro ⟨hD, hP⟩; exact (H1 D hD).1 hP
        · intro hD; exact ⟨H2 hD, (H1 D (H2 hD)).2 hD⟩
    rw [e]
    refine MeasurableSet.inter ?_ (MeasurableSet.const _)
    refine Finset.measurableSet_biInter _ fun D _ => ?_
    by_cases hC : C ⊆ D <;> by_cases hG : D ∈ G <;> simp [hC, hG]
    all_goals first
      | exact measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_id)
      | exact measurableSet_setOfPred.mp (measurableSet_lt (f := fun h : ℝ => h) measurable_id
          measurable_const)
  exact measurableSet_preimage_of_countable_fibers hF {G | G.sup id = D}

/-- The rate along the lineage of `C` is jointly measurable in the randomness of the rate field
and the height. -/
theorem measurable_rate_mscBranchAt (σ : SpeciesTree X) (C : Finset X) {Ω' : Type*}
    [MeasurableSpace Ω'] {ρ : Ω' → MSCRateField X}
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) :
    Measurable fun p : Ω' × ℝ => ρ p.1 (mscBranchAt σ C p.2) p.2 :=
  measurable_of_countable_fibers (N := fun p : Ω' × ℝ => mscBranchAt σ C p.2)
    (fun D => measurable_snd (measurableSet_mscBranchAt_eq σ C D)) hρ

/-- The rate along the lineage of a taxon is locally integrable when the rates of the branches
are. -/
theorem intervalIntegrable_lineage (σ : SpeciesTree X) {r : MSCRateField X}
    (hrm : ∀ D, Measurable (r D)) (hr : ∀ D a b, IntervalIntegrable (r D) volume a b) (x : X)
    (a b : ℝ) : IntervalIntegrable (fun h => r (mscBranchAt σ {x} h) h) volume a b := by
  set V := σ.clusters.powerset.image fun F => F.sup id
  have hV : ∀ h, mscBranchAt σ {x} h ∈ V := fun h =>
    mem_image.2 ⟨_, mem_powerset.2 (filter_subset _ _), rfl⟩
  have hg : IntervalIntegrable (∑ D ∈ V, fun h => ‖r D h‖) volume a b :=
    IntervalIntegrable.sum V fun D _ => (hr D a b).norm
  have hm : Measurable fun h => r (mscBranchAt σ {x} h) h :=
    measurable_of_countable_fibers (N := fun h => mscBranchAt σ {x} h)
      (measurableSet_mscBranchAt_eq σ {x}) hrm
  refine hg.mono_fun' hm.aestronglyMeasurable (ae_of_all _ fun h => ?_)
  simp only [Finset.sum_apply]
  exact single_le_sum (f := fun D => ‖r D h‖) (fun D _ => norm_nonneg _) (hV h)

section Law

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X}
  {lam ε : ℝ}

/-- **The induced rate field** on a quartet species tree satisfies the four-taxon assumptions of
the variable-rate model with the same mean `λ` and variance bound `ε²`: each of its multipliers
is a multiplier of `ρ`. -/
theorem IsMSCRateLaw.inducedRate (hρ : IsMSCRateLaw ν ρ lam ε) (σ : SpeciesTree X)
    (e : Fin 4 ↪ X) (c : ℝ) : IsRateLaw ν (fun ω => inducedRate σ e c (ρ ω)) lam ε where
  measurable D := by
    have hc : Measurable fun p : Ω' × ℝ => p.2 + c := measurable_snd.add_const c
    exact measurable_of_countable_fibers
      (N := fun p : Ω' × ℝ => mscBranchAt σ (D.map e) (p.2 + c))
      (fun B => hc (measurableSet_mscBranchAt_eq σ _ B))
      (fun B => (hρ.measurable B).comp (measurable_fst.prodMk hc))
  nonneg := by filter_upwards [hρ.nonneg] with ω hω D h using hω _ _
  memLp D h := hρ.memLp _ _
  mean D h := hρ.mean _ _
  variance_le D h := hρ.variance_le _ _

omit [Fintype X] [DecidableEq X] in
/-- Almost surely, the rate of a branch is integrable on `[-N, N]`. -/
theorem IsMSCRateLaw.ae_integrableOn [IsProbabilityMeasure ν] (hρ : IsMSCRateLaw ν ρ lam ε)
    (D : Finset X) (N : ℕ) :
    ∀ᵐ ω ∂ν, IntegrableOn (ρ ω D) (Set.Icc (-(N : ℝ)) N) := by
  have hint : Integrable (fun p : Ω' × ℝ => ρ p.1 D p.2)
      (ν.prod (volume.restrict (Set.Icc (-(N : ℝ)) N))) := by
    refine (integrable_prod_iff' (hρ.measurable D).aestronglyMeasurable).2
      ⟨ae_of_all _ fun h => (hρ.memLp D h).integrable one_le_two, ?_⟩
    have hc : (fun h => ∫ ω, ‖ρ ω D h‖ ∂ν) = fun _ => lam := by
      funext h
      rw [← hρ.mean D h]
      refine integral_congr_ae ?_
      filter_upwards [hρ.nonneg] with ω hω
      exact Real.norm_of_nonneg (hω D h)
    rw [hc]
    exact integrable_const lam
  exact hint.prod_right_ae

omit [DecidableEq X] in
/-- **The rates are locally integrable almost surely.** -/
theorem IsMSCRateLaw.ae_intervalIntegrable [IsProbabilityMeasure ν]
    (hρ : IsMSCRateLaw ν ρ lam ε) :
    ∀ᵐ ω ∂ν, ∀ D (a b : ℝ), IntervalIntegrable (ρ ω D) volume a b := by
  filter_upwards [ae_all_iff.2 fun D => ae_all_iff.2 fun N => hρ.ae_integrableOn D N]
    with ω hω D a b
  obtain ⟨N, hN⟩ := exists_nat_ge (max |a| |b|)
  refine ((hω D N).mono_set fun h hh => ?_).intervalIntegrable
  rw [Set.mem_uIcc] at hh
  have ha := le_abs_self a
  have ha' := neg_abs_le a
  have hb := le_abs_self b
  have hb' := neg_abs_le b
  have h1 := le_max_left |a| |b|
  have h2 := le_max_right |a| |b|
  constructor <;> rcases hh with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith

end Law

/-! ### The length weights from the shape, the heights and the rate field -/

/-- The length weight (4) of `q` in the input gene tree of the variable-rate model on `n` taxa,
from the shape `s` and the heights `hv` of the true gene tree and the rate field `r`. -/
def mscSuWeightOf (σ : SpeciesTree X) (q : QuartetTree X) (s : Finset X × Finset (Finset X))
    (hv : Finset X → ℝ) (r : MSCRateField X) : ℝ :=
  Real.exp (-∑ P ∈ q.val, ∑ C ∈ (s.2.erase s.1).filter (fun C => (C ∩ P).card = 1),
      ∫ h in hv C..TimedTree.parentHeightOf s hv C, r (mscBranchAt σ C h) h) *
    @ite ℝ (q.taxa ⊆ s.1 ∧ ∃ C ∈ s.2, C ∩ q.taxa ∈ q.val) (Classical.propDecidable _) 1 0

/-- The length weights of the variable-rate model on `n` taxa are jointly measurable in the
coalescent and the rate field. -/
theorem measurable_mscVariableWeight (σ : SpeciesTree X) (q : QuartetTree X) {Ω' : Type*}
    [MeasurableSpace Ω'] {ρ : Ω' → MSCRateField X}
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) :
    Measurable fun p : MSCSources X × Ω' => (mscVariableGeneTree σ ρ p).weightLength q := by
  have := (goodTree_mscGeneTree σ).measurable_comp_prod (Ω' := Ω')
    (fun s p => mscSuWeightOf σ q s p.1 (ρ p.2)) fun s => ?_
  · exact this
  · unfold mscSuWeightOf
    refine Measurable.mul ?_ measurable_const
    refine Real.measurable_exp.comp (Measurable.neg ?_)
    refine Finset.measurable_sum _ fun P _ => Finset.measurable_sum _ fun C _ => ?_
    exact measurable_intervalIntegral_prod (g := fun ω' h => ρ ω' (mscBranchAt σ C h) h)
      (measurable_pi_apply C) (TimedTree.measurable_parentHeightOf s C)
      (measurable_rate_mscBranchAt σ C hρ)

/-- Under the variable-rate model with nonnegative rates, the length weights lie in `[0, 1]`
almost surely. -/
theorem ae_mscVariableWeight_mem_unit (σ : SpeciesTree X) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {ρ : Ω' → MSCRateField X}
    (hρ : ∀ᵐ ω ∂ν, ∀ D h, 0 ≤ ρ ω D h) (q : QuartetTree X) :
    ∀ᵐ p ∂((mscSourcesLaw X).prod ν), 0 ≤ (mscVariableGeneTree σ ρ p).weightLength q ∧
      (mscVariableGeneTree σ ρ p).weightLength q ≤ 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mscGeneTree_spec σ),
    Measure.quasiMeasurePreserving_snd.ae hρ] with p hp1 hp2
  refine GeneTreeData.weightLength_mem_unit (mscVariableGeneTree σ ρ p) (fun C hC => ?_) q
  have hl := TimedTree.Built.len_nonneg hp1.1 C hC
  simp only [TimedTree.toGeneTreeData, sub_nonneg] at hl
  exact intervalIntegral.integral_nonneg hl fun u _ => hp2 _ _

/-- `suWeightOf` reads the heights only on the clusters. -/
theorem QuartetSpeciesTree.suWeightOf_congr (S : QuartetSpeciesTree) (q : QuartetTree (Fin 4))
    (s : Finset (Fin 4) × Finset (Finset (Fin 4))) {hv hv' : Finset (Fin 4) → ℝ}
    (h : ∀ C ∈ s.2, hv C = hv' C) (r : RateField) :
    S.suWeightOf q s hv r = S.suWeightOf q s hv' r := by
  have hp : ∀ C, TimedTree.parentHeightOf s hv C = TimedTree.parentHeightOf s hv' C := by
    intro C
    unfold TimedTree.parentHeightOf
    congr 1
    exact Set.image_congr fun D hD => h D hD.1
  unfold QuartetSpeciesTree.suWeightOf
  congr 3
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun C hC => ?_
  rw [hp, h C (mem_of_mem_erase (mem_filter.1 hC).1)]

/-- The four-taxon length weights of the variable-rate model from the profile of the gene tree. -/
theorem QuartetSpeciesTree.suWeightOf_profile (S : QuartetSpeciesTree) (q : QuartetTree (Fin 4))
    (T : TimedTree (Fin 4)) (r : RateField) :
    S.suWeightOf q T.profile.1 T.profile.2 r = S.suWeightOf q T.shape T.height r :=
  S.suWeightOf_congr q _ (fun _ hC => ite_eq_left hC) r

/-- The four-taxon length weights of the variable-rate model are jointly measurable in the profile
of the gene tree and the rate field. -/
theorem QuartetSpeciesTree.measurable_suWeightOf_profile (S : QuartetSpeciesTree)
    (q : QuartetTree (Fin 4)) {Ω' : Type*} [MeasurableSpace Ω'] {ρ : Ω' → RateField}
    (hρ : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2) :
    Measurable fun z : ((Finset (Fin 4) × Finset (Finset (Fin 4))) × (Finset (Fin 4) → ℝ)) × Ω' =>
      S.suWeightOf q z.1.1 z.1.2 (ρ z.2) := by
  have hin : ∀ s : Finset (Fin 4) × Finset (Finset (Fin 4)),
      Measurable fun p : (Finset (Fin 4) → ℝ) × Ω' => S.suWeightOf q s p.1 (ρ p.2) := by
    intro s
    unfold QuartetSpeciesTree.suWeightOf
    refine Measurable.mul ?_ measurable_const
    refine Real.measurable_exp.comp (Measurable.neg ?_)
    refine Finset.measurable_sum _ fun P _ => Finset.measurable_sum _ fun C _ => ?_
    exact measurable_intervalIntegral_prod (α := Finset (Fin 4) → ℝ) (β := Ω')
      (a := fun hv => hv C) (b := fun hv => TimedTree.parentHeightOf s hv C)
      (g := fun ω' h => ρ ω' (S.branchAt C h) h) (measurable_pi_apply C)
      (TimedTree.measurable_parentHeightOf s C) (S.measurable_rate_branchAt C hρ)
  have hm : ∀ s : Finset (Fin 4) × Finset (Finset (Fin 4)), Measurable
      fun z : ((Finset (Fin 4) × Finset (Finset (Fin 4))) × (Finset (Fin 4) → ℝ)) × Ω' =>
        S.suWeightOf q s z.1.2 (ρ z.2) := fun s =>
    Measurable.comp (g := fun p : (Finset (Fin 4) → ℝ) × Ω' => S.suWeightOf q s p.1 (ρ p.2))
      (f := fun z : ((Finset (Fin 4) × Finset (Finset (Fin 4))) × (Finset (Fin 4) → ℝ)) × Ω' =>
        (z.1.2, z.2)) (hin s) ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact measurable_of_countable_fibers
    (N := fun z : ((Finset (Fin 4) × Finset (Finset (Fin 4))) × (Finset (Fin 4) → ℝ)) × Ω' =>
      z.1.1)
    (fun s => (measurable_fst.comp measurable_fst) (measurableSet_singleton s))
    (g := fun s z => S.suWeightOf q s z.1.2 (ρ z.2)) hm

/-! ### The expected length weights -/

section Expected

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {ρ : Ω' → MSCRateField X} {lam ε : ℝ}

/-- The four-taxon length weights of the variable-rate model lie in `[0, 1]` almost surely. -/
theorem QuartetSpeciesTree.integrable_variableWeight (S : QuartetSpeciesTree) (hS : S.IsValid)
    {ρq : Ω' → RateField} (hρq : IsRateLaw ν ρq lam ε) (q : QuartetTree (Fin 4)) :
    Integrable (fun p => (S.variableGeneTree ρq p).weightLength q) (sourcesLaw.prod ν) := by
  refine Integrable.of_bound (S.measurable_variableWeight q hρq.measurable).aestronglyMeasurable 1
    ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S.geneTree_isValid hS).2,
    Measure.quasiMeasurePreserving_snd.ae hρq.nonneg] with p hp1 hp2
  obtain ⟨h0, h1⟩ := weightLength_nonneg_le_one (S.variableGeneTree ρq p) (fun C hC => by
    have hl := hp1.len_nonneg C hC
    simp only [TimedTree.toGeneTreeData, sub_nonneg] at hl
    exact intervalIntegral.integral_nonneg hl fun u _ => hp2 _ _) q
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-- **The expected length weights of a quartet under the variable-rate model** (`rem:1`). Let `S`
be the quartet species tree that `σ` induces on `e 0, …, e 3`. The expected length weight of the
quartet tree `e(q)` under the variable-rate model on `σ` with the rate law `ν` is the expected
length weight of `q` under the variable-rate model on `S` with the induced rate field. -/
theorem integral_mscVariableWeight (σ : SpeciesTree X) (e : Fin 4 ↪ X) (S : QuartetSpeciesTree)
    (hS : S.IsInducedBy σ e) (hρ : IsMSCRateLaw ν ρ lam ε) (q : QuartetTree (Fin 4)) :
    ∫ p, (mscVariableGeneTree σ ρ p).weightLength (q.map e.injective)
        ∂((mscSourcesLaw X).prod ν) =
      ∫ p, (S.variableGeneTree
        (fun ω => inducedRate σ e (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) (ρ ω)) p
          ).weightLength q ∂(sourcesLaw.prod ν) := by
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)
  set ρq : Ω' → RateField := fun ω => inducedRate σ e c (ρ ω) with hρq_def
  have hρq : IsRateLaw ν ρq lam ε := hρ.inducedRate σ e c
  have hΨ := S.measurable_suWeightOf_profile q hρq.measurable
  have hSv := hS.isValid.1
  -- on `n` taxa, the length weight is that of the induced timed tree, almost surely
  have hae : (fun p => (mscVariableGeneTree σ ρ p).weightLength (q.map e.injective)) =ᵐ[
      (mscSourcesLaw X).prod ν] fun p => S.suWeightOf q
        (TimedTree.restrictQuartet (mscGeneTree σ p.1) e c).profile.1
        (TimedTree.restrictQuartet (mscGeneTree σ p.1) e c).profile.2 (ρq p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mscGeneTree_spec σ),
      Measure.quasiMeasurePreserving_snd.ae hρ.ae_intervalIntegrable] with p hp1 hp2
    have hloc := intervalIntegrable_lineage σ
      (fun D => (hρ.measurable D).comp measurable_prodMk_left) hp2
    rw [mscVariableGeneTree, weightLength_mscSuGeneTree_restrictQuartet σ hp1.1 hp1.2.1 hp1.2.2
      hS (ρ p.2) hloc q, QuartetSpeciesTree.weightLength_suGeneTree, S.suWeightOf_profile]
  have hint : Integrable (fun p => (mscVariableGeneTree σ ρ p).weightLength (q.map e.injective))
      ((mscSourcesLaw X).prod ν) := by
    refine Integrable.of_bound (measurable_mscVariableWeight σ _ hρ.measurable).aestronglyMeasurable
      1 ((ae_mscVariableWeight_mem_unit σ hρ.nonneg (q.map e.injective)).mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  -- on four taxa, the length weight is a function of the profile
  have h4 : ∀ p : Sources × Ω', (S.variableGeneTree ρq p).weightLength q =
      S.suWeightOf q (S.geneTree p.1).profile.1 (S.geneTree p.1).profile.2 (ρq p.2) := by
    intro p
    rw [S.suWeightOf_profile]
    rfl
  have hint4 := S.integrable_variableWeight hSv hρq q
  simp_rw [h4] at hint4 ⊢
  rw [integral_congr_ae hae, integral_prod_symm _ (hint.congr hae), integral_prod_symm _ hint4]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact ((marginal_quartet σ e S hS).comp
    (hΨ.comp (measurable_id.prodMk measurable_const))).integral_eq

/-- **The expected gap under the variable-rate model on `n` taxa** (`rem:1`, by Proposition 3).
Let `σ` be a binary species tree, `λ ≥ 0`, and the rate fields drawn from a law with mean `λ`.
Under the variable-rate model, every quartet tree displayed by the unrooted species tree has a
larger expected length weight than each of its alternatives. -/
theorem integral_mscVariableWeight_lt (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    (hρ : IsMSCRateLaw ν ρ lam ε) {s : QuartetTree X} (hs : Displays (unroot σ.clusters) s)
    {r : QuartetTree X} (hr : r ∈ s.alternatives) :
    ∫ p, (mscVariableGeneTree σ ρ p).weightLength r ∂((mscSourcesLaw X).prod ν) <
      ∫ p, (mscVariableGeneTree σ ρ p).weightLength s ∂((mscSourcesLaw X).prod ν) := by
  obtain ⟨e, S, rfl, hS⟩ := exists_isInducedBy σ hσ hs
  obtain ⟨hSv, hf⟩ := hS.isValid
  set ρq : Ω' → RateField :=
    fun ω => inducedRate σ e (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e)) (ρ ω)
  have hρq : IsRateLaw ν ρq lam ε := hρ.inducedRate σ e _
  rw [alternatives_map_quartetABCD, mem_insert, mem_singleton] at hr
  have hint := S.integrable_variableWeight hSv hρq
  have hgap : ∫ p, (S.variableGeneTree ρq p).weightLength quartetACBD ∂(sourcesLaw.prod ν) <
      ∫ p, (S.variableGeneTree ρq p).weightLength quartetABCD ∂(sourcesLaw.prod ν) := by
    have h := (naiveMean_pos (L := S.L) hlam hf).trans_le (prop3_mean_ge S hSv hlam hρq)
    have hsub := integral_sub (hint quartetABCD) (hint quartetACBD)
    unfold QuartetSpeciesTree.variableX lengthGap at h
    linarith
  have hsym : ∫ p, (S.variableGeneTree ρq p).weightLength quartetACBD ∂(sourcesLaw.prod ν) =
      ∫ p, (S.variableGeneTree ρq p).weightLength quartetADBC ∂(sourcesLaw.prod ν) :=
    ((alternatives_identDistrib_variable S hSv hρq).comp measurable_snd).integral_eq
  rw [integral_mscVariableWeight σ e S hS hρ]
  rcases hr with rfl | rfl
  · rw [integral_mscVariableWeight σ e S hS hρ]
    exact hgap
  · rw [integral_mscVariableWeight σ e S hS hρ, ← hsym]
    exact hgap

end Expected

end Wastral
