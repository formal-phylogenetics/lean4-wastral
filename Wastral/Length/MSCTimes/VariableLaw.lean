module

public import Wastral.Length.MSCTimes.Variable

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

end Wastral
