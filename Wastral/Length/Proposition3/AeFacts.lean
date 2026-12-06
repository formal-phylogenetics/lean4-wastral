module

public import Wastral.Length.Proposition3.Measurable
public import Mathlib.Probability.Distributions.Exponential

/-!
# Almost sure properties of the sources and of the rate fields

The waiting times are almost surely nonnegative (`ae_clock_nonneg`), and almost every rate
field of a law `IsRateLaw` is integrable on bounded intervals along every lineage
(`ae_rateIntegrable`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Wastral

/-- An exponential random variable is almost surely nonnegative. -/
theorem ae_nonneg_expMeasure (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  unfold expMeasure gammaMeasure
  show (volume.withDensity (gammaPDF 1 r)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0) fun x hx => gammaPDF_of_neg hx]
  simp

/-- The waiting times are almost surely nonnegative. -/
theorem ae_clock_nonneg : ∀ᵐ ω ∂sourcesLaw, ∀ P k, 0 ≤ ω.clock P k := by
  rw [ae_all_iff]; intro P
  rw [ae_all_iff]; intro k
  have hm : Measurable fun ω : Sources => ω.clock P k := by unfold Sources.clock; fun_prop
  have := ae_nonneg_expMeasure (coalescenceRate ((k : ℕ) + 2))
  rw [← sourcesLaw_clock P k] at this
  exact ae_of_ae_map hm.aemeasurable this

namespace QuartetSpeciesTree

/-- The rates along every lineage are integrable on bounded intervals. -/
def RateIntegrable (S : QuartetSpeciesTree) (r : RateField) : Prop :=
  ∀ C a b, IntervalIntegrable (fun h => r (S.branchAt C h) h) volume a b

/-- **Almost every rate field is integrable on bounded intervals along every lineage.** -/
theorem ae_rateIntegrable (S : QuartetSpeciesTree) {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {ρ : Ω' → RateField} {lam ε : ℝ}
    (hρ : IsRateLaw ν ρ lam ε) : ∀ᵐ ω' ∂ν, S.RateIntegrable (ρ ω') := by
  -- each multiplier is integrable on each bounded interval, almost surely
  have h1 : ∀ D (n : ℕ), ∀ᵐ ω' ∂ν,
      IntegrableOn (fun h => ρ ω' D h) (Icc (-(n : ℝ)) n) volume := by
    intro D n
    have hm := hρ.measurable D
    have hlin : ∫⁻ ω', ∫⁻ h in Icc (-(n : ℝ)) n, ‖ρ ω' D h‖ₑ ∂volume ∂ν < ∞ := by
      rw [lintegral_lintegral_swap hm.eNorm.aemeasurable]
      have : ∀ h, ∫⁻ ω', ‖ρ ω' D h‖ₑ ∂ν = ENNReal.ofReal lam := by
        intro h
        have hint := (hρ.memLp D h).integrable one_le_two
        rw [← hρ.mean D h, ofReal_integral_eq_lintegral_ofReal hint]
        · refine lintegral_congr_ae ?_
          filter_upwards [hρ.nonneg] with ω' hω'
          rw [Real.eNorm_of_nonneg (hω' D h)]
        · filter_upwards [hρ.nonneg] with ω' hω'
          exact hω' D h
      simp_rw [this]
      simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (hm.comp (by fun_prop :
        Measurable fun p : Ω' × ℝ => (p.1, p.2))).eNorm.aemeasurable.lintegral_prod_right'
        hlin.ne] with ω' hω'
    exact ⟨(hm.comp measurable_prodMk_left).aestronglyMeasurable, hω'⟩
  have h2 : ∀ᵐ ω' ∂ν, ∀ D (n : ℕ), IntegrableOn (fun h => ρ ω' D h) (Icc (-(n : ℝ)) n) volume := by
    rw [ae_all_iff]; intro D
    rw [ae_all_iff]; exact h1 D
  filter_upwards [h2] with ω' hω' C a b
  obtain ⟨n, hn⟩ := exists_nat_ge (max |a| |b|)
  have hsub : Set.uIcc a b ⊆ Icc (-(n : ℝ)) n := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    have ha := le_abs_self a; have ha' := neg_abs_le a
    have hb := le_abs_self b; have hb' := neg_abs_le b
    have h1 : |a| ≤ n := (le_max_left _ _).trans hn
    have h2 : |b| ≤ n := (le_max_right _ _).trans hn
    constructor <;> rcases hx with hx | hx <;> linarith [hx.1, hx.2]
  refine (IntegrableOn.mono_set ?_ hsub).intervalIntegrable
  -- the rate along the lineage is dominated by the sum of the rates of all branches
  have hdom : IntegrableOn (fun h => ∑ D : Finset (Fin 4), ‖ρ ω' D h‖) (Icc (-(n : ℝ)) n) :=
    integrable_finsetSum _ fun D _ => (hω' D n).norm
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun h => ?_)
  · exact ((S.measurable_rate_branchAt C hρ.measurable).comp
      measurable_prodMk_left).aestronglyMeasurable
  · exact Finset.single_le_sum (f := fun D => ‖ρ ω' D h‖) (fun D _ => norm_nonneg _)
      (Finset.mem_univ (S.branchAt C h))

end QuartetSpeciesTree

end Wastral
