module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The mean and the variance of the integral of a random field

For a jointly measurable random field `φ ω y`, nonnegative, square integrable, of mean `c` and
of variance at most `v` at every point `y`, and a finite measure `m` on the points, the random
variable `s ω = ∫ φ ω y ∂m` has mean `c m(Y)` and variance at most `v m(Y)²`: its standard
deviation is at most the integral of the standard deviations of `φ`. The variance bound uses the
Cauchy-Schwarz inequality `(∫ f ∂m)² ≤ m(Y) ∫ f² ∂m` and Fubini's theorem.
-/

@[expose] public section

open MeasureTheory Function

namespace MeasureTheory

/-- The Cauchy-Schwarz inequality against a finite measure: `(∫ f)² ≤ m(Y) ∫ f²`. -/
theorem sq_integral_le_measureReal_mul_integral_sq {Y : Type*} [MeasurableSpace Y]
    {m : Measure Y} [IsFiniteMeasure m] {f : Y → ℝ} (hf : Integrable f m)
    (hf2 : Integrable (fun y => f y ^ 2) m) :
    (∫ y, f y ∂m) ^ 2 ≤ m.real Set.univ * ∫ y, f y ^ 2 ∂m := by
  set ℓ := m.real Set.univ
  rcases (measureReal_nonneg : 0 ≤ ℓ).eq_or_lt with hℓ | hℓ
  · have : m = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      rw [eq_comm, measureReal_def, ENNReal.toReal_eq_zero_iff] at hℓ
      exact hℓ.resolve_right (measure_ne_top _ _)
    simp [this]
  · set a := ∫ y, f y ∂m
    have h0 : 0 ≤ ∫ y, (f y - a / ℓ) ^ 2 ∂m := integral_nonneg fun y => sq_nonneg _
    have hexp : ∫ y, (f y - a / ℓ) ^ 2 ∂m = ∫ y, f y ^ 2 ∂m - a ^ 2 / ℓ := by
      have e : ∀ y, (f y - a / ℓ) ^ 2 = f y ^ 2 - 2 * (a / ℓ) * f y + (a / ℓ) ^ 2 := by
        intro y; ring
      simp_rw [e]
      have i1 : Integrable (fun y => f y ^ 2 - 2 * (a / ℓ) * f y) m := hf2.sub (hf.const_mul _)
      rw [integral_add i1 (integrable_const _)]
      rw [integral_sub hf2 (hf.const_mul _), integral_const_mul, integral_const, smul_eq_mul]
      rw [show (∫ (y : Y), f y ∂m) = a from rfl, show m.real Set.univ = ℓ from rfl]
      field_simp
      ring
    rw [hexp] at h0
    have : a ^ 2 / ℓ ≤ ∫ y, f y ^ 2 ∂m := by linarith
    rw [div_le_iff₀ hℓ] at this
    linarith

end MeasureTheory

namespace ProbabilityTheory

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {m : Measure Y} [IsFiniteMeasure m] {φ : Ω → Y → ℝ} {c v : ℝ}

/-- A nonnegative square-integrable random field of constant mean is integrable against
`ν.prod m`. -/
theorem integrable_uncurry_of_field (hφ : Measurable (uncurry φ))
    (h0 : ∀ y, ∀ᵐ ω ∂ν, 0 ≤ φ ω y) (hL2 : ∀ y, MemLp (fun ω => φ ω y) 2 ν)
    (hmean : ∀ y, ∫ ω, φ ω y ∂ν = c) : Integrable (uncurry φ) (ν.prod m) := by
  rw [integrable_prod_iff' hφ.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y => (hL2 y).integrable one_le_two, ?_⟩
  have e : (fun y => ∫ ω, ‖uncurry φ (ω, y)‖ ∂ν) = fun _ => c := by
    funext y
    rw [← hmean y]
    refine integral_congr_ae ?_
    filter_upwards [h0 y] with ω hω
    simp [Real.norm_eq_abs, abs_of_nonneg hω]
  rw [e]
  exact integrable_const c

/-- The mean of the integral of a random field: `E[∫ φ ∂m] = c m(Y)`. -/
theorem integral_integral_field (hφ : Measurable (uncurry φ))
    (h0 : ∀ y, ∀ᵐ ω ∂ν, 0 ≤ φ ω y) (hL2 : ∀ y, MemLp (fun ω => φ ω y) 2 ν)
    (hmean : ∀ y, ∫ ω, φ ω y ∂ν = c) :
    ∫ ω, ∫ y, φ ω y ∂m ∂ν = c * m.real Set.univ := by
  rw [integral_integral_swap (integrable_uncurry_of_field hφ h0 hL2 hmean)]
  simp_rw [hmean]
  rw [integral_const, smul_eq_mul, mul_comm]

/-- The integral of a random field is square integrable, and its variance is at most
`v m(Y)²`. -/
theorem memLp_variance_integral_field (hφ : Measurable (uncurry φ))
    (h0 : ∀ y, ∀ᵐ ω ∂ν, 0 ≤ φ ω y) (hL2 : ∀ y, MemLp (fun ω => φ ω y) 2 ν)
    (hmean : ∀ y, ∫ ω, φ ω y ∂ν = c) (hvar : ∀ y, variance (fun ω => φ ω y) ν ≤ v) :
    MemLp (fun ω => ∫ y, φ ω y ∂m) 2 ν ∧
      variance (fun ω => ∫ y, φ ω y ∂m) ν ≤ v * m.real Set.univ ^ 2 := by
  set ℓ := m.real Set.univ
  have hint := integrable_uncurry_of_field (m := m) hφ h0 hL2 hmean
  -- the squared deviations of the field
  set U : Ω × Y → ℝ := fun p => (φ p.1 p.2 - c) ^ 2
  have hUm : Measurable U := (hφ.sub_const c).pow_const 2
  have hvar' : ∀ y, ∫ ω, (φ ω y - c) ^ 2 ∂ν = variance (fun ω => φ ω y) ν := by
    intro y
    rw [variance_eq_integral (hL2 y).aemeasurable, hmean y]
  have hUint : Integrable U (ν.prod m) := by
    rw [integrable_prod_iff' hUm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · exact ((hL2 y).sub (memLp_const c)).integrable_sq
    · refine Integrable.of_bound (C := v)
        (hUm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun y => ?_
      have : ∫ ω, ‖U (ω, y)‖ ∂ν = variance (fun ω => φ ω y) ν := by
        rw [← hvar' y]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only [U]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [this, Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]
      exact hvar y
  -- the integral of the field, and its deviation from `c ℓ`
  set s : Ω → ℝ := fun ω => ∫ y, φ ω y ∂m
  have hsm : Measurable s := (hφ.stronglyMeasurable.integral_prod_right' (ν := m)).measurable
  have hbound : ∀ᵐ ω ∂ν, (s ω - c * ℓ) ^ 2 ≤ ℓ * ∫ y, U (ω, y) ∂m := by
    filter_upwards [hint.prod_right_ae, hUint.prod_right_ae] with ω h1 h2
    have h1 : Integrable (fun y => φ ω y) m := h1
    have e : s ω - c * ℓ = ∫ y, (φ ω y - c) ∂m := by
      rw [integral_sub h1 (integrable_const c), integral_const, smul_eq_mul]
      simp [s, ℓ, mul_comm]
    rw [e]
    exact sq_integral_le_measureReal_mul_integral_sq (h1.sub (integrable_const c)) h2
  have hRint : Integrable (fun ω => ℓ * ∫ y, U (ω, y) ∂m) ν :=
    hUint.integral_prod_left.const_mul ℓ
  have hdev : Integrable (fun ω => (s ω - c * ℓ) ^ 2) ν := by
    refine Integrable.mono' hRint ((hsm.sub_const _).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  have hmemdev : MemLp (fun ω => s ω - c * ℓ) 2 ν :=
    (memLp_two_iff_integrable_sq (hsm.sub_const _).aestronglyMeasurable).2 hdev
  have hmem : MemLp s 2 ν := by
    have e : s = fun ω => (s ω - c * ℓ) + c * ℓ := by funext ω; ring
    rw [e]
    exact hmemdev.add (memLp_const (c * ℓ))
  have hmeanS : ∫ ω, s ω ∂ν = c * ℓ := integral_integral_field hφ h0 hL2 hmean
  refine ⟨hmem, ?_⟩
  rw [variance_eq_integral hmem.aemeasurable, hmeanS]
  calc ∫ ω, (s ω - c * ℓ) ^ 2 ∂ν ≤ ∫ ω, ℓ * ∫ y, U (ω, y) ∂m ∂ν :=
        integral_mono_ae hdev hRint hbound
    _ = ℓ * ∫ y, ∫ ω, U (ω, y) ∂ν ∂m := by
        rw [integral_const_mul]
        congr 1
        exact integral_integral_swap (f := fun ω y => U (ω, y)) hUint
    _ ≤ ℓ * ∫ _y, v ∂m := by
        gcongr
        · exact hUint.integral_prod_right
        · exact integrable_const v
        · intro y
          simp only [U]
          rw [hvar' y]
          exact hvar y
    _ = v * ℓ ^ 2 := by
        rw [integral_const, smul_eq_mul]
        ring

end ProbabilityTheory
