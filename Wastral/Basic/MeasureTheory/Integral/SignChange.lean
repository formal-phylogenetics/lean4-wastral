module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals against a function that changes sign once

Let `φ` have integral `0` over a set `S` of reals and, once positive, stay nonnegative: `φ`
changes sign at most once on `S`, from `-` to `+`. Then `∫_S f φ ≥ 0` for every monotone `f`:
with `v₁` the point where `φ` turns positive, `(f(v) - f(v₁)) φ(v) ≥ 0` on `S`, and its integral is
`∫_S f φ`.
-/

@[expose] public section

open Set

namespace MeasureTheory

/-- If `∫_S φ = 0` and `φ`, once positive on `S`, stays nonnegative, then `∫_S f φ ≥ 0` for every
monotone `f`. -/
theorem setIntegral_mul_nonneg_of_signChange {μ : Measure ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hbdd : BddBelow S) {f φ : ℝ → ℝ} (hf : Monotone f) (hφ : IntegrableOn φ S μ)
    (hfφ : IntegrableOn (fun v => f v * φ v) S μ) (h0 : ∫ v in S, φ v ∂μ = 0)
    (hup : ∀ v ∈ S, ∀ w ∈ S, v < w → 0 < φ v → 0 ≤ φ w) :
    0 ≤ ∫ v in S, f v * φ v ∂μ := by
  by_cases hP : ∃ v ∈ S, 0 < φ v
  · set T := {v | v ∈ S ∧ 0 < φ v} with hT
    have hTne : T.Nonempty := let ⟨v, hv, hφv⟩ := hP; ⟨v, hv, hφv⟩
    have hTbdd : BddBelow T := hbdd.mono fun v hv => hv.1
    set v₁ := sInf T
    have hpt : ∀ v ∈ S, 0 ≤ (f v - f v₁) * φ v := by
      intro v hv
      by_cases hφv : 0 < φ v
      · exact mul_nonneg (sub_nonneg.2 (hf (csInf_le hTbdd ⟨hv, hφv⟩))) hφv.le
      · rw [not_lt] at hφv
        by_cases hv1 : v ≤ v₁
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf hv1)) hφv
        · rw [not_le] at hv1
          obtain ⟨w, ⟨hwS, hφw⟩, hwv⟩ := exists_lt_of_csInf_lt hTne hv1
          rw [le_antisymm hφv (hup w hwS v hv hwv hφw), mul_zero]
    have hint : ∫ v in S, (f v - f v₁) * φ v ∂μ = ∫ v in S, f v * φ v ∂μ := by
      have e : ∫ v in S, (f v - f v₁) * φ v ∂μ =
          ∫ v in S, f v * φ v ∂μ - ∫ v in S, f v₁ * φ v ∂μ := by
        rw [← integral_sub hfφ (hφ.const_mul _)]
        exact setIntegral_congr_fun hS fun v _ => by ring
      rw [e, integral_const_mul, h0, mul_zero, sub_zero]
    rw [← hint]
    exact setIntegral_nonneg hS hpt
  · simp only [not_exists, not_and, not_lt] at hP
    -- `φ ≤ 0` on `S` with integral `0`: `φ = 0` almost everywhere on `S`
    have hneg : ∫ v in S, -φ v ∂μ = 0 := by rw [integral_neg, h0, neg_zero]
    have hae : (fun v => -φ v) =ᵐ[μ.restrict S] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hS).2
        (Filter.Eventually.of_forall fun v hv => neg_nonneg.2 (hP v hv))) hφ.neg).1 hneg
    have hfae : (fun v => f v * φ v) =ᵐ[μ.restrict S] 0 := by
      filter_upwards [hae] with v hv
      have : φ v = 0 := neg_eq_zero.1 hv
      simp [this]
    rw [integral_congr_ae hfae]
    simp

end MeasureTheory
