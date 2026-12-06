module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Products with a measure of finite support

Integrals and `Lᵖ` membership against `μ.prod ν` when `ν` is a Dirac mass or a combination
`a δ_x + b δ_y` of two Dirac masses.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
  {μ : Measure α} [SFinite μ] [NormedAddCommGroup E]

/-- `Lᵖ` membership against `μ.prod (dirac y)` is that of the slice at `y`. -/
theorem memLp_prod_dirac_iff (y : β) {F : α × β → E} {p : ℝ≥0∞} :
    MemLp F p (μ.prod (Measure.dirac y)) ↔ MemLp (fun x => F (x, y)) p μ := by
  rw [Measure.prod_dirac, (measurableEmbedding_prod_mk_right y).memLp_map_measure_iff]
  rfl

/-- The integral against `μ.prod (dirac y)` is that of the slice at `y`. -/
theorem integral_prod_dirac [NormedSpace ℝ E] (y : β) (F : α × β → E) :
    ∫ p, F p ∂(μ.prod (Measure.dirac y)) = ∫ x, F (x, y) ∂μ := by
  rw [Measure.prod_dirac, (measurableEmbedding_prod_mk_right y).integral_map]

/-- `Lᵖ` membership against `μ.prod (a δ_x + b δ_y)` from that of the two slices. -/
theorem memLp_prod_two_dirac {a b : ℝ≥0} {x y : β} {F : α × β → E} {p : ℝ≥0∞}
    (hx : MemLp (fun z => F (z, x)) p μ) (hy : MemLp (fun z => F (z, y)) p μ) :
    MemLp F p (μ.prod (a • Measure.dirac x + b • Measure.dirac y)) := by
  rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]
  exact (((memLp_prod_dirac_iff x).2 hx).smul_measure_nnreal).add_measure
    ((memLp_prod_dirac_iff y).2 hy).smul_measure_nnreal

/-- The integral against `μ.prod (a δ_x + b δ_y)` is `a` times the integral of the slice at `x`
plus `b` times that of the slice at `y`, for integrable slices. -/
theorem integral_prod_two_dirac [NormedSpace ℝ E] {a b : ℝ≥0} {x y : β} {F : α × β → E}
    (hx : Integrable (fun z => F (z, x)) μ) (hy : Integrable (fun z => F (z, y)) μ) :
    ∫ p, F p ∂(μ.prod (a • Measure.dirac x + b • Measure.dirac y)) =
      a • ∫ z, F (z, x) ∂μ + b • ∫ z, F (z, y) ∂μ := by
  have hx' : Integrable F (μ.prod (Measure.dirac x)) := by
    rw [← memLp_one_iff_integrable, memLp_prod_dirac_iff]; exact memLp_one_iff_integrable.2 hx
  have hy' : Integrable F (μ.prod (Measure.dirac y)) := by
    rw [← memLp_one_iff_integrable, memLp_prod_dirac_iff]; exact memLp_one_iff_integrable.2 hy
  rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
    integral_add_measure (hx'.smul_measure_nnreal) (hy'.smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_prod_dirac,
    integral_prod_dirac]

end MeasureTheory
