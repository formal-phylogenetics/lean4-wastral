module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals against finite sums of measures

Integrability and integrals against `∑ i ∈ s, μ i`, by induction on the finite set `s`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : ι → Measure α}
  {f : α → E}

/-- A function is integrable against a finite sum of measures if and only if it is integrable
against each of them. -/
theorem integrable_finset_sum_measure_iff (s : Finset ι) :
    Integrable f (∑ i ∈ s, μ i) ↔ ∀ i ∈ s, Integrable f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, integrable_add_measure, ih, Finset.forall_mem_insert]

/-- The integral against a finite sum of measures is the sum of the integrals. -/
theorem integral_finset_sum_measure [NormedSpace ℝ E] (s : Finset ι)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hj, integral_add_measure hf.1
      ((integrable_finset_sum_measure_iff s).2 hf.2), ih hf.2, Finset.sum_insert hj]

/-- A finite sum of finite measures is finite. -/
theorem isFiniteMeasure_finset_sum (s : Finset ι) (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert j s hj ih =>
    rw [Finset.forall_mem_insert] at hμ
    rw [Finset.sum_insert hj]
    have := hμ.1
    have := ih hμ.2
    infer_instance

end MeasureTheory
