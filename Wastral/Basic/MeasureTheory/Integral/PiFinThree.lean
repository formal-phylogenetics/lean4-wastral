module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.UniformOn

/-!
# Iterated integrals of bounded measurable functions

Fubini's theorem for bounded measurable real functions on products of finite measures, where no
integrability hypothesis is needed: the integral over a product of two measures, over the product
`Measure.pi` of three measures, and over the uniform law on a finite type, as iterated integrals
or sums.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A bounded measurable real function is integrable for a finite measure. -/
theorem integrable_of_measurable_of_abs_le {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa using hC x)

/-- Fubini's theorem for a bounded measurable function on a product of finite measures. -/
theorem integral_prod_of_abs_le {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {F : α × β → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ z, F z ∂μ.prod ν = ∫ x, ∫ y, F (x, y) ∂ν ∂μ :=
  integral_prod F (integrable_of_measurable_of_abs_le hF hC)

/-- The integral against a probability measure of a bounded function is bounded by the bound. -/
theorem abs_integral_le_of_abs_le {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC x)
  simpa using this

/-- The integral in the second variable of a bounded measurable function on a product is a
bounded measurable function of the first variable, hence integrable. -/
theorem integrable_integral_of_abs_le {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {F : α × β → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    Integrable (fun a => ∫ b, F (a, b) ∂ν) μ :=
  integrable_of_measurable_of_abs_le hF.stronglyMeasurable.integral_prod_right'.measurable
    (fun a => abs_integral_le_of_abs_le fun b => hC (a, b))

/-- Fubini's theorem for a bounded measurable function on the product of two finite measures
indexed by `Fin 2`. -/
theorem integral_pi_fin_two_of_abs_le {μ : Fin 2 → Measure β} [∀ i, IsFiniteMeasure (μ i)]
    {F : (Fin 2 → β) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ x, F x ∂Measure.pi μ = ∫ a, ∫ b, F ![a, b] ∂μ 1 ∂μ 0 := by
  have e := measurePreserving_piFinTwo (α := fun _ => β) μ
  rw [← e.symm.integral_comp']
  rw [integral_prod_of_abs_le (F := fun x => F ((MeasurableEquiv.piFinTwo fun _ => β).symm x))
    (hF.comp (MeasurableEquiv.piFinTwo fun _ => β).symm.measurable) (fun x => hC _)]
  rfl

/-- Fubini's theorem for a bounded measurable function on the product of three finite measures
indexed by `Fin 3`. -/
theorem integral_pi_fin_three_of_abs_le {μ : Fin 3 → Measure β} [∀ i, IsFiniteMeasure (μ i)]
    {F : (Fin 3 → β) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ x, F x ∂Measure.pi μ = ∫ a, ∫ b, ∫ c, F ![a, b, c] ∂μ 2 ∂μ 1 ∂μ 0 := by
  have e := measurePreserving_piFinSuccAbove (α := fun _ => β) μ 0
  rw [← e.symm.integral_comp']
  rw [integral_prod_of_abs_le
    (F := fun x => F ((MeasurableEquiv.piFinSuccAbove (fun _ => β) 0).symm x))
    (hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ => β) 0).symm.measurable) (fun x => hC _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only
  rw [integral_pi_fin_two_of_abs_le
    (F := fun y => F ((MeasurableEquiv.piFinSuccAbove (fun _ => β) 0).symm (a, y)))
    ((hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ => β) 0).symm.measurable).comp
      measurable_prodMk_left) (fun x => hC _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  simp only
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Fubini's theorem for a bounded measurable function on a product of finite measures indexed by
`Fin (n + 1)`: integrate the first coordinate last. -/
theorem integral_pi_fin_succ_of_abs_le {n : ℕ} {μ : Fin (n + 1) → Measure β}
    [∀ i, IsFiniteMeasure (μ i)] {F : (Fin (n + 1) → β) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ x, |F x| ≤ C) :
    ∫ x, F x ∂Measure.pi μ = ∫ a, ∫ x, F (Fin.cons a x) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  have e := measurePreserving_piFinSuccAbove (α := fun _ => β) μ 0
  rw [← e.symm.integral_comp']
  rw [integral_prod_of_abs_le
    (F := fun x => F ((MeasurableEquiv.piFinSuccAbove (fun _ => β) 0).symm x))
    (hF.comp (MeasurableEquiv.piFinSuccAbove (fun _ => β) 0).symm.measurable) (fun x => hC _)]
  simp only [Fin.succAbove_zero]
  congr 1 with a
  congr 1 with x
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove]

/-- The integral against a product measure indexed by `Fin 1`. -/
theorem integral_pi_fin_one {μ : Fin 1 → Measure β} [∀ i, SigmaFinite (μ i)] (F : (Fin 1 → β) → ℝ) :
    ∫ x, F x ∂Measure.pi μ = ∫ a, F ![a] ∂μ 0 := by
  rw [← (measurePreserving_piUnique (X := fun _ : Fin 1 => β) μ).symm.integral_comp']
  congr 1 with a
  congr 1
  funext i
  fin_cases i
  rfl

/-- Fubini's theorem for a bounded measurable function on a product of finite measures indexed by
`Fin 6`. -/
theorem integral_pi_fin_six_of_abs_le {μ : Fin 6 → Measure β} [∀ i, IsFiniteMeasure (μ i)]
    {F : (Fin 6 → β) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    ∫ x, F x ∂Measure.pi μ = ∫ a₀, ∫ a₁, ∫ a₂, ∫ a₃, ∫ a₄, ∫ a₅, F ![a₀, a₁, a₂, a₃, a₄, a₅]
      ∂μ 5 ∂μ 4 ∂μ 3 ∂μ 2 ∂μ 1 ∂μ 0 := by
  have hcons : ∀ {m : ℕ} (a : β),
      Measurable (fun x : Fin m → β => (Fin.cons a x : Fin (m + 1) → β)) := by
    intro m a
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using measurable_pi_apply j
  rw [integral_pi_fin_succ_of_abs_le hF hC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a₀ => ?_)
  beta_reduce
  rw [integral_pi_fin_succ_of_abs_le (F := fun x => F (Fin.cons a₀ x)) (hF.comp (hcons a₀))
    (fun x => hC _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a₁ => ?_)
  beta_reduce
  rw [integral_pi_fin_succ_of_abs_le (F := fun x => F (Fin.cons a₀ (Fin.cons a₁ x)))
    ((hF.comp (hcons a₀)).comp (hcons a₁)) (fun x => hC _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a₂ => ?_)
  beta_reduce
  rw [integral_pi_fin_succ_of_abs_le (F := fun x => F (Fin.cons a₀ (Fin.cons a₁ (Fin.cons a₂ x))))
    (((hF.comp (hcons a₀)).comp (hcons a₁)).comp (hcons a₂)) (fun x => hC _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a₃ => ?_)
  beta_reduce
  rw [integral_pi_fin_succ_of_abs_le
    (F := fun x => F (Fin.cons a₀ (Fin.cons a₁ (Fin.cons a₂ (Fin.cons a₃ x)))))
    ((((hF.comp (hcons a₀)).comp (hcons a₁)).comp (hcons a₂)).comp (hcons a₃)) (fun x => hC _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a₄ => ?_)
  beta_reduce
  rw [integral_pi_fin_one]
  rfl

/-- The measurable equivalence between the functions on `Fin 3` and the triples. -/
def _root_.MeasurableEquiv.piFinThree (β : Type*) [MeasurableSpace β] :
    (Fin 3 → β) ≃ᵐ β × β × β where
  toFun x := (x 0, x 1, x 2)
  invFun y := ![y.1, y.2.1, y.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk
    ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  measurable_invFun := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact measurable_fst
    · exact measurable_fst.comp measurable_snd
    · exact measurable_snd.comp measurable_snd

/-- The product measure on the functions on `Fin 3` is the product of the three measures. -/
theorem measurePreserving_piFinThree (μ : Fin 3 → Measure β) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (MeasurableEquiv.piFinThree β) (Measure.pi μ)
      ((μ 0).prod ((μ 1).prod (μ 2))) := by
  refine MeasurePreserving.symm (MeasurableEquiv.piFinThree β).symm ⟨(MeasurableEquiv.piFinThree
    β).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (MeasurableEquiv.piFinThree β).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have : (MeasurableEquiv.piFinThree β).symm ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ s 2) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  rw [this, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three, mul_assoc]

/-- The integral against the product measure on the functions on `Fin 3`, as an integral against
the product of the three measures. -/
theorem integral_pi_fin_three_eq_prod (μ : Fin 3 → Measure β) [∀ i, SigmaFinite (μ i)]
    (F : (Fin 3 → β) → ℝ) :
    ∫ x, F x ∂Measure.pi μ = ∫ y, F ![y.1, y.2.1, y.2.2] ∂(μ 0).prod ((μ 1).prod (μ 2)) := by
  rw [← (measurePreserving_piFinThree μ).symm.integral_comp']
  rfl

/-- The integral against the uniform law on a finite type is the average. -/
theorem integral_uniformOn_univ {γ : Type*} [Fintype γ] [Nonempty γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (g : γ → ℝ) :
    ∫ x, g x ∂(uniformOn (Set.univ : Set γ)) = (Fintype.card γ : ℝ)⁻¹ * ∑ x, g x := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set γ)) :=
    isProbabilityMeasure_uniformOn' Set.finite_univ Set.univ_nonempty MeasurableSet.univ
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, measureReal_def, uniformOn_univ]
  simp

end MeasureTheory
