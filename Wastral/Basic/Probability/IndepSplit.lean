module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Integrating out an independent variable

* `ProbabilityTheory.measure_setOf_eq_lintegral_of_indepFun`: if `Ψ (z, ω)` depends on `ω` only
  through `W ω`, and `Z` is independent of `W`, then the probability that `Ψ (Z ω, ω) ∈ B` is the
  integral, against the law of `Z`, of the probability that `Ψ (z, ω) ∈ B`.
* `ProbabilityTheory.indepFun_eval_update`: under a product measure, a coordinate is independent
  of the point with that coordinate replaced by a constant.
* `ProbabilityTheory.indepFun_of_dependsOn`: under a product measure, functions of disjoint sets
  of coordinates are independent.
* `MeasureTheory.measurePreserving_pi_prodMk`: two independent families of independent variables
  are a family of independent pairs.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

/-- If `Ψ (z, ω)` depends on `ω` only through `W ω` and `Z` is independent of `W`, then
`P(Ψ (Z, ·) ∈ B) = ∫ P(Ψ (z, ·) ∈ B) d(law Z)(z)`. -/
theorem measure_setOf_eq_lintegral_of_indepFun {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → α}
    {W : Ω → Ω} (hZ : Measurable Z) (hW : Measurable W) (hind : IndepFun Z W μ)
    {Ψ : α × Ω → β} (hΨ : Measurable Ψ) (hΨW : ∀ z ω, Ψ (z, W ω) = Ψ (z, ω)) {B : Set β}
    (hB : MeasurableSet B) :
    μ {ω | Ψ (Z ω, ω) ∈ B} = ∫⁻ z, μ {ω | Ψ (z, ω) ∈ B} ∂(μ.map Z) := by
  have hset : {ω | Ψ (Z ω, ω) ∈ B} = (fun ω => (Z ω, W ω)) ⁻¹' (Ψ ⁻¹' B) := by
    ext ω
    simp [hΨW]
  have hZW : Measurable fun ω => (Z ω, W ω) := hZ.prodMk hW
  rw [hset, ← Measure.map_apply hZW (hΨ hB),
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind,
    Measure.prod_apply (hΨ hB)]
  refine lintegral_congr fun z => ?_
  rw [Measure.map_apply hW (measurable_prodMk_left (hΨ hB))]
  congr 1
  ext ω
  simp [hΨW]

/-- If `Ψ (z, ω)` depends on `ω` only through `W ω` and `Z` is independent of `W`, then
`P(Ψ (Z, ·) ∈ B) = ∫ P(Ψ (·, ω) ∈ B) dμ(ω)`, the law of `Z` integrated first. -/
theorem measure_setOf_eq_lintegral_of_indepFun' {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → α}
    {W : Ω → Ω} (hZ : Measurable Z) (hW : Measurable W) (hind : IndepFun Z W μ)
    {Ψ : α × Ω → β} (hΨ : Measurable Ψ) (hΨW : ∀ z ω, Ψ (z, W ω) = Ψ (z, ω)) {B : Set β}
    (hB : MeasurableSet B) :
    μ {ω | Ψ (Z ω, ω) ∈ B} = ∫⁻ ω, (μ.map Z) {z | Ψ (z, ω) ∈ B} ∂μ := by
  have hset : {ω | Ψ (Z ω, ω) ∈ B} = (fun ω => (Z ω, W ω)) ⁻¹' (Ψ ⁻¹' B) := by
    ext ω
    simp [hΨW]
  have hZW : Measurable fun ω => (Z ω, W ω) := hZ.prodMk hW
  rw [hset, ← Measure.map_apply hZW (hΨ hB),
    (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable hW.aemeasurable).1 hind,
    Measure.prod_apply_symm (hΨ hB), lintegral_map _ hW]
  · refine lintegral_congr fun ω => ?_
    congr 1
    ext z
    simp [hΨW]
  · exact measurable_measure_prodMk_right (hΨ hB)

/-- Under a product measure, the coordinate `k` is independent of the point with its coordinate
`k` replaced by `d`. -/
theorem indepFun_eval_update {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {ν : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (ν i)]
    (k : ι) (d : α k) :
    IndepFun (fun s : ∀ i, α i => s k) (fun s => Function.update s k d) (Measure.pi ν) := by
  have hi : iIndepFun (fun i (s : ∀ i, α i) => s i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h := hi.indepFun_finset {k} {k}ᶜ disjoint_compl_right fun i => measurable_pi_apply i
  let G : (∀ j : ({k}ᶜ : Finset ι), α j) → ∀ i, α i := fun f i =>
    if h : i = k then h ▸ d else f ⟨i, by simp [h]⟩
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = k
    · subst h
      simp only [G, dite_true]
      exact measurable_const
    · simp only [G, h, dite_false]
      exact measurable_pi_apply _
  have hφ : Measurable fun f : (∀ i : ({k} : Finset ι), α i) =>
      f ⟨k, Finset.mem_singleton_self k⟩ := measurable_pi_apply _
  have h2 := h.comp hφ hG
  convert h2 using 1
  · rfl
  funext s i
  by_cases hik : i = k
  · subst hik
    simp [G]
  · simp [G, hik]

/-- Under a product measure, functions of disjoint sets of coordinates are independent. -/
theorem indepFun_of_dependsOn {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {ν : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (ν i)]
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {f : (∀ i, α i) → β}
    {g : (∀ i, α i) → γ} (hf : Measurable f) (hg : Measurable g) {S T : Finset ι}
    (hST : Disjoint S T) (hfS : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    (hgT : ∀ x y, (∀ i ∈ T, x i = y i) → g x = g y) : IndepFun f g (Measure.pi ν) := by
  have x0 : ∀ i, α i := fun i => (nonempty_of_isProbabilityMeasure (ν i)).some
  have hi : iIndepFun (fun i (s : ∀ i, α i) => s i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h := hi.indepFun_finset S T hST fun i => measurable_pi_apply i
  let ext : (U : Finset ι) → (∀ j : U, α j) → ∀ i, α i := fun U z i =>
    if h : i ∈ U then z ⟨i, h⟩ else x0 i
  have hext : ∀ U, Measurable (ext U) := by
    intro U
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i ∈ U
    · simp only [ext, h, dite_true]
      exact measurable_pi_apply _
    · simp only [ext, h, dite_false]
      exact measurable_const
  have h2 := h.comp (hf.comp (hext S)) (hg.comp (hext T))
  convert h2 using 1
  · funext x
    refine hfS _ _ fun i hi => ?_
    simp [ext, hi]
  · funext x
    refine hgT _ _ fun i hi => ?_
    simp [ext, hi]

end ProbabilityTheory

namespace MeasureTheory

/-- Two independent families of independent variables form a family of independent pairs: the
product of two product measures is carried to the product of the products of their factors. -/
theorem measurePreserving_pi_prodMk {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (α i))
    (ν : ∀ i, Measure (β i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (∀ i, α i) × (∀ i, β i) => fun i => (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i)) := by
  have hm : Measurable fun p : (∀ i, α i) × (∀ i, β i) => fun i => (p.1 i, p.2 i) :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq_generateFrom (C := fun i => image2 (· ×ˢ ·)
    {s : Set (α i) | MeasurableSet s} {t : Set (β i) | MeasurableSet t})
    (fun i => generateFrom_prod) (fun i => isPiSystem_prod)
    (fun i => ⟨fun _ => univ ×ˢ univ, fun _ => ⟨univ, MeasurableSet.univ, univ,
      MeasurableSet.univ, rfl⟩, fun _ => measure_lt_top _ _, by simp [iUnion_const]⟩) ?_
  intro s hs
  choose A hA B hB hAB using hs
  have hpre : (fun p : (∀ i, α i) × (∀ i, β i) => fun i => (p.1 i, p.2 i)) ⁻¹' univ.pi s =
      univ.pi A ×ˢ univ.pi B := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, ← hAB]
    constructor
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1 i, h2 i⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi fun i => (hAB i) ▸ (hA i).prod (hB i)), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hAB, Measure.prod_prod]

end MeasureTheory
