module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Wastral.External.BerryEsseen.Uniform

/-!
# The Berry-Esseen theorem, for independent identically distributed variables

A. C. Berry, *The accuracy of the Gaussian approximation to the sum of independent variates*,
Trans. Amer. Math. Soc. 49 (1941) 122-136; C.-G. Esseen, *On the Liapunoff limit of error in the
theory of probability*, Ark. Mat. Astr. Fys. 28A (1942) 1-19.

Zhang and Mirarab use it in the proof of Theorem 2 (Supplementary Material, p. 42): for
`n` independent copies of a real random variable `Y` with mean `m`, variance `σ² > 0` and
`ρ = E|Y - m|³ < ∞`, the distribution function of the standardized sum
`(S_n - n m)/(σ sqrt n)` is within `C ρ/(σ³ sqrt n)` of the standard normal one `Φ`, uniformly in
the argument, for an absolute constant `C`. The theorem below takes `C = 30`, the constant of the
uniform bound for sums of independent, not necessarily identically distributed, variables by
Stein's method (Chen, Goldstein, Shao, *Normal Approximation by Stein's Method*, Springer 2011);
`berryEsseen_exists_const` is the form the paper cites. The proof applies the uniform bound
`uniformBerryEsseen_thirdMoment` to the standardized summands `(X i - m)/(σ sqrt n)`, whose
variances sum to `1` and whose third absolute moments sum to `ρ/(σ³ sqrt n)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace External.BerryEsseen

universe u v

/-- **The Berry-Esseen theorem** (`berry-esseen`, Berry 1941, Esseen 1942), with the constant
`30`. Let `X 0, …, X (n-1)` be independent random variables on `(Ω, μ)`, each distributed as `Y` on
`(Ω₀, μ₀)`, where `Y` has mean `m`, variance `σ² > 0` and a finite third moment. Then for every
`x`, `|P((S_n - n m)/(σ sqrt n) ≤ x) - Φ(x)| ≤ 30 E|Y - m|³/(σ³ sqrt n)`, with `Φ` the standard
normal distribution function. -/
theorem berryEsseen {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ω₀ : Type v} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {Y : Ω₀ → ℝ} (hident : ∀ i, IdentDistrib (X i) Y μ μ₀)
    (hY : MemLp Y 3 μ₀) (hσ : 0 < variance Y μ₀) (x : ℝ) :
    |cdf (μ.map fun ω => (∑ i, X i ω - n * ∫ y, Y y ∂μ₀) /
          (Real.sqrt (variance Y μ₀) * Real.sqrt n)) x - cdf (gaussianReal 0 1) x| ≤
      30 * (∫ y, |Y y - ∫ y', Y y' ∂μ₀| ^ 3 ∂μ₀) /
        (Real.sqrt (variance Y μ₀) ^ 3 * Real.sqrt n) := by
  set m := ∫ y, Y y ∂μ₀ with hm
  set σ := Real.sqrt (variance Y μ₀) with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.2 hσ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  set s := σ * Real.sqrt n with hs
  have hspos : 0 < s := mul_pos hσpos hsqn
  set ξ : Fin n → Ω → ℝ := fun i ω => (X i ω - m) / s with hξ
  have hsum : (fun ω => (∑ i, X i ω - n * m) / s) = fun ω => ∑ i, ξ i ω := by
    funext ω
    simp only [hξ, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hX3 : ∀ i, MemLp (X i) 3 μ := fun i => (hident i).symm.memLp_snd hY
  have hX2 : ∀ i, MemLp (X i) 2 μ := fun i => (hX3 i).mono_exponent (by norm_num)
  have hξ2 : ∀ i, MemLp (ξ i) 2 μ := fun i => by
    simpa [hξ, div_eq_mul_inv] using ((hX2 i).sub (memLp_const m)).mul_const s⁻¹
  have hξ3 : ∀ i, MemLp (ξ i) 3 μ := fun i => by
    simpa [hξ, div_eq_mul_inv] using ((hX3 i).sub (memLp_const m)).mul_const s⁻¹
  have hξmeas : ∀ i, Measurable (ξ i) := fun i => ((hX i).sub_const m).div_const s
  have hξind : iIndepFun ξ μ :=
    hind.comp (fun _ x => (x - m) / s) fun _ => (measurable_id.sub_const m).div_const s
  have hmeanX : ∀ i, ∫ ω, X i ω ∂μ = m := fun i => (hident i).integral_eq
  have hξmean : ∀ i, ∫ ω, ξ i ω ∂μ = 0 := by
    intro i
    simp only [hξ]
    rw [integral_div, integral_sub ((hX2 i).integrable one_le_two) (integrable_const m),
      hmeanX i]
    simp
  have hvarX : ∀ i, variance (X i) μ = variance Y μ₀ := fun i => (hident i).variance_eq
  have hξvar : ∑ i, variance (ξ i) μ = 1 := by
    have h1 : ∀ i, variance (ξ i) μ = variance Y μ₀ / s ^ 2 := by
      intro i
      have : ξ i = fun ω => (X i ω - m) * s⁻¹ := by
        funext ω; simp [hξ, div_eq_mul_inv]
      rw [this, variance_mul_const, variance_sub_const (hX i).aestronglyMeasurable, hvarX i]
      field_simp
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : s ^ 2 = variance Y μ₀ * n := by
      rw [hs, mul_pow, Real.sq_sqrt hσ.le, Real.sq_sqrt hnpos.le]
    rw [this]
    field_simp
  have hξ3int : ∀ i, Integrable (fun ω => |ξ i ω| ^ 3) μ := by
    intro i
    have := (hξ3 i).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  have hBE := uniformBerryEsseen_thirdMoment hξ2 hξmeas hξind hξmean hξvar hξ3int x
  have hthird : thirdMomentSum (X := ξ) μ =
      (∫ y, |Y y - m| ^ 3 ∂μ₀) / (σ ^ 3 * Real.sqrt n) := by
    have h1 : ∀ i, ∫ ω, |ξ i ω| ^ 3 ∂μ = (∫ y, |Y y - m| ^ 3 ∂μ₀) / s ^ 3 := by
      intro i
      have hc : ∀ ω, |ξ i ω| ^ 3 = |X i ω - m| ^ 3 / s ^ 3 := by
        intro ω
        simp only [hξ, abs_div, abs_of_pos hspos, div_pow]
      simp_rw [hc]
      rw [integral_div]
      congr 1
      exact ((hident i).comp (u := fun x => |x - m| ^ 3) (by fun_prop)).integral_eq
    simp only [thirdMomentSum, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : s ^ 3 = σ ^ 3 * Real.sqrt n * n := by
      rw [hs, mul_pow]
      have : Real.sqrt n ^ 3 = Real.sqrt n * n := by
        rw [pow_succ, Real.sq_sqrt hnpos.le, mul_comm]
      rw [this]; ring
    rw [this]
    field_simp
  rw [hsum]
  calc _ ≤ thirdMomentBerryEsseenConstant * thirdMomentSum (X := ξ) μ := hBE
    _ = _ := by rw [hthird, thirdMomentBerryEsseenConstant]; ring

/-- **The Berry-Esseen theorem** (`berry-esseen`, Berry 1941, Esseen 1942), as the paper cites
it: there is an absolute constant `C` such that, for independent identically distributed real
random variables with mean `m`, variance `σ² > 0` and `ρ = E|Y - m|³ < ∞`,
`sup_x |P((S_n - n m)/(σ sqrt n) ≤ x) - Φ(x)| ≤ C ρ/(σ³ sqrt n)`. -/
theorem berryEsseen_exists_const : ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {Ω₀ : Type v} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
      {n : ℕ} (_ : 0 < n) {X : Fin n → Ω → ℝ} (_ : ∀ i, Measurable (X i))
      (_ : iIndepFun X μ) {Y : Ω₀ → ℝ} (_ : ∀ i, IdentDistrib (X i) Y μ μ₀)
      (_ : MemLp Y 3 μ₀) (_ : 0 < variance Y μ₀) (x : ℝ),
      |cdf (μ.map fun ω => (∑ i, X i ω - n * ∫ y, Y y ∂μ₀) /
            (Real.sqrt (variance Y μ₀) * Real.sqrt n)) x - cdf (gaussianReal 0 1) x| ≤
        C * (∫ y, |Y y - ∫ y', Y y' ∂μ₀| ^ 3 ∂μ₀) /
          (Real.sqrt (variance Y μ₀) ^ 3 * Real.sqrt n) := by
  refine ⟨30, by norm_num, ?_⟩
  intro Ω _ μ _ Ω₀ _ μ₀ _ n hn X hX hind Y hident hY hσ x
  exact berryEsseen hn hX hind hident hY hσ x

end External.BerryEsseen
