module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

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
`berryEsseen_exists_const` is the form the paper cites.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace External.BerryEsseen

universe u v

/-- **The Berry-Esseen theorem** (Berry 1941, Esseen 1942), with the constant `30`. Let
`X 0, …, X (n-1)` be independent random variables on `(Ω, μ)`, each distributed as `Y` on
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
  sorry

/-- **The Berry-Esseen theorem** (Berry 1941, Esseen 1942), as the paper cites it: there is an
absolute constant `C` such that, for independent identically distributed real random variables
with mean `m`, variance `σ² > 0` and `ρ = E|Y - m|³ < ∞`,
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
  sorry

end External.BerryEsseen
