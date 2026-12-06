module

public import Wastral.Length.Proposition2
public import Wastral.Basic.Probability.Moments.ExpNeg
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Proposition 3: the variable-rate model

Zhang, Mirarab 2022, Proposition 3 ("Weighting by length", "Variable Rate Model"), proved in the
Supplementary Material, pp. 35-42.

The printed statement: for a true quartet species tree `S*` with topology `ab|cd` and input gene
trees generated under the variable-rate model, with `f` the distance between the anchors of `S*`
and `L` the total length of the other branches, if every segment multiplier has
`Var(Λ^I) ≤ ε²` with `ε² = (e^{-λL}/C)(20(λ+λ²)/(9(1+2λ)²))³`, `C = (16+32λ) + (6+32λ+32λ²)L`,
then as `f → 0`, given `k = Θ(f^{-2})` gene trees, `Var[X_G] = Θ_f(1)` and
`E[X_G]/sqrt(Var[X_G]) ≥ sqrt(3/2)(1 - 4λ²/(1+4λ)²)^{-1/2} f + O(f²)`.

With the printed `ε` the statement is false (`prop3_printed_false`): for `λ = 1`, `L = 10`, a single
multiplier shared by all segments, equal to `0` with probability `q ≈ ε²/λ²` and to `λ/(1-q)`
otherwise, has mean `λ` and variance `ε²`, and gives `E[X_G]/sqrt(Var[X_G]) ≈ 0.214 f`, below the
printed `1.336 f` (and below the `sqrt(3/2) f ≈ 1.225 f` of unweighted ASTRAL). The proof uses
`ε = (e^{-λL}/C)(20(λ+λ²)/(9(1+2λ)²))^{3/2}` (`proofEps`): `ε²` carries `(e^{-λL}/C)²`, not
`e^{-λL}/C`. With that `ε` the printed conclusion holds (`prop3`). The paper's own route to it does
not: its last display (p. 42) drops the factor `e^{-2λL}` and pulls `1/(1+2λ)²` out of a bracket
whose term `3` lacks it, and its quantile bound by Chebyshev's inequality cannot reach `sqrt(3/2)`
for small `λ`. `prop3_variance_le` gives the variance bound that suffices instead:
`Var[X_G] ≤ Var_naive[X_G] + ε²/λ²` (from `ProbabilityTheory.exp_neg_le_of_mean_var`), and
`prop3_mean_ge` is the paper's Jensen step for the mean.

Both are stated for any random rate field (`IsRateLaw`), of which the paper's segment model is an
instance (`IsSegmentLaw.isRateLaw`); `prop3_segment` is the statement for the segment model.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace Wastral

open QuartetSpeciesTree

universe u

/-! ### The constants -/

/-- `C = (16 + 32λ) + (6 + 32λ + 32λ²) L`. -/
def prop3C (lam L : ℝ) : ℝ := (16 + 32 * lam) + (6 + 32 * lam + 32 * lam ^ 2) * L

/-- `g = 20(λ + λ²)/(9(1+2λ)²)`. -/
def prop3G (lam : ℝ) : ℝ := 20 * (lam + lam ^ 2) / (9 * (1 + 2 * lam) ^ 2)

/-- The bound on the variances of the multipliers as printed: `ε² = (e^{-λL}/C) g³`. -/
def printedEpsSq (lam L : ℝ) : ℝ := exp (-lam * L) / prop3C lam L * prop3G lam ^ 3

/-- The bound on the standard deviations of the multipliers that the proof uses (p. 41,
"recalling that"): `ε = (e^{-λL}/C) g^{3/2}`. -/
def proofEps (lam L : ℝ) : ℝ :=
  exp (-lam * L) / prop3C lam L * (prop3G lam * Real.sqrt (prop3G lam))

/-- The constant of Proposition 3: `sqrt(3/2) (1 - 4λ²/(1+4λ)²)^{-1/2}`. -/
def prop3Const (lam : ℝ) : ℝ := Real.sqrt (3 / 2) / Real.sqrt (1 - 4 * lam ^ 2 / (1 + 4 * lam) ^ 2)

/-- The constant of Proposition 3 lies strictly between the constant `sqrt(3/2)` of unweighted
ASTRAL (equation (16)) and the constant of the naive model (`prop2Const`), for `λ > 0`. -/
theorem prop3Const_bounds {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (3 / 2) < prop3Const lam ∧ prop3Const lam < prop2Const lam := by
  sorry

/-! ### Symmetry and equations (11)-(14) under the variable-rate model -/

section Identities

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {ρ : Ω' → RateField} {lam ε : ℝ}

/-- **The two alternative topologies have the same law** under the variable-rate model (the
"w.l.o.g." of the supplement's unbalanced case): `(w_G(ab|cd), w_G(ac|bd))` and
`(w_G(ab|cd), w_G(ad|bc))` have the same joint law, for both shapes. -/
theorem alternatives_identDistrib_variable (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hρ : IsRateLaw ν ρ lam ε) :
    IdentDistrib
      (fun p => ((S.variableGeneTree ρ p).weightLength quartetABCD,
        (S.variableGeneTree ρ p).weightLength quartetACBD))
      (fun p => ((S.variableGeneTree ρ p).weightLength quartetABCD,
        (S.variableGeneTree ρ p).weightLength quartetADBC)) (sourcesLaw.prod ν)
      (sourcesLaw.prod ν) := by
  sorry

/-- **Symmetry of the deep scenarios, unbalanced case** (`supp:sym`), under the variable-rate
model ("we follow the same logic"): `E[w_G(ac|bd)] = E[(δ₂ + δ₃) w_G(ab|cd)]` and the same for the
squares. The rate field is drawn independently of the coalescent, and the lineages that meet
above `q` share their rates there. -/
theorem supp_sym_variable_caterpillar {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) :
    ∫ p, (S.variableGeneTree ρ p).weightLength quartetACBD ∂(sourcesLaw.prod ν) =
        ∫ p, (S.scenarioIndicator 2 p.1 + S.scenarioIndicator 3 p.1) * S.variableW ρ p
          ∂(sourcesLaw.prod ν) ∧
      ∫ p, (S.variableGeneTree ρ p).weightLength quartetACBD ^ 2 ∂(sourcesLaw.prod ν) =
        ∫ p, (S.scenarioIndicator 2 p.1 + S.scenarioIndicator 3 p.1) * S.variableW ρ p ^ 2
          ∂(sourcesLaw.prod ν) := by
  sorry

/-- **Symmetry of the deep scenario, balanced case** (`supp:sym`), under the variable-rate model:
`E[w_G(ac|bd)] = E[δ₃ w_G(ab|cd)]` and the same for the squares. -/
theorem supp_sym_variable_balanced {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) :
    ∫ p, (S.variableGeneTree ρ p).weightLength quartetACBD ∂(sourcesLaw.prod ν) =
        ∫ p, S.scenarioIndicator 3 p.1 * S.variableW ρ p ∂(sourcesLaw.prod ν) ∧
      ∫ p, (S.variableGeneTree ρ p).weightLength quartetACBD ^ 2 ∂(sourcesLaw.prod ν) =
        ∫ p, S.scenarioIndicator 3 p.1 * S.variableW ρ p ^ 2 ∂(sourcesLaw.prod ν) := by
  sorry

/-- **Equations (11) and (12)** (`eq:11`, `eq:12`) under the variable-rate model, caterpillar:
`E[X_G] = E[δ₁ w_G(ab|cd)]` and `Var[X_G] = E[(δ₁ + 2δ₂ + 2δ₃) w_G²(ab|cd)] - E²[X_G]`. -/
theorem eq11_eq12_variable {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) :
    ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) =
        ∫ p, S.scenarioIndicator 1 p.1 * S.variableW ρ p ∂(sourcesLaw.prod ν) ∧
      variance (S.variableX ρ) (sourcesLaw.prod ν) =
        ∫ p, (S.scenarioIndicator 1 p.1 + 2 * S.scenarioIndicator 2 p.1 +
            2 * S.scenarioIndicator 3 p.1) * S.variableW ρ p ^ 2 ∂(sourcesLaw.prod ν) -
          (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) ^ 2 := by
  sorry

/-- **Equations (13) and (14)** (`eq:13`, `eq:14`) under the variable-rate model, balanced tree:
`E[X_G] = E[(δ₁ + δ₂) w_G(ab|cd)]` and
`Var[X_G] = E[(δ₁ + δ₂ + 2δ₃) w_G²(ab|cd)] - E²[X_G]`. -/
theorem eq13_eq14_variable {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) :
    ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) =
        ∫ p, (S.scenarioIndicator 1 p.1 + S.scenarioIndicator 2 p.1) * S.variableW ρ p
          ∂(sourcesLaw.prod ν) ∧
      variance (S.variableX ρ) (sourcesLaw.prod ν) =
        ∫ p, (S.scenarioIndicator 1 p.1 + S.scenarioIndicator 2 p.1 +
            2 * S.scenarioIndicator 3 p.1) * S.variableW ρ p ^ 2 ∂(sourcesLaw.prod ν) -
          (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) ^ 2 := by
  sorry

/-- **The mean under the variable-rate model** (proof of Proposition 3, p. 37 and p. 40, Jensen's
inequality): `E[X_G]` is at least its value `e^{-λL}(1 - e^{-(1+2λ)f})/(1+2λ)²` under the naive
model with the mean multiplier `λ`, for both shapes. -/
theorem prop3_mean_ge (S : QuartetSpeciesTree) (hS : S.IsValid) (hlam : 0 ≤ lam)
    (hρ : IsRateLaw ν ρ lam ε) :
    naiveMean lam S.L S.f ≤ ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) := by
  sorry

/-- **The variance under the variable-rate model** (the bound that the proof of Proposition 3
needs; it replaces the paper's bound by quantiles, pp. 38-42). For `λ > 0`,
`Var[X_G] ≤ Var_naive[X_G] + ε²/λ²`, where `Var_naive` is the variance under the naive model with
multiplier `λ`. Given the coalescent, the SU length `s` of the two cherry paths has mean `λ` times
their CU length `l` and standard deviation at most `ε l`, so
`E[e^{-2s}] ≤ e^{-2λl} + ε²/λ²` (`ProbabilityTheory.exp_neg_le_of_mean_var`). -/
theorem prop3_variance_le (S : QuartetSpeciesTree) (hS : S.IsValid) (hlam : 0 < lam)
    (hρ : IsRateLaw ν ρ lam ε) :
    variance (S.variableX ρ) (sourcesLaw.prod ν) ≤
      variance (S.naiveX lam) sourcesLaw + ε ^ 2 / lam ^ 2 := by
  sorry

end Identities

/-! ### Proposition 3 -/

/-- **Proposition 3** (`prop:3`), with the proof's `ε`. Under the variable-rate model with mean
multiplier `λ ≥ 0`, for random rate fields whose multipliers have mean `λ` and variance at most
`ε²`, `ε = (e^{-λL}/C)(20(λ+λ²)/(9(1+2λ)²))^{3/2}` (`proofEps`, the `ε` of the proof):

* `Var[X_G] = Θ_f(1)`: there are constants `0 < c₁ ≤ c₂` with `c₁ ≤ Var[X_G] ≤ c₂` for every
  species tree with `L(S) = L` and `f` small enough, and every such law;
* `E[X_G]/sqrt(Var[X_G]) ≥ sqrt(3/2)(1 - 4λ²/(1+4λ)²)^{-1/2} f + O(f²)` (`prop3Const`), uniformly
  over these species trees and laws.

The printed `ε² = (e^{-λL}/C)(…)³` makes the statement false (`prop3_printed_false`, E2). The
variance bound it rests on is `prop3_variance_le`, in place of the paper's bound by quantiles (see
the module docstring). -/
theorem prop3 {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) :
    (∃ c₁ > 0, ∃ c₂ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f →
      S.f < f₀ → ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → RateField), IsRateLaw ν ρ lam (proofEps lam L) →
          c₁ ≤ variance (S.variableX ρ) (sourcesLaw.prod ν) ∧
            variance (S.variableX ρ) (sourcesLaw.prod ν) ≤ c₂) ∧
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → RateField), IsRateLaw ν ρ lam (proofEps lam L) →
          prop3Const lam * S.f - C * S.f ^ 2 ≤
            standardizedMean (S.variableX ρ) (sourcesLaw.prod ν) := by
  sorry

/-- **Proposition 3** (`prop:3`) for the paper's segment model, with the proof's `ε`: the
multipliers `Λ D n` of the segments of the species tree's branches (cut at the heights `cuts D`)
are jointly drawn from any law under which each has mean `λ` and variance at most `ε²`. -/
theorem prop3_segment {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) :
    (∃ c₁ > 0, ∃ c₂ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f →
      S.f < f₀ → ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (cuts : Finset (Fin 4) → Finset ℝ) (Λ : Ω' → Finset (Fin 4) → ℕ → ℝ),
        IsSegmentLaw ν Λ lam (proofEps lam L) →
          c₁ ≤ variance (S.variableX fun ω => segmentRate cuts (Λ ω)) (sourcesLaw.prod ν) ∧
            variance (S.variableX fun ω => segmentRate cuts (Λ ω)) (sourcesLaw.prod ν) ≤ c₂) ∧
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (cuts : Finset (Fin 4) → Finset ℝ) (Λ : Ω' → Finset (Fin 4) → ℕ → ℝ),
        IsSegmentLaw ν Λ lam (proofEps lam L) →
          prop3Const lam * S.f - C * S.f ^ 2 ≤
            standardizedMean (S.variableX fun ω => segmentRate cuts (Λ ω))
              (sourcesLaw.prod ν) := by
  sorry

/-! ### The printed statement is false -/

/-- The probability `q = ε²/(λ² + ε²)` of the atom at `0` of the two-point multiplier. -/
def twoPointQ (lam ε : ℝ) : ℝ := ε ^ 2 / (lam ^ 2 + ε ^ 2)

/-- The law of a two-point multiplier: `0` with probability `q = ε²/(λ² + ε²)` and `λ/(1 - q)`
with probability `1 - q`; its mean is `λ` and its variance `ε²`. -/
def twoPointMultiplier (lam ε : ℝ) : Measure ℝ :=
  (twoPointQ lam ε).toNNReal • Measure.dirac 0 +
    (1 - twoPointQ lam ε).toNNReal • Measure.dirac (lam / (1 - twoPointQ lam ε))

instance (lam ε : ℝ) : IsFiniteMeasure (twoPointMultiplier lam ε) := by
  unfold twoPointMultiplier
  infer_instance

/-- The two-point multiplier is a probability law. -/
theorem isProbabilityMeasure_twoPointMultiplier {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    IsProbabilityMeasure (twoPointMultiplier lam ε) := by
  sorry

/-- The rate field of a single multiplier `m` shared by all the segments: the segment model with
no cuts. -/
def globalRate (m : ℝ) : RateField := segmentRate (fun _ => ∅) fun _ _ => m

/-- **Proposition 3 as printed is false** (`prop:3`, E2). Take `λ = 1`, `L = 10` and `ε` the
printed bound (`ε² = printedEpsSq 1 10`). A single multiplier shared by all segments, with the
two-point law `twoPointMultiplier 1 ε`, satisfies the printed hypotheses (each segment multiplier
is nonnegative with mean `1` and variance `ε²`). For every family of species trees `S f` with
internal branch `f` and `L = 10`, the printed conclusion
`E[X_G]/sqrt(Var[X_G]) ≥ sqrt(3/2)(1 - 4/25)^{-1/2} f + O(f²)` fails as `f → 0⁺`: the ratio is
`≈ 0.214 f` (`prop3_counterexample`). -/
theorem prop3_printed_false :
    IsSegmentLaw (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))) (fun m _ _ => m) 1
        (Real.sqrt (printedEpsSq 1 10)) ∧
    ∀ S : ℝ → QuartetSpeciesTree, (∀ f, 0 < f → (S f).IsValid ∧ (S f).f = f ∧ (S f).L = 10) →
      ¬ ∃ C, ∀ᶠ f in 𝓝[>] 0, prop3Const 1 * f - C * f ^ 2 ≤
        standardizedMean ((S f).variableX globalRate)
          (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10)))) := by
  sorry

/-- **The counterexample to the printed Proposition 3, quantitatively** (`prop:3`, E2): with
`λ = 1`, `L = 10` and the two-point global multiplier at the printed `ε`, the ratio
`E[X_G]/sqrt(Var[X_G])` is at most `f/4` for every species tree with `L = 10` and `f` small enough
(its leading coefficient is `≈ 0.2143`), while the printed constant is `≈ 1.336` and the
constant of unweighted ASTRAL is `sqrt(3/2) ≈ 1.225`. -/
theorem prop3_counterexample :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = 10 → 0 < S.f → S.f < f₀ →
      standardizedMean (S.variableX globalRate)
          (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10)))) ≤ S.f / 4 := by
  sorry

end Wastral
