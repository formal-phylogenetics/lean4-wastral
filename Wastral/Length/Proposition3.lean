module

public import Wastral.Length.Proposition2
public import Wastral.Basic.Probability.Moments.ExpNeg
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Wastral.Basic.MeasureTheory.ProdDirac
public import Wastral.Length.Proposition3.Weights
public import Wastral.Length.Proposition3.SymCaterpillar
public import Wastral.Length.Proposition3.SymBalanced
public import Wastral.Length.Proposition3.SymAlternatives
public import Wastral.Length.Proposition3.PickSymmetry
public import Wastral.Length.Proposition3.AeFacts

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
open scoped NNReal ENNReal

namespace Wastral

open QuartetSpeciesTree Phylogenetics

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
  have hb : 0 < 1 + 4 * lam := by linarith
  have hu : 1 - 4 * lam ^ 2 / (1 + 4 * lam) ^ 2 =
      (1 + 2 * lam) * (1 + 6 * lam) / (1 + 4 * lam) ^ 2 := by
    field_simp; ring
  have hu0 : 0 < 1 - 4 * lam ^ 2 / (1 + 4 * lam) ^ 2 := by rw [hu]; positivity
  have hu1 : 1 - 4 * lam ^ 2 / (1 + 4 * lam) ^ 2 < 1 := by
    have : 0 < 4 * lam ^ 2 / (1 + 4 * lam) ^ 2 := by positivity
    linarith
  have hs : 0 < Real.sqrt (3 / 2) := by positivity
  unfold prop3Const
  constructor
  · rw [lt_div_iff₀ (sqrt_pos.2 hu0)]
    exact mul_lt_of_lt_one_right hs ((sqrt_lt' one_pos).2 (by simpa using hu1))
  · unfold prop2Const
    rw [div_lt_iff₀ (sqrt_pos.2 hu0), mul_assoc, mul_comm (Real.sqrt (3 / 2)), ← mul_assoc]
    refine lt_mul_of_one_lt_left hs ?_
    rw [← sqrt_mul (by positivity), lt_sqrt zero_le_one, one_pow, hu]
    have ha : 0 < 1 + 2 * lam := by linarith
    rw [show (1 + (4 * lam + 4 * lam ^ 2) / (3 * (1 + 2 * lam) ^ 2)) *
        ((1 + 2 * lam) * (1 + 6 * lam) / (1 + 4 * lam) ^ 2) =
        (3 + 4 * lam) * (1 + 6 * lam) / (3 * (1 + 2 * lam) * (1 + 4 * lam)) by
      field_simp; ring]
    rw [one_lt_div (by positivity)]
    nlinarith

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
  have hX : Measurable fun p : Sources × Ω' => ((S.variableGeneTree ρ p).weightLength quartetABCD,
      (S.variableGeneTree ρ p).weightLength quartetACBD) :=
    (S.measurable_variableWeight quartetABCD hρ.measurable).prodMk
      (S.measurable_variableWeight quartetACBD hρ.measurable)
  have hY : Measurable fun p : Sources × Ω' => ((S.variableGeneTree ρ p).weightLength quartetABCD,
      (S.variableGeneTree ρ p).weightLength quartetADBC) :=
    (S.measurable_variableWeight quartetABCD hρ.measurable).prodMk
      (S.measurable_variableWeight quartetADBC hρ.measurable)
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    rw [← map_comp_pickInvolution (measurable_catSwapAB f y₀) (fun _ => rfl)
      (catSwapAB_involutive f y₀) ν hY]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_clock_nonneg,
      Measure.quasiMeasurePreserving_snd.ae ((caterpillar f y₀ la lb lc ld).ae_rateIntegrable hρ)]
      with p hc hr
    obtain ⟨h1, h2⟩ := weights_catSwapAB hS hr p.1 hc
    exact Prod.ext h1.symm h2.symm
  | balanced x₀ y₀ la lb lc ld =>
    rw [← map_comp_pickInvolution (measurable_balSwapAB x₀ y₀) (fun _ => rfl)
      (balSwapAB_involutive x₀ y₀) ν hY]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_clock_nonneg,
      Measure.quasiMeasurePreserving_snd.ae ((balanced x₀ y₀ la lb lc ld).ae_rateIntegrable hρ)]
      with p hc hr
    obtain ⟨h1, h2⟩ := weights_balSwapAB hS hr p.1 hc
    exact Prod.ext h1.symm h2.symm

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
  subst hcat
  have key : ∀ᵐ p ∂(sourcesLaw.prod ν),
      ((caterpillar f y₀ la lb lc ld).variableGeneTree ρ (catSwapBC f y₀ p.1, p.2)).weightLength
        quartetACBD =
        ((caterpillar f y₀ la lb lc ld).scenarioIndicator 2 p.1 +
          (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 p.1) *
          (caterpillar f y₀ la lb lc ld).variableW ρ p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_clock_nonneg,
      Measure.quasiMeasurePreserving_snd.ae ((caterpillar f y₀ la lb lc ld).ae_rateIntegrable hρ)]
      with p hc hr
    have h := (caterpillar f y₀ la lb lc ld).scenarioIndicator_add p.1
    rw [show (caterpillar f y₀ la lb lc ld).scenarioIndicator 2 p.1 +
        (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 p.1 =
        1 - (caterpillar f y₀ la lb lc ld).scenarioIndicator 1 p.1 by linarith]
    exact weight_catSwapBC hS hr p.1 hc
  have hδ : ∀ ω, ((caterpillar f y₀ la lb lc ld).scenarioIndicator 2 ω +
      (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 ω) ^ 2 =
      (caterpillar f y₀ la lb lc ld).scenarioIndicator 2 ω +
        (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 ω := by
    intro ω
    have h := (caterpillar f y₀ la lb lc ld).scenarioIndicator_add ω
    have h1 : (caterpillar f y₀ la lb lc ld).scenarioIndicator 1 ω = 0 ∨
        (caterpillar f y₀ la lb lc ld).scenarioIndicator 1 ω = 1 := by
      unfold scenarioIndicator; split_ifs <;> simp
    rcases h1 with h1 | h1
    · rw [show (caterpillar f y₀ la lb lc ld).scenarioIndicator 2 ω +
        (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 ω = 1 by linarith]; norm_num
    · rw [show (caterpillar f y₀ la lb lc ld).scenarioIndicator 2 ω +
        (caterpillar f y₀ la lb lc ld).scenarioIndicator 3 ω = 0 by linarith]; norm_num
  have hτ := integral_comp_pickInvolution (E := ℝ) (measurable_catSwapBC f y₀) (fun _ => rfl)
    (catSwapBC_involutive f y₀) ν
  refine ⟨?_, ?_⟩
  · rw [← hτ fun p => ((caterpillar f y₀ la lb lc ld).variableGeneTree ρ p).weightLength
      quartetACBD]
    exact integral_congr_ae key
  · rw [← hτ fun p => ((caterpillar f y₀ la lb lc ld).variableGeneTree ρ p).weightLength
      quartetACBD ^ 2]
    refine integral_congr_ae ?_
    filter_upwards [key] with p hp
    rw [hp, mul_pow, hδ]

/-- **Symmetry of the deep scenario, balanced case** (`supp:sym`), under the variable-rate model:
`E[w_G(ac|bd)] = E[δ₃ w_G(ab|cd)]` and the same for the squares. -/
theorem supp_sym_variable_balanced {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) :
    ∫ p, (S.variableGeneTree ρ p).weightLength quartetACBD ∂(sourcesLaw.prod ν) =
        ∫ p, S.scenarioIndicator 3 p.1 * S.variableW ρ p ∂(sourcesLaw.prod ν) ∧
      ∫ p, (S.variableGeneTree ρ p).weightLength quartetACBD ^ 2 ∂(sourcesLaw.prod ν) =
        ∫ p, S.scenarioIndicator 3 p.1 * S.variableW ρ p ^ 2 ∂(sourcesLaw.prod ν) := by
  subst hbal
  have key : ∀ᵐ p ∂(sourcesLaw.prod ν),
      ((balanced x₀ y₀ la lb lc ld).variableGeneTree ρ (balSwapBC x₀ y₀ p.1, p.2)).weightLength
        quartetACBD =
        (balanced x₀ y₀ la lb lc ld).scenarioIndicator 3 p.1 *
          (balanced x₀ y₀ la lb lc ld).variableW ρ p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_clock_nonneg,
      Measure.quasiMeasurePreserving_snd.ae ((balanced x₀ y₀ la lb lc ld).ae_rateIntegrable hρ)]
      with p hc hr
    exact weight_balSwapBC hS hr p.1 hc
  have hδ : ∀ ω, (balanced x₀ y₀ la lb lc ld).scenarioIndicator 3 ω ^ 2 =
      (balanced x₀ y₀ la lb lc ld).scenarioIndicator 3 ω := by
    intro ω; unfold scenarioIndicator; split_ifs <;> norm_num
  have hτ := integral_comp_pickInvolution (E := ℝ) (measurable_balSwapBC x₀ y₀) (fun _ => rfl)
    (balSwapBC_involutive x₀ y₀) ν
  refine ⟨?_, ?_⟩
  · rw [← hτ fun p => ((balanced x₀ y₀ la lb lc ld).variableGeneTree ρ p).weightLength
      quartetACBD]
    exact integral_congr_ae key
  · rw [← hτ fun p => ((balanced x₀ y₀ la lb lc ld).variableGeneTree ρ p).weightLength
      quartetACBD ^ 2]
    refine integral_congr_ae ?_
    filter_upwards [key] with p hp
    rw [hp, mul_pow, hδ]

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
  obtain ⟨h1, h2⟩ := supp_sym_variable_caterpillar S hcat hS hρ
  have hw1 := S.integrable_variableWeight_pow hS hρ quartetABCD 1
  have hw2 := S.integrable_variableWeight_pow hS hρ quartetABCD 2
  simp only [pow_one] at hw1
  have hδ : ∀ i, Measurable fun p : Sources × Ω' => S.scenarioIndicator i p.1 := fun i =>
    (S.measurable_scenarioIndicator i).comp measurable_fst
  have hF23 : Integrable (fun p => (S.scenarioIndicator 2 p.1 + S.scenarioIndicator 3 p.1) *
      S.variableW ρ p) (sourcesLaw.prod ν) :=
    hw1.bdd_mul ((hδ 2).add (hδ 3)).aestronglyMeasurable (c := 2) (Filter.Eventually.of_forall
      fun p => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [S.scenarioIndicator_nonneg 2 p.1,
          S.scenarioIndicator_nonneg 3 p.1, S.scenarioIndicator_le_one 2 p.1,
          S.scenarioIndicator_le_one 3 p.1])
  have hF23' : Integrable (fun p => (S.scenarioIndicator 2 p.1 + S.scenarioIndicator 3 p.1) *
      S.variableW ρ p ^ 2) (sourcesLaw.prod ν) :=
    hw2.bdd_mul ((hδ 2).add (hδ 3)).aestronglyMeasurable (c := 2) (Filter.Eventually.of_forall
      fun p => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [S.scenarioIndicator_nonneg 2 p.1,
          S.scenarioIndicator_nonneg 3 p.1, S.scenarioIndicator_le_one 2 p.1,
          S.scenarioIndicator_le_one 3 p.1])
  have hsum : ∀ p : Sources × Ω', S.scenarioIndicator 1 p.1 =
      1 - (S.scenarioIndicator 2 p.1 + S.scenarioIndicator 3 p.1) := fun p => by
    linarith [S.scenarioIndicator_add p.1]
  refine ⟨?_, ?_⟩
  · rw [S.integral_variableX hS hρ, h1]
    simp_rw [hsum, sub_mul, one_mul]
    exact (integral_sub hw1 hF23).symm
  · rw [S.variance_variableX hS hρ, h2]
    congr 1
    have e : ∀ p : Sources × Ω', (S.scenarioIndicator 1 p.1 + 2 * S.scenarioIndicator 2 p.1 +
        2 * S.scenarioIndicator 3 p.1) * S.variableW ρ p ^ 2 = S.variableW ρ p ^ 2 +
        (S.scenarioIndicator 2 p.1 + S.scenarioIndicator 3 p.1) * S.variableW ρ p ^ 2 := by
      intro p; rw [hsum]; ring
    simp_rw [e]
    exact (integral_add hw2 hF23').symm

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
  obtain ⟨h1, h2⟩ := supp_sym_variable_balanced S hbal hS hρ
  have hw1 := S.integrable_variableWeight_pow hS hρ quartetABCD 1
  have hw2 := S.integrable_variableWeight_pow hS hρ quartetABCD 2
  simp only [pow_one] at hw1
  have hδ : Measurable fun p : Sources × Ω' => S.scenarioIndicator 3 p.1 :=
    (S.measurable_scenarioIndicator 3).comp measurable_fst
  have hF3 : Integrable (fun p => S.scenarioIndicator 3 p.1 * S.variableW ρ p)
      (sourcesLaw.prod ν) :=
    hw1.bdd_mul hδ.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [S.scenarioIndicator_nonneg 3 p.1,
        S.scenarioIndicator_le_one 3 p.1])
  have hF3' : Integrable (fun p => S.scenarioIndicator 3 p.1 * S.variableW ρ p ^ 2)
      (sourcesLaw.prod ν) :=
    hw2.bdd_mul hδ.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [S.scenarioIndicator_nonneg 3 p.1,
        S.scenarioIndicator_le_one 3 p.1])
  have hsum : ∀ p : Sources × Ω', S.scenarioIndicator 1 p.1 + S.scenarioIndicator 2 p.1 =
      1 - S.scenarioIndicator 3 p.1 := fun p => by
    linarith [S.scenarioIndicator_add p.1]
  refine ⟨?_, ?_⟩
  · rw [S.integral_variableX hS hρ, h1]
    simp_rw [hsum, sub_mul, one_mul]
    exact (integral_sub hw1 hF3).symm
  · rw [S.variance_variableX hS hρ, h2]
    congr 1
    have e : ∀ p : Sources × Ω', (S.scenarioIndicator 1 p.1 + S.scenarioIndicator 2 p.1 +
        2 * S.scenarioIndicator 3 p.1) * S.variableW ρ p ^ 2 = S.variableW ρ p ^ 2 +
        S.scenarioIndicator 3 p.1 * S.variableW ρ p ^ 2 := by
      intro p; rw [hsum]; ring
    simp_rw [e]
    exact (integral_add hw2 hF3').symm

/-- **The mean under the variable-rate model** (proof of Proposition 3, p. 37 and p. 40, Jensen's
inequality): `E[X_G]` is at least its value `e^{-λL}(1 - e^{-(1+2λ)f})/(1+2λ)²` under the naive
model with the mean multiplier `λ`, for both shapes. -/
theorem prop3_mean_ge (S : QuartetSpeciesTree) (hS : S.IsValid) (hlam : 0 ≤ lam)
    (hρ : IsRateLaw ν ρ lam ε) :
    naiveMean lam S.L S.f ≤ ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) := by
  obtain ⟨f, y₀, la, lb, lc, ld, hcat⟩ | ⟨x₀, y₀, la, lb, lc, ld, hbal⟩ :
      (∃ f y₀ la lb lc ld, S = .caterpillar f y₀ la lb lc ld) ∨
        ∃ x₀ y₀ la lb lc ld, S = .balanced x₀ y₀ la lb lc ld := by
    cases S
    · exact Or.inl ⟨_, _, _, _, _, _, rfl⟩
    · exact Or.inr ⟨_, _, _, _, _, _, rfl⟩
  · rw [(eq11_eq12_variable S hcat hS hρ).1, ← naive_mean S hS hlam, eq11 S hcat hS hlam]
    exact S.integral_mul_naiveWeight_le hS hρ hlam quartetABCD
      (S.measurable_scenarioIndicator 1) (S.scenarioIndicator_nonneg 1)
      (S.scenarioIndicator_le_one 1)
  · rw [(eq13_eq14_variable S hbal hS hρ).1, ← naive_mean S hS hlam, eq13 S hbal hS hlam]
    exact S.integral_mul_naiveWeight_le hS hρ hlam quartetABCD
      (F := fun ω => S.scenarioIndicator 1 ω + S.scenarioIndicator 2 ω)
      ((S.measurable_scenarioIndicator 1).add (S.measurable_scenarioIndicator 2))
      (fun ω => add_nonneg (S.scenarioIndicator_nonneg 1 ω) (S.scenarioIndicator_nonneg 2 ω))
      (fun ω => by linarith [S.scenarioIndicator_add ω, S.scenarioIndicator_nonneg 3 ω])

/-- **The variance under the variable-rate model** (the bound that the proof of Proposition 3
needs). Departure from the paper: it replaces the paper's bound by quantiles and Chebyshev's
inequality (pp. 38-42), whose last steps are wrong (E8). For `λ > 0`,
`Var[X_G] ≤ Var_naive[X_G] + ε²/λ²`, where `Var_naive` is the variance under the naive model with
multiplier `λ`. Given the coalescent, the SU length `s` of the two cherry paths has mean `λ` times
their CU length `l` and standard deviation at most `ε l`, so
`E[e^{-2s}] ≤ e^{-2λl} + ε²/λ²` (`ProbabilityTheory.exp_neg_le_of_mean_var`). -/
theorem prop3_variance_le (S : QuartetSpeciesTree) (hS : S.IsValid) (hlam : 0 < lam)
    (hρ : IsRateLaw ν ρ lam ε) :
    variance (S.variableX ρ) (sourcesLaw.prod ν) ≤
      variance (S.naiveX lam) sourcesLaw + ε ^ 2 / lam ^ 2 := by
  have hF : Measurable fun _ : Sources => (1 : ℝ) := measurable_const
  have hab := S.integral_mul_variableWeight_sq_le hS hρ hlam quartetABCD hF
    (fun _ => zero_le_one) (fun _ => le_rfl)
  have hac := S.integral_mul_variableWeight_sq_le hS hρ hlam quartetACBD hF
    (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_mul] at hab hac
  have hmean := prop3_mean_ge S hS hlam.le hρ
  have hf0 : 0 ≤ S.f := by
    cases S <;> simp only [IsValid, QuartetSpeciesTree.f] at hS ⊢ <;> linarith
  have hNM0 : 0 ≤ naiveMean lam S.L S.f := by
    rw [naiveMean_eq]; exact mul_nonneg (exp_pos _).le (naiveMeanCore_nonneg hlam.le hf0)
  have hn1 := S.integrable_mul_naiveWeight_pow hS hlam.le quartetABCD hF (fun _ => zero_le_one)
    (fun _ => le_rfl) 2
  have hn2 := S.integrable_mul_naiveWeight_pow hS hlam.le quartetACBD hF (fun _ => zero_le_one)
    (fun _ => le_rfl) 2
  simp only [one_mul] at hn1 hn2
  have hSM : naiveSecondMoment lam S.L S.f =
      ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetABCD ^ 2 ∂sourcesLaw +
        ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2 ∂sourcesLaw := by
    rw [← naive_second_moment S hS hlam.le, ← integral_add hn1 hn2]
    congr 1
    funext ω
    exact S.naiveX_sq hS lam ω
  have hd1 := S.integrable_mul_delta quartetABCD hF (fun _ => zero_le_one) (fun _ => le_rfl)
  have hd2 := S.integrable_mul_delta quartetACBD hF (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_mul] at hd1 hd2
  have hδ : ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD ∂sourcesLaw +
      ∫ ω, (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD ∂sourcesLaw ≤ 1 := by
    rw [← integral_add hd1 hd2]
    calc _ ≤ ∫ _ω, (1 : ℝ) ∂sourcesLaw := by
          refine integral_mono (hd1.add hd2) (integrable_const 1) fun ω => ?_
          have h := delta_mul_delta_eq_zero (TimedTree.toGeneTreeData (S.geneTree ω))
            ((S.geneTree_isValid hS).1 ω).2
          have h1 := delta_le_one (TimedTree.toGeneTreeData (S.geneTree ω)) quartetABCD
          have h2 := delta_le_one (TimedTree.toGeneTreeData (S.geneTree ω)) quartetACBD
          have h3 := delta_nonneg (TimedTree.toGeneTreeData (S.geneTree ω)) quartetABCD
          have h4 := delta_nonneg (TimedTree.toGeneTreeData (S.geneTree ω)) quartetACBD
          simp only
          nlinarith
      _ = 1 := by simp
  have hsq : naiveMean lam S.L S.f ^ 2 ≤ (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) ^ 2 :=
    pow_le_pow_left₀ hNM0 hmean 2
  have hc : 0 ≤ ε ^ 2 / lam ^ 2 := by positivity
  rw [S.variance_variableX hS hρ, naive_variance S hS hlam.le, hSM]
  nlinarith

end Identities

/-! ### The bounds that Proposition 3 rests on -/

/-- `R(λ) = (2/3)(1+6λ)/((1+4λ)²(1+2λ))`: the variance at which the naive mean `f/(1+2λ)` gives
the constant of Proposition 3. -/
def prop3R (lam : ℝ) : ℝ := 2 / 3 * (1 + 6 * lam) / ((1 + 4 * lam) ^ 2 * (1 + 2 * lam))

theorem prop3R_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < prop3R lam := by
  unfold prop3R; positivity

/-- `R(λ) - 2/((1+4λ)(3+4λ)) = 8λ/(3(1+4λ)²(1+2λ)(3+4λ))`. -/
theorem prop3R_sub_naiveVarLimit {lam : ℝ} (hlam : 0 ≤ lam) :
    prop3R lam - naiveVarLimit lam =
      8 * lam / (3 * (1 + 4 * lam) ^ 2 * (1 + 2 * lam) * (3 + 4 * lam)) := by
  unfold prop3R naiveVarLimit
  have : 0 < 1 + 2 * lam := by linarith
  have : 0 < 1 + 4 * lam := by linarith
  have : 0 < 3 + 4 * lam := by linarith
  field_simp
  ring

/-- The constant of Proposition 3 is `(1/(1+2λ))/sqrt(R(λ))`. -/
theorem prop3Const_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    prop3Const lam = 1 / (1 + 2 * lam) / sqrt (prop3R lam) := by
  have ha : 0 < 1 + 2 * lam := by linarith
  have hb : 0 < 1 + 4 * lam := by linarith
  have hu : 1 - 4 * lam ^ 2 / (1 + 4 * lam) ^ 2 =
      (1 + 2 * lam) * (1 + 6 * lam) / (1 + 4 * lam) ^ 2 := by
    field_simp; ring
  have hR := prop3R_pos hlam
  unfold prop3Const
  rw [hu, show 1 / (1 + 2 * lam) = sqrt ((1 / (1 + 2 * lam)) ^ 2) from
    (sqrt_sq (by positivity)).symm, ← sqrt_div' _ hR.le, ← sqrt_div' _ (by positivity)]
  congr 1
  unfold prop3R
  field_simp

/-- **The polynomial inequality of Proposition 3**: with the proof's `ε`,
`ε²/λ² ≤ e^{-2λL}(R(λ) - 2/((1+4λ)(3+4λ)))`; the left side is at least twenty times smaller. -/
theorem proofEps_sq_div_le {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) :
    proofEps lam L ^ 2 / lam ^ 2 ≤
      exp (-lam * L) ^ 2 * (prop3R lam - naiveVarLimit lam) := by
  rcases hlam.eq_or_lt with rfl | hlam
  · simp [prop3R, naiveVarLimit]
  set a := 1 + 2 * lam with ha_def
  have ha : 1 ≤ a := by rw [ha_def]; linarith
  have ha0 : 0 < a := by linarith
  set g := prop3G lam with hg_def
  have hg0 : 0 ≤ g := by rw [hg_def]; unfold prop3G; positivity
  have hC : 16 * a ≤ prop3C lam L := by
    unfold prop3C; rw [ha_def]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 + 32 * lam +
      32 * lam ^ 2) hL]
  have hC0 : 0 < prop3C lam L := by linarith
  have heps : proofEps lam L ^ 2 = exp (-lam * L) ^ 2 * (g ^ 3 / prop3C lam L ^ 2) := by
    unfold proofEps
    rw [← hg_def]
    have : (g * sqrt g) ^ 2 = g ^ 3 := by
      rw [mul_pow, sq_sqrt hg0]; ring
    rw [div_mul_eq_mul_div, div_pow, mul_pow, this]
    ring
  rw [heps, mul_div_assoc, prop3R_sub_naiveVarLimit hlam.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hgl : g ^ 3 = 8000 * lam ^ 3 * (1 + lam) ^ 3 / (729 * a ^ 6) := by
    rw [hg_def]; unfold prop3G; rw [← ha_def]; field_simp; ring
  calc g ^ 3 / prop3C lam L ^ 2 / lam ^ 2 ≤ g ^ 3 / (16 * a) ^ 2 / lam ^ 2 := by
        gcongr
    _ = 8000 * lam * (1 + lam) ^ 3 / (729 * 256 * a ^ 8) := by
        rw [hgl]; field_simp; ring
    _ ≤ 8 * lam / (3 * (1 + 4 * lam) ^ 2 * a * (3 + 4 * lam)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 1 + lam ≤ a := by rw [ha_def]; linarith
        have h2 : 1 + 4 * lam ≤ 2 * a := by rw [ha_def]; linarith
        have h3 : 3 + 4 * lam ≤ 3 * a := by rw [ha_def]; linarith
        have key : 8000 * (1 + lam) ^ 3 * (3 * (1 + 4 * lam) ^ 2 * a * (3 + 4 * lam)) ≤
            8 * (729 * 256 * a ^ 8) := by
          calc 8000 * (1 + lam) ^ 3 * (3 * (1 + 4 * lam) ^ 2 * a * (3 + 4 * lam))
              ≤ 8000 * a ^ 3 * (3 * (2 * a) ^ 2 * a * (3 * a)) := by gcongr
            _ = 288000 * a ^ 7 := by ring
            _ ≤ 288000 * a ^ 8 := by
                have : a ^ 7 ≤ a ^ 8 := pow_le_pow_right₀ ha (by norm_num)
                linarith
            _ ≤ 8 * (729 * 256 * a ^ 8) := by nlinarith [pow_pos ha0 8]
        nlinarith [mul_le_mul_of_nonneg_left key hlam.le]

section Bounds

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {ρ : Ω' → RateField} {lam ε : ℝ}

/-- The length weight of the naive model with multiplier `0` is `δ`. -/
theorem naiveWeight_zero (S : QuartetSpeciesTree) (ω : Sources) (q : QuartetTree (Fin 4)) :
    (S.naiveGeneTree 0 ω).weightLength q = (TimedTree.toGeneTreeData (S.geneTree ω)).delta q := by
  rw [S.naiveWeight_eq]; simp

/-- `E[X_G] ≤ 1 - e^{-f}` under the variable-rate model: `E[X_G] = E[F w]` with `F` the shallow
scenarios, and `w ≤ δ`. -/
theorem integral_variableX_le (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hρ : IsRateLaw ν ρ lam ε) :
    ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) ≤ naiveMean 0 S.L S.f := by
  obtain ⟨f, y₀, la, lb, lc, ld, hcat⟩ | ⟨x₀, y₀, la, lb, lc, ld, hbal⟩ :
      (∃ f y₀ la lb lc ld, S = .caterpillar f y₀ la lb lc ld) ∨
        ∃ x₀ y₀ la lb lc ld, S = .balanced x₀ y₀ la lb lc ld := by
    cases S
    · exact Or.inl ⟨_, _, _, _, _, _, rfl⟩
    · exact Or.inr ⟨_, _, _, _, _, _, rfl⟩
  · rw [(eq11_eq12_variable S hcat hS hρ).1, ← naive_mean S hS le_rfl, eq11 S hcat hS le_rfl]
    simp_rw [naiveW, naiveWeight_zero]
    exact S.integral_mul_variableWeight_le_delta hS hρ quartetABCD
      (S.measurable_scenarioIndicator 1) (S.scenarioIndicator_nonneg 1)
      (S.scenarioIndicator_le_one 1)
  · rw [(eq13_eq14_variable S hbal hS hρ).1, ← naive_mean S hS le_rfl, eq13 S hbal hS le_rfl]
    simp_rw [naiveW, naiveWeight_zero]
    exact S.integral_mul_variableWeight_le_delta hS hρ quartetABCD
      (F := fun ω => S.scenarioIndicator 1 ω + S.scenarioIndicator 2 ω)
      ((S.measurable_scenarioIndicator 1).add (S.measurable_scenarioIndicator 2))
      (fun ω => add_nonneg (S.scenarioIndicator_nonneg 1 ω) (S.scenarioIndicator_nonneg 2 ω))
      (fun ω => by linarith [S.scenarioIndicator_add ω, S.scenarioIndicator_nonneg 3 ω])

/-- `E[X_G²] = E[w_G(ab|cd)²] + E[w_G(ac|bd)²]` under the naive model. -/
theorem naiveSecondMoment_eq (S : QuartetSpeciesTree) (hS : S.IsValid) (hlam : 0 ≤ lam) :
    naiveSecondMoment lam S.L S.f =
      ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetABCD ^ 2 ∂sourcesLaw +
        ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2 ∂sourcesLaw := by
  have hF : Measurable fun _ : Sources => (1 : ℝ) := measurable_const
  have hn1 := S.integrable_mul_naiveWeight_pow hS hlam quartetABCD hF (fun _ => zero_le_one)
    (fun _ => le_rfl) 2
  have hn2 := S.integrable_mul_naiveWeight_pow hS hlam quartetACBD hF (fun _ => zero_le_one)
    (fun _ => le_rfl) 2
  simp only [one_mul] at hn1 hn2
  rw [← naive_second_moment S hS hlam, ← integral_add hn1 hn2]
  congr 1
  funext ω
  exact S.naiveX_sq hS lam ω

/-- `Var[X_G] ≥ E_naive[X_G²] - E[X_G]²` under the variable-rate model (Jensen). -/
theorem variance_variableX_ge (S : QuartetSpeciesTree) (hS : S.IsValid) (hlam : 0 ≤ lam)
    (hρ : IsRateLaw ν ρ lam ε) :
    naiveSecondMoment lam S.L S.f - (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) ^ 2 ≤
      variance (S.variableX ρ) (sourcesLaw.prod ν) := by
  have hF : Measurable fun _ : Sources => (1 : ℝ) := measurable_const
  have hab := S.integral_mul_naiveWeight_sq_le hS hρ hlam quartetABCD hF
    (fun _ => zero_le_one) (fun _ => le_rfl)
  have hac := S.integral_mul_naiveWeight_sq_le hS hρ hlam quartetACBD hF
    (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_mul] at hab hac
  rw [S.variance_variableX hS hρ, naiveSecondMoment_eq S hS hlam]
  linarith

/-- `Var[X_G] ≤ Var_naive[X_G] + ε²/λ²` under the variable-rate model, for `λ ≥ 0` (for `λ = 0`
the last term is `0`: the weights are at most `δ`, the naive weights with multiplier `0`). -/
theorem variance_variableX_le (S : QuartetSpeciesTree) (hS : S.IsValid) (hlam : 0 ≤ lam)
    (hρ : IsRateLaw ν ρ lam ε) :
    variance (S.variableX ρ) (sourcesLaw.prod ν) ≤
      variance (S.naiveX lam) sourcesLaw + ε ^ 2 / lam ^ 2 := by
  rcases hlam.eq_or_lt with rfl | hlam
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, add_zero]
    have hF : Measurable fun _ : Sources => (1 : ℝ) := measurable_const
    have hf0 : 0 ≤ S.f := by
      cases S <;> simp only [IsValid, QuartetSpeciesTree.f] at hS ⊢ <;> linarith
    have hNM0 : 0 ≤ naiveMean 0 S.L S.f := by
      rw [naiveMean_eq]; exact mul_nonneg (exp_pos _).le (naiveMeanCore_nonneg le_rfl hf0)
    have hmean := prop3_mean_ge S hS le_rfl hρ
    have hsq : naiveMean 0 S.L S.f ^ 2 ≤ (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) ^ 2 :=
      pow_le_pow_left₀ hNM0 hmean 2
    -- the squared weights are at most `δ`
    have hw : ∀ q : QuartetTree (Fin 4),
        ∫ p, (S.variableGeneTree ρ p).weightLength q ^ 2 ∂(sourcesLaw.prod ν) ≤
          ∫ ω, (S.naiveGeneTree 0 ω).weightLength q ^ 2 ∂sourcesLaw := by
      intro q
      have hint := S.integrable_variableWeight_pow hS hρ q 2
      have hn := S.integrable_mul_naiveWeight_pow hS le_rfl q hF (fun _ => zero_le_one)
        (fun _ => le_rfl) 2
      simp only [one_mul] at hn
      have hn' : Integrable (fun p : Sources × Ω' => (S.naiveGeneTree 0 p.1).weightLength q ^ 2)
          (sourcesLaw.prod ν) := hn.comp_fst ν
      calc _ ≤ ∫ p, (S.naiveGeneTree 0 p.1).weightLength q ^ 2 ∂(sourcesLaw.prod ν) := by
            refine integral_mono_ae hint hn' ?_
            filter_upwards [S.ae_variableWeight_bounds hS hρ q] with p hp
            rw [naiveWeight_zero]
            exact pow_le_pow_left₀ hp.1 hp.2 2
        _ = _ := by rw [integral_prod _ hn']; simp
    rw [S.variance_variableX hS hρ, naive_variance S hS le_rfl, naiveSecondMoment_eq S hS le_rfl]
    linarith [hw quartetABCD, hw quartetACBD]
  · exact prop3_variance_le S hS hlam hρ

end Bounds

/-! ### Proposition 3 -/

/-- **Proposition 3** (`prop:3`), with the proof's `ε`. Under the variable-rate model with mean
multiplier `λ ≥ 0`, for random rate fields whose multipliers have mean `λ` and variance at most
`ε²`, `ε = (e^{-λL}/C)(20(λ+λ²)/(9(1+2λ)²))^{3/2}` (`proofEps`, the `ε` of the proof):

* `Var[X_G] = Θ_f(1)`: there are constants `0 < c₁ ≤ c₂` with `c₁ ≤ Var[X_G] ≤ c₂` for every
  species tree with `L(S) = L` and `f` small enough, and every such law;
* `E[X_G]/sqrt(Var[X_G]) ≥ sqrt(3/2)(1 - 4λ²/(1+4λ)²)^{-1/2} f + O(f²)` (`prop3Const`), uniformly
  over these species trees and laws.

The printed `ε² = (e^{-λL}/C)(…)³` makes the statement false (`prop3_printed_false`, E8).
Departure from the paper: the variance is bounded by `prop3_variance_le`,
`Var[X_G] ≤ Var_naive[X_G] + ε²/λ²`, in place of the paper's bound through comonotone quantiles and
Chebyshev's inequality (pp. 38-42), whose last steps are wrong and do not reach the constant for
small `λ` (E8). The bound on the mean is the paper's (Jensen's inequality). -/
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
  set a := 1 + 2 * lam with ha_def
  set b := 1 + 4 * lam with hb_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hb : 1 ≤ b := by rw [hb_def]; linarith
  set v₀ := naiveVarLimit lam with hv₀_def
  set R := prop3R lam with hR_def
  set E := exp (-lam * L) with hE_def
  have hv₀ : 0 < v₀ := naiveVarLimit_pos hlam
  have hR : 0 < R := prop3R_pos hlam
  have hRv : v₀ ≤ R := by
    have := prop3R_sub_naiveVarLimit hlam
    have : 0 ≤ 8 * lam / (3 * (1 + 4 * lam) ^ 2 * (1 + 2 * lam) * (3 + 4 * lam)) := by
      positivity
    linarith
  have hE : 0 < E := exp_pos _
  set f₀ := min (min 1 (R / 6)) (min (1 / (4 * b)) (E * sqrt v₀ / 2)) with hf₀_def
  have hf₀ : 0 < f₀ := by
    have : 0 < sqrt v₀ := sqrt_pos.2 hv₀
    positivity
  -- the bounds on the mean and the variance, for `0 < f < f₀`
  have key : ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → RateField), IsRateLaw ν ρ lam (proofEps lam L) →
          naiveMean lam L S.f ≤ ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) ∧
          E ^ 2 * (v₀ / 2) ≤ variance (S.variableX ρ) (sourcesLaw.prod ν) ∧
          variance (S.variableX ρ) (sourcesLaw.prod ν) ≤ E ^ 2 * (R + 3 * S.f) := by
    intro S hS hSL hf hff Ω' _ ν _ ρ hρ
    have hf1 : S.f ≤ 1 := (hff.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    have hfb : S.f ≤ 1 / (4 * b) :=
      (hff.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hfE : S.f ≤ E * sqrt v₀ / 2 :=
      (hff.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    have hmean := prop3_mean_ge S hS hlam hρ
    rw [hSL] at hmean
    refine ⟨hmean, ?_, ?_⟩
    · -- lower bound: `Var ≥ E_naive[X²] - E[X]² ≥ E² v₀ (1 - bf) - f²`
      have h1 := variance_variableX_ge S hS hlam hρ
      have h2 := integral_variableX_le S hS hρ
      have hNM0 : 0 ≤ naiveMean lam L S.f := by
        rw [naiveMean_eq]; exact mul_nonneg hE.le (naiveMeanCore_nonneg hlam hf.le)
      have h3 : naiveMean 0 S.L S.f ≤ S.f := by
        unfold naiveMean; simp only [neg_zero, zero_mul, exp_zero, one_mul, mul_zero,
          add_zero, one_pow, div_one]
        have := one_sub_exp_neg_le S.f
        simpa using this
      have hX0 : 0 ≤ ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) := hNM0.trans hmean
      have hXf : (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) ^ 2 ≤ S.f ^ 2 :=
        pow_le_pow_left₀ hX0 (h2.trans h3) 2
      have hSM : E ^ 2 * (v₀ * (3 / 4)) ≤ naiveSecondMoment lam S.L S.f := by
        unfold naiveSecondMoment
        rw [hSL]
        have he : exp (-2 * lam * L) = E ^ 2 := by
          rw [hE_def, ← exp_natCast_mul]; ring_nf
        rw [he]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hx : 1 - b * S.f ≤ exp (-(1 + 4 * lam) * S.f) := by
          have := add_one_le_exp (-(1 + 4 * lam) * S.f)
          rw [hb_def]; linarith
        have hbf : b * S.f ≤ 1 / 4 := by
          rw [le_div_iff₀ (by positivity)] at hfb; linarith
        have hexp0 : exp (-(1 + 4 * lam) * S.f) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
        have hA : 0 ≤ (1 - exp (-(1 + 4 * lam) * S.f)) / (1 + 4 * lam) ^ 2 := by
          have : 0 ≤ 1 - exp (-(1 + 4 * lam) * S.f) := by linarith
          positivity
        have hB : v₀ * (3 / 4) ≤ 2 * exp (-(1 + 4 * lam) * S.f) / ((1 + 4 * lam) *
            (3 + 4 * lam)) := by
          rw [hv₀_def]; unfold naiveVarLimit
          rw [mul_comm, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
          linarith
        linarith
      have hf2 : S.f ^ 2 ≤ E ^ 2 * (v₀ / 4) := by
        have : S.f ^ 2 ≤ (E * sqrt v₀ / 2) ^ 2 := pow_le_pow_left₀ hf.le hfE 2
        rw [div_pow, mul_pow, sq_sqrt hv₀.le] at this
        linarith
      nlinarith
    · -- upper bound: `Var ≤ Var_naive + ε²/λ² ≤ E² (R + 3f)`
      have h1 := variance_variableX_le S hS hlam hρ
      have h2 := proofEps_sq_div_le hlam hL
      rw [naive_variance S hS hlam, naiveSecondMoment_sub_eq, hSL] at h1
      have h3 := (abs_le.1 (abs_naiveVarCore_sub_le hlam hf.le hf1)).2
      have : E ^ 2 * naiveVarCore lam S.f ≤ E ^ 2 * (v₀ + 3 * S.f) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
  refine ⟨⟨E ^ 2 * (v₀ / 2), by positivity, E ^ 2 * (R + 3), by positivity, f₀, hf₀,
      fun S hS hSL hf hff Ω' _ ν _ ρ hρ => ?_⟩, ?_⟩
  · obtain ⟨-, h1, h2⟩ := key S hS hSL hf hff Ω' ν ρ hρ
    have hf1 : S.f ≤ 1 := (hff.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    refine ⟨h1, h2.trans ?_⟩
    gcongr
    linarith
  · refine ⟨(1 / 2 + 1 / a * 3 / R) / sqrt (R / 2), by positivity, f₀, hf₀,
      fun S hS hSL hf hff Ω' _ ν _ ρ hρ => ?_⟩
    obtain ⟨h0, h1, h2⟩ := key S hS hSL hf hff Ω' ν ρ hρ
    have hfR : S.f ≤ R / 6 := (hff.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hV : 0 < variance (S.variableX ρ) (sourcesLaw.prod ν) := lt_of_lt_of_le
      (by positivity) h1
    have hNM : naiveMean lam L S.f = E * naiveMeanCore lam S.f := naiveMean_eq _ _ _
    have hcore0 := naiveMeanCore_nonneg hlam hf.le
    -- `E[X]/sqrt(Var) ≥ core/sqrt(R + 3f)`
    have hratio : naiveMeanCore lam S.f / sqrt (R + 3 * S.f) ≤
        standardizedMean (S.variableX ρ) (sourcesLaw.prod ν) := by
      unfold standardizedMean
      have hsV : sqrt (variance (S.variableX ρ) (sourcesLaw.prod ν)) ≤
          E * sqrt (R + 3 * S.f) := by
        rw [← sqrt_sq hE.le, ← sqrt_mul (by positivity)]
        exact sqrt_le_sqrt h2
      have hpos : 0 < sqrt (variance (S.variableX ρ) (sourcesLaw.prod ν)) := sqrt_pos.2 hV
      calc naiveMeanCore lam S.f / sqrt (R + 3 * S.f)
          = E * naiveMeanCore lam S.f / (E * sqrt (R + 3 * S.f)) := by
            rw [mul_div_mul_left _ _ hE.ne']
        _ ≤ (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) / (E * sqrt (R + 3 * S.f)) := by
            gcongr
            rw [← hNM]; exact h0
        _ ≤ (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) /
              sqrt (variance (S.variableX ρ) (sourcesLaw.prod ν)) := by
            have : 0 ≤ ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) := by
              rw [hNM] at h0; exact (mul_nonneg hE.le hcore0).trans h0
            gcongr
    have hest := abs_div_sqrt_sub_le (m := naiveMeanCore lam S.f) (v := R + 3 * S.f)
      (v₀ := R) (α := 1 / a) (A := 1 / 2) (B := 3) hR (by positivity) hf.le (by norm_num)
      (abs_naiveMeanCore_sub_le hlam hf.le) (by simp [abs_of_nonneg hf.le]) (by linarith)
    rw [← prop3Const_eq hlam] at hest
    have := (abs_le.1 hest).1
    linarith

/-- **Proposition 3** (`prop:3`) for the paper's segment model, with the proof's `ε`: the
multipliers `Λ D n` of the segments of the species tree's branches (cut at the heights `cuts D`)
are jointly drawn from any law under which each has mean `λ` and variance at most `ε²`. Departure
from the paper: as in `prop3`, the variance is bounded by `prop3_variance_le`. -/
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
  obtain ⟨⟨c₁, hc₁, c₂, hc₂, f₀, hf₀, h1⟩, ⟨C, hC, f₁, hf₁, h2⟩⟩ := prop3.{u} hlam hL
  exact ⟨⟨c₁, hc₁, c₂, hc₂, f₀, hf₀, fun S hS hSL hf hff Ω' _ ν _ cuts Λ hΛ =>
      h1 S hS hSL hf hff Ω' ν _ (hΛ.isRateLaw cuts)⟩,
    ⟨C, hC, f₁, hf₁, fun S hS hSL hf hff Ω' _ ν _ cuts Λ hΛ =>
      h2 S hS hSL hf hff Ω' ν _ (hΛ.isRateLaw cuts)⟩⟩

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

/-- `q ≥ 0`. -/
theorem twoPointQ_nonneg (lam ε : ℝ) : 0 ≤ twoPointQ lam ε := by
  unfold twoPointQ; positivity

/-- `q < 1` when `λ > 0`. -/
theorem twoPointQ_lt_one {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) : twoPointQ lam ε < 1 := by
  unfold twoPointQ; rw [div_lt_one (by positivity)]; nlinarith

/-- `1 - q = λ²/(λ² + ε²)`. -/
theorem one_sub_twoPointQ {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    1 - twoPointQ lam ε = lam ^ 2 / (lam ^ 2 + ε ^ 2) := by
  unfold twoPointQ; field_simp; ring

/-- The two-point multiplier is a probability law. -/
theorem isProbabilityMeasure_twoPointMultiplier {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    IsProbabilityMeasure (twoPointMultiplier lam ε) := by
  constructor
  have h0 := twoPointQ_nonneg lam ε
  have h1 := twoPointQ_lt_one hlam ε
  simp only [twoPointMultiplier, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ]
  rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.coe_add, ← Real.toNNReal_add h0 (by linarith)]
  simp

/-- The rate field of a single multiplier `m` shared by all the segments: the segment model with
no cuts. -/
def globalRate (m : ℝ) : RateField := segmentRate (fun _ => ∅) fun _ _ => m

/-- The integral of a function against the law of the two-point multiplier. -/
theorem integral_twoPointMultiplier {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) (g : ℝ → ℝ) :
    ∫ m, g m ∂twoPointMultiplier lam ε =
      twoPointQ lam ε * g 0 + (1 - twoPointQ lam ε) * g (lam / (1 - twoPointQ lam ε)) := by
  have h0 := twoPointQ_nonneg lam ε
  have h1 := twoPointQ_lt_one hlam ε
  unfold twoPointMultiplier
  rw [integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
    Real.coe_toNNReal _ h0, Real.coe_toNNReal _ (by linarith)]
  · exact (integrable_dirac (by simp)).smul_measure_nnreal
  · exact (integrable_dirac (by simp)).smul_measure_nnreal


/-- The two-point multiplier satisfies the assumptions of the segment model, as one multiplier
shared by all the segments: it is nonnegative, of mean `λ` and of variance `ε²`. -/
theorem isSegmentLaw_twoPointMultiplier {lam : ℝ} (hlam : 0 < lam) (ε : ℝ) :
    IsSegmentLaw (twoPointMultiplier lam ε) (fun m _ _ => m) lam ε := by
  have h0 := twoPointQ_nonneg lam ε
  have h1 := twoPointQ_lt_one hlam ε
  have := isProbabilityMeasure_twoPointMultiplier hlam ε
  have hc : 0 ≤ lam / (1 - twoPointQ lam ε) := div_nonneg hlam.le (by linarith)
  have hmem : MemLp (fun m : ℝ => m) 2 (twoPointMultiplier lam ε) := by
    unfold twoPointMultiplier
    exact ((memLp_dirac (by simp)).smul_measure_nnreal).add_measure
      (memLp_dirac (by simp)).smul_measure_nnreal
  have hmean : ∫ m, m ∂twoPointMultiplier lam ε = lam := by
    rw [integral_twoPointMultiplier hlam ε (fun m => m)]
    field_simp
    ring
  refine ⟨fun _ _ => measurable_id, fun _ _ => ?_, fun _ _ => hmem, fun _ _ => hmean, ?_⟩
  · unfold twoPointMultiplier
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (by simp [hc]) _⟩
  · intro _ _
    rw [variance_eq_sub hmem]
    have hsq : ∫ m, ((fun m : ℝ => m) ^ 2) m ∂twoPointMultiplier lam ε =
        lam ^ 2 / (1 - twoPointQ lam ε) := by
      rw [integral_twoPointMultiplier hlam ε]
      simp only [Pi.pow_apply]
      field_simp
      ring
    rw [hsq, hmean, one_sub_twoPointQ hlam]
    field_simp
    ring_nf
    rfl

/-- The single multiplier `m` shared by all the segments is the constant rate field `m`. -/
theorem globalRate_eq (m : ℝ) : globalRate m = fun _ _ => m := by
  funext D h; simp [globalRate, segmentRate]

/-- With a single multiplier `m` shared by all the segments, `X_G` is the naive `X_G` with
multiplier `m`. -/
theorem variableX_globalRate (S : QuartetSpeciesTree) (p : Sources × ℝ) :
    S.variableX globalRate p = S.naiveX p.2 p.1 := by
  have := S.variableGeneTree_const p.2 p
  unfold variableX naiveX
  rw [← this]
  simp only [variableGeneTree, globalRate_eq]

/-- **The counterexample to the printed Proposition 3, quantitatively** (`prop:3`, E8): with
`λ = 1`, `L = 10` and the two-point global multiplier at the printed `ε`, the ratio
`E[X_G]/sqrt(Var[X_G])` is at most `f/4` for every species tree with `L = 10` and `f` small enough
(its leading coefficient is `≈ 0.2143`), while the printed constant is `≈ 1.336` and the
constant of unweighted ASTRAL is `sqrt(3/2) ≈ 1.225`. -/
theorem prop3_counterexample :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = 10 → 0 < S.f → S.f < f₀ →
      standardizedMean (S.variableX globalRate)
          (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10)))) ≤ S.f / 4 := by
  refine ⟨1, one_pos, fun S hS hL hf hf1 => ?_⟩
  set ε := Real.sqrt (printedEpsSq 1 10) with hε
  set q := twoPointQ 1 ε with hq
  have hq0 : 0 ≤ q := twoPointQ_nonneg 1 ε
  have hq1 : q < 1 := twoPointQ_lt_one one_pos ε
  set c := 1 / (1 - q) with hc
  have hc1 : 1 ≤ c := by rw [hc, le_div_iff₀ (by linarith)]; linarith
  have hc0 : 0 ≤ c := by linarith
  set f := S.f with hfdef
  -- the moments of `X_G` against the two-point multiplier
  have hX0 := memLp_naiveX hS (le_refl 0)
  have hXc := memLp_naiveX hS hc0
  have hslice : ∀ m : ℝ, (fun ω => S.variableX globalRate (ω, m)) = S.naiveX m := by
    intro m; funext ω; exact variableX_globalRate S (ω, m)
  have hmem : MemLp (S.variableX globalRate)
      2 (sourcesLaw.prod (twoPointMultiplier 1 ε)) := by
    unfold twoPointMultiplier
    exact memLp_prod_two_dirac (by rw [hslice]; exact hX0) (by rw [hslice]; exact hXc)
  have hcoe : ((q.toNNReal : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  have hcoe' : (((1 - q).toNNReal : ℝ≥0) : ℝ) = 1 - q := Real.coe_toNNReal _ (by linarith)
  have hmean : ∫ p, S.variableX globalRate p ∂(sourcesLaw.prod (twoPointMultiplier 1 ε)) =
      q * naiveMean 0 10 f + (1 - q) * naiveMean c 10 f := by
    unfold twoPointMultiplier
    rw [integral_prod_two_dirac (by rw [hslice]; exact hX0.integrable one_le_two)
      (by rw [hslice]; exact hXc.integrable one_le_two), hslice, hslice, NNReal.smul_def,
      NNReal.smul_def, smul_eq_mul, smul_eq_mul, hcoe, hcoe', naive_mean S hS le_rfl,
      naive_mean S hS hc0, hL]
  have hsq : ∫ p, (S.variableX globalRate ^ 2) p ∂(sourcesLaw.prod (twoPointMultiplier 1 ε)) =
      q * naiveSecondMoment 0 10 f + (1 - q) * naiveSecondMoment c 10 f := by
    unfold twoPointMultiplier
    have hslice2 : ∀ m : ℝ, (fun ω => (S.variableX globalRate ^ 2) (ω, m)) =
        fun ω => S.naiveX m ω ^ 2 := by
      intro m; funext ω; simp [variableX_globalRate]
    rw [integral_prod_two_dirac (by rw [hslice2]; exact hX0.integrable_sq)
      (by rw [hslice2]; exact hXc.integrable_sq), hslice2, hslice2, NNReal.smul_def,
      NNReal.smul_def, smul_eq_mul, smul_eq_mul, hcoe, hcoe', naive_second_moment S hS le_rfl,
      naive_second_moment S hS hc0, hL]
  -- the numbers
  set E := exp (-10) with hE
  have hE0 : 0 < E := exp_pos _
  have hE1 : E ≤ 1 / 20000 := exp_neg_ten_le
  have heps : ε ^ 2 = E * (16000 / 99379467) := by
    rw [hε, sq_sqrt (by unfold printedEpsSq prop3C prop3G; positivity)]
    unfold printedEpsSq prop3C prop3G
    rw [hE]; norm_num; ring
  have hqE : q = E * (16000 / 99379467) / (1 + E * (16000 / 99379467)) := by
    rw [hq]; unfold twoPointQ; rw [heps]; ring
  -- bounds on the moments
  have hm0 : naiveMean 0 10 f ≤ f := by
    have := one_sub_exp_neg_le f
    unfold naiveMean; norm_num; linarith
  have hm0' : 0 ≤ naiveMean 0 10 f := (naiveMean_pos (L := 10) le_rfl hf).le
  have hmc : naiveMean c 10 f ≤ E * f / 3 := by
    rw [naiveMean_eq]
    have h1 : naiveMeanCore c f ≤ f / (1 + 2 * c) := by
      unfold naiveMeanCore
      have := one_sub_exp_neg_le ((1 + 2 * c) * f)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e : -(1 + 2 * c) * f = -((1 + 2 * c) * f) := by ring
      rw [e]; nlinarith
    have h2 : f / (1 + 2 * c) ≤ f / 3 := div_le_div_of_nonneg_left hf.le (by norm_num)
      (by linarith)
    have h3 : exp (-c * 10) ≤ E := exp_le_exp.2 (by linarith)
    have h4 : 0 ≤ naiveMeanCore c f := naiveMeanCore_nonneg hc0 hf.le
    calc exp (-c * 10) * naiveMeanCore c f ≤ E * (f / 3) := by
          gcongr; exact h1.trans h2
      _ = E * f / 3 := by ring
  have hmc' : 0 ≤ naiveMean c 10 f := (naiveMean_pos (L := 10) hc0 hf).le
  have hs0 : 2 / 3 ≤ naiveSecondMoment 0 10 f := by
    unfold naiveSecondMoment
    have : exp (-f) ≤ 1 := exp_le_one_iff.2 (by linarith)
    norm_num
    linarith
  have hsc : 0 ≤ naiveSecondMoment c 10 f := (naiveSecondMoment_pos hc0 hf.le).le
  set M := q + E / 3 with hM
  have hmean_le : q * naiveMean 0 10 f + (1 - q) * naiveMean c 10 f ≤ f * M := by
    have : (1 - q) * naiveMean c 10 f ≤ E * f / 3 := by
      calc (1 - q) * naiveMean c 10 f ≤ 1 * naiveMean c 10 f := by gcongr; linarith
        _ ≤ E * f / 3 := by rw [one_mul]; exact hmc
    nlinarith
  have hmean_ge : 0 ≤ q * naiveMean 0 10 f + (1 - q) * naiveMean c 10 f := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  have hsq_ge : 2 / 3 * q ≤ q * naiveSecondMoment 0 10 f + (1 - q) * naiveSecondMoment c 10 f := by
    have : 0 ≤ 1 - q := by linarith
    nlinarith
  -- the key numerical inequality `17 M² ≤ (2/3) q`
  have hkey : 17 * M ^ 2 ≤ 2 / 3 * q := by
    set K : ℝ := 16000 / 99379467 with hK
    set D := 1 + E * K with hD
    have hK0 : 0 < K := by rw [hK]; norm_num
    have hD1 : 1 ≤ D := by rw [hD]; nlinarith
    have hD2 : D ≤ 1 + K := by rw [hD]; nlinarith
    have hnum : 17 * (1 / 20000) * (K + (1 + K) / 3) ^ 2 ≤ 2 / 3 * K := by rw [hK]; norm_num
    have step1 : 17 * (E * K + E * D / 3) ^ 2 ≤ 2 / 3 * (E * K) * D := by
      have h1 : (K + D / 3) ^ 2 ≤ (K + (1 + K) / 3) ^ 2 := by
        gcongr
      calc 17 * (E * K + E * D / 3) ^ 2 = E * (17 * E * (K + D / 3) ^ 2) := by ring
        _ ≤ E * (17 * (1 / 20000) * (K + (1 + K) / 3) ^ 2) := by
          gcongr
        _ ≤ E * (2 / 3 * K) := by gcongr
        _ = 2 / 3 * (E * K) * 1 := by ring
        _ ≤ 2 / 3 * (E * K) * D := by gcongr
    have hMD : M = (E * K + E * D / 3) / D := by
      rw [hM, hqE]; field_simp
    have hqD : q = E * K / D := hqE
    have hD0 : 0 < D := by linarith
    have e1 : 17 * ((E * K + E * D / 3) / D) ^ 2 = 17 * (E * K + E * D / 3) ^ 2 / D ^ 2 := by
      field_simp
    have e2 : 2 / 3 * (E * K / D) = 2 / 3 * (E * K) * D / D ^ 2 := by
      field_simp
    rw [hMD, hqD, e1, e2]
    exact div_le_div_of_nonneg_right step1 (by positivity)
  have hMpos : 0 < M := by positivity
  -- conclusion
  have := isProbabilityMeasure_twoPointMultiplier one_pos ε
  unfold standardizedMean
  rw [variance_eq_sub hmem, hsq, hmean]
  set m := q * naiveMean 0 10 f + (1 - q) * naiveMean c 10 f
  set v := q * naiveSecondMoment 0 10 f + (1 - q) * naiveSecondMoment c 10 f
  have hv : 16 * M ^ 2 ≤ v - m ^ 2 := by
    have : m ^ 2 ≤ M ^ 2 := by
      have : m ≤ M := hmean_le.trans (by nlinarith)
      exact pow_le_pow_left₀ hmean_ge this 2
    linarith
  have hsv : 4 * M ≤ sqrt (v - m ^ 2) := by
    rw [le_sqrt (by positivity) (by nlinarith)]; nlinarith
  rw [div_le_iff₀ (by linarith)]
  calc m ≤ f * M := hmean_le
    _ = f / 4 * (4 * M) := by ring
    _ ≤ f / 4 * sqrt (v - m ^ 2) := by gcongr

/-- **Proposition 3 as printed is false** (`prop:3`, E8). Take `λ = 1`, `L = 10` and `ε` the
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
  refine ⟨isSegmentLaw_twoPointMultiplier one_pos _, fun S hS => ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨f₀, hf₀, h⟩ := prop3_counterexample
  have hs : 1 < Real.sqrt (3 / 2) := by rw [lt_sqrt zero_le_one]; norm_num
  set δ := prop3Const 1 - 1 / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith [(prop3Const_bounds one_pos).1]
  have hlim : Tendsto (fun f : ℝ => |C| * f) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun f : ℝ => |C| * f) (𝓝 0) (𝓝 (|C| * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ f in 𝓝[>] 0, |C| * f < δ := hlim.eventually (gt_mem_nhds hδ0)
  have hpos : ∀ᶠ f in 𝓝[>] (0 : ℝ), 0 < f ∧ f < f₀ := Ioo_mem_nhdsGT hf₀
  obtain ⟨f, hCf, hsf, hf0, hff⟩ := (hC.and (hsmall.and hpos)).exists
  obtain ⟨hSv, hSf, hSL⟩ := hS f hf0
  have h2 := h (S f) hSv hSL (by rw [hSf]; exact hf0) (by rw [hSf]; exact hff)
  rw [hSf] at h2
  have h3 : δ * f ≤ |C| * f ^ 2 := by
    have := le_abs_self C
    nlinarith [sq_nonneg f]
  have : δ ≤ |C| * f := by
    rw [pow_two, ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 hf0
  linarith


end Wastral
