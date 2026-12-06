module

public import Wastral.Length.Moments

/-!
# Proposition 2: the naive model

Zhang, Mirarab 2022, Proposition 2 ("Weighting by length", "Naive Model"), proved in the
Supplementary Material, pp. 31-35.

The printed statement: for a true quartet species tree `S*` with topology `ab|cd` and input gene
trees generated under the naive model with any multiplier `λ`, with `f` the distance between the
anchors of `S*`, as `f → 0`, given `k = Θ(f^{-2})` gene trees, `Var[X_G] = Θ_f(1)` and
`E[X_G]/sqrt(Var[X_G]) = (1+4λ)/(1+2λ) sqrt(3/2) f + O(f²)`.

The printed constant is false for every `λ > 0` (`prop2_printed_false`). The proof computes
`E[X_G] = e^{-λL} f/(1+2λ) + O(f²)` and `Var[X_G] = 2e^{-2λL}/((1+4λ)(3+4λ)) + O(f)` and concludes
with the constant `sqrt(1 + (4λ+4λ²)/(3(1+2λ)²)) sqrt(3/2) = sqrt((1+4λ)(3+4λ)/2)/(1+2λ)`
(`prop2Const`), which is the correct one (`prop2`). The two agree only at `λ = 0`.

The number `k = Θ(f^{-2})` of gene trees plays no role in the statement about one gene; it is the
regime of Theorem 2. The statements here hold uniformly over the shapes, the root positions and
the terminal lengths (the ratio depends on `λ` and `f` only, the variance on `λ`, `L` and `f`
only).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace Wastral

open QuartetSpeciesTree

/-- The constant of Proposition 2 that the proof computes:
`sqrt(1 + (4λ + 4λ²)/(3(1+2λ)²)) sqrt(3/2)`, equal to `sqrt((1+4λ)(3+4λ)/2)/(1+2λ)`. -/
def prop2Const (lam : ℝ) : ℝ :=
  Real.sqrt (1 + (4 * lam + 4 * lam ^ 2) / (3 * (1 + 2 * lam) ^ 2)) * Real.sqrt (3 / 2)

/-- The constant of Proposition 2 as printed: `(1+4λ)/(1+2λ) sqrt(3/2)`. -/
def prop2PrintedConst (lam : ℝ) : ℝ := (1 + 4 * lam) / (1 + 2 * lam) * Real.sqrt (3 / 2)

/-- **Proposition 2** (`prop:2`), corrected. Under the naive model with multiplier `λ ≥ 0`:

* `Var[X_G] = Θ_f(1)`: for every `L ≥ 0` there are constants `0 < c₁ ≤ c₂` such that
  `c₁ ≤ Var[X_G] ≤ c₂` for every species tree with `L(S) = L` and `f` small enough;
* `E[X_G]/sqrt(Var[X_G]) = c(λ) f + O(f²)` as `f → 0`, with
  `c(λ) = sqrt(1 + (4λ+4λ²)/(3(1+2λ)²)) sqrt(3/2)` (`prop2Const`), uniformly over the species
  trees.

The printed constant `(1+4λ)/(1+2λ) sqrt(3/2)` is false for `λ > 0` (`prop2_printed_false`);
`c(λ)` is the value the proof computes (the last display of the proof, p. 35). -/
theorem prop2 {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ L, 0 ≤ L → ∃ c₁ > 0, ∃ c₂ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid →
      S.L = L → 0 < S.f → S.f < f₀ →
        c₁ ≤ variance (S.naiveX lam) sourcesLaw ∧ variance (S.naiveX lam) sourcesLaw ≤ c₂) ∧
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → 0 < S.f → S.f < f₀ →
      |standardizedMean (S.naiveX lam) sourcesLaw - prop2Const lam * S.f| ≤ C * S.f ^ 2 := by
  sorry

/-- **Proposition 2 as printed is false** (`prop:2`, E1). For every `λ > 0` and every family of
species trees `S f` with internal branch of length `f`, the printed asymptotics
`E[X_G]/sqrt(Var[X_G]) = (1+4λ)/(1+2λ) sqrt(3/2) f + O(f²)` fail as `f → 0⁺`. -/
theorem prop2_printed_false {lam : ℝ} (hlam : 0 < lam) (S : ℝ → QuartetSpeciesTree)
    (hS : ∀ f, 0 < f → (S f).IsValid ∧ (S f).f = f) :
    ¬ ∃ C, ∀ᶠ f in 𝓝[>] 0,
      |standardizedMean ((S f).naiveX lam) sourcesLaw - prop2PrintedConst lam * f| ≤ C * f ^ 2 := by
  sorry

/-- The corrected constant differs from the printed one for every `λ > 0`, and is larger than the
constant `sqrt(3/2)` of unweighted ASTRAL (equation (16)). -/
theorem prop2Const_lt_printed {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (3 / 2) < prop2Const lam ∧ prop2Const lam < prop2PrintedConst lam := by
  sorry

end Wastral
