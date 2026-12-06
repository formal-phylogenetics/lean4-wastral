module

public import Wastral.Length.Proposition3
public import Wastral.External.BerryEsseen.Statement

/-!
# Theorem 2: weighting by length needs fewer gene trees

Zhang, Mirarab 2022, Theorem 2 ("Weighting by length"), proved in the Supplementary Material,
pp. 42-43.

The printed statement: under the conditions of Proposition 2 or Proposition 3,
`P(∑_{G∈𝒢} w_G(ab|cd) ≤ ∑_{G∈𝒢} w_G(ac|bd)) ≤ P(∑_{G∈𝒢} δ_G(ab|cd) ≤ ∑_{G∈𝒢} δ_G(ac|bd))`.
The conditions include `f → 0` with `k = Θ(f^{-2})` gene trees, and the proof is asymptotic (the
Berry-Esseen theorem, `External.BerryEsseen.berryEsseen`, with errors `O(f)`), so the statement
read here is: for all `0 < c₁`, `c₂`, for `f` small enough and every `k` with
`c₁/f² ≤ k ≤ c₂/f²`, the inequality holds. Gene trees are independent and identically distributed
(`probLengthWrong`, `probDeltaWrong`: the product law over `Fin k`); the length weights are those
of the input gene tree `G`, whose topology is that of the true gene tree.

* `theorem2_naive`: under the naive model (the conditions of Proposition 2), for every `λ ≥ 0`;
  `theorem2_naive_gap`: for `λ > 0` the difference of the two probabilities is at least a positive
  constant (`length:gap`: the gap is `Θ(1)`).
* `theorem2_variable`, `theorem2_segment`: under the variable-rate model with the `ε` of the proof
  of Proposition 3 (`proofEps`); `theorem2_variable_gap`.
* `theorem2_printed_false`: under the printed conditions of Proposition 3 the theorem fails (the
  counterexample of `prop3_printed_false`): the weighted probability is strictly larger, for all
  small `f` and `1/f² ≤ k ≤ 2/f²`.

The proof's equation (15) has a wrong sign and quotes the constant of Proposition 3 for the naive
model; with the constants of `prop2` and `prop3`, both larger than the `sqrt(3/2)` of equation
(16) when `λ > 0`, the argument goes through (E3).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace Wastral

open QuartetSpeciesTree

universe u

/-- **Theorem 2** (`thm:2`) under the conditions of Proposition 2 (the naive model with multiplier
`λ ≥ 0`). For every `c₁ > 0` and `c₂`, there is `f₀ > 0` such that for every species tree with
`L(S) = L` and `0 < f < f₀`, and every number `k` of independent gene trees with
`c₁/f² ≤ k ≤ c₂/f²`, `P(∑ w_G(ab|cd) ≤ ∑ w_G(ac|bd)) ≤ P(∑ δ_G(ab|cd) ≤ ∑ δ_G(ac|bd))`. -/
theorem theorem2_naive {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
        probLengthWrong sourcesLaw (S.naiveGeneTree lam) k ≤
          probDeltaWrong sourcesLaw (S.naiveGeneTree lam) k := by
  sorry

/-- **Theorem 2** (`thm:2`, `length:gap`) under the naive model, the gap: for `λ > 0` and
`0 < c₁ ≤ c₂`, the probability that weighting by length fails to rank `ab|cd` above `ac|bd` is
smaller than for unweighted ASTRAL by at least a constant `δ > 0`, for `f` small enough and
`c₁/f² ≤ k ≤ c₂/f²` (the proof's `Φ(-sqrt(3/2) f sqrt k) - Φ(-c f sqrt k) = Θ(1)`). -/
theorem theorem2_naive_gap {lam L c₁ c₂ : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) :
    ∃ δ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
        probLengthWrong sourcesLaw (S.naiveGeneTree lam) k + δ ≤
          probDeltaWrong sourcesLaw (S.naiveGeneTree lam) k := by
  sorry

/-- **Theorem 2** (`thm:2`) under the conditions of Proposition 3, with the proof's `ε`
(`proofEps`): the variable-rate model with any random rate field whose multipliers have mean
`λ ≥ 0` and variance at most `ε²`, drawn independently for each gene. The printed `ε` makes the
theorem false (`theorem2_printed_false`). -/
theorem theorem2_variable {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → RateField), IsRateLaw ν ρ lam (proofEps lam L) →
        ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
          probLengthWrong (sourcesLaw.prod ν) (S.variableGeneTree ρ) k ≤
            probDeltaWrong (sourcesLaw.prod ν) (S.variableGeneTree ρ) k := by
  sorry

/-- **Theorem 2** (`thm:2`, `length:gap`) under the conditions of Proposition 3 with the proof's
`ε`, the gap: for `λ > 0` and `0 < c₁ ≤ c₂`, the difference of the two probabilities is at least a
constant `δ > 0`, for `f` small enough, uniformly over the laws of the rates. -/
theorem theorem2_variable_gap {lam L c₁ c₂ : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) :
    ∃ δ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → RateField), IsRateLaw ν ρ lam (proofEps lam L) →
        ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
          probLengthWrong (sourcesLaw.prod ν) (S.variableGeneTree ρ) k + δ ≤
            probDeltaWrong (sourcesLaw.prod ν) (S.variableGeneTree ρ) k := by
  sorry

/-- **Theorem 2** (`thm:2`) for the paper's segment model, with the proof's `ε`: the multipliers
`Λ D n` of the segments (the branches cut at the heights `cuts D`) jointly drawn from any law under
which each has mean `λ ≥ 0` and variance at most `ε²`. -/
theorem theorem2_segment {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (cuts : Finset (Fin 4) → Finset ℝ) (Λ : Ω' → Finset (Fin 4) → ℕ → ℝ),
        IsSegmentLaw ν Λ lam (proofEps lam L) →
        ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
          probLengthWrong (sourcesLaw.prod ν)
              (S.variableGeneTree fun ω => segmentRate cuts (Λ ω)) k ≤
            probDeltaWrong (sourcesLaw.prod ν)
              (S.variableGeneTree fun ω => segmentRate cuts (Λ ω)) k := by
  sorry

/-- **Theorem 2 under the printed conditions of Proposition 3 is false** (`thm:2`, E3). With
`λ = 1`, `L = 10`, the printed `ε` and the two-point global multiplier of
`prop3_printed_false` (which satisfies the printed hypotheses), for every species tree with
`L = 10` and `f` small enough and every `k` with `1/f² ≤ k ≤ 2/f²`, weighting by length fails to
rank `ab|cd` above `ac|bd` with a strictly larger probability than unweighted ASTRAL:
`P(∑ δ_G(ab|cd) ≤ ∑ δ_G(ac|bd)) < P(∑ w_G(ab|cd) ≤ ∑ w_G(ac|bd))`. -/
theorem theorem2_printed_false :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = 10 → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, 1 / S.f ^ 2 ≤ k → (k : ℝ) ≤ 2 / S.f ^ 2 →
        probDeltaWrong (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))))
            (S.variableGeneTree globalRate) k <
          probLengthWrong (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))))
            (S.variableGeneTree globalRate) k := by
  sorry

end Wastral
