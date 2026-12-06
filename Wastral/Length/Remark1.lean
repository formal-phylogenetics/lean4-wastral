module

public import Wastral.Length.Proposition3
public import Wastral.Support.Consistency
public import Wastral.Algorithm.Consistency
public import Mathlib.Probability.ProductMeasure

/-!
# Remarks 1 and 2 for weighting by length, on four taxa

Zhang, Mirarab 2022, Remark 1: "for a binary true species tree `S*`, as `k → ∞`, `S*` satisfies the
condition of Theorem 4 with an arbitrarily high probability ... for wASTRAL-bl under the
assumptions of Theorem 2. ... Thus, by Theorem 4, Algorithm S2 is a statistically consistent
estimator of the species tree", and Remark 2, the same for Algorithm S3. The assumptions of
Theorem 2 are those of Propositions 2 and 3, the naive and the variable-rate models, which the
paper defines on a quartet species tree; here they are taken on the four taxa `a, b, c, d` with
the species tree `ab|cd` (`speciesTree4`). On more taxa they need the multispecies coalescent with
coalescence times on `n` taxa, which the paper does not define.

The genes are independent: the sources of gene `g` are the `g`-th coordinate of a point of
`ℕ → Sources` under the product of copies of `sourcesLaw` (and, for the variable-rate model, of
the law `ν` of the rate field). The algorithms weight by length through the hybrid weights of the
gene trees with all supports set to `1` (`GeneTreeData.withSupportOne`, `hybrid:special`).

The proof: under each model the expected weight of `ab|cd` exceeds that of each alternative
(`naive_mean`, `prop3_mean_ge`, `alternatives_identDistrib`, `alternatives_identDistrib_variable`),
so condition (6) holds with probability tending to `1` (`consistent_of_gap`), and Theorems 4 and 6
conclude (`naivePlacement_consistent`, `twoStepPlacement_consistent`).
-/

@[expose] public noncomputable section

open Finset Phylogenetics Filter Topology MeasureTheory ProbabilityTheory

namespace Wastral

/-- **Remark 1 for wASTRAL-bl under the naive model** (`rem:1`). Let `S` be a valid quartet species
tree with internal branch `f > 0` and `λ ≥ 0`, and the genes independent with the law of the naive
model. As the number `k` of genes grows, the probability that their length weights satisfy
condition (6) for `ab|cd` tends to `1`, and so does the probability that Algorithm S2, weighting by
length, returns `ab|cd` for every number of rounds and all shuffles. -/
theorem remark1_naive {lam : ℝ} (hlam : 0 ≤ lam) (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hf : 0 < S.f) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => S.naiveGeneTree lam (ω g)) speciesTree4}) atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List (Fin 4),
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (naivePlacement (fun g : Fin k => (S.naiveGeneTree lam (ω g)).withSupportOne)
              univ r π).1 = speciesTree4}) atTop (𝓝 1) := by
  sorry

/-- **Remark 2 for wASTRAL-bl under the naive model** (`rem:2`). Under the hypotheses of
`remark1_naive`, the probability that Algorithm S3, weighting by length, returns `ab|cd` for every
number of rounds, all subsamples with at least four species and all shuffles, tends to `1`. -/
theorem remark2_naive {lam : ℝ} (hlam : 0 ≤ lam) (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hf : 0 < S.f) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset (Fin 4), (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List (Fin 4), (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (twoStepPlacement
              (fun g : Fin k => (S.naiveGeneTree lam (ω g)).withSupportOne) univ r Ti π).1 =
              speciesTree4}) atTop (𝓝 1) := by
  sorry

/-- **Remark 1 for wASTRAL-bl under the variable-rate model** (`rem:1`), with the `ε` of the
paper's proof of Proposition 3. Let `S` be a valid quartet species tree with `L(S) = L` and internal
branch `f > 0`, `λ ≥ 0`, and the genes independent, each with its own coalescent sources and its own
rate field drawn from a law `ν` with mean `λ` and variances at most `proofEps λ L ^ 2`. As the number
of genes grows, condition (6) for `ab|cd` holds with probability tending to `1`, and Algorithm S2,
weighting by length, returns `ab|cd` with probability tending to `1`. -/
theorem remark1_variable {lam L : ℝ} (hlam : 0 ≤ lam) (S : QuartetSpeciesTree) (hS : S.IsValid)
    (hL : S.L = L) (hf : 0 < S.f) {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (ρ : Ω' → RateField) (hρ : IsRateLaw ν ρ lam (proofEps lam L)) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw.prod ν)
        {ω | GeneCondition6 GeneTreeData.weightLength
          (fun g : Fin k => S.variableGeneTree ρ (ω g)) speciesTree4}) atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => sourcesLaw.prod ν)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List (Fin 4),
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (naivePlacement
              (fun g : Fin k => (S.variableGeneTree ρ (ω g)).withSupportOne) univ r π).1 =
              speciesTree4}) atTop (𝓝 1) := by
  sorry

end Wastral
