# Berry 1941, Esseen 1942: the uniform Berry–Esseen bound

A. C. Berry, *The accuracy of the Gaussian approximation to the sum of independent variates*,
Transactions of the American Mathematical Society 49(1) (1941) 122–136.

C.-G. Esseen, *On the Liapounoff limit of error in the theory of probability*, Arkiv för
Matematik, Astronomi och Fysik 28A(9) (1942) 1–19.

For independent real random variables `X_1, …, X_n` with mean zero, `∑ Var X_i = 1` and finite
third absolute moments, and for every `x`,

    |P(X_1 + … + X_n ≤ x) - Φ(x)| ≤ C ∑ E|X_i|³,

where `Φ` is the standard normal distribution function and `C` is an absolute constant. Zhang and
Mirarab use it in the proof of Theorem 2 of their Supplementary Material, to approximate the
probability that the mean of a quartet score difference over `k` gene trees is nonpositive by a
value of `Φ`, with error `O(1/√k)`.

| Lean | Statement |
| --- | --- |
| [`External.BerryEsseen.berryEsseen`](Statement.lean#L42) | the identically distributed form that the paper cites: `\|P((S_n - n m)/(σ√n) ≤ x) - Φ(x)\| ≤ 30 ρ/(σ³√n)` |
| [`External.BerryEsseen.berryEsseen_exists_const`](Statement.lean#L125) | the same with an unnamed absolute constant |
| [`External.BerryEsseen.uniformBerryEsseen_thirdMoment`](Uniform.lean#L2964) | the bound with `C = 30` |
| [`External.BerryEsseen.uniformBerryEsseen_thirdMoment_max`](Uniform.lean#L2996) | the bound `30 · max (∑ E\|X_i\|³) (1/30)` |
| [`External.BerryEsseen.thirdMomentBerryEsseenConstant`](Uniform.lean#L766) | the constant `30` |
| [`External.BerryEsseen.thirdMomentSum`](Concentration.lean#L1243) | `∑ E\|X_i\|³` |

The family is `X : ι → Ω → ℝ` over a finite type `ι` on a probability space `(Ω, μ)`, with the
hypotheses `MemLp (X k) 2 μ`, `Measurable (X k)`, `iIndepFun X μ`, `∫ ω, X k ω ∂μ = 0`,
`∑ k, variance (X k) μ = 1` and `Integrable (fun ω => |X k ω| ^ 3) μ`. The conclusion compares
`cdf (μ.map fun ω ↦ ∑ i, X i ω) x` with `cdf (gaussianReal 0 1) x`.

## Source of the proof

The proof is taken from ProbabilityApproximation by Asher Yan with ChatGPT 5.6
(<https://github.com/Polarnova/ProbabilityApproximation>, commit `a2fc5bd`). It is the
concentration-inequality proof by Stein's method of L. H. Y. Chen, L. Goldstein and Q.-M. Shao,
*Normal Approximation by Stein's Method*, Springer (2011), Chapter 3 (cited as CGS in the
comments), with the solution of Stein's equation for a half-line indicator from L. H. Y. Chen and
Q.-M. Shao, *Stein's method for normal approximation*, in *An Introduction to Stein's Method*,
Lecture Notes Series 4, Institute for Mathematical Sciences, National University of Singapore
(2005), 1–59. The constant `30` is the one this proof gives: the concentration step contributes
`concentrationUpgradeCoeff = (3/2)√2 + 2(√2 + 1)` times `∑ E|X_i|³`, the residual estimate `6`
times it, and `concentrationUpgradeCoeff + 6 ≤ 30`.

| Module | Upstream file | Content |
| --- | --- | --- |
| [`Wastral.External.BerryEsseen.Leaves`](Leaves.lean) | `ProbabilityApproximation/ChenShao/Leaves.lean` | sums and leave-one-out sums, their measurability and laws, additivity of variance |
| [`Wastral.External.BerryEsseen.Concentration`](Concentration.lean) | `ProbabilityApproximation/ChenShao/Concentration.lean` | truncated moments, the Stein exchange kernel, the leave-one-out concentration inequality |
| [`Wastral.External.BerryEsseen.IndicatorSolution`](IndicatorSolution.lean) | `ProbabilityApproximation/Stein/IndicatorSolution.lean` | Stein's equation for `1_{(−∞, z]}`, its solution and the bounds on it |
| [`Wastral.External.BerryEsseen.Uniform`](Uniform.lean) | `ProbabilityApproximation/ChenShao/UniformBerryEsseen.lean` | the uniform bound |

The declarations are in the namespace `External.BerryEsseen`. The theorem depends only on the
axioms [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).

## License

ProbabilityApproximation is released under the Apache License 2.0, the license of this repository
([`LICENSE`](../../../LICENSE)). Each module keeps the copyright header of its upstream file (Copyright (c) 2026 Asher
Yan) and states that it was adapted from ProbabilityApproximation to the Lean module system and
Mathlib v4.37.0-rc1, as Section 4(b) of the license asks of modified files.
