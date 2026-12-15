# General mathematics

Lemmas that say nothing about phylogenetics, filed by field as Mathlib files them
(`Combinatorics/`, [`Probability/`](Probability), … in `Wastral/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib and the general
mathematics of lean4-phylogenetics, `Phylogenetics/ForMathlib/`, which is in Mathlib's namespaces
and imports only Mathlib too:
[`Probability/ExponentialIntegrals.lean`](Probability/ExponentialIntegrals.lean) builds on the exponential law of
[`Phylogenetics.ForMathlib.Probability.Distributions.Exponential`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Probability/Distributions/Exponential.lean).

Before adding one, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a lemma
that a second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).

| Module | Holds |
| --- | --- |
| [`Algebra/BigOperators/List.lean`](Algebra/BigOperators/List.lean) | sums over a list of targets with distinct images |
| [`Algebra/BigOperators/PowersetCard.lean`](Algebra/BigOperators/PowersetCard.lean) | sums over the two-element subsets of a disjoint union |
| [`Analysis/SpecialFunctions/ExpBounds.lean`](Analysis/SpecialFunctions/ExpBounds.lean) | polynomial bounds on `e^{-x}` and `1 - e^{-x}` |
| [`Data/List/Foldl.lean`](Data/List/Foldl.lean) | invariants of a left fold |
| [`MeasureTheory/Integral/PiFinThree.lean`](MeasureTheory/Integral/PiFinThree.lean) | iterated integrals of bounded measurable functions on finite products |
| [`MeasureTheory/Integral/SignChange.lean`](MeasureTheory/Integral/SignChange.lean) | `∫ f φ ≥ 0` for monotone `f` and `φ` of integral `0` that changes sign once |
| [`MeasureTheory/IntervalIntegralParam.lean`](MeasureTheory/IntervalIntegralParam.lean) | measurability of interval integrals with measurable bounds |
| [`MeasureTheory/Measure/Prod.lean`](MeasureTheory/Measure/Prod.lean) | events of a product measure decided by finitely many values |
| [`MeasureTheory/ProdDirac.lean`](MeasureTheory/ProdDirac.lean) | integrals against products with a measure of finite support |
| [`Probability/ConcentratedIcc.lean`](Probability/ConcentratedIcc.lean) | measures on the real line with no mass outside a closed interval |
| [`Probability/Distributions/Beta.lean`](Probability/Distributions/Beta.lean) | the beta integral, and the mean and variance of the beta law |
| [`Probability/ExponentialIntegrals.lean`](Probability/ExponentialIntegrals.lean) | mixtures of exponential laws, and integrals of exponentials |
| [`Probability/IdentDistrib.lean`](Probability/IdentDistrib.lean) | composition with a measure-preserving map |
| [`Probability/LaplaceDerivative.lean`](Probability/LaplaceDerivative.lean) | the mean from the derivative of the Laplace transform at `0` |
| [`Probability/Moments/ExpNeg.lean`](Probability/Moments/ExpNeg.lean) | `E[e^{-Y}] ≤ e^{-m} + v/m²` for `Y ≥ 0` with mean `m` and variance `v` |
| [`Probability/Moments/IntegralOfField.lean`](Probability/Moments/IntegralOfField.lean) | the mean and variance of the integral of a random field |
| [`Probability/Moments/Variance.lean`](Probability/Moments/Variance.lean) | the variance as the least mean square deviation |

The modules [`MeasureTheory/CountablePiecewise.lean`](MeasureTheory/CountablePiecewise.lean), [`Probability/Distributions/Exponential.lean`](Probability/Distributions/Exponential.lean),
[`Probability/ExponentialMixture.lean`](Probability/ExponentialMixture.lean) and [`Probability/IndepSplit.lean`](Probability/IndepSplit.lean) are deprecated: each
imports the module of lean4-phylogenetics that holds its lemmas, under the same names
([`Probability/ExponentialMixture.lean`](Probability/ExponentialMixture.lean) also imports [`Probability/ExponentialIntegrals.lean`](Probability/ExponentialIntegrals.lean)). Functions
defined piecewise on countably many measurable pieces are in
[`Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/MeasureTheory/CountablePiecewise.lean), where [`Finset.measurable_inf'`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/MeasureTheory/CountablePiecewise.lean#L73) holds for
any measurable infimum (`Finset.measurable_inf'_real` is its deprecated alias); the tails,
memorylessness and thinning of exponential laws, and the integrals of `e^{-cE}` and of
`1{t ≤ E} φ(E)` against them, are in
[`Phylogenetics.ForMathlib.Probability.Distributions.Exponential`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Probability/Distributions/Exponential.lean); independence under product
measures is in [`Phylogenetics.ForMathlib.Probability.Independence.Pi`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Probability/Independence/Pi.lean).
