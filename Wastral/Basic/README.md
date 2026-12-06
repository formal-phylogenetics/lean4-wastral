# General mathematics

Lemmas that say nothing about phylogenetics, filed by field as Mathlib files them
(`Combinatorics/`, [`Probability/`](Probability), … in `Wastral/Basic/`) and named as Mathlib would name
them, so that they can be contributed to Mathlib. They import only Mathlib.

Before adding one, search Mathlib and lean4-phylogenetics (`Phylogenetics/ForMathlib/`): a lemma
that a second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-phylogenetics, docs/CONVENTIONS.md, Section 4).

| Module | Holds |
| --- | --- |
| [`Algebra/BigOperators/List.lean`](Algebra/BigOperators/List.lean) | sums over a list of targets with distinct images |
| [`Algebra/BigOperators/PowersetCard.lean`](Algebra/BigOperators/PowersetCard.lean) | sums over the two-element subsets of a disjoint union |
| [`Analysis/SpecialFunctions/ExpBounds.lean`](Analysis/SpecialFunctions/ExpBounds.lean) | polynomial bounds on `e^{-x}` and `1 - e^{-x}` |
| [`Data/List/Foldl.lean`](Data/List/Foldl.lean) | invariants of a left fold |
| [`MeasureTheory/CountablePiecewise.lean`](MeasureTheory/CountablePiecewise.lean) | measurability of functions defined piecewise on countably many measurable pieces |
| [`MeasureTheory/Integral/PiFinThree.lean`](MeasureTheory/Integral/PiFinThree.lean) | iterated integrals of bounded measurable functions on finite products |
| [`MeasureTheory/Integral/SignChange.lean`](MeasureTheory/Integral/SignChange.lean) | `∫ f φ ≥ 0` for monotone `f` and `φ` of integral `0` that changes sign once |
| [`MeasureTheory/IntervalIntegralParam.lean`](MeasureTheory/IntervalIntegralParam.lean) | measurability of interval integrals with measurable bounds |
| [`MeasureTheory/Measure/Prod.lean`](MeasureTheory/Measure/Prod.lean) | events of a product measure decided by finitely many values |
| [`MeasureTheory/ProdDirac.lean`](MeasureTheory/ProdDirac.lean) | integrals against products with a measure of finite support |
| [`Probability/ConcentratedIcc.lean`](Probability/ConcentratedIcc.lean) | measures on the real line with no mass outside a closed interval |
| [`Probability/Distributions/Beta.lean`](Probability/Distributions/Beta.lean) | the beta integral, and the mean and variance of the beta law |
| [`Probability/Distributions/Exponential.lean`](Probability/Distributions/Exponential.lean) | tails and expectations of the exponential law |
| [`Probability/ExponentialIntegrals.lean`](Probability/ExponentialIntegrals.lean) | mixtures of exponential laws, and integrals of exponentials |
| [`Probability/ExponentialMixture.lean`](Probability/ExponentialMixture.lean) | memorylessness and thinning of exponential laws, for lower integrals |
| [`Probability/IdentDistrib.lean`](Probability/IdentDistrib.lean) | composition with a measure-preserving map |
| [`Probability/IndepSplit.lean`](Probability/IndepSplit.lean) | integrating out an independent variable; independence of functions of disjoint sets of coordinates; independent pairs from independent families |
| [`Probability/LaplaceDerivative.lean`](Probability/LaplaceDerivative.lean) | the mean from the derivative of the Laplace transform at `0` |
| [`Probability/Moments/ExpNeg.lean`](Probability/Moments/ExpNeg.lean) | `E[e^{-Y}] ≤ e^{-m} + v/m²` for `Y ≥ 0` with mean `m` and variance `v` |
| [`Probability/Moments/IntegralOfField.lean`](Probability/Moments/IntegralOfField.lean) | the mean and variance of the integral of a random field |
| [`Probability/Moments/Variance.lean`](Probability/Moments/Variance.lean) | the variance as the least mean square deviation |
