# Audit of the paper and the formalization

Paper: C. Zhang, S. Mirarab, *Weighting by Gene Tree Uncertainty Improves Accuracy of
Quartet-based Species Trees*, Molecular Biology and Evolution 39(12) (2022) msac215,
<https://doi.org/10.1093/molbev/msac215>, with its Supplementary Material (Algorithms S1-S3,
Table S1 and the proofs of all results). The paper has no TeX source and no arXiv version: the
audit was made against the published text and the Supplementary Material. Section, result,
equation and line numbers are the paper's; page numbers of the form "supp. p. 38" are those of the
Supplementary Material. The labels in backticks are assigned in
[`paper_routes.tsv`](paper_routes.tsv) and appear in the docstrings of the Lean results.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: the weighting schemes and their
  properties, the MSC+Error+Support model with Tables 1 and 2, Lemma 1, Proposition 1, Theorem 1
  and the claims about Figure 1; the coalescent with coalescence times on four taxa and on any
  number of taxa, with its marginalization to quartets, the naive and the variable-rate models,
  Propositions 2 and 3 and Theorem 2; Algorithms S1-S3 as programs with
  operation counts, Table S1, Propositions 4-8, Corollaries 1-2, Theorems 3-6, Remarks 1-2; the
  branch support of equations (7)-(8) and localPP; the claims in running text. Section 9 lists what
  is not a mathematical claim.
- The results the paper cites in its proofs are proved (Section 2): the four-taxon gene tree
  probabilities of Degnan (2013) from lean4-allman2011 and lean4-astral, the Berry–Esseen theorem
  by Stein's method in [`Wastral/External/BerryEsseen/`](../../Wastral/External/BerryEsseen), and the NP-hardness of MQSST from
  lean4-astral.
- `lake build` succeeds with no `sorry` outside the Challenge, no `axiom` and no `native_decide`.
  [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the library, and every theorem that
  Comparator checks, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge ([`palomar/Wastral/Challenge.lean`](../../palomar/Wastral/Challenge.lean)) states the theoretical results on weighting in
  Mathlib's vocabulary; the Solution proves them from the library, and Comparator accepts it.
- Some statements of the paper are false as printed: the constant of Proposition 2 (E7), the bound
  `ε` of Proposition 3 (E8) and Theorem 2 under the printed Proposition 3 (E9), the weighted bounds
  of Table 2, Lemma 1 and Proposition 1 for a bias `β > 1` (E5), and the localPP claim of the
  Discussion for a branch whose count is not the largest (E3), and the necessity claimed in the
  proof of Theorem 1 (E17). Each is formalized in its corrected form, beside a Lean refutation of
  the printed one. Other statements need a hypothesis that the
  paper leaves implicit (Section 4).
- The proofs follow the paper's, except where Section 7 says otherwise and why.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E5: the weighted bounds of Table 2, Lemma 1 and Proposition 1 fail for `β ∈ (1, 2]`. E7: the constant of Proposition 2 is `sqrt((1+4λ)(3+4λ)/3)/(1+2λ) sqrt(3/2)`, not `(1+4λ)/(1+2λ) sqrt(3/2)`. E8: Proposition 3 is false with the printed `ε`; it holds with the `ε` of its proof, by another argument for the variance. E9: Theorem 2 is false under the printed Proposition 3. E16: line 41 of Algorithm S1 is printed inside the loop. E17: the necessity of the per-quartet gaps claimed in the proof of Theorem 1 fails on five taxa. E1: the Introduction claims theoretical guarantees for wASTRAL-h, which the paper only conjectures |
| Gaps | E3: the localPP claim has no proof. E10: the dynamic program of Theorem 3 searches more trees than the placements. E12: the running time of Proposition 4 leaves out the dynamic programs. E13: the level `ε′` of Remark 1 does not fit the union bound. E14: the Methods and Algorithm S3 draw the backbone differently |
| Missing hypotheses | E2: the band of Figure 1e needs `β > 0` and `θ_w < 1`. E3: the localPP claim needs the branch's count to be the largest. E4: "unweighted ASTRAL remains consistent" without bias needs `θ ᾱ > 0`. E6: consistency needs strict inequalities in (9) and Theorem 1. E11: Propositions 4-6, Theorem 3 and Corollary 1 need every species to be a leaf of some gene tree. E15: Theorem 6 and Remark 2 need every subsample to have at least four species |
| Redundant hypotheses | Propositions 2-3 do not use their number of genes; Remark 1 for wASTRAL-bl under the variable-rate model does not need the bound of Proposition 3 on the rates (Section 5) |
| Use of cited results | Degnan (2013), the Berry–Esseen theorem, the dynamic program of Mirarab and Warnow (2015) and the NP-hardness of MQSST are used correctly; the dynamic program with the gap E10 (Section 2) |
| Typos | E18 |

## 2. Results from prior work and how the paper uses them

### Proved in `External/` and in the required libraries

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| Under the multispecies coalescent, a gene tree displays the quartet topology `ab\|cd` of the species tree with probability `(1 + 2θ_Q)/3`, each other topology with probability `(1 - θ_Q)/3` (`msc-quartet`) | "Common Notations"; Tables 1-2, Lemma 1 and Proposition 1 (the law of the true topology); Theorem 2 (the moments of `Y_G`) | Degnan (2013) | [`External.Degnan2013.displayCF_matching`](../../Wastral/External/Degnan2013/FourTaxa.lean#L40), [`External.Degnan2013.displayCF_other`](../../Wastral/External/Degnan2013/FourTaxa.lean#L52) | from lean4-allman2011's four-taxon unrooted gene tree probabilities ([`Allman2011.four_unrootedDist_of_mem`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/FourTaxa/Analysis.lean#L299), Allman, Degnan, Rhodes 2011, Section 4.1), through lean4-astral's reduction of a display probability to one unrooted gene tree ([`Astral.four_sum_displays`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Coalescent.lean#L229)). The support model's law of the true topology is tied to it by [`Wastral.mscProb_eq_displayCF`](../../Wastral/Support/Model.lean#L130). For the length models the formalization computes the same probabilities from its construction of the coalescent with times ([`Wastral.QuartetSpeciesTree.prob_displays_abcd`](../../Wastral/Length/Coalescent.lean#L1565)), which [`Wastral.QuartetSpeciesTree.geneTree_rootedDist`](../../Wastral/Length/Coalescent.lean#L1538) ties to the collection's multispecies coalescent |
| The Berry–Esseen theorem: for i.i.d. variables with mean `m`, variance `σ² > 0` and `ρ = E\|Y - m\|³`, `sup_x \|P((S_n - nm)/(σ√n) ≤ x) - Φ(x)\| ≤ C ρ/(σ³√n)` (`berry-esseen`) | Theorem 2 (supp. p. 42) | Berry (1941), Esseen (1942) | [`External.BerryEsseen.berryEsseen`](../../Wastral/External/BerryEsseen/Statement.lean#L42) (with `C = 30`), [`External.BerryEsseen.berryEsseen_exists_const`](../../Wastral/External/BerryEsseen/Statement.lean#L125) | Stein's method with a concentration inequality (Chen, Goldstein, Shao 2011, Chapter 3), for independent, not necessarily identically distributed summands (`uniformBerryEsseen_thirdMoment`), adapted from the Lean library ProbabilityApproximation |
| The maximum quartet support species tree problem (MQSST) is NP-hard (`astral:np-hard`) | Discussion: DAC "is also a heuristic method addressing an NP-hard problem" | ASTRAL (Mirarab et al. 2014), the proof by Lafond and Scornavacca (2019) | [`Astral.mqsst_npHard`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/NPHard.lean#L375), in lean4-astral | the reduction of Lafond and Scornavacca from Cyclic Ordering, NP-complete by Galil and Megiddo (1977) |

The paper uses only the statements of these results.

### Assumed

None.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| The strong law of large numbers | (9), Theorem 1, Remark 1: the sample score of each quartet tree converges | `ProbabilityTheory.strong_law_ae_real`, in [`Wastral.consistent_of_gap`](../../Wastral/Support/Consistency.lean#L139) |
| Kingman's coalescent: with `i` lineages in a population the waiting time to the next coalescence is exponential with rate `C(i, 2)`, and the pair that coalesces is uniform and independent of it (equation (10)) | Propositions 2-3, the densities of the supplement; Remark 1 on `n` taxa | the construction itself ([`Wastral.sourcesLaw`](../../Wastral/Length/Coalescent.lean#L391) on four taxa, [`Phylogenetics.mscSourcesLaw`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Defs.lean#L81) of lean4-phylogenetics on any number), with the laws proved: [`Wastral.sourcesLaw_clock`](../../Wastral/Length/Coalescent.lean#L537), [`Wastral.sourcesLaw_pick3`](../../Wastral/Length/Coalescent.lean#L547), [`Wastral.sourcesLaw_pick4`](../../Wastral/Length/Coalescent.lean#L557), [`Wastral.indepFun_clocks_picks`](../../Wastral/Length/Coalescent.lean#L568), [`Phylogenetics.mscSourcesLaw_clock`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Defs.lean#L129), [`Phylogenetics.mscSourcesLaw_pair`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Defs.lean#L142) |
| The marginalization of the multispecies coalescent with coalescence times: the gene tree restricted to four taxa follows the coalescent on the induced species tree (`msc-times:marginal`) | Remark 1 for wASTRAL-bl on `n` taxa, which applies the four-taxon analysis to every quartet | [`Wastral.marginal_quartet`](../../Wastral/Length/MSCTimes/Marginal.lean#L50), by the consistency of Kingman's coalescent under sampling, population by population (Section 7) |
| Jensen's inequality for `e^{-y}` | Proposition 3 (supp. pp. 37, 40) | [`ProbabilityTheory.exp_neg_integral_le`](../../Wastral/Basic/Probability/Moments/ExpNeg.lean#L62) |
| Chebyshev's inequality and the comonotone (Fréchet) bound on a joint distribution function | Proposition 3 (supp. p. 38) | not used: Section 7 |
| The moments of the Beta(1/2, 1/2) law | Figure 1c-d (`fig1:beta`) | [`Wastral/Basic/Probability/Distributions/Beta.lean`](../../Wastral/Basic/Probability/Distributions/Beta.lean) |
| The size of a binomial sample, and a union bound | Theorem 5, Proposition 8 | proved for the law of the subsamples: Markov's inequality ([`Wastral.subsampleProb_card_ge_le`](../../Wastral/Algorithm/DAC.lean#L3278)) and the union bound over pairs of nodes ([`Wastral.subsampleProb_exists_pathSpecies_le`](../../Wastral/Algorithm/DAC.lean#L2812)) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Degnan (2013) | Common Notations, Tables 1-2, Theorem 2 | correct |
| Berry–Esseen | Theorem 2 | applied correctly to i.i.d. bounded variables; the standardized mean (15) to which it is applied has a wrong sign and a constant that matches neither Proposition 2 nor Proposition 3 (E9) |
| The dynamic program of ASTRAL-II (Mirarab and Warnow 2015) | Theorem 3: OptimalTreeDP is "similar" to it | correct, with the gap E10: the search space of this dynamic program is the trees whose node tripartitions are in the table, which the proof does not relate to the placements; the formalization proves the correctness of this dynamic program ([`Wastral.optimalTreeDP_spec`](../../Wastral/Algorithm/DP.lean#L348), `dp:correct`) |
| NP-hardness of MQSST | Discussion | correct: with the weights (2) and complete gene trees, wASTRAL's score is ASTRAL's ([`Wastral.score_unweighted_eq_astral`](../../Wastral/Algorithm/Hardness.lean#L61)), so the weighted problem contains MQSST |

Shekhar et al. (2017; IEEE/ACM TCBB 15(5), 2018) is cited for the regime `k = Θ(f^{-2})` of Theorem 2 and Sayyari and Mirarab
(2016) for localPP; both give context and are not used in proofs.

## 3. Errors and gaps in the paper

### E1. The guarantees claimed for wASTRAL-h (Introduction)

The Introduction says: "We show that wASTRAL-h is superior to unweighted ASTRAL in terms of its
theoretical guarantees under the MSC model". The theoretical results concern wASTRAL-s (Theorem 1)
and wASTRAL-bl (Theorem 2); for wASTRAL-h the paper conjectures consistency after Remark 1, and the
Discussion says that "the treatment of wASTRAL-h" is left "to future work". The paper's results
stand; the sentence overstates them.

### E2. The band of Figure 1e (Results; Figure 1e)

The Results say: "for fixed α and β, there exists a range of CU quartet internal branch lengths for
which unweighted ASTRAL is not consistent but wASTRAL-s is (fig. 1e); note that for branch lengths
below this range, neither method is consistent and for branch lengths above this range, both
methods are consistent", and the caption of Figure 1e draws the band "for eight values of α and
every value of β". In the worst case of Table 1 the band is `(θ_w, θ_u)`, where `θ_w` and `θ_u`
are the values of `θ` at which the gaps of wASTRAL-s and of unweighted ASTRAL against `ac|bd`
vanish. For `α ∈ (0, 1)` and `β ∈ (0, 1]`, `θ_w < 1`, `θ_u < 1` and `θ_w < θ_u` are each equivalent to
`β < 3α/(2(1 - α))`. With `β = 0` both thresholds are `0` and there is no band; with `α = 1` the band
is empty; when `β ≥ 3α/(2(1 - α))` (small `α`, large `β`) no branch length makes either method
consistent. The claim holds for `α ∈ (0, 1)`, `β ∈ (0, 1]` and `θ_w < 1` ([`Wastral.fig1_band`](../../Wastral/Support/Figure1.lean#L415),
[`Wastral.fig1_band_length`](../../Wastral/Support/Figure1.lean#L532)). The figure's curves for `α = 0.2` and `α = 0.3` stop near `β = 0.375`
and `β = 0.643`, where `θ_w` reaches `1`.

### E3. The localPP decreases (Discussion)

The Discussion says that the handling of missing data in equation (8) changes localPP and that "it
can be easily shown that, all else being equal, this change will decrease the localPP"; no argument
is given. Read with every gene having the same quartet frequencies around the branch, equation (8)
multiplies the three counts `x₁, x₂, x₃` of Sayyari and Mirarab (2016) by the same factor
`c = (∑_g N_g/sqrt(mean N_g²))/|𝒢| ≤ 1` ([`Wastral.totalVote_le_card`](../../Wastral/BranchSupport/Defs.lean#L665)), so the claim is
`localPP(c x) ≤ localPP(x)`. It is false when the branch's own count is not the largest: with the
default `λ = 1/2`, `localPP(1, 2, 1) = 7/30 > 145/816 = localPP(2, 4, 2)`, and eight genes with
frequencies `(1/4, 1/2, 1/4)` and `N_g = 140, 44, 4, 4, 4, 4, 4, 4` give exactly these counts
([`Wastral.localPP_decrease_false`](../../Wastral/BranchSupport/LocalPP.lean#L125)). When `x₁ ≥ x₂` and `x₁ ≥ x₃` the claim holds, for every Yule
rate `λ > 0` and every factor `c ∈ (0, 1]` ([`Wastral.localPP_scale_le`](../../Wastral/BranchSupport/LocalPP.lean#L879),
[`Wastral.localPP_normalizedCount_le`](../../Wastral/BranchSupport/LocalPP.lean#L914)). The proof (Section 7) shows that the ratio
`h(c x₁)/h(c x_j)` is nondecreasing in `c` when `x₁ ≥ x_j`.

### E4. No bias (Methods, "MSC+Error+Support Model")

"When these numbers are equal, there is no bias in gene tree estimation, and unweighted ASTRAL
remains consistent (easy to prove)." With `p_i = 1/3` the expected gap between the species
topology and each alternative is `θ_Q ᾱ_Q` ([`Wastral.unbiased_gap`](../../Wastral/Support/Model.lean#L775)). It is positive exactly when
`θ_Q > 0` and `ᾱ_Q > 0` ([`Wastral.unbiased_gap_pos_iff`](../../Wastral/Support/Model.lean#L793)); with `ᾱ_Q = 0` every estimated gene tree
is drawn uniformly and the three topologies tie. `θ_Q > 0` holds for a species tree with positive
branch lengths, so the missing condition is `ᾱ_Q > 0`. With it the claim follows from the positive
gap ([`Wastral.consistent_of_gap`](../../Wastral/Support/Consistency.lean#L139)). With `p_i = 1/3` the support model is the unbiased error model
of Shekhar, Roch and Mirarab (2018, Section 4.1), with error probability `e₀ = (2/3)(1 - ᾱ_Q)`; their
remark there concerns the sample complexity (Section 10).

### E5. The weighted bounds need `β ≤ 1` (Table 2, Lemma 1, Proposition 1)

`β_Q = max_G max_i |3 p_i - 1|` ranges over `[0, 2]`, but the weighted bounds of Table 2, Lemma 1
and Proposition 1 are false for `β ∈ (1, 2]`: with `α = 0` and `p = (0, (1 + β)/3, (2 - β)/3)` the
expected gap of wASTRAL-s against `ac|bd` is `-(1 + β)²/9`, below the bound `-(4/9)β` by
`(β - 1)²/9` ([`Wastral.lemma1_weighted_false`](../../Wastral/Support/Model.lean#L678), [`Wastral.prop1_weighted_false`](../../Wastral/Support/Model.lean#L750); for Table 2,
[`Wastral.table2_weight_false`](../../Wastral/Support/Model.lean#L568) at `β = 2`, `p = (0, 1, 0)`). The paper's worst case
`3 p₁ = 1 - β ≥ 0` and the cube `[0, 1]⁴` of Theorem 1 assume `β ≤ 1`, and with `β ≤ 1` the bounds
hold ([`Wastral.table2_weight`](../../Wastral/Support/Model.lean#L514), [`Wastral.lemma1_weighted`](../../Wastral/Support/Model.lean#L662), [`Wastral.prop1_weighted`](../../Wastral/Support/Model.lean#L722)). The unweighted
bounds hold for every `β`.

### E6. Consistency needs strict inequalities ((9), Theorem 1)

"For consistency of unweighted ASTRAL and wASTRAL-s, we need `E[δ_G(ab|cd) - δ_G(ac|bd)] ≥ 0` and
`E[w_G(ab|cd) - w_G(ac|bd)] ≥ 0`", and the proof of Theorem 1 defines the sets `D′` and `D` of
parameters by these weak inequalities. The weak inequalities are necessary (on four taxa,
[`Wastral.inconsistent_of_reversed_gap`](../../Wastral/Support/Consistency.lean#L244)), but with a zero expected gap the species tree ties with an
alternative and the probability that it has the strictly largest score need not tend to `1`.
Consistency follows from strict inequalities ([`Wastral.consistent_of_gap`](../../Wastral/Support/Consistency.lean#L139),
[`Wastral.consistent_of_DStrict`](../../Wastral/Support/Consistency.lean#L621)), and the strict sets nest as the weak ones do
([`Wastral.theorem1_strict`](../../Wastral/Support/Theorem1.lean#L140)). Theorem 1 itself holds as printed ([`Wastral.theorem1`](../../Wastral/Support/Theorem1.lean#L129)), and its witness
point has strict gaps.

### E7. The constant of Proposition 2 (Methods, "Naive Model"; supp. pp. 31-35)

Proposition 2 states `E[X_G]/sqrt(Var[X_G]) = ((1 + 4λ)/(1 + 2λ)) sqrt(3/2) f + O(f²)`. The proof
computes `Var[X_G] → 2 e^{-2λL}/((1 + 4λ)(3 + 4λ))` and `E[X_G] = (e^{-λL}/(1 + 2λ)) f + O(f²)`,
and its last display (supp. p. 35) prints the ratio
`sqrt(1 + (4λ + 4λ²)/(3(1 + 2λ)²)) sqrt(3/2) f + O(f²)`
`= sqrt((1 + 4λ)(3 + 4λ)/3)/(1 + 2λ) · sqrt(3/2) f + O(f²)`. The two constants agree at `λ = 0` and
differ for every `λ > 0` ([`Wastral.prop2_printed_false`](../../Wastral/Length/Proposition2.lean#L252)); at `λ = 1` they are `2.041` and `1.394`.
The formalization proves the value of the proof ([`Wastral.prop2`](../../Wastral/Length/Proposition2.lean#L199)). It is still larger than
`sqrt(3/2)`, the constant of unweighted ASTRAL, so the conclusion of Theorem 2 stands.

### E8. The bound `ε` of Proposition 3 (Methods, "Variable-rate Model"; supp. pp. 35-42)

Proposition 3 assumes that the standard deviations of the rate multipliers are at most `ε` with
`ε² = (e^{-λL}/C)(20(λ + λ²)/(9(1 + 2λ)²))³` (main text and supplement), and concludes
`E[X_G]/sqrt(Var[X_G]) ≥ sqrt(3/2)(1 - 4λ²/(1 + 4λ)²)^{-1/2} f + O(f²)`. The proof uses
`ε = (e^{-λL}/C)(20(λ + λ²)/(9(1 + 2λ)²))^{3/2}` (supp. p. 41), whose square has `(e^{-λL}/C)²`.
With the printed `ε` the statement is false: for `λ = 1`, `L = 10` and one multiplier shared by all
branches with a two-point law (an atom at `0`), the coefficient of `f` is about `0.2143` (at most
`1/4` in Lean), against `1.3363` ([`Wastral.prop3_printed_false`](../../Wastral/Length/Proposition3.lean#L1025), [`Wastral.prop3_counterexample`](../../Wastral/Length/Proposition3.lean#L882)).
The proof does not reach its conclusion either. Its last steps are wrong (supp. p. 42): it takes
`1/(1 + 2λ)²` out of a bracket whose term `3` does not carry it, and drops a factor `e^{-2λL}`. Even
with these slips repaired, its Chebyshev bound on the variance, at the chosen `t₀` or at the best
`t₀`, exceeds what the printed constant needs, at every `λ` checked in `[0.001, 20]`; and the bound
its own last line states, `Var < (2/(3(1 + 2λ)²))(3 + 16λ + 15λ²)/(3 + 16λ + 16λ²)`, gives the
constant `sqrt(3/2) sqrt(D/(D - λ²))` with `D = 3 + 16λ + 16λ²`, below the printed one for every
`λ > 0`. With the proof's `ε` the printed conclusion is true. The formalization proves it
([`Wastral.prop3`](../../Wastral/Length/Proposition3.lean#L613)) from the paper's bound on the mean (Jensen's inequality) and a different bound on
the variance (Section 7).

### E9. Theorem 2 (Methods, "Weighting by length"; supp. pp. 42-43)

Theorem 2 compares `P(∑_G w_G(ab|cd) ≤ ∑_G w_G(ac|bd))` with the same probability for unweighted
ASTRAL, for `k = Θ(f^{-2})` genes, as `f → 0`. Its proof applies the Berry–Esseen theorem and
compares the standardized means of Propositions 2-3 with that of `Y_G`. Equation (15) gives the
standardized mean "under Proposition 2, proved below" (Proposition 2 is proved above) with a wrong
sign and with the constant `sqrt((3 + 16λ + 16λ²)/(3 + 16λ + 15λ²)) sqrt(3/2)` of the end of the
proof of Proposition 3, which matches neither Proposition 2's statement nor its proof; p. 43 then
uses the constant of Proposition 2's proof, and (19) the printed constant of Proposition 3. Under
the printed hypotheses of Proposition 3 the theorem is false: in the counterexample of E8 the
inequality is reversed, strictly, for all small `f` ([`Wastral.theorem2_printed_false`](../../Wastral/Length/Theorem2.lean#L684)). The theorem
holds, for `f` small enough, under the naive model ([`Wastral.theorem2_naive`](../../Wastral/Length/Theorem2.lean#L554)) and under the
variable-rate model with the `ε` of the proof of Proposition 3 ([`Wastral.theorem2_variable`](../../Wastral/Length/Theorem2.lean#L640)), with
the corrected constant of E7 and the corrected `ε` of E8. For `λ = 0` the length weights are the
unweighted ones and the two probabilities are equal.

### E10. The dynamic program of Theorem 3 (Methods, "Dynamic Programming"; supp. pp. 44-47)

The proof of Theorem 3 says that OptimalTreeDP, "similar to" the dynamic program of Mirarab and
Warnow (2015), returns the placement of the new species with the largest score. The dynamic program
searches every rooted binary tree whose node tripartitions are all in the table, and the proof does
not show that these trees are placements. They are: the table of `Place` forces each node to be a
node `L_w` of the backbone or `L_w ∪ {i}`, with prescribed children
([`Wastral.isTableTree_iff_mem_placements`](../../Wastral/Algorithm/Place.lean#L1428)). Theorem 3 holds as stated, with E11.

### E11. Every species must be in some gene tree (Propositions 4-6, Theorem 3, Corollary 1)

Proposition 5 says that after `ColorLeafSet` the table entry `W[T]` is the total weight of `T`. The
entry is assigned at line 11 of Algorithm S1, inside the loop over the species of `L*` that a gene
tree has; when the species of a side of `T` are in no gene tree, `W[T]` is never assigned, and the
dynamic program then has no tree to return ([`Wastral.placeState_dpScore_eq_bot`](../../Wastral/Algorithm/Place.lean#L1513)). Propositions 4-6,
Theorem 3 and Corollary 1 hold when every species is a leaf of some gene tree, a hypothesis of the
formal statements. Under condition (6) on at least four species this holds.

### E12. The running time leaves out the dynamic programs (Proposition 4)

The proof of Proposition 4 counts the calls of `UpdateCounters` (Proposition 7, Corollary 2), but
not the dynamic programs of `Place` and of NaivePlacement's last step. Counted, they cost
`O(|T|)` table entries per call of `Place` and `O(r |T|)` for the last step, and do not change the
bound `O(k H n² log n)` ([`Wastral.naivePlacement_cost_le`](../../Wastral/Algorithm/Cost.lean#L792)).

### E13. The level `ε′` of Remark 1

Remark 1 sets `ε′ = 1 - (1 - ε)^{1/C(n, 4)}` for each quartet and invokes a union bound. That level
fits independent events; for a union bound over `C(n, 4)` quartets, `ε′ = ε/C(n, 4)` is needed, and
`1 - (1 - ε)^{1/C(n,4)} ≥ ε/C(n, 4)` (for `n = 5`, `ε = 1/2`, the union bound gives only
`0.647 > ε`). The conclusion holds. The formal proof applies the union bound to the null sets on
which the sample scores fail to converge ([`Wastral.consistent_of_gap`](../../Wastral/Support/Consistency.lean#L139)).

### E14. The backbone of the DAC algorithm (Methods, "DAC Algorithm"; Algorithm S3)

The Methods select exactly `m = ⌈√n⌉` species for the backbone and apply Algorithm S2 to it with
`r = ⌈√n⌉` rounds. Line 4 of Algorithm S3 keeps each species independently with probability
`1/√|T|`, and the proof of Theorem 5 uses the resulting binomial size. The formalization follows
Algorithm S3. Under the Methods' reading every backbone has at least four species when `n ≥ 10`, and
E15 does not arise.

### E15. Every subsample needs four species (Theorem 6, Remark 2)

Theorem 6 and Remark 2 apply Theorem 4 to each subsample `T_i`, which needs `|T_i| ≥ 4`: with three
species the loop of NaivePlacement is empty and its final dynamic program has no table. Under
Algorithm S3's sampling, `P(|T_i| < 4) > 0` for each fixed `n`
([`Wastral.subsampleProb_card_lt_four_pos`](../../Wastral/Algorithm/DAC.lean#L2738)), so Remark 2 holds on the event that every subsample has
at least four species ([`Wastral.twoStepPlacement_consistent`](../../Wastral/Algorithm/Consistency.lean#L69)). The probability of the other event
tends to `0` as `n` grows: the formal proof of Theorem 5, which needs no such hypothesis, bounds it
by `4(1 - 1/√n)^{⌊n/4⌋}`.

### E16. Line 41 of Algorithm S1 (supp. p. 25)

Algorithm S1 prints line 41, `RecursiveUpdate(the parent of w)`, at the indentation of lines 33-40,
inside the `for` loop of line 27 and its `if`: each node would call `RecursiveUpdate` three times,
at a cost exponential in the depth, against Proposition 7. One call after the loop is intended, and
the formalization makes one ([`Wastral.recursiveUpdate`](../../Wastral/Algorithm/Counters.lean#L207)).

### E17. The necessity of the per-quartet gaps (proof of Theorem 1, supp. p. 29)

After (9), the proof says that the per-quartet inequalities, for every quartet "where the internal
branch of `S*|Q` corresponds to only one branch in `S*`", are "necessary to prove (9)". On four taxa
they are ([`Wastral.inconsistent_of_reversed_gap`](../../Wastral/Support/Consistency.lean#L244)). On five taxa they are not, when the quartets have
different parameters: take `S*` with the splits `ab|cde` and `abc|de`, a small negative gap for
`ac|bd` on the quartet `abcd` (whose internal path is the branch `ab|cde`) and large positive gaps
for every other alternative of every quartet. A binary tree on five taxa other than `S*` differs
from it on at least two quartets, so (9) holds, strictly, for every `S ≠ S*`. The formalization
realizes this within the MSC+Error+Support model, with `θ = 1/2` on every quartet; quality `0` and
bias vector `(1/3, 1/2, 1/6)` on `abcd`, whose expected weights are then `1/9` for `ab|cd` and `1/4`
for `ac|bd`; quality `1` and no bias on the others ([`Wastral.eq9_necessity_false`](../../Wastral/Support/Necessity.lean#L342)). Only the sum of the gaps of the quartets that an NNI around a branch
changes is necessary. The proof of Theorem 1 does not use the necessity, and Theorem 1 stands.

### E18. Typos

- Discussion: "We only studied the statistical consistency of wASTRAL-s and wASTRAL-bl under the MSC
  and MSC+Error+Support models, respectively": the pairing is reversed (wASTRAL-s under the
  MSC+Error+Support model, wASTRAL-bl under the MSC).
- Methods, after Proposition 1: "It shows that wASTRAL-h is consistent for a larger set of species
  tree CU branch lengths": Figure 1e and Theorem 1 concern wASTRAL-s.
- Algorithm S3, line 10: "add `T_j` to `C_e`": the species `j` is meant, as in line 18, "add `j` to
  `C_∅`".
- Algorithm S3, caption (supp. p. 27): the running time `O(n^{1.5+ε} k)` lacks the factor `H` of
  Theorem 5.
- Proof of Lemma 1 (supp. p. 28): the middle line of the unweighted computation carries a factor
  `1/3` too many on the terms `(1 - α)(1 ∓ β)`. It should read
  `≥ (1/3)((1 + 2θ)α + (1 - α)(1 - β)) - (1/3)((1 - θ)α + (1 - α)(1 + β))`; as printed it equals
  `θα - (2/9)(1 - α)β`, so its `≥` and the `=` after it are false. The final bound is right.
- Proofs of Propositions 2 and 3: `f_{Z|Y}(z; y)` for `f_{Z|X}(z; x)` (supp. pp. 33, 37).
- Proof of Proposition 3: `(λ - ε/√t₀) y` for `(λ - ε/√t₀) z` (supp. p. 38); in the variance term of
  `δ₃`, `4e^{-5x-z+2f+2y₀}` for `4e^{-5x-z+4f+2y₀}` (supp. pp. 37, 39), a slip absorbed in `O(f)`.
- Proof of Proposition 6 (supp. p. 47): "under `u`" and "under `v`" are exchanged.
- Sketch of the proof of Proposition 7 (supp. p. 47): the second "ColorNode on `u`" should be on `v`.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Figure 1e (E2) | `α ∈ (0, 1)`, `β ∈ (0, 1]` and `θ_w < 1` | `β = 0` or `α = 1`: no band; `θ_w ≥ 1`: neither method is ever consistent | hypotheses of [`Wastral.fig1_band`](../../Wastral/Support/Figure1.lean#L415) |
| Discussion, localPP (E3) | the branch's count `x₁` is the largest | `localPP(1, 2, 1) > localPP(2, 4, 2)` | hypotheses of [`Wastral.localPP_scale_le`](../../Wastral/BranchSupport/LocalPP.lean#L879); [`Wastral.localPP_decrease_false`](../../Wastral/BranchSupport/LocalPP.lean#L125) |
| No bias (E4) | `ᾱ_Q > 0` | `ᾱ_Q = 0`: all three topologies tie | [`Wastral.unbiased_gap_pos_iff`](../../Wastral/Support/Model.lean#L793) |
| Table 2, Lemma 1, Proposition 1, weighted (E5) | `β ≤ 1` | `α = 0`, `p = (0, (1 + β)/3, (2 - β)/3)` | hypotheses of [`Wastral.prop1_weighted`](../../Wastral/Support/Model.lean#L722); [`Wastral.prop1_weighted_false`](../../Wastral/Support/Model.lean#L750) |
| (9), Theorem 1 (E6) | strict inequalities | a zero gap: a tie | [`Wastral.consistent_of_DStrict`](../../Wastral/Support/Consistency.lean#L621), [`Wastral.theorem1_strict`](../../Wastral/Support/Theorem1.lean#L140) |
| Propositions 4-6, Theorem 3, Corollary 1 (E11) | every species is a leaf of some gene tree | a species in no gene tree: no table entry | the hypothesis `hcov` |
| Theorem 6, Remark 2 (E15) | every subsample has at least four species | `\|T_i\| = 3` | hypotheses of [`Wastral.twoStepPlacement_eq`](../../Wastral/Algorithm/DAC.lean#L2636) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Propositions 2 and 3 | "given `k = Θ(f^{-2})` gene trees": the conclusions are about one gene | [`Wastral.prop2`](../../Wastral/Length/Proposition2.lean#L199) and [`Wastral.prop3`](../../Wastral/Length/Proposition3.lean#L613) have no number of genes |
| Remark 1 for wASTRAL-bl under the variable-rate model | the assumptions of Theorem 2, through the bound `ε` on the standard deviations of the multipliers (Proposition 3): consistency as `k → ∞` needs only a positive expected gap, which holds for every `ε` | [`Wastral.remark1_variable`](../../Wastral/Length/Remark1.lean#L202) and [`Wastral.remark2_variable`](../../Wastral/Length/Remark1.lean#L238) take any `ε` |

## 6. How the formalization reads the paper

- **Gene trees.** A gene tree is a rooted binary tree with distinct leaf labels (the root library's
  [`Phylogenetics.GeneTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/GeneTree/Basic.lean#L29)), with lengths and supports on its clusters ([`Wastral.GeneTreeData`](../../Wastral/Score/Defs.lean#L66)). Its
  unrooted tree suppresses the root; the two edges at the root form one edge, with the sum of their
  lengths and the support of the edge that carries one. The weights (2)-(5) depend only on the
  unrooted tree ([`Wastral/Score/Bridge.lean`](../../Wastral/Score/Bridge.lean)). A gene tree may miss species (`L_G ⊆ L_S`); its
  weight of a quartet with a species outside `L_G` is `0`.
- **Species trees** are unrooted binary trees, as families of splits ([`Phylogenetics.IsBinaryTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L57));
  the algorithms build rooted binary trees as families of clusters.
- **The weights** are functions `QuartetTree X → ℝ`; the score (1) is the sum over the gene trees of
  [`Phylogenetics.quartetSupport`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L100). Equations (2)-(4) are the hybrid weight (5) of a gene tree with
  all lengths set to `0`, or all supports to `1`, or both (`hybrid:special`).
- **Lemma 1** holds for every `θ` in its unweighted part; for `θ ∈ [0, 1]` its proof is the
  paper's, through Table 2, and outside `[0, 1]`, where Table 2 does not apply, the gap is affine in
  `θ` ([`Wastral.condExp_deltaGap_eq`](../../Wastral/Support/Model.lean#L629)). Table 2 states the bounds for the estimated topologies
  `ab|cd` and `ac|bd`; those for `ad|bc`, which the case `ad|bc` of Lemma 1 and Proposition 1
  (`prop:1:alt`) needs, follow by exchanging the two alternatives ([`Wastral.table2_delta_alt`](../../Wastral/Support/Model.lean#L582),
  [`Wastral.table2_weight_alt`](../../Wastral/Support/Model.lean#L606)).
- **The MSC+Error+Support model** is formalized for one quartet and one gene as a law on
  `ℝ × Fin 3 × Fin 3` (the quality `α`, the true and the estimated topology); the support of the
  estimated topology is the probability of drawing it, as the paper assumes. `β_Q` bounds the bias of
  every gene. The theory, and the formalization, use this support `s` in equation (3); the paper's
  experiments rescale aBayes supports, which lie in `[1/3, 1]`, to `(3s - 1)/2` (Materials and Methods,
  where the datasets and the computation of support are described), a weight the theory does not
  analyze.
- **Theorem 1** reads "there exist conditions where (3) guarantee a statistically consistent
  estimator of `S*` but (2) does not, and the reverse is not true" as `D′ ⊊ D` for the sets of
  parameters of the proof ([`Wastral.theorem1`](../../Wastral/Support/Theorem1.lean#L129)). What it means for estimators is proved too: on four
  taxa at the proof's point, the probability that the species tree has the strictly largest support
  score tends to `1` and that it has the largest unweighted score tends to `0`
  ([`Wastral.theorem1_four_taxa`](../../Wastral/Support/Consistency.lean#L459)), and on any number of taxa, parameters in the strict `D′` or `D`
  make the corresponding estimator consistent ([`Wastral.theorem1_consistency`](../../Wastral/Support/Consistency.lean#L679)).
- **The coalescent with coalescence times** is built on each of the two rooted shapes of a quartet
  species tree (caterpillar and balanced) from independent sources: for each population and each
  number of lineages an exponential clock of the right rate and a uniform choice of the pair
  ([`Wastral.QuartetSpeciesTree.geneTree`](../../Wastral/Length/Coalescent.lean#L720), [`Wastral.sourcesLaw`](../../Wastral/Length/Coalescent.lean#L391)). Its quartet probabilities are those
  of the multispecies coalescent ([`Wastral.QuartetSpeciesTree.prob_displays_abcd`](../../Wastral/Length/Coalescent.lean#L1565)), and its gene tree
  topology has the law of the collection's coalescent ([`Wastral.QuartetSpeciesTree.geneTree_rootedDist`](../../Wastral/Length/Coalescent.lean#L1538)).
- **The variable-rate model** takes a rate field on the gene tree, constant on the segments of
  each branch, with mean `λ` and variance at most `ε²` on each segment and any joint law, independent
  of the coalescent ([`Wastral.IsRateLaw`](../../Wastral/Length/Model.lean#L198)); the SU length of a path is the integral of the rates along
  it. [`Wastral.prop3_segment`](../../Wastral/Length/Proposition3.lean#L753) states Proposition 3 for the multipliers of the paper's segments.
- **Theorem 2** is asymptotic: for `λ ≥ 0`, `L ≥ 0` and `0 < c₁`, there is `f₀ > 0` such that for
  every species tree with `f < f₀` and every `k` with `c₁/f² ≤ k ≤ c₂/f²` the inequality holds.
- **Algorithms S1-S3** are programs with their random choices (the shuffles of line 4 of
  Algorithm S2, the subsamples of Algorithm S3) as inputs, and with operation counters: one unit per
  gene tree node that `UpdateCounters` visits and one per table entry that a dynamic program can
  examine. Line 41 of Algorithm S1 is one call after the loop (E16). The running time of
  Algorithm S3 counts the calls to `Place` and `NaivePlacement`, as the proof of Theorem 5 does,
  and not the merges of line 21.
- **Remarks 1 and 2** for the support weights hold on any number of taxa
  ([`Wastral.remark1_support`](../../Wastral/Support/Remark1.lean#L65), [`Wastral.remark2_support`](../../Wastral/Support/Remark1.lean#L87)), with the assumptions of Theorem 1 read as
  the strict `D` (E6): independent gene trees whose support weights follow the support model on
  every quartet. For the length weights they hold on any number of taxa too
  ([`Wastral.remark1_mscNaive`](../../Wastral/Length/MSCTimes/Remark1.lean#L133), [`Wastral.remark2_mscNaive`](../../Wastral/Length/MSCTimes/Remark1.lean#L156), [`Wastral.remark1_mscVariable`](../../Wastral/Length/MSCTimes/Remark1.lean#L205),
  [`Wastral.remark2_mscVariable`](../../Wastral/Length/MSCTimes/Remark1.lean#L228)), under the multispecies coalescent with coalescence times on a
  binary species tree (the root library's [`Phylogenetics.SpeciesTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Hierarchy/SpeciesTree.lean#L57), whose pendant branches have
  positive length), that of lean4-phylogenetics, built population by population from independent
  sources as on four taxa ([`Phylogenetics.mscGeneTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Defs.lean#L304), [`Phylogenetics.mscSourcesLaw`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Defs.lean#L81)); restricted
  to a quartet, the timed gene tree has the law of the four-taxon construction on the induced quartet species tree
  ([`Wastral.marginal_quartet`](../../Wastral/Length/MSCTimes/Marginal.lean#L50), label `msc-times:marginal`), so each quartet's expected gap is the
  four-taxon one. The variable-rate model on `n` taxa takes multipliers on the segments of the
  species tree's branches, as the paper defines it; a quartet's rates are those along its paths
  ([`Wastral.IsMSCRateLaw.inducedRate`](../../Wastral/Length/MSCTimes/VariableLaw.lean#L154)). The four-taxon versions ([`Wastral.remark1_naive`](../../Wastral/Length/Remark1.lean#L156),
  [`Wastral.remark1_variable`](../../Wastral/Length/Remark1.lean#L202), and the Remark 2 versions) are the case `n = 4`, with zero-length
  pendant branches allowed. The topology law of the `n`-taxon construction is the root library's
  `rootedDist` ([`Phylogenetics.SpeciesTree.map_clusters_mscGeneTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Topology.lean#L308)), and that of the four-taxon
  one is too ([`Wastral.QuartetSpeciesTree.geneTree_rootedDist`](../../Wastral/Length/Coalescent.lean#L1538)).
- **localPP** is the formula of Sayyari and Mirarab (2016) with the counts of equation (8), the
  regularized incomplete beta function defined by its integral
  ([`External.SayyariMirarab2016.incBetaReg`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/External/SayyariMirarab2016/LocalPP.lean#L60), in lean4-phylo-astral). The paper writes the factors
  `2^(xⱼ)` inside `h`; with them divided by `2^(x₁)`, it is the local posterior probability of
  lean4-phylo-astral, [`External.SayyariMirarab2016.localPP`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/External/SayyariMirarab2016/LocalPP.lean#L108), for `x₁ + x₂ + x₃` gene trees
  ([`Wastral.localPP_eq_sayyariMirarab2016`](../../Wastral/BranchSupport/Defs.lean#L751)).

## 7. Departures from the paper's proofs

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Proposition 3 ([`Wastral.prop3`](../../Wastral/Length/Proposition3.lean#L613)) | the variance of `X_G` bounded through (12) and (14), comonotone quantiles, Chebyshev's inequality at a constant `t₀`, and algebra (supp. pp. 38-42) | the mean as in the paper (Jensen's inequality); the variance by `Var_var ≤ Var_naive + ε²/λ²`, from `E[e^{-Y}] ≤ e^{-μ} + v/μ²` for `Y ≥ 0` | the paper's last steps are wrong, and its variance bound does not reach the stated constant at any `λ > 0` | E8 |
| Theorem 2 for `λ = 0` ([`Wastral.theorem2_naive`](../../Wastral/Length/Theorem2.lean#L554), [`Wastral.theorem2_variable`](../../Wastral/Length/Theorem2.lean#L640)) | the standardized means of the weighted and unweighted gaps differ by a constant factor, and Berry–Esseen turns this into a gap of `Θ(1)` between the probabilities | for `λ = 0` the length weights are the unweighted ones (under the variable-rate model the rates vanish almost surely), so the two probabilities are equal | at `λ = 0` the two standardized means coincide and the paper's argument gives no inequality | E9 |

The variance bound replaces the paper's whole variance argument: the formal proof does not go
through (12) and (14), but bounds the second moment of `X_G` directly (`X_G² = w(ab|cd)² + w(ac|bd)²`,
the two topologies excluding each other). It bounds `E[e^{-2 s}]`, for the SU length `s` of the two
cherry paths of a fixed gene tree, by `e^{-2λℓ} + Var(s)/(λℓ)²` with `Var(s) ≤ ε² ℓ²`, and checks
that the resulting constant exceeds the printed one with the proof's `ε`
([`Wastral.prop3_variance_le`](../../Wastral/Length/Proposition3.lean#L359)). The mean is bounded as in the paper, through (11) and (13).

The other proofs follow the paper's. Where the paper leaves a step out, the formal proof supplies
it along the paper's route:

- (9) and Theorem 1: from positive expected gaps to consistency, by the strong law of large numbers
  for the score of each quartet tree, then condition (6) on the sample scores and the unique
  optimum.
- Remark 1: the per-quartet consistency is combined over the finitely many quartet trees by a
  union bound, as in the paper; the formal proof applies it to the null sets on which the sample
  scores fail to converge (a finite union of null sets is null), which avoids the level `ε′` of
  E13.
- The densities and the symmetries of the supplement (`supp:fX`, `supp:sym`), which the paper reads
  off the coalescent, are proved from its sources: each gene tree is written case by case as a
  function of the waiting times and the choices of pairs, and the symmetries are maps of the choices
  that preserve their law. Under the variable-rate model the paper says that the symmetries "follow
  the same logic"; the formal proof uses the same maps, with the rates above the root shared by all
  lineages.
- Proposition 3: `Var[X_G] = Θ_f(1)` under the variable-rate model, which the paper states without
  argument, from `Var[X_G] ≥ E[X_G²] - E[X_G]²` with Jensen's inequality and `E[X_G] ≤ 1 - e^{-f}`.
- Theorem 3: the trees that the dynamic program searches are the placements (E10).
- Theorem 6: the proof takes `S′_i = S*` at line 26, which needs every species of `T` in `S′_i`.
  Under (6) no species is left over after the refinement of the edges (`C_∅ = ∅`, the claim of the
  proof of Theorem 5, `supp:Ce`), and the formal proof uses that claim.
- Theorem 5 and Proposition 8: the structure of the sets `C_e` ("it is easy to verify"), and
  `C_∅ = ∅` ("it is easy to confirm"). The step "since `|T_i| ∼ Binomial(n, 1/√n)`, with high
  probability `|T_i| = O(√n)`" is closed by Markov's inequality with `E|T_i| = √n`. It gives
  `|T_i| ≤ M√n` with probability at least `1 - 1/M`, weaker than the binomial concentration the
  paper invokes, and enough for the "arbitrarily high probability" of Theorem 5. The formal bound
  also drops the factor `log log n` of the proof, since `log(√n log n) ≤ log n`.

The route check records, with their reasons, the uses of results that the paper's proofs take for
granted ([`route_differences.tsv`](route_differences.tsv)): the naive model's `E[X_G]` in the proof
of Proposition 3; the construction's laws in the moments of `Y_G`; the special cases of the hybrid
weight in Remarks 1 and 2, and the assumptions of Theorem 2, rather than its conclusion, in
Remark 1; the tree that `Place` returns, from the dynamic program and its search space, in
Proposition 4; and the merge of line 21 (`dac:merge`) and `C_∅ = ∅` in Theorem 6.

The marginalization of the coalescent with coalescence times ([`Wastral.marginal_quartet`](../../Wastral/Length/MSCTimes/Marginal.lean#L50)), which
Remark 1 uses on `n` taxa without stating it, is proved population by population: in one
population, the events among the lineages ancestral to the quartet follow Kingman's coalescent on
those lineages, by induction on the number of lineages, with the first event after an `Exp(C(i, 2))`
time merging two of the `j` marked lineages with probability `C(j, 2)/C(i, 2)` and the thinning
identity `Exp(a) = (a/r) Exp(r) + (1 - a/r) Exp(r) * Exp(a)`; consecutive populations that the quartet
crosses with no marked lineage entering concatenate by memorylessness; and the sources of distinct
populations are independent.

These claims have no proof in the paper, and the formalization proves them by arguments of its own:

- Corollary 1 (a placement compatible with `S*` under (6)), stated after Theorem 3 without proof:
  from Theorem 3 and the fact that a binary tree is determined by its quartet trees
  ([`Wastral.placeSpecies_agrees`](../../Wastral/Algorithm/NaivePlacement.lean#L815));
- `length:shorter` (gene trees that match the species tree have shorter terminal branches on
  average), by the derivative at `0` of the Laplace transform of the cherry lengths
  ([`Wastral.length_shorter`](../../Wastral/Length/Moments.lean#L2217));
- the localPP claim of the Discussion, where it holds (E3). With `t = σ(u) = e^u/(e^u + 2)`, the
  weight `h` of a count `c x` among `c s` is `(2/3)^{cs}` times `Φ(x, c) = ∫₀^∞ e^{c G_x(u) + P(u)} du`,
  with `G_x(u) = x u - s log((e^u + 2)/3)` concave and `P` the log-density of the prior; it suffices
  that `Φ(x₁, c)/Φ(x₂, c)` is nondecreasing in `c` for `x₂ < x₁`. After `v = c u`,
  `c Φ(x, c) = ∫₀^∞ e^{x v} k_c(v) dv` with a kernel `k_c` that does not depend on `x`. Two facts
  conclude: `c Φ(x, c)` is nondecreasing in `c` (a sign-change argument on `c′e^{c′G} - c e^{cG}`),
  and `log k_{c′} - log k_c` vanishes at `0` and changes sign at most once, from `-` to `+`, so that
  `k_{c′}/k_c` has nonnegative covariance with the increasing `e^{(x₁ - x₂)v}`
  ([`MeasureTheory.setIntegral_mul_nonneg_of_signChange`](../../Wastral/Basic/MeasureTheory/Integral/SignChange.lean#L22)). The argument uses only pointwise
  inequalities, the mean value theorem and the fundamental theorem of calculus.

## 8. What each result depends on

Every result below depends only on the axioms [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and so
does every declaration of the library; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks both and prints this table.

<!-- generated: lake env lean scripts/Audit.lean -->
| Result | Lean | Results from prior work used |
| --- | --- | --- |
| msc-quartet: prob_displays_abcd | [`Wastral.QuartetSpeciesTree.prob_displays_abcd`](../../Wastral/Length/Coalescent.lean#L1565) | none |
| msc-quartet: prob_displays_acbd | [`Wastral.QuartetSpeciesTree.prob_displays_acbd`](../../Wastral/Length/Coalescent.lean#L1597) | none |
| msc-quartet: prob_displays_adbc | [`Wastral.QuartetSpeciesTree.prob_displays_adbc`](../../Wastral/Length/Coalescent.lean#L1629) | none |
| msc-quartet: mscProb_eq_displayCF | [`Wastral.mscProb_eq_displayCF`](../../Wastral/Support/Model.lean#L130) | [`External.Degnan2013.displayCF_matching`](../../Wastral/External/Degnan2013/FourTaxa.lean#L40), [`External.Degnan2013.displayCF_other`](../../Wastral/External/Degnan2013/FourTaxa.lean#L52) |
| intro:quartets: card_quartets | [`Wastral.card_quartets`](../../Wastral/Score/Quartets.lean#L23) | none |
| hybrid:special: weightHybrid_withLengthZero | [`Wastral.GeneTreeData.weightHybrid_withLengthZero`](../../Wastral/Score/Bridge.lean#L451) | none |
| hybrid:special: weightHybrid_withSupportOne | [`Wastral.GeneTreeData.weightHybrid_withSupportOne`](../../Wastral/Score/Bridge.lean#L467) | none |
| hybrid:special: weightHybrid_withLengthZero_withSupportOne | [`Wastral.GeneTreeData.weightHybrid_withLengthZero_withSupportOne`](../../Wastral/Score/Bridge.lean#L482) | none |
| eq:W-tri: tripartitionWeight_eq_half_sum | [`Wastral.tripartitionWeight_eq_half_sum`](../../Wastral/Score/Bridge.lean#L719) | none |
| eq:W-tri: two_mul_score_eq_sum_tripartitionWeight | [`Wastral.two_mul_score_eq_sum_tripartitionWeight`](../../Wastral/Score/Bridge.lean#L776) | none |
| model:alpha1: estLaw_one | [`Wastral.estLaw_one`](../../Wastral/Support/Model.lean#L410) | none |
| model:alpha1: estLaw_zero_of_unbiased | [`Wastral.estLaw_zero_of_unbiased`](../../Wastral/Support/Model.lean#L416) | none |
| model:worst: estLaw_worst | [`Wastral.estLaw_worst`](../../Wastral/Support/Model.lean#L430) | none |
| model:unbiased: unbiased_gap | [`Wastral.unbiased_gap`](../../Wastral/Support/Model.lean#L775) | none |
| model:unbiased: unbiased_gap_pos_iff | [`Wastral.unbiased_gap_pos_iff`](../../Wastral/Support/Model.lean#L793) | none |
| tab:1: table1 | [`Wastral.table1`](../../Wastral/Support/Model.lean#L469) | none |
| tab:2: table2_delta | [`Wastral.table2_delta`](../../Wastral/Support/Model.lean#L484) | none |
| tab:2: table2_weight | [`Wastral.table2_weight`](../../Wastral/Support/Model.lean#L514) | none |
| tab:2: table2_delta_alt | [`Wastral.table2_delta_alt`](../../Wastral/Support/Model.lean#L582) | none |
| tab:2: table2_weight_alt | [`Wastral.table2_weight_alt`](../../Wastral/Support/Model.lean#L606) | none |
| tab:2: table2_weight_false | [`Wastral.table2_weight_false`](../../Wastral/Support/Model.lean#L568) | none |
| supp:lem1: lemma1_unweighted | [`Wastral.lemma1_unweighted`](../../Wastral/Support/Model.lean#L638) | none |
| supp:lem1: lemma1_weighted | [`Wastral.lemma1_weighted`](../../Wastral/Support/Model.lean#L662) | none |
| supp:lem1: lemma1_weighted_false | [`Wastral.lemma1_weighted_false`](../../Wastral/Support/Model.lean#L678) | none |
| prop:1: prop1_unweighted | [`Wastral.prop1_unweighted`](../../Wastral/Support/Model.lean#L696) | none |
| prop:1: prop1_weighted | [`Wastral.prop1_weighted`](../../Wastral/Support/Model.lean#L722) | none |
| prop:1: prop1_weighted_false | [`Wastral.prop1_weighted_false`](../../Wastral/Support/Model.lean#L750) | none |
| eq:9: consistent_of_gap | [`Wastral.consistent_of_gap`](../../Wastral/Support/Consistency.lean#L139) | none |
| eq:9: inconsistent_of_reversed_gap | [`Wastral.inconsistent_of_reversed_gap`](../../Wastral/Support/Consistency.lean#L244) | none |
| thm:1: theorem1_four_taxa | [`Wastral.theorem1_four_taxa`](../../Wastral/Support/Consistency.lean#L459) | none |
| thm:1: consistent_of_DStrict | [`Wastral.consistent_of_DStrict`](../../Wastral/Support/Consistency.lean#L621) | none |
| thm:1: theorem1_consistency | [`Wastral.theorem1_consistency`](../../Wastral/Support/Consistency.lean#L679) | none |
| thm:1: theorem1_identity | [`Wastral.theorem1_identity`](../../Wastral/Support/Theorem1.lean#L73) | none |
| thm:1: theorem1_point | [`Wastral.theorem1_point`](../../Wastral/Support/Theorem1.lean#L83) | none |
| thm:1: theorem1 | [`Wastral.theorem1`](../../Wastral/Support/Theorem1.lean#L129) | none |
| thm:1: theorem1_strict | [`Wastral.theorem1_strict`](../../Wastral/Support/Theorem1.lean#L140) | none |
| fig1:darkness: fig1_darkness | [`Wastral.fig1_darkness`](../../Wastral/Support/Figure1.lean#L198) | none |
| fig1:species-less: fig1_species_less | [`Wastral.fig1_species_less`](../../Wastral/Support/Figure1.lean#L341) | none |
| fig1:highlight: fig1_highlight | [`Wastral.fig1_highlight`](../../Wastral/Support/Figure1.lean#L103) | none |
| fig1:highlight: fig1_highlight_moderate | [`Wastral.fig1_highlight_moderate`](../../Wastral/Support/Figure1.lean#L123) | none |
| fig1:beta: fig1_beta | [`Wastral.fig1_beta`](../../Wastral/Support/Figure1.lean#L151) | none |
| fig1:band: fig1_band | [`Wastral.fig1_band`](../../Wastral/Support/Figure1.lean#L415) | none |
| fig1:band: fig1_band_length | [`Wastral.fig1_band_length`](../../Wastral/Support/Figure1.lean#L532) | none |
| eq:10: sourcesLaw_clock | [`Wastral.sourcesLaw_clock`](../../Wastral/Length/Coalescent.lean#L537) | none |
| eq:10: sourcesLaw_pick3 | [`Wastral.sourcesLaw_pick3`](../../Wastral/Length/Coalescent.lean#L547) | none |
| eq:10: sourcesLaw_pick4 | [`Wastral.sourcesLaw_pick4`](../../Wastral/Length/Coalescent.lean#L557) | none |
| eq:10: indepFun_clocks_picks | [`Wastral.indepFun_clocks_picks`](../../Wastral/Length/Coalescent.lean#L568) | none |
| eq:10: geneTree_rootedDist | [`Wastral.QuartetSpeciesTree.geneTree_rootedDist`](../../Wastral/Length/Coalescent.lean#L1538) | none |
| supp:fX: supp_fX_caterpillar | [`Wastral.supp_fX_caterpillar`](../../Wastral/Length/Moments.lean#L445) | none |
| supp:fX: supp_fX_balanced_shallow | [`Wastral.supp_fX_balanced_shallow`](../../Wastral/Length/Moments.lean#L466) | none |
| supp:fX: supp_fX_balanced_deep | [`Wastral.supp_fX_balanced_deep`](../../Wastral/Length/Moments.lean#L539) | none |
| supp:sym: supp_sym_caterpillar | [`Wastral.supp_sym_caterpillar`](../../Wastral/Length/Moments.lean#L637) | none |
| supp:sym: supp_sym_balanced | [`Wastral.supp_sym_balanced`](../../Wastral/Length/Moments.lean#L685) | none |
| supp:sym: supp_sym_variable_caterpillar | [`Wastral.supp_sym_variable_caterpillar`](../../Wastral/Length/Proposition3.lean#L153) | none |
| supp:sym: supp_sym_variable_balanced | [`Wastral.supp_sym_variable_balanced`](../../Wastral/Length/Proposition3.lean#L204) | none |
| eq:11: eq11 | [`Wastral.eq11`](../../Wastral/Length/Moments.lean#L783) | none |
| eq:11: eq11_eq12_variable | [`Wastral.eq11_eq12_variable`](../../Wastral/Length/Proposition3.lean#L237) | none |
| eq:12: eq12 | [`Wastral.eq12`](../../Wastral/Length/Moments.lean#L794) | none |
| eq:13: eq13 | [`Wastral.eq13`](../../Wastral/Length/Moments.lean#L807) | none |
| eq:13: eq13_eq14_variable | [`Wastral.eq13_eq14_variable`](../../Wastral/Length/Proposition3.lean#L286) | none |
| eq:14: eq14 | [`Wastral.eq14`](../../Wastral/Length/Moments.lean#L818) | none |
| supp:prop2:integrals: integrals_caterpillar | [`Wastral.integrals_caterpillar`](../../Wastral/Length/Moments.lean#L1041) | none |
| supp:prop2:integrals: integrals_balanced | [`Wastral.integrals_balanced`](../../Wastral/Length/Moments.lean#L1362) | none |
| prop:2: naive_mean | [`Wastral.naive_mean`](../../Wastral/Length/Moments.lean#L1620) | none |
| prop:2: naive_second_moment | [`Wastral.naive_second_moment`](../../Wastral/Length/Moments.lean#L1638) | none |
| prop:2: prop2 | [`Wastral.prop2`](../../Wastral/Length/Proposition2.lean#L199) | none |
| prop:2: prop2_printed_false | [`Wastral.prop2_printed_false`](../../Wastral/Length/Proposition2.lean#L252) | none |
| prop:3: prop3 | [`Wastral.prop3`](../../Wastral/Length/Proposition3.lean#L613) | none |
| prop:3: prop3_variance_le | [`Wastral.prop3_variance_le`](../../Wastral/Length/Proposition3.lean#L359) | none |
| prop:3: prop3_segment | [`Wastral.prop3_segment`](../../Wastral/Length/Proposition3.lean#L753) | none |
| prop:3: prop3_printed_false | [`Wastral.prop3_printed_false`](../../Wastral/Length/Proposition3.lean#L1025) | none |
| prop:3: prop3_counterexample | [`Wastral.prop3_counterexample`](../../Wastral/Length/Proposition3.lean#L882) | none |
| thm2:Y: topoY_mean | [`Wastral.topoY_mean`](../../Wastral/Length/Moments.lean#L1962) | none |
| thm2:Y: topoY_variance | [`Wastral.topoY_variance`](../../Wastral/Length/Moments.lean#L1971) | none |
| thm2:Y: topoY_standardizedMean | [`Wastral.topoY_standardizedMean`](../../Wastral/Length/Moments.lean#L2058) | none |
| thm:2: theorem2_naive_gap | [`Wastral.theorem2_naive_gap`](../../Wastral/Length/Theorem2.lean#L495) | [`External.BerryEsseen.berryEsseen`](../../Wastral/External/BerryEsseen/Statement.lean#L42) |
| thm:2: theorem2_naive | [`Wastral.theorem2_naive`](../../Wastral/Length/Theorem2.lean#L554) | [`External.BerryEsseen.berryEsseen`](../../Wastral/External/BerryEsseen/Statement.lean#L42) |
| thm:2: theorem2_variable_gap | [`Wastral.theorem2_variable_gap`](../../Wastral/Length/Theorem2.lean#L574) | [`External.BerryEsseen.berryEsseen`](../../Wastral/External/BerryEsseen/Statement.lean#L42) |
| thm:2: theorem2_variable | [`Wastral.theorem2_variable`](../../Wastral/Length/Theorem2.lean#L640) | [`External.BerryEsseen.berryEsseen`](../../Wastral/External/BerryEsseen/Statement.lean#L42) |
| thm:2: theorem2_segment | [`Wastral.theorem2_segment`](../../Wastral/Length/Theorem2.lean#L664) | [`External.BerryEsseen.berryEsseen`](../../Wastral/External/BerryEsseen/Statement.lean#L42) |
| thm:2: theorem2_printed_false | [`Wastral.theorem2_printed_false`](../../Wastral/Length/Theorem2.lean#L684) | [`External.BerryEsseen.berryEsseen`](../../Wastral/External/BerryEsseen/Statement.lean#L42) |
| length:shorter: length_shorter | [`Wastral.length_shorter`](../../Wastral/Length/Moments.lean#L2217) | none |
| tab:S1: counterOne_leaf | [`Wastral.counterOne_leaf`](../../Wastral/Algorithm/Counters.lean#L1239) | none |
| tab:S1: counterOne_node | [`Wastral.counterOne_node`](../../Wastral/Algorithm/Counters.lean#L1267) | none |
| tab:S1: counterPlus_node_self | [`Wastral.counterPlus_node_self`](../../Wastral/Algorithm/Counters.lean#L1284) | none |
| tab:S1: counterPlus_node_ne | [`Wastral.counterPlus_node_ne`](../../Wastral/Algorithm/Counters.lean#L1298) | none |
| tab:S1: counterMinus_node_self | [`Wastral.counterMinus_node_self`](../../Wastral/Algorithm/Counters.lean#L1318) | none |
| tab:S1: counterMinus_node_ne | [`Wastral.counterMinus_node_ne`](../../Wastral/Algorithm/Counters.lean#L1345) | none |
| tab:S1: counterThree_node_self | [`Wastral.counterThree_node_self`](../../Wastral/Algorithm/Counters.lean#L1382) | none |
| tab:S1: counterThree_node_ne | [`Wastral.counterThree_node_ne`](../../Wastral/Algorithm/Counters.lean#L1407) | none |
| tab:S1: counterFour_node | [`Wastral.counterFour_node`](../../Wastral/Algorithm/Counters.lean#L1436) | none |
| tab:S1: counterQ_eq_sum_counterFour | [`Wastral.counterQ_eq_sum_counterFour`](../../Wastral/Algorithm/Counters.lean#L1487) | none |
| supp:prop5: colorLeafSet_W_eq | [`Wastral.colorLeafSet_W_eq`](../../Wastral/Algorithm/Counters.lean#L2543) | none |
| supp:prop5: placeState_W_eq | [`Wastral.placeState_W_eq`](../../Wastral/Algorithm/Place.lean#L1394) | none |
| supp:prop6: placeState_W_isSome_of_mem_placements | [`Wastral.placeState_W_isSome_of_mem_placements`](../../Wastral/Algorithm/Place.lean#L1416) | none |
| supp:prop6: isTableTree_of_mem_placements | [`Wastral.isTableTree_of_mem_placements`](../../Wastral/Algorithm/Place.lean#L1266) | none |
| dp:correct: nodeTrace_spec | [`PhyloAstral.nodeTrace_spec`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1331) | none |
| dp:correct: dynamicProgram | [`PhyloAstral.dynamicProgram`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1367) | none |
| dp:correct: optimalTreeDP_spec | [`Wastral.optimalTreeDP_spec`](../../Wastral/Algorithm/DP.lean#L348) | none |
| thm:3: theorem3 | [`PhyloAstral.theorem3`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/NodeDP.lean#L1349) | none |
| thm:3: optimalTreeDP_optimal_of_placeEntries | [`Wastral.optimalTreeDP_optimal_of_placeEntries`](../../Wastral/Algorithm/Place.lean#L1447) | none |
| thm:3: placeSpecies_optimal | [`Wastral.placeSpecies_optimal`](../../Wastral/Algorithm/Place.lean#L1489) | none |
| thm:3: isTableTree_iff_mem_placements | [`Wastral.isTableTree_iff_mem_placements`](../../Wastral/Algorithm/Place.lean#L1428) | none |
| thm:3: placeState_dpScore_eq_bot | [`Wastral.placeState_dpScore_eq_bot`](../../Wastral/Algorithm/Place.lean#L1513) | none |
| supp:cor1: placeSpecies_agrees | [`Wastral.placeSpecies_agrees`](../../Wastral/Algorithm/NaivePlacement.lean#L815) | none |
| thm:4: naivePlacement_agrees | [`Wastral.naivePlacement_agrees`](../../Wastral/Algorithm/NaivePlacement.lean#L1163) | none |
| thm:4: naivePlacement_eq | [`Wastral.naivePlacement_eq`](../../Wastral/Algorithm/NaivePlacement.lean#L1207) | none |
| thm:4: naivePlacement_eq_of_weighting | [`Wastral.naivePlacement_eq_of_weighting`](../../Wastral/Algorithm/NaivePlacement.lean#L1224) | none |
| rem:1: naivePlacement_consistent | [`Wastral.naivePlacement_consistent`](../../Wastral/Algorithm/Consistency.lean#L49) | none |
| rem:1: remark1_support | [`Wastral.remark1_support`](../../Wastral/Support/Remark1.lean#L65) | none |
| rem:1: remark1_naive | [`Wastral.remark1_naive`](../../Wastral/Length/Remark1.lean#L156) | none |
| rem:1: remark1_variable | [`Wastral.remark1_variable`](../../Wastral/Length/Remark1.lean#L202) | none |
| supp:prop7: colorNode_calls_le_of_laminar | [`Wastral.colorNode_calls_le_of_laminar`](../../Wastral/Algorithm/Cost.lean#L248) | none |
| supp:prop7: colorNode_visits_le_of_laminar | [`Wastral.colorNode_visits_le_of_laminar`](../../Wastral/Algorithm/Cost.lean#L328) | none |
| supp:prop7: colorNode_calls_le | [`Wastral.colorNode_calls_le`](../../Wastral/Algorithm/Cost.lean#L353) | none |
| supp:prop7: colorNode_calls_sum_le | [`Wastral.colorNode_calls_sum_le`](../../Wastral/Algorithm/Cost.lean#L362) | none |
| supp:prop7: colorNode_visits_le | [`Wastral.colorNode_visits_le`](../../Wastral/Algorithm/Cost.lean#L377) | none |
| supp:cor2: placeSpecies_cost_le | [`Wastral.placeSpecies_cost_le`](../../Wastral/Algorithm/Cost.lean#L574) | none |
| prop:4: naivePlacement_cost_le | [`Wastral.naivePlacement_cost_le`](../../Wastral/Algorithm/Cost.lean#L792) | none |
| prop4:worst: naivePlacement_cost_le_of_height_le | [`Wastral.naivePlacement_cost_le_of_height_le`](../../Wastral/Algorithm/Cost.lean#L851) | none |
| prop4:worst: naivePlacement_cost_le_of_nodup | [`Wastral.naivePlacement_cost_le_of_nodup`](../../Wastral/Algorithm/Cost.lean#L871) | none |
| dac:2m-3: card_edgesOf | [`Wastral.card_edgesOf`](../../Wastral/Algorithm/DAC.lean#L210) | none |
| dac:merge: exists_merge | [`Wastral.exists_merge`](../../Wastral/Algorithm/DAC.lean#L1195) | none |
| supp:Ce: dacRound_orphans_eq_nil | [`Wastral.dacRound_orphans_eq_nil`](../../Wastral/Algorithm/DAC.lean#L2100) | none |
| supp:Ce: dacRound_groups_eq_pathSpecies | [`Wastral.dacRound_groups_eq_pathSpecies`](../../Wastral/Algorithm/DAC.lean#L2114) | none |
| thm:6: twoStepPlacement_eq | [`Wastral.twoStepPlacement_eq`](../../Wastral/Algorithm/DAC.lean#L2636) | none |
| thm:6: subsampleProb_card_lt_four_pos | [`Wastral.subsampleProb_card_lt_four_pos`](../../Wastral/Algorithm/DAC.lean#L2738) | none |
| supp:prop8: subsampleProb_exists_pathSpecies_le | [`Wastral.subsampleProb_exists_pathSpecies_le`](../../Wastral/Algorithm/DAC.lean#L2812) | none |
| supp:prop8: pathSpecies_prob_tendsto | [`Wastral.pathSpecies_prob_tendsto`](../../Wastral/Algorithm/DAC.lean#L2886) | none |
| thm:5: twoStepPlacement_cost | [`Wastral.twoStepPlacement_cost`](../../Wastral/Algorithm/DAC.lean#L3507) | none |
| thm:5: subsampleProb_card_lt_four_le | [`Wastral.subsampleProb_card_lt_four_le`](../../Wastral/Algorithm/DAC.lean#L3308) | none |
| opt:2.5: twoStepPlacement_cost_rpow | [`Wastral.twoStepPlacement_cost_rpow`](../../Wastral/Algorithm/DAC.lean#L3798) | none |
| rem:2: twoStepPlacement_consistent | [`Wastral.twoStepPlacement_consistent`](../../Wastral/Algorithm/Consistency.lean#L69) | none |
| rem:2: remark2_support | [`Wastral.remark2_support`](../../Wastral/Support/Remark1.lean#L87) | none |
| rem:2: remark2_naive | [`Wastral.remark2_naive`](../../Wastral/Length/Remark1.lean#L178) | none |
| rem:2: remark2_variable | [`Wastral.remark2_variable`](../../Wastral/Length/Remark1.lean#L238) | none |
| disc:nphard: score_unweighted_eq_astral | [`Wastral.score_unweighted_eq_astral`](../../Wastral/Algorithm/Hardness.lean#L61) | none |
| disc:nphard: npHard | [`Wastral.npHard`](../../Wastral/Algorithm/Hardness.lean#L79) | [`Astral.mqsst_npHard`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/NPHard.lean#L375) |
| bs:quadripartition: quadripartition_quartet | [`Wastral.quadripartition_quartet`](../../Wastral/BranchSupport/Defs.lean#L238) | none |
| bs:reduce: x1_unweighted | [`Wastral.x1_unweighted`](../../Wastral/BranchSupport/Defs.lean#L501) | none |
| bs:identical: normalizedCount_eq_perGene_of_const | [`Wastral.normalizedCount_eq_perGene_of_const`](../../Wastral/BranchSupport/Defs.lean#L550) | none |
| bs:identical: x1_unweighted_eq_perGene | [`Wastral.x1_unweighted_eq_perGene`](../../Wastral/BranchSupport/Defs.lean#L567) | none |
| bs:only-when: normalizedCount_eq_perGene_iff | [`Wastral.normalizedCount_eq_perGene_iff`](../../Wastral/BranchSupport/Defs.lean#L604) | none |
| bs:old-votes: perGeneNormalizedCount_votes | [`Wastral.perGeneNormalizedCount_votes`](../../Wastral/BranchSupport/Defs.lean#L640) | none |
| bs:new-votes: normalizedCount_votes | [`Wastral.normalizedCount_votes`](../../Wastral/BranchSupport/Defs.lean#L652) | none |
| disc:localpp-decrease: totalVote_le_card | [`Wastral.totalVote_le_card`](../../Wastral/BranchSupport/Defs.lean#L665) | none |
| disc:localpp-decrease: localPP_scale_le | [`Wastral.localPP_scale_le`](../../Wastral/BranchSupport/LocalPP.lean#L879) | none |
| disc:localpp-decrease: localPP_normalizedCount_le | [`Wastral.localPP_normalizedCount_le`](../../Wastral/BranchSupport/LocalPP.lean#L914) | none |
| disc:localpp-decrease: localPP_decrease_false | [`Wastral.localPP_decrease_false`](../../Wastral/BranchSupport/LocalPP.lean#L125) | none |
<!-- end generated -->

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) confirms that every proof uses the results that the
paper's proof cites, except the differences recorded, each with its reason, in
[`route_differences.tsv`](route_differences.tsv).

## 9. Not formalized

- The simulation studies and the analyses of empirical data, and the paper's statements about them.
- The remark after Proposition 4 that the hierarchical decomposition tree (HDT) of Brodal et al.
  (2013) could reduce the running time to `O(k n² log² n)`: the paper gives no algorithm.
- "Our assumptions are sufficient but not necessary": a remark about the method of proof.
- The conjecture after Remark 1 that wASTRAL-h is consistent under similar assumptions (Section 11).

## 10. The paper in the literature

The search was made on 2026-12-06. It used Crossref (the paper's record, its `updates` filter, and the
records of the works below), the bioRxiv and arXiv APIs, Europe PMC, the citation lists of OpenAlex
and Semantic Scholar, web search, and the full texts of the works. For formalizations it used
GitHub code search, the Lean package registry Reservoir, the source of Mathlib at the commit this
repository pins, and the pages of the Isabelle libraries. Earlier work was found from the paper's
references and from those of the works found. Most works that cite the paper are empirical studies
that run its software. The citing works were screened by title and then by abstract, and kept when
they state a mathematical or algorithmic result, or a method, about weighted quartet scores, their
consistency or sample complexity, or placement-based search. Each statement below comes from the
work's abstract, or from its text where marked "(text read)". Preprints are reported as claimed.

The paper: Chao Zhang, Siavash Mirarab, "Weighting by gene tree uncertainty improves accuracy of
quartet-based species trees", Molecular Biology and Evolution 39(12): msac215, Advance Access
2022-10-06, <https://doi.org/10.1093/molbev/msac215>, PMC9750496. Preprint: bioRxiv
<https://doi.org/10.1101/2022.02.19.481132>, v1 posted 2022-02-20, v2 2022-07-13. The two preprint
abstracts are identical. The journal abstract differs in wording: "original ASTRAL" becomes
"unweighted ASTRAL", "weighting dramatically improves accuracy in a wide range of simulations"
becomes "weighting improves accuracy across many conditions", "More consequentially" becomes "Our
simulations show that", and "dramatically improves the utility" becomes "improves the utility". The full texts of the preprint versions
could not be retrieved (bioRxiv refuses automated requests), so their statements were not compared
with the journal's. Software: <https://github.com/chaoszhang/ASTER>; data: Dryad
<https://doi.org/10.6076/D1WK5R>.

### Before the paper

- **ASTRAL.** S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, "ASTRAL:
  genome-scale coalescent-based species tree estimation", Bioinformatics 30(17): i541-i548, 2014,
  <https://doi.org/10.1093/bioinformatics/btu462>. Published. ASTRAL looks for the binary tree, with
  bipartitions from a set `X`, that shares the most quartet trees with the input gene trees, by a
  dynamic program over clusters. Its Theorem 1: the dynamic program solves this constrained problem
  in polynomial time. Its Theorem 2: ASTRAL is statistically consistent under the multispecies
  coalescent, given true gene trees (text read; formalized in lean4-astral). With the weights (2),
  wASTRAL's score is ASTRAL's; the paper changes the weight of each gene tree quartet and the search.
- **ASTRAL-II and ASTRAL-III.** S. Mirarab, T. Warnow, "ASTRAL-II: coalescent-based species tree
  estimation with many hundreds of taxa and thousands of genes", Bioinformatics 31(12): i44-i52,
  2015, <https://doi.org/10.1093/bioinformatics/btv234>. Published. It computes the weights of the
  dynamic program in `O(nk|X|²)` (its Theorem 2), enlarges `X` by heuristics, keeps consistency, and
  reports no gain in accuracy from contracting gene tree branches with low SH-like support. C. Zhang,
  M. Rabiee, E. Sayyari, S. Mirarab, "ASTRAL-III: polynomial time species tree reconstruction from
  partially resolved gene trees", BMC Bioinformatics 19 (Suppl 6): 153, 2018,
  <https://doi.org/10.1186/s12859-018-2129-y>. Published. It keeps `|X| = O(nk)`, scores a polytomy
  in linear time, and runs in `O((nk)^{1.726} D)` with `D = O(nk)` (text read). Its abstract reports
  that contracting branches with very low support (below about 10%) improves accuracy, while overly
  aggressive filtering is harmful. wASTRAL takes this contraction as the practice to replace, and
  ASTRAL-III's worst case `O((kn)^{2.73})` as the running time to compare with. The search spaces
  differ: ASTRAL-III draws bipartitions from the gene trees, while wASTRAL's dynamic program draws
  tripartitions from its own greedy placement trees (Algorithm S2), whose weighted scores the
  placement step computes.
- **The four-taxon probabilities of the multispecies coalescent.** E. S. Allman, J. H. Degnan, J. A.
  Rhodes, "Identifying the rooted species tree from the distribution of unrooted gene trees under the
  coalescent", J. Math. Biol. 62: 833-862, 2011, <https://doi.org/10.1007/s00285-010-0355-7>,
  arXiv:0912.4472. Published. Section 4.1: on four taxa with internal branch length `t`, the matching
  unrooted gene tree has probability `1 - (2/3)e^{-t}` and each other one `(1/3)e^{-t}`; the unrooted
  species tree is identifiable on four taxa, the rooted one on five or more (text read; formalized in
  lean4-allman2011). J. H. Degnan, "Anomalous unrooted gene trees", Syst. Biol. 62(4): 574-590, 2013,
  <https://doi.org/10.1093/sysbio/syt023>. Published. Its main result: every species tree topology on
  seven taxa or more has branch lengths with anomalous unrooted gene trees. The paper cites Degnan for
  `(1 + 2θ_Q)/3` and `(1 - θ_Q)/3` with `θ_Q = 1 - e^{-d}`, which are Allman et al.'s values with
  `t = d`. The supplement's equation (10), exponential waiting times of rate `C(i, 2)` with `i`
  lineages and a uniform pair, is Kingman's coalescent (J. F. C. Kingman, "The coalescent", Stoch.
  Process. Appl. 13(3): 235-248, 1982, <https://doi.org/10.1016/0304-4149(82)90011-4>; listing
  only); the supplement cites no source for it.
- **Summary methods and gene tree support.** STAR and STEAC (L. Liu, L. Yu, D. K. Pearl, S. V.
  Edwards, Syst. Biol. 58(5): 468-477, 2009, <https://doi.org/10.1093/sysbio/syp031>), MP-EST (L. Liu,
  L. Yu, S. V. Edwards, BMC Evol. Biol. 10: 302, 2010, <https://doi.org/10.1186/1471-2148-10-302>) and
  NJst (L. Liu, L. Yu, Syst. Biol. 60(5): 661-667, 2011, <https://doi.org/10.1093/sysbio/syr027>) are
  proved consistent under the multispecies coalescent given correct gene trees. All published. None
  uses gene tree branch support in its criterion; MP-EST's abstract obtains support for the species
  tree by bootstrapping. Multilocus bootstrapping (T.-K. Seo, Mol. Biol. Evol. 25(5): 960-971, 2008,
  <https://doi.org/10.1093/molbev/msn043>; published) runs a method on bootstrap replicates of the
  gene trees. S. Mirarab, Md. S. Bayzid, T. Warnow, Syst. Biol. 65(3): 366-380, 2016 (online 2014),
  <https://doi.org/10.1093/sysbio/syu063>, published, report conditions where species trees from ML
  gene trees are more accurate than multilocus bootstrapping (text read); the paper cites them for
  this. Md. S. Bayzid, S. Mirarab, B. Boussau, T. Warnow, "Weighted statistical binning", PLoS ONE
  10(6): e0129183, 2015, <https://doi.org/10.1371/journal.pone.0129183>, published, show that
  weighting the re-estimated gene trees of statistical binning by bin size makes the pipeline
  consistent under the multispecies coalescent. That is an earlier case of a weighting that keeps
  consistency, but the weights count genes and do not measure uncertainty.
- **Weighted quartet methods.** Quartet MaxCut (S. Snir, S. Rao, IEEE/ACM TCBB 7(4): 704-718, 2010,
  <https://doi.org/10.1109/TCBB.2008.133>; published) builds a tree from quartet trees by recursive
  max cuts. Weighted QMC (E. Avni, R. Cohen, S. Snir, "Weighted quartets phylogenetics", Syst. Biol.
  64(2): 233-242, 2015, <https://doi.org/10.1093/sysbio/syu087>; published) extends it to weighted
  quartets and weights a quartet of an edge-weighted tree by `(d_h - d_l)/(exp(d_h - d_m) d_h)`, which
  grows with the internal edge and, through the diameter `d_h`, favours short quartets (text read). It
  states no consistency result. wASTRAL's length weight `e^{-(l(a,b)+l(c,d))}` has the same aim of
  down-weighting long quartets. S. Yourdkhani, J. A. Rhodes, "Inferring metric trees from weighted
  quartets via an intertaxon distance", Bull. Math. Biol. 82: 97, 2020,
  <https://doi.org/10.1007/s11538-020-00773-4>, arXiv:2002.04564. Published. From quartet weights
  induced by a metric tree they define intertaxon distances that fit the tree, and obtain consistent
  methods for the metric species tree from topological gene trees under the coalescent. A. Richards,
  L. Kubatko, "Bayesian-weighted triplet and quartet methods for species tree inference", Bull. Math.
  Biol. 83: 93, 2021 (online 2021-07-23), <https://doi.org/10.1007/s11538-021-00918-z>. Published.
  Posterior probabilities of triplets or quartets computed from site data are assembled by weighted
  QMC. Their Theorem 1 proves consistency of the three-taxon maximum a posteriori tree as the number
  of sites grows; for four taxa they write that it "remains unproven" (text read). wQFM (M. Mahbub,
  Z. Wahab, R. Reaz, M. S. Rahman, Md. S. Bayzid; bioRxiv 2020-12-01,
  <https://doi.org/10.1101/2020.11.30.403352>; Bioinformatics 37(21): 3734-3743, 2021,
  <https://doi.org/10.1093/bioinformatics/btab428>; published) amalgamates quartets weighted by their
  frequencies in the gene trees; its preprint title claims statistical consistency. The paper does not
  cite wQFM. All these methods take a weight for every quartet, `Θ(n⁴)` of them; the paper names this
  as the reason they scale poorly, and designs weights computable from `O(n)` gene tree branches.
- **Gene tree uncertainty in a quartet-based summary.** C. Ané, B. Larget, D. A. Baum, S. D. Smith,
  A. Rokas, "Bayesian estimation of concordance among gene trees", Mol. Biol. Evol. 24(2): 412-426,
  2007 (online 2006), <https://doi.org/10.1093/molbev/msl170>, and B. Larget, S. K. Kotha, C. N. Dewey,
  C. Ané, "BUCKy: gene tree/species tree reconciliation with Bayesian concordance analysis",
  Bioinformatics 26(22): 2910-2911, 2010, <https://doi.org/10.1093/bioinformatics/btq539>. Published.
  BUCKy builds a quartet-based population tree from samples of each gene's posterior distribution of
  trees, so that each gene's uncertainty enters the estimate. The paper does not cite it.
- **Gene tree estimation error.** S. Roch, T. Warnow, "On the robustness to gene tree estimation error
  (or lack thereof) of coalescent-based species tree methods", Syst. Biol. 64(4): 663-676, 2015,
  <https://doi.org/10.1093/sysbio/syv016>. Published. Their Theorem 1: under a strict clock and an
  equivariant, triplet-faithful model of gene tree error (biased toward the true gene tree), every
  method with the triplet unanimity property is consistent. Their Theorem 3: without a clock, under
  Jukes–Cantor, two quartet-based methods return the true species tree with probability at least
  `1 - ε` from enough gene trees when the sequence length exceeds a bound in the shortest branch, the
  diameter and the bounds on the rates (text read). S. Roch, M. Nute, T. Warnow, "Long-branch attraction in species tree
  estimation: inconsistency of partitioned likelihood and topology-based summary methods", Syst. Biol.
  68(2): 281-297, 2019 (online 2018-09-21), <https://doi.org/10.1093/sysbio/syy061>. Published. With
  the sequence length per locus bounded, summary methods and partitioned likelihood are not
  consistent, because of long branch attraction. The paper's bias parameter `β_Q` models this effect,
  and its Theorem 1 gives parameters where wASTRAL-s is consistent and unweighted ASTRAL is not.
- **Sample complexity.** S. Shekhar, S. Roch, S. Mirarab, "Species tree estimation using ASTRAL: how
  many genes are enough?", IEEE/ACM TCBB 15(5): 1738-1747, 2018 (early access 2017),
  <https://doi.org/10.1109/TCBB.2017.2757930>, arXiv:1704.06831. Published. Theorem 2.1: exact ASTRAL
  recovers the species tree with high probability from `O(f^{-2} log n)` true gene trees, `f` the
  shortest branch. Theorem 2.2: on four taxa, for every `ε < 1/2` there is `δ` such that, for `f`
  small enough, with at most `δ/f²` gene trees the error probability is at least `ε`. The paper's
  Theorem 2 works in this regime, `k = Θ(f^{-2})`. Their Section 4.1
  adds an unbiased error model: each gene tree quartet is wrong with probability at most `e₀`,
  independently, and both alternatives are equally likely; the bound then keeps its form, with larger
  constants, as long as the matching topology stays the most probable (text read). L. H. Uricchio,
  T. Warnow, N. A. Rosenberg, BMC Bioinformatics 17 (Suppl 14): 417, 2016,
  <https://doi.org/10.1186/s12859-016-1266-4>. Published. They bound the number of gene trees needed
  for every bipartition of the species tree to appear among them, which bounds ASTRAL's default
  search space. That bound does not bear on Algorithm S2, whose search space comes from placement and
  whose consistency rests on condition (6) and Theorem 4. M. Hill, B. Legried, S. Roch, Ann. Appl.
  Probab. 32(6): 4681-4705, 2022, <https://doi.org/10.1214/22-AAP1799>, arXiv:2007.06697 (2020).
  Published. They give sample complexity bounds for quartet methods under coalescence with
  duplication and loss. None of these treats weighted scores.
- **Placement and the dynamic program.** G. S. Brodal, R. Fagerberg, C. N. S. Pedersen, "Computing the
  quartet distance between evolutionary trees in time O(n log n)", Algorithmica 38(2): 377-395, 2004
  (online 2003), <https://doi.org/10.1007/s00453-003-1065-y> (listing; cited by the next work for the
  binary case). G. S. Brodal, R. Fagerberg, T. Mailund, C. N. S. Pedersen, A. Sand, SODA 2013,
  pp. 1814-1832, <https://doi.org/10.1137/1.9781611973105.130>. Published. Quartet distance in
  `O(dn log n)`, by colouring leaves along a traversal that recolours the smaller subtrees, with a
  balanced hierarchical decomposition tree (HDT). U. Mai, S. Mirarab, "Completing gene trees without
  species trees in sub-quadratic time", Bioinformatics 38(6): 1532-1541, 2022 (online 2022-01-03),
  <https://doi.org/10.1093/bioinformatics/btab875>. Published. They extend Brodal et al. to add one
  taxon to a tree so that its quartet distance to `k` reference trees is least, in
  `O(k d² n log² n)` (text read). M. Rabiee, S. Mirarab, "INSTRAL: discordance-aware phylogenetic
  placement using quartet scores", Syst. Biol. 69(2): 384-391, 2020 (online 2019-08-12),
  <https://doi.org/10.1093/sysbio/syz045>. Published. It places a new species on an existing species
  tree with ASTRAL's quartet score. The dynamic program over allowed clusters for quartet optimization
  goes back to D. Bryant, M. Steel, J. Algorithms 38(1): 237-259, 2001,
  <https://doi.org/10.1006/jagm.2000.1133> (as read in lean4-astral's report). The NP-hardness the
  Discussion invokes is M. Lafond, C. Scornavacca, Theor. Comput. Sci. 769: 1-17, 2019,
  <https://doi.org/10.1016/j.tcs.2018.10.005>, arXiv:1610.00505 (published).
- **Branch support.** E. Sayyari, S. Mirarab, "Fast coalescent-based computation of local branch
  support from quartet frequencies", Mol. Biol. Evol. 33(7): 1654-1668, 2016,
  <https://doi.org/10.1093/molbev/msw079>. Published. It defines the local posterior probability of a
  branch from the quartet frequencies around it. The paper's equation (7) weights each gene's quartet
  counts and normalizes them; with all weights `1` it becomes equation (8), which agrees with the
  original when every gene has the same number of quartets around the branch (no missing data) and
  can differ otherwise.
- **Berry–Esseen.** A. C. Berry, Trans. Amer. Math. Soc. 49(1): 122-136, 1941,
  <https://doi.org/10.1090/S0002-9947-1941-0003498-3>; C.-G. Esseen, Ark. Mat. Astr. Fys. 28A(9):
  1-19, 1942 (no DOI). The supplement uses the theorem in the proof of Theorem 2 (p. 42).

Earlier proofs of the paper's results:

- The remark that unweighted ASTRAL stays consistent when the bias vanishes ("easy to prove", not
  proved in the paper) is close to Shekhar et al.'s Section 4.1, a remark without proof that their
  sample complexity bound keeps its form under an unbiased quartet error model. With `p_i = 1/3`, the
  support model is that model with error probability `e₀ = (2/3)(1 - ᾱ_Q)`, and the gap between the
  matching and each other topology is `(p - r)(1 - 3e₀/2) = θ_Q ᾱ_Q`, the value the audit records for
  the unbiased gap; consistency follows from that positive gap. Roch and Warnow's Theorem 1 is the
  triplet analogue under a clock, and their section on the unrooted case shows that a
  quartet-faithful error alone does not suffice.
- In the proof of Proposition 4 (supplement, Proposition 7), the bound of `O(n log n)` recolourings
  per placement is the smaller-subtree argument of Brodal et al. The time of one unweighted placement with HDTs, `O(k n log² n)` for binary
  trees, is Mai and Mirarab's. The paper's remark that an HDT would give `O(kn² log² n)` for Algorithm
  S2 restates their bound times `n` placements.
- The four-taxon probabilities are Allman et al.'s (and earlier P. Pamilo, M. Nei, Mol. Biol. Evol.
  5(5): 568-583, 1988, <https://doi.org/10.1093/oxfordjournals.molbev.a040517>, for rooted gene
  trees; listing only). The NP-hardness is Lafond and Scornavacca's.
- No earlier statement was found of Proposition 1, Theorem 1, Propositions 2-3, Theorem 2, the
  weighted counters, or Theorems 3-6. In particular no earlier work proves that weighting by support
  or by length keeps a quartet method consistent, or compares the sample complexity of weighted and
  unweighted quartet scores.

### Concurrent work

These works were first posted within about a year of the preprint (2022-02-20). None cites the paper's
results as a basis, and the paper does not cite them.

- Y.-B. Chan, Q. Li, C. Scornavacca, "The large-sample asymptotic behaviour of quartet-based summary
  methods for species tree inference", J. Math. Biol. 85: 22, 2022 (received 2022-02-23, online
  2022-08-17), <https://doi.org/10.1007/s00285-022-01786-4>. Published; no preprint found. On four
  taxa the error probability `P` of quartet maximization from `N` gene trees satisfies
  `ln P ~ f(p) N`, with `f` in closed form in the probability `p` of the correct topology
  (Theorem 1). Theorem 4 allows unequal probabilities
  `p₁ > p₂ ≥ p₃` of the three topologies, so it covers the unweighted score on estimated gene trees
  such as those of the paper's support model. They also derive sample complexity bounds under the
  multispecies coalescent that they state improve on Shekhar et al.'s (text read): their Theorem 6
  gives `N ~ g(l) ln ε` with `g(l) ~ -(4/3) l^{-2}` as the branch length `l → 0`, the regime
  `k = Θ(f^{-2})` of the paper's Theorem 2, and their Theorem 3 holds for every `N`. The paper's
  Theorem 2 compares weighted with unweighted scores in that regime through Berry–Esseen; Chan et al.
  treat no weights from support or length.
- M. Casanellas, J. Fernández-Sánchez, M. Garrote-López, M. Sabaté-Vidales, "Designing weights for
  quartet-based methods when data are heterogeneous across lineages", arXiv:2202.13365 (2022-02-27);
  Bull. Math. Biol. 85: 68, 2023, <https://doi.org/10.1007/s11538-023-01167-y>. Published. They define
  quartet weights (ASAQ) from sequence data by algebraic and semi-algebraic tools, state that ASAQ is
  consistent under the general Markov model, and compare quartet amalgamation methods with these
  weights. The weights come from site patterns, not from gene trees, and are computed for every
  quartet.
- Y. Han, E. K. Molloy, "TREE-QMC: improving quartet graph construction for scalable and accurate
  species tree estimation from gene trees" (preprint; the journal's title is "Improving quartet graph
  construction for scalable and accurate species tree estimation from gene trees"), bioRxiv <https://doi.org/10.1101/2022.06.25.497608> (v1
  2022-06-29, v3 2023-01-03); Genome Res. 33(7): 1042-1052, 2023 (online 2023-05-17),
  <https://doi.org/10.1101/gr.277629.122>. Published. It builds the weighted quartet graph of QMC
  directly from the gene trees, normalizing quartet weights for the artificial taxa of the divide
  phase, in `O(n³k)` for balanced subproblems. The journal version says that weighted ASTRAL "was
  published during our study" and leaves a comparison, and other weighting schemes, to future work.

### Since the paper

**Corrections.** No erratum, correction, retraction or later version of the paper was found. Crossref
lists no update to the DOI, the PMC record carries no correction notice, and web search found none.
No later work found reports a counterexample to, or a slip in, any statement of the paper. The slips
that this audit records in Propositions 2 and 3, in Theorem 2 as printed, in Table 2 and Proposition 1
for `β > 1`, and in Remark 1's union bound (E5, E7-E9, E13) appear in no source found. Two later works
restate the consistency results more broadly than the paper proves them (weighted TREE-QMC and
ASTER, below).

Methods that adopt the weights:

- B. Liu, T. Warnow, "Fast and accurate species trees from weighted internode distances" (the title
  of the preprint and of the WABI paper), "Weighted ASTRID: fast and accurate species trees from
  weighted internode distances" (the journal's): bioRxiv <https://doi.org/10.1101/2022.05.24.493312> (2022-05-26); WABI 2022, LIPIcs 242:
  8, <https://doi.org/10.4230/LIPIcs.WABI.2022.8>; Algorithms Mol. Biol. 18: 6, 2023,
  <https://doi.org/10.1186/s13015-023-00230-6>. Published. "Inspired by" wASTRAL, it weights the
  internode distances of ASTRID by branch support or path length. Its Theorem 2 computes the matrix
  in `O(kn²)`; it restates ASTRID's consistency (Theorem 1) and proves none for the weighted
  distances. It leaves a hybrid weighting to future work (text read).
- Y. Han, E. K. Molloy, "Improved robustness to gene tree incompleteness, estimation errors, and
  systematic homology errors with weighted TREE-QMC", bioRxiv
  <https://doi.org/10.1101/2024.09.27.615467> (2024-09-30); Syst. Biol. 74(5): 758-777, 2025,
  <https://doi.org/10.1093/sysbio/syaf009>. Published. It puts the paper's length, support and hybrid
  weights into the quartet graph of TREE-QMC, at `O((a²b + ab²n + b³n)k)` per subproblem and
  `O(n⁴k)` overall for balanced subproblems, and proves no consistency result. Its Discussion says
  that under the MSC+Error+Support model "weighted ASTRAL-IV is statistically consistent, unlike the
  unweighted method" (text read). The paper proves less: for support weighting, consistency on a
  strictly larger set of parameters than unweighted ASTRAL (Theorem 1; below the band of Figure 1e
  neither method is consistent), and for the default hybrid weighting a conjecture (Remark 1). The
  paper's own Introduction claims more as well (E1).
- N. B. Hasan, A. Biswas, Z. Wahab, M. Mahbub, R. Reaz, Md. S. Bayzid, "Leveraging weighted quartet
  distributions for enhanced species tree inference from genome-wide data", bioRxiv
  <https://doi.org/10.1101/2024.09.15.613103> (2024-09-19); Genome Biol. Evol. 17(9): evaf159, 2025,
  <https://doi.org/10.1093/gbe/evaf159>. Published. An empirical comparison of ways to generate
  weighted quartets; it reports that wQFM on quartets from Bayesian gene tree distributions is more
  accurate than ASTRAL and wASTRAL in its simulations. No theorem.
- N. B. Hasan, Sohaib, Md. S. Bayzid, "QT-WEAVER: correcting quartet distribution improves
  phylogenomic analyses despite gene tree estimation error", bioRxiv
  <https://doi.org/10.1101/2024.11.11.622962> (v1 2024-11-12, v3 2025-03-15); RECOMB-CG 2025, LNCS
  15666, <https://doi.org/10.1007/978-3-031-94928-9_11>. Published. It re-weights the quartet
  distribution induced by estimated gene trees and reports, with wQFM, accuracy above ASTRAL-III and
  wASTRAL in simulations. No theorem.

The search algorithm:

- C. Zhang, S. Mirarab, "ASTRAL-Pro 2: ultrafast species tree reconstruction from multi-copy gene
  family trees", Bioinformatics 38(21): 4949-4950, 2022 (online 2022-09-12),
  <https://doi.org/10.1093/bioinformatics/btac620>. Published. It re-implements ASTRAL-Pro with the
  paper's optimization algorithm, which makes the running time grow linearly rather than
  quadratically with the number of genes. It does not weight quartets.
- Y. Tabatabaee, C. Zhang, T. Warnow, S. Mirarab, "Phylogenomic branch length estimation using
  quartets" (CASTLES), Bioinformatics 39 (Suppl 1): i185-i193, 2023,
  <https://doi.org/10.1093/bioinformatics/btad221>. Published. It estimates species tree branch
  lengths in substitution units from quartets, by an `O(n²k)` dynamic program that "borrows many ideas
  from weighted ASTRAL" (text read). The paper names branch lengths in such units as missing from
  wASTRAL-h.
- S. Arasti, S. Mirarab, "Optimal subtree prune and regraft for quartet score in sub-quadratic time",
  WABI 2023, LIPIcs 273: 4, <https://doi.org/10.4230/LIPIcs.WABI.2023.4>; "Median quartet tree search
  algorithms using optimal subtree prune and regraft", Algorithms Mol. Biol. 19: 12, 2024,
  <https://doi.org/10.1186/s13015-024-00257-3>. Published. A pruned subtree of size `m` is placed
  optimally in `O((n - m) log(n - m) log(n) k)`, which enables SPR hill climbing for the unweighted
  quartet score; they describe ASTER (the paper's search) as rounds of stepwise addition followed by
  an ASTRAL-like dynamic program (text read).
- C. Zhang, R. Nielsen, S. Mirarab, "ASTER: a package for large-scale phylogenomic reconstructions",
  Mol. Biol. Evol. 42(8): msaf172, 2025, <https://doi.org/10.1093/molbev/msaf172>. Published. It
  gathers ASTRAL-IV, wASTRAL, ASTRAL-Pro 3, CASTER and WASTER around one search: greedy placement,
  nearest-neighbour interchanges, and a dynamic program over the tripartitions found, "first
  introduced by Zhang and Mirarab (2022b) for weighted ASTRAL". It says that every tool optimizes a
  score proved statistically consistent for a quartet, that no scalable algorithm yet weights quartets
  of multi-copy genes, and it recommends wASTRAL over ASTRAL-IV (text read). The first claim is
  broader than this paper's results: wASTRAL's default hybrid weighting is only conjectured
  consistent (Remark 1).
- C. Zhang, R. Nielsen, S. Mirarab, "CASTER: direct species tree inference from whole-genome
  alignments", bioRxiv <https://doi.org/10.1101/2023.10.04.560884> (2023-10-06); Science 387(6737):
  eadk9688, 2025, <https://doi.org/10.1126/science.adk9688>. Published. It weights site patterns per
  quartet, some negatively, to obtain a statistically consistent estimator (its Theorem 1), optimized
  with the same search, and compares with wASTRAL in simulations (text read).

Consistency and sample complexity:

- M. Hill, S. Roch, "Lower bounds on the sample complexity of species tree estimation when
  substitution rates vary across loci", Bull. Math. Biol. 87: 152, 2025,
  <https://doi.org/10.1007/s11538-025-01533-y>. Published. With substitution rates varying across
  loci, `Ω(f^{-2})` loci are needed even from metric gene trees. It does not cite the paper, but it
  bears on Theorem 2 and on the role of rate variation there.
- Y. Han, E. K. Molloy, "Quartets enable statistically consistent estimation of cell lineage trees
  under an unbiased error and missingness model", bioRxiv <https://doi.org/10.1101/2023.04.04.535437>
  (2023-04-06); Algorithms Mol. Biol. 18: 19, 2023, <https://doi.org/10.1186/s13015-023-00248-w>.
  Published. Under an unbiased model of errors and missing values in tumour mutation data, the most
  probable quartet identifies the unrooted cell lineage tree on four cells, and maximizing the shared
  quartets is consistent. It is an unbiased-error result in another setting; it treats no weights.
- Z. McNulty, "An improved bipartition cover bound for the multispecies coalescent model",
  arXiv:2604.09509 (v1 2026-04-10, v2 2026-07-28). Preprint. It claims topology-free bounds on the
  number of loci for a bipartition cover that improve on Uricchio et al.'s. It lists wASTRAL among
  methods that restrict the species tree to bipartitions of the gene trees (text read); the paper's
  Algorithm S2 restricts it to tripartitions of its greedy placement trees instead, so the bound
  concerns ASTRAL's default mode.
- W. He, C. Scornavacca, Y.-B. Chan, "The effect of gene tree dependence on summary methods for
  species tree inference", bioRxiv <https://doi.org/10.1101/2024.06.06.597697> (2024-06-09); Peer
  Community Journal 6: e25, 2026,
  <https://doi.org/10.24072/pcjournal.694>. Published. With gene trees dependent through
  recombination, a fixed amount of dependence reduces ASTRAL's effective sample size by a constant
  factor. It expects wASTRAL and other quartet methods to be affected similarly, without testing
  them (text read). The paper's theorems assume independent genes.
- V. Dinh, H. Baños, "Misspecification strikes: ASTRAL can mislead in the presence of hybridization,
  even for non-anomalous scenarios", Mol. Biol. Evol. 42: msaf049, 2025,
  <https://doi.org/10.1093/molbev/msaf049>. Published. Under the network multispecies coalescent,
  ASTRAL can return a tree displayed by no tree of the network. The paper's consistency results assume
  the multispecies coalescent without gene flow; ASTER states the same limitation for the whole family.
### Formalizations

No formalization of this paper or of its theorems outside the collection was found (GitHub code
search for wASTRAL in Lean, and web search). What exists for the results it uses:

- **This formalization** takes the four-taxon probabilities (Degnan 2013, as the paper cites them)
  from lean4-allman2011 through lean4-astral's reduction of a display probability on four taxa, and the
  NP-hardness of MQSST from lean4-astral ([`Astral.mqsst_npHard`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/NPHard.lean#L375)). It builds Kingman's coalescent with
  coalescence times on the two rooted four-taxon shapes ([`Wastral/Length/Coalescent.lean`](../../Wastral/Length/Coalescent.lean)). It proves
  the Berry–Esseen bound with constant `30` by Chen, Goldstein and Shao's Stein-method argument,
  adapted from ProbabilityApproximation (below) ([`Wastral/External/BerryEsseen/README.md`](../../Wastral/External/BerryEsseen/README.md)).
- **lean4-astral** ([formal-phylogenetics/lean4-astral](https://github.com/formal-phylogenetics/lean4-astral),
  published) describes itself as a formalization of ASTRAL (2014) in which every claim of the paper
  and its supplement is proved: the dynamic program solves MQSST (Theorem 1, with operation counts),
  ASTRAL is consistent under the multispecies coalescent for binary species trees (Theorem 2, exact
  and default mode), and MQSST is NP-hard by Lafond and Scornavacca's reduction, through
  lean4-complexity on the CSLib frontier library.
- **lean4-allman2011** ([formal-phylogenetics/lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011),
  published) describes itself as an unconditional formalization of Allman, Degnan, Rhodes 2011,
  including the four-taxon formulas of Section 4.1 ([`Allman2011.fourTaxa_balanced`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/FourTaxa/Formulas.lean#L81),
  [`Allman2011.fourTaxa_caterpillar`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/FourTaxa/Formulas.lean#L97), [`Allman2011.n4_unrootedDist_of_mem`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/8341cf2f2d091844533c8b948ea62e132c064640/Allman2011/Nonbinary/FourTaxa.lean#L186)). It rests on the root
  library [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics), whose
  README lists Kingman's coalescent on forests (jump chain, Tavaré's formula for the number of
  lineages), the multispecies coalescent with marginalization, and ASTRAL's dynamic program.
- **Berry–Esseen.** Mathlib, at the commit this repository pins (`v4.37.0-rc1`, 2026-11-19), proves
  the central limit theorem (`ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum`,
  `Mathlib/Probability/CentralLimitTheorem.lean`) and has no Berry–Esseen theorem. Isabelle's
  HOL-Probability has the central limit theorem (J. Avigad, J. Hölzl, L. Serafin, J. Autom. Reasoning
  59(4): 389-423, 2017, <https://doi.org/10.1007/s10817-017-9404-x>, arXiv:1405.7012); no Berry–Esseen
  entry was found in the Archive of Formal Proofs. In Lean, outside Mathlib, as their documentation
  claims (not built here):
  - [ProbabilityApproximation](https://github.com/Polarnova/ProbabilityApproximation) (Asher Yan with
    ChatGPT 5.6, 2026): nonuniform Berry–Esseen bounds and Bentkus's multivariate bound over convex
    sets; the uniform bound used here comes from its Chen–Shao modules.
  - PaperLib in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
    (AI-generated; its README asks readers to "expect mistakes"): Berry–Esseen for independent sums
    with constant `27`, and Shevtsova's constant `0.4748` for identically distributed summands, stated
    as proved under the standard axioms. Its companion
    [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) formalizes both proofs
    of R. Vershynin, "Two friendly proofs of the Berry–Esseen theorem", arXiv:2602.06234v2.
  - [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) (generated with
    AutoformBot): a Berry–Esseen theorem in `MathlibExt/Probability/BerryEsseen.lean`.
  - [Jiyuan-Tan/CausalSmith](https://github.com/Jiyuan-Tan/CausalSmith) (Esseen's inversion and
    Prawitz smoothing modules) and [CoolRmal/BerryEsseen](https://github.com/CoolRmal/BerryEsseen)
    (bounds on the constant, in progress).
  - [bjbraams/lean-CKMA](https://github.com/bjbraams/lean-CKMA): a Berry–Esseen bound with constant
    `40` by Stein's method in the style of Chen and Shao, with no `sorry`, the route of the bound
    used here.
  The Lean Zulip thread on the status of the central limit theorem ends with a question about
  Berry–Esseen (2026-08-30); no thread on it was found.
- **Kingman's coalescent and the multispecies coalescent.** Mathlib has neither. Besides the
  collection's root library: [SauersML/Descent](https://github.com/SauersML/Descent), "a Lean 4
  formalization of genetics", has coalescent modules (Kingman's generator after Kingman's "On the
  genealogy of large populations", the jump chain, holding times, Λ- and Ξ-coalescents) and the
  three-taxon discordance probability `(2/3)e^{-T}` (module `Descent/Coalescent/GeneTreeDiscordance.lean`).
  ATLAS (above) has proved modules, with no `sorry`, on Kingman's coalescent
  (`Coalescent/Kingman.lean`) and on the multispecies coalescent
  (`PopulationGenetics/MultispeciesCoalescent.lean`), including Tavaré's probabilities and the
  four-taxon unrooted probabilities `1 - (2/3)e^{-t}` and `(1/3)e^{-t}` of Allman, Degnan and Rhodes,
  the fact the paper takes from Degnan (2013). PaperLib (above) has Kingman's coalescent
  (`kingmanCoalescentLaw`, in `Exchangeable.lean`), and
  [cenozoic-works/rhone-theory](https://github.com/cenozoic-works/rhone-theory) a module
  `Kingman.lean`. No formalization of Kingman's coalescent or of the multispecies coalescent
  was found in Isabelle or Coq.
- **ASTRAL's consistency** is formalized only in the collection (lean4-astral and the repositories
  above that use it).

## 11. What's next

### Open directions

- **Consistency of wASTRAL-h.** The paper conjectures, after Remark 1, that wASTRAL-h is
  consistent under assumptions like those of Theorems 1 and 2. The target is a positive expected
  gap for the hybrid weights (5) on every quartet. The paper's two models do not combine as they
  stand: the support model draws the estimated topology and its support, the length models assume
  that the estimated topology is the true one, and a joint model of support, topology error and
  branch length has to be chosen first.
- **The condition on rate variation in Theorem 2.** The printed bound on the standard deviations
  of the multipliers fails (E8) and the bound of the proof suffices. What is the right condition? The
  counterexample of E8 shares one multiplier across all branches, with an atom at `0`. A
  characterization of the laws of the multipliers for which weighting by length keeps a larger
  standardized gap than unweighted ASTRAL would replace a sufficient condition by an exact one.
  Hill and Roch (2025) show that rate variation across loci keeps the number of loci needed at
  `Ω(f^{-2})` even from metric gene trees, so the question concerns the constant.
- **The DAC algorithm as the Methods describe it.** With exactly `⌈√n⌉` species in each backbone
  (E14), every backbone has at least four species when `n ≥ 10`, and Theorem 6 and Remark 2 hold
  with no exceptional event (E15). The analysis of Theorem 5 changes only in the size of the
  backbone, which is then deterministic.

### Simpler proofs

- **Proposition 3.** The bound `E[e^{-Y}] ≤ e^{-μ} + Var(Y)/μ²` for `Y ≥ 0` with mean `μ` (from
  `e^{-y} ≤ e^{-μ} - e^{-μ}(y - μ) + (y - μ)²/μ²` on `y ≥ 0`, checked in Lean:
  [`Wastral/Basic/Probability/Moments/ExpNeg.lean`](../../Wastral/Basic/Probability/Moments/ExpNeg.lean)) bounds the second moment of the length weight
  under the variable-rate model by that of the naive model plus `ε²/λ²`, in a few lines, against the
  five pages of quantile and Chebyshev estimates of supp. pp. 37-42, which do not reach the stated
  constant (E8). It also gives more than the statement: with the paper's bound on the mean, the
  ratio satisfies `E[X_G]/sqrt(Var[X_G]) ≥ (e^{-λL}/(1 + 2λ)) f / sqrt(V_λ e^{-2λL} + ε²/λ²) + O(f²)`,
  with `V_λ = 2/((1 + 4λ)(3 + 4λ))`, which tends as `ε → 0` to the constant of Proposition 2 (E7),
  larger than the printed constant of Proposition 3; the variable-rate model is then a perturbation
  of the naive one. This follows in a few lines from [`Wastral.prop3_mean_ge`](../../Wastral/Length/Proposition3.lean#L332) and
  [`Wastral.prop3_variance_le`](../../Wastral/Length/Proposition3.lean#L359) (checked on paper).

### The formalization

- **The multispecies coalescent with coalescence times** on any rooted species tree, its topology
  law and its marginalization along an embedding of taxa are in lean4-phylogenetics
  (`Phylogenetics/Coalescent/Times/`, `Phylogenetics/MSC/Times/`, on the timed trees of
  `Phylogenetics/Tree/GeneTree/Timed.lean`), with Kingman's coalescent restricted to a subset of
  lineages ([`Phylogenetics.popLaw_map_restrictLineages_popRun`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Coalescent/Times/Kingman.lean#L315)) and the thinning of exponential
  laws ([`Phylogenetics.ForMathlib.Probability.Distributions.Exponential`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Probability/Distributions/Exponential.lean)). This repository keeps
  the four-taxon construction, whose pendant branches may have length zero, which the root
  library's species trees exclude, and the marginalization to quartets in its four-taxon terms
  ([`Wastral.quartetForestLaw_eq`](../../Wastral/Length/MSCTimes/InducedForests.lean#L248), [`Wastral.marginal_quartet`](../../Wastral/Length/MSCTimes/Marginal.lean#L50)), proved by its own induction on the
  clusters of the species tree from the root library's coalescent in one population. A bridge from
  [`Wastral.QuartetSpeciesTree`](../../Wastral/Length/Coalescent.lean#L647) to the root library's `SpeciesTree (Fin 4)` would derive both from
  [`Phylogenetics.restrictedForestLaw_eq`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Marginal.lean#L367) and
  [`Phylogenetics.SpeciesTree.IsInducedAlong.identDistrib_profile`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/MSC/Times/Marginal.lean#L738), and pendant branches of length
  zero in the root library would cover the four-taxon remarks too. The modules
  [`Wastral/Length/TimedTree.lean`](../../Wastral/Length/TimedTree.lean) and `Sources.lean`, `GeneTree.lean`, `Population.lean`,
  `Forest.lean`, `GoodForest.lean`, `Kingman.lean` and `Lineages.lean` of [`Wastral/Length/MSCTimes/`](../../Wastral/Length/MSCTimes)
  are deprecated: each imports the modules of lean4-phylogenetics that hold its declarations, and
  its theorems keep their names as deprecated aliases.
- **[`Wastral/Basic/`](../../Wastral/Basic)** holds general mathematics, filed as Mathlib would file it:
  - the exponential law's integrals (`Probability/ExponentialIntegrals.lean`), the derivative of a
    Laplace transform (`Probability/LaplaceDerivative.lean`) and the bound on `E[e^{-Y}]`
    (`Probability/Moments/ExpNeg.lean`) and variances (`Probability/Moments/Variance.lean`), all for
    Mathlib's `Probability`;
  - integrals over products indexed by `Fin n` (`MeasureTheory/Integral/PiFinThree.lean`) and
    measures on products (`MeasureTheory/Measure/Prod.lean`), for Mathlib's `MeasureTheory`;
  - the moments of the Beta(1/2, 1/2) law and the beta integral
    (`Probability/Distributions/Beta.lean`), laws concentrated on an interval
    (`Probability/ConcentratedIcc.lean`), identically distributed families
    (`Probability/IdentDistrib.lean`), and the mean and variance of the integral of a random field
    (`Probability/Moments/IntegralOfField.lean`);
  - products with Dirac masses (`MeasureTheory/ProdDirac.lean`), interval integrals depending on
    a parameter (`MeasureTheory/IntervalIntegralParam.lean`), and the sign-change inequality
    `∫ f φ ≥ 0` for monotone `f` and `φ` of integral `0` changing sign once
    (`MeasureTheory/Integral/SignChange.lean`);
  - bounds on the exponential (`Analysis/SpecialFunctions/ExpBounds.lean`);
  - lemmas on folds and big operators over lists and powersets (`Data/List/Foldl.lean`,
    `Algebra/BigOperators/`).

  The rest of the general mathematics that the formalization uses comes from the root library's
  `Phylogenetics/ForMathlib/`: the tails, memorylessness and thinning of exponential laws
  ([`Phylogenetics.ForMathlib.Probability.Distributions.Exponential`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Probability/Distributions/Exponential.lean)), independence under product
  measures ([`Phylogenetics.ForMathlib.Probability.Independence.Pi`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/Probability/Independence/Pi.lean)), and the measurability of
  functions defined piecewise on countably many measurable pieces
  ([`Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/ForMathlib/MeasureTheory/CountablePiecewise.lean)).
- **[`Wastral/External/BerryEsseen/`](../../Wastral/External/BerryEsseen)** is the Berry–Esseen theorem with an explicit constant, for
  independent summands, from Stein's method. Mathlib has the central limit theorem but not its rate;
  this is the part of the project that other formalizations citing Berry and Esseen could reuse,
  and that belongs in Mathlib.
