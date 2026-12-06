# wASTRAL (Zhang, Mirarab 2022), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-wastral/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-wastral/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Chao Zhang and Siavash Mirarab (2022), "Weighting by
Gene Tree Uncertainty Improves Accuracy of Quartet-based Species Trees", Molecular Biology and
Evolution 39(12), msac215, [doi:10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215),
with its Supplementary Material. Weighted ASTRAL (wASTRAL) estimates a species tree from gene trees
by maximizing a quartet score in which each quartet of each gene tree counts with a weight: its
branch support (wASTRAL-s), its terminal branch lengths (wASTRAL-bl), or both (wASTRAL-h). The paper
proves that weighting by support keeps the method consistent under more conditions than unweighted
ASTRAL (Theorem 1), that weighting by length improves the sample complexity by a constant factor
(Theorem 2), and that a new placement-based algorithm and its divide-and-conquer version find the
species tree when the weights favour it (Theorems 3-6).

Every mathematical claim of the paper and of its supplement is formalized and proved. Several
statements are false as printed (the constants of Propositions 2 and 3 and Theorem 2 under the
printed Proposition 3, the weighted bounds of Proposition 1 for a large bias, and a claim about
localPP): each is proved in corrected form beside a Lean refutation of the printed one. The results
that the proofs take from other works are proved too, the Berry–Esseen theorem among them. The paper
belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in
the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| The weights (1)-(5), their special cases, the tripartition score | Proved |
| Weighting by support: Tables 1-2, Lemma 1, Proposition 1, Theorem 1, Figure 1 | Proved; the weighted bounds with bias `β ≤ 1`, refuted for `β > 1` (E4); consistency with strict inequalities (E5) |
| Weighting by length: the coalescent with times on four taxa, Proposition 2 | Proved with the constant of its proof; the printed constant refuted (E6) |
| Proposition 3, Theorem 2 | Proved with the `ε` of Proposition 3's proof; the printed statements refuted (E7, E8) |
| Algorithms S1-S3, Table S1, Propositions 4-8, Corollaries 1-2, Theorems 3-6 | Proved, the running times as counts of operations; with every species in some gene tree (E10) and, for Algorithm S3, subsamples of at least four species (E14) |
| Remarks 1-2: the algorithms are consistent | Proved, for weighting by support on any number of taxa and by length on four taxa |
| Branch support: equations (7)-(8), localPP | Proved; the claim that (8) decreases localPP refuted when the branch's count is not the largest (E2) |
| Discussion: DAC addresses an NP-hard problem | Proved, from lean4-astral |
| Simulations and empirical analyses | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/Wastral/Challenge.lean`](palomar/Wastral/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Proposition 1 ✓ | `Wastral.prop1_unweighted`, `Wastral.prop1_weighted` | Under the MSC+Error+Support model, the expected gap between the species topology of a quartet and each alternative is at least `θᾱ - (2/3)(1 - ᾱ)β` unweighted, and at least the paper's bound for wASTRAL-s when `β ≤ 1`. |
| Theorem 1 ✓ | `Wastral.theorem1`, `Wastral.theorem1_four_taxa` | The parameters for which Proposition 1 guarantees unweighted ASTRAL a nonnegative gap form a proper subset of those for wASTRAL-s; at the proof's point, with independent genes on four taxa, wASTRAL-s is consistent and unweighted ASTRAL is not. |
| Theorem 1, consistency | `Wastral.theorem1_consistency` | On any number of taxa, strictly positive bounds of Proposition 1 on every quartet make the estimator consistent. |
| Proposition 2 ✓ | `Wastral.prop2` | Under the naive model, `E[X_G]/sqrt(Var[X_G]) = sqrt(1 + (4λ + 4λ²)/(3(1 + 2λ)²)) sqrt(3/2) f + O(f²)` as `f → 0`. |
| Proposition 3 ✓ | `Wastral.prop3` | Under the variable-rate model with the `ε` of the paper's proof, `E[X_G]/sqrt(Var[X_G]) ≥ sqrt(3/2)(1 - 4λ²/(1 + 4λ)²)^{-1/2} f + O(f²)`. |
| Theorem 2 ✓ | `Wastral.theorem2_naive`, `Wastral.theorem2_variable` | For `k = Θ(f^{-2})` genes and `f` small enough, weighting by length ranks the alternative `ac\|bd` at least as high as the species topology with probability at most that of unweighted ASTRAL. |
| Theorem 3 | `Wastral.placeSpecies_optimal` | `Place` returns a placement of the new species with the largest weighted score. |
| Theorem 4 | `Wastral.naivePlacement_eq` | If condition (6) holds for the species tree, Algorithm S2 returns it. |
| Proposition 4 | `Wastral.naivePlacement_cost_le` | Algorithm S2 takes `O(r k H n² log n)` operations. |
| Theorem 5 | `Wastral.twoStepPlacement_cost` | Under (6), Algorithm S3 takes `O(n^{1.5+ε} k H)` operations with arbitrarily high probability. |
| Theorem 6 | `Wastral.twoStepPlacement_eq` | Under (6), Algorithm S3 returns the species tree when every subsample has at least four species. |
| Remarks 1-2 | `Wastral.naivePlacement_consistent`, `Wastral.twoStepPlacement_consistent`, `Wastral.remark1_naive`, `Wastral.remark1_variable` | Algorithms S2 and S3 are statistically consistent. |
| Discussion | `Wastral.npHard` | Maximizing the weighted score over all binary trees is NP-hard. |

The Challenge also states the refutations of the printed statements (`WastralChallenge.prop1_weighted_false`,
`WastralChallenge.prop2_printed_false`, `WastralChallenge.prop3_printed_false`,
`WastralChallenge.theorem2_printed_false`) and `WastralChallenge.quartet_probabilities`, which ties
its coalescent with times to the known quartet probabilities.

## What the audit found

| | Finding |
| --- | --- |
| E6 | The constant of Proposition 2 is `sqrt((1 + 4λ)(3 + 4λ)/3)/(1 + 2λ) · sqrt(3/2)`, the value its proof computes; the printed `(1 + 4λ)/(1 + 2λ) · sqrt(3/2)` is false for every `λ > 0`. |
| E7 | Proposition 3 is false with the printed `ε` (a shared multiplier with an atom near `0`); it holds with the `ε` of its proof, whose last steps are wrong and are replaced by a short variance bound. |
| E8 | Theorem 2 is false under the printed hypotheses of Proposition 3, and true under the corrected ones. |
| E4 | The weighted bounds of Table 2, Lemma 1 and Proposition 1 fail for a bias `β ∈ (1, 2]`, which the definition of `β` allows. |
| E2 | The Discussion's claim that equation (8) decreases localPP fails when the branch's count is not the largest of the three. |
| E15 | Line 41 of Algorithm S1 is printed inside the loop; it is one call after it. |
| E9, E10, E14 | Theorem 3's dynamic program searches more trees than the placements (they are placements); the algorithms need every species in some gene tree, and Algorithm S3 subsamples of at least four species. |
| E5 | Consistency needs the inequalities of (9) and Theorem 1 to be strict. |

The full list, with the use of cited results, is in [REPORT.md](docs/Wastral/REPORT.md). Every formal
proof follows the paper's argument except where the paper's argument fails; the departures are in
[REPORT.md](docs/Wastral/REPORT.md), Section 7.

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `axiom` and no
  `native_decide`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the libraries it
  requires, depends only on `propext`, `Classical.choice` and `Quot.sound`, and lists the results
  from prior work that each result uses.
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites
  ([`docs/Wastral/paper_routes.tsv`](docs/Wastral/paper_routes.tsv), written from the text, since the paper has no TeX source).
- Comparator accepts the Solution.
- AI agents reviewed the statements against the paper before the proofs, and the proofs against the
  paper's arguments afterwards. No person has reviewed the formalization yet.

## Dependencies

| Library | Provides |
| --- | --- |
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Probability, the strong law of large numbers, the exponential and beta laws |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) | Trees as split families and hierarchies, quartet trees, the multispecies coalescent, tripartition weights |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) | The hub's library of species tree estimation |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011) | Allman, Degnan, Rhodes 2011: the four-taxon gene tree probabilities |
| [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) | ASTRAL: the four-taxon reduction of display probabilities, and the NP-hardness of MQSST |

## Palomar

[`palomar/Wastral/`](palomar/Wastral) holds the submission: [`Challenge.lean`](palomar/Wastral/Challenge.lean) (the statements, in Mathlib's
vocabulary, with the definitions copied from [`Wastral/Defs.lean`](Wastral/Defs.lean)), [`Solution.lean`](palomar/Wastral/Solution.lean) (their
proofs, from the library, through [`Wastral/ChallengeBridge.lean`](Wastral/ChallengeBridge.lean)) and [`comparator.json`](palomar/Wastral/comparator.json). The
algorithms are not in the Challenge: restated in Mathlib's vocabulary, the programs would exceed the
size that Palomar allows a Challenge. To compare them:

```sh
lake env lake comparator --config=palomar/Wastral/comparator.json
```

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/route_check.py check docs/Wastral/paper_routes.tsv --accept docs/Wastral/route_differences.tsv
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The audit reads every module of the required
libraries: build them first (`lake build Phylogenetics PhyloSpeciesTree Allman2011 Astral Complexity`).

## Layout

| Path | Holds |
| --- | --- |
| [`Wastral/Score/`](Wastral/Score) | The weights (1)-(5), their special cases and the tripartition score |
| [`Wastral/Support/`](Wastral/Support) | The MSC+Error+Support model, Tables 1-2, Lemma 1, Proposition 1, Theorem 1, Figure 1, consistency |
| [`Wastral/Length/`](Wastral/Length) | The coalescent with times on four taxa, the naive and variable-rate models, the moments of the supplement, Propositions 2-3, Theorem 2, Remarks 1-2 for weighting by length |
| [`Wastral/Algorithm/`](Wastral/Algorithm) | Algorithms S1-S3, the counters of Table S1, the dynamic program, Theorems 3-6, Propositions 4-8, consistency, NP-hardness |
| [`Wastral/BranchSupport/`](Wastral/BranchSupport) | Equations (7)-(8) and localPP |
| [`Wastral/External/`](Wastral/External) | The results the paper takes from other works, proved ([README](Wastral/External/README.md)) |
| [`Wastral/Basic/`](Wastral/Basic) | General mathematics: integrals of exponential laws, products of measures, the Beta law ([README](Wastral/Basic/README.md)) |
| [`Wastral/Defs.lean`](Wastral/Defs.lean), [`Wastral/ChallengeBridge.lean`](Wastral/ChallengeBridge.lean) | The Challenge's definitions in Mathlib's vocabulary, and their agreement with the library's |
| [`palomar/Wastral/`](palomar/Wastral) | The Palomar submission |
| [`docs/Wastral/`](docs/Wastral) | The audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | The audit, the route check, the documentation checks |

## Related work and credits

- Weighted quartet methods before the paper (weighted Quartet MaxCut, Avni, Cohen, Snir 2015;
  wQFM, Mahbub et al. 2021) take a weight for every quartet and prove no consistency; ASTRAL's
  consistency (Mirarab et al. 2014) and sample complexity (Shekhar, Roch, Mirarab 2018) are for
  unweighted quartets. Later methods adopt the paper's weights (weighted ASTRID, weighted TREE-QMC)
  and its search (ASTRAL-Pro 2, ASTER); two of them state its consistency results for the hybrid
  weighting too, which the paper only conjectures. No erratum of the paper was found. The paper's
  place in the literature, and what could come next: [REPORT.md](docs/Wastral/REPORT.md), Sections
  10 and 11.
- The Berry–Esseen theorem is adapted from ProbabilityApproximation by Asher Yan with ChatGPT 5.6
  (<https://github.com/Polarnova/ProbabilityApproximation>, Apache-2.0), a Lean proof by Stein's
  method ([`Wastral/External/BerryEsseen/README.md`](Wastral/External/BerryEsseen/README.md)).
- The formalization was written by AI agents (Claude Opus 5.5, in Claude Code), at the request of
  The-Anh Vu-Le, following the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) procedure; no person has
  reviewed the proofs yet. How it was made: [CREDITS.md](docs/Wastral/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
