# Mirarab et al. 2014: MQSST is NP-hard

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL:
genome-scale coalescent-based species tree estimation*, Bioinformatics 30(17) (2014) i541–i548,
<https://doi.org/10.1093/bioinformatics/btu462>.

Zhang and Mirarab's Discussion says that DAC, like ASTRAL-III's search, is "a heuristic method
addressing an NP-hard problem". With the unweighted weights (2) and gene trees on all the species,
wASTRAL's score is ASTRAL's objective ([`Wastral.score_unweighted_eq_astral`](../../Algorithm/Hardness.lean#L61)), whose exact
maximization over all binary trees is MQSST.

| Lean | Statement |
| --- | --- |
| [`External.Mirarab2014.mqsst_npHard`](NPHard.lean#L24) | the decision version of MQSST over all bipartitions is NP-hard |

It is proved from lean4-astral ([`Astral.mqsst_npHard`](https://github.com/formal-phylogenetics/lean4-astral/blob/453397afa0eefdaa97c90135fdc6456ec14335ce/Astral/Approach/NPHard.lean#L375), its routes label `np-hard`), which uses
Lafond and Scornavacca's reduction (2019) from Cyclic Ordering and Galil and Megiddo's
NP-completeness of Cyclic Ordering (1977), through the package lean4-complexity on the CSLib
frontier library.
