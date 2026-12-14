# Degnan 2013: the unrooted gene tree probabilities on four taxa

J. H. Degnan, *Anomalous unrooted gene trees*, Systematic Biology 62(4) (2013) 574–590,
<https://doi.org/10.1093/sysbio/syt023>.

Zhang and Mirarab cite it in "Common Notations and Background": under the multispecies coalescent,
for a quartet `Q = {a, b, c, d}` with topology `ab|cd` in the species tree and
`θ_Q = 1 - e^{-d}` (`d` the coalescent-unit length of the quartet's internal branch), a true gene
tree displays `ab|cd` with probability `(1 + 2θ_Q)/3` and each of `ac|bd`, `ad|bc` with probability
`(1 - θ_Q)/3`.

| Lean | Statement |
| --- | --- |
| [`External.Degnan2013.displayCF_matching`](FourTaxa.lean#L40) | the matching quartet tree has probability `(1 + 2θ)/3` |
| [`External.Degnan2013.displayCF_other`](FourTaxa.lean#L52) | each other quartet tree has probability `(1 - θ)/3` |

The statements are about the collection's multispecies coalescent on a binary species tree on four
taxa ([`Phylogenetics.SpeciesTree`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Hierarchy/SpeciesTree.lean#L57), `rootedDist`), with the probability that the unrooted gene tree
displays a quartet tree ([`Phylogenetics.displayCF`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/10b63503e039bd264af3d7a6f9b680b67d77fb00/Phylogenetics/Tree/Defs.lean#L149)). They are proved from lean4-allman2011
([`Allman2011.four_unrootedDist_of_mem`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/85e3e995b5e7a1407cc815a37c57e7d6ee4f8797/Allman2011/FourTaxa/Analysis.lean#L299), [`Allman2011.four_unrootedDist_of_ne_of_isBinary`](https://github.com/formal-phylogenetics/lean4-allman2011/blob/85e3e995b5e7a1407cc815a37c57e7d6ee4f8797/Allman2011/FourTaxa/Analysis.lean#L307): Allman,
Degnan, Rhodes 2011, Section 4.1), through lean4-astral's reduction of a display probability on
four taxa to the probability of one unrooted gene tree ([`Astral.displayCF_eq_sum`](https://github.com/formal-phylogenetics/lean4-astral/blob/7653289da44010a21c215befe2d715092b89b957/Astral/Approach/Coalescent.lean#L98),
[`Astral.four_sum_displays`](https://github.com/formal-phylogenetics/lean4-astral/blob/7653289da44010a21c215befe2d715092b89b957/Astral/Approach/Coalescent.lean#L229)).
