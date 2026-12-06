module

public import Allman2011.FourTaxa.Analysis
public import Phylogenetics.Tree.Defs

/-!
# The unrooted gene tree probabilities on four taxa (Degnan 2013)

J. H. Degnan, *Anomalous unrooted gene trees*, Syst. Biol. 62 (2013) 574–590. Zhang and Mirarab
cite it in "Common Notations and Background": for a quartet `Q = {a, b, c, d}` with topology
`ab|cd` in the species tree and `θ_Q = 1 - e^{-d}`, `d` the coalescent-unit length of the internal
branch of the quartet, a true gene tree has `P(δ_G(ab|cd) = 1) = (1 + 2θ_Q)/3` and
`P(δ_G(ac|bd) = 1) = P(δ_G(ad|bc) = 1) = (1 - θ_Q)/3`.

The probabilities are proved in lean4-allman2011 (Allman, Degnan, Rhodes 2011, Section 4.1):
`1 - (2/3) e^{-t}` for the matching unrooted gene tree and `(1/3) e^{-t}` for each other
(`Allman2011.four_unrootedDist_of_mem`, `Allman2011.four_unrootedDist_of_ne_of_isBinary`). They
are restated here as the probabilities that the unrooted gene tree displays a quartet tree, in
the variable `θ = 1 - e^{-t}`.
-/

@[expose] public section

namespace External.Degnan2013

open Finset Phylogenetics Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `θ = 1 - e^{-t}` for an internal branch of coalescent-unit length `t`. -/
noncomputable def theta (t : ℝ) : ℝ := 1 - exp (-t)

/-- **The matching quartet tree** (`msc-quartet`, Degnan 2013, as Zhang and Mirarab use it). For a
binary species tree on four taxa whose internal edge has the side `B`, the unrooted gene tree under
the multispecies coalescent displays the quartet tree with cherry `B` with probability
`(1 + 2θ)/3`. -/
theorem displayCF_matching (hX : Fintype.card X = 4) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    {s : QuartetTree X} {B : Finset X} (hB : B ∈ s.val) (hBσ : B ∈ unroot σ.clusters) :
    displayCF (σ.rootedDist id) unroot s = (1 + 2 * theta (σ.unrootedLength B)) / 3 := by
  sorry

/-- **The other quartet trees** (`msc-quartet`, Degnan 2013, as Zhang and Mirarab use it). For a
binary species tree on four taxa whose internal edge has the side `A` (two taxa), each quartet tree
that the species tree does not display is displayed by the unrooted gene tree with probability
`(1 - θ)/3`. -/
theorem displayCF_other (hX : Fintype.card X = 4) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    {A : Finset X} (hA : A ∈ unroot σ.clusters) (hA2 : A.card = 2) {s : QuartetTree X}
    (hs : ¬ Displays (unroot σ.clusters) s) :
    displayCF (σ.rootedDist id) unroot s = (1 - theta (σ.unrootedLength A)) / 3 := by
  sorry

end External.Degnan2013
