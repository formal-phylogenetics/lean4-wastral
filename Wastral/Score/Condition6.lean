module

public import PhyloAstral.Dominance

/-!
# Condition (6)

Zhang, Mirarab 2022, Theorem 4: a species tree `S*` satisfies condition (6) for the quartet weights
`c` (the total weights `c(s) = ∑_{G ∈ 𝒢} w_G(s)` of the gene trees) when, for every quartet tree
`ab|cd` that `S*` displays, `c(ab|cd) > max(c(ac|bd), c(ad|bc))`. Theorems 4 and 6 show that the
placement algorithms return `S*` under it, and Remark 1 that it holds with probability tending to
`1` as the number of genes grows.

The condition is the dominance of the library lean4-phylo-astral (`PhyloAstral.Dominates`), which
the methods built on ASTRAL share, with its consequence that `S*` is the only binary tree of
largest score (`PhyloAstral.quartetSupport_lt_of_dominates`).
-/

@[expose] public section

open Finset Phylogenetics

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Condition (6)** of Theorem 4: for every quartet tree `ab|cd` displayed by `S`, its total
weight exceeds those of both alternatives, `c(ab|cd) > max(c(ac|bd), c(ad|bc))`. -/
abbrev Condition6 (c : QuartetTree X → ℝ) (S : Finset (Finset X)) : Prop :=
  PhyloAstral.Dominates c S

end Wastral
