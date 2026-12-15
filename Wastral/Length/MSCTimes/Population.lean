module

public import Phylogenetics.Coalescent.Times.Sources
public import Phylogenetics.MSC.Times.Defs
public import Wastral.Length.Proposition3.Measurable

/-!
# `Wastral.Length.MSCTimes.Population`, deprecated

Its content is the module `Phylogenetics.Coalescent.Times.Sources` of the library `Phylogenetics` of
lean4-phylogenetics, with the same names (`PopSources`, `popLaw`, `popRun`, `popRun_update`,
`popLaw_setOf_popRun`, …), and the modules it imports: `Phylogenetics.Coalescent.Times.Population`
(`pairAt`, `length_mergeLineages`, `coalesceIn_congr`) and
`Phylogenetics.ForMathlib.Probability.UniformOn`, where `lintegral_uniformOn_fin` is
`ProbabilityTheory.lintegral_uniformOn_fin`. Import that module instead, with
`Phylogenetics.MSC.Times.Defs` and `Wastral.Length.Proposition3.Measurable`, which this module
imports too. Its theorems keep their names below as deprecated aliases.
-/

deprecated_module "use Phylogenetics.Coalescent.Times.Sources"
  (since := "2026-12-14")

@[expose] public section

namespace Wastral

@[deprecated (since := "2026-12-14")] protected alias PopSources.measurable_wait :=
  Phylogenetics.PopSources.measurable_wait
@[deprecated (since := "2026-12-14")] protected alias PopSources.measurableSet_pick :=
  Phylogenetics.PopSources.measurableSet_pick
@[deprecated (since := "2026-12-14")] protected alias length_mergeLineages :=
  Phylogenetics.length_mergeLineages
@[deprecated (since := "2026-12-14")] protected alias coalesceIn_congr :=
  Phylogenetics.coalesceIn_congr
@[deprecated (since := "2026-12-14")] protected alias popRun_of_length_le_one :=
  Phylogenetics.popRun_of_length_le_one
@[deprecated (since := "2026-12-14")] protected alias popRun_of_two_le :=
  Phylogenetics.popRun_of_two_le
@[deprecated (since := "2026-12-14")] protected alias popRun_update := Phylogenetics.popRun_update
@[deprecated (since := "2026-12-14")] protected alias lintegral_uniformOn_fin :=
  ProbabilityTheory.lintegral_uniformOn_fin
@[deprecated (since := "2026-12-14")] protected alias popLaw_setOf_popRun :=
  Phylogenetics.popLaw_setOf_popRun

end Wastral

end
