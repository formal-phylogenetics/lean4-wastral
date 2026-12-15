module

public import Phylogenetics.MSC.Times.Defs
public import Wastral.Length.Coalescent

/-!
# `Wastral.Length.MSCTimes.Sources`, deprecated

Its content is the module `Phylogenetics.MSC.Times.Defs` of the library `Phylogenetics` of
lean4-phylogenetics, with the same names (`MSCSources`, `mscSourcesLaw`, `iIndepFun_mscClocks`,
`ae_mscWait_nonneg`, …). Import that module instead, and `Wastral.Length.Coalescent`, which this
module imports too. Its theorems keep their names below as deprecated aliases.
-/

deprecated_module "use Phylogenetics.MSC.Times.Defs"
  (since := "2026-12-14")

@[expose] public section

namespace Wastral

@[deprecated (since := "2026-12-14")] protected alias measurable_mscClock :=
  Phylogenetics.measurable_mscClock
@[deprecated (since := "2026-12-14")] protected alias measurable_mscPair :=
  Phylogenetics.measurable_mscPair
@[deprecated (since := "2026-12-14")] protected alias mscSourcesLaw_clock :=
  Phylogenetics.mscSourcesLaw_clock
@[deprecated (since := "2026-12-14")] protected alias mscSourcesLaw_pair :=
  Phylogenetics.mscSourcesLaw_pair
@[deprecated (since := "2026-12-14")] protected alias iIndepFun_mscClocks :=
  Phylogenetics.iIndepFun_mscClocks
@[deprecated (since := "2026-12-14")] protected alias iIndepFun_mscPairs :=
  Phylogenetics.iIndepFun_mscPairs
@[deprecated (since := "2026-12-14")] protected alias indepFun_mscClocks_mscPairs :=
  Phylogenetics.indepFun_mscClocks_mscPairs
@[deprecated (since := "2026-12-14")] protected alias ae_mscClock_nonneg :=
  Phylogenetics.ae_mscClock_nonneg
@[deprecated (since := "2026-12-14")] protected alias ae_mscWait_nonneg :=
  Phylogenetics.ae_mscWait_nonneg

end Wastral

end
