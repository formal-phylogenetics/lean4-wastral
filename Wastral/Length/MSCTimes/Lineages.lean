module

public import Phylogenetics.MSC.Times.Basic
public import Phylogenetics.Coalescent.Times.Kingman
public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.MSCTimes.Induce
public import Wastral.Length.MSCTimes.Valid

/-!
# `Wastral.Length.MSCTimes.Lineages`, deprecated

Its content is the module `Phylogenetics.MSC.Times.Basic` of the library `Phylogenetics` of
lean4-phylogenetics, with the same names (`popSources`, `ofPopSources`, `enteringLineages`,
`mscLineages_eq_popRun`, …), but `restrictForest_mscLineages_eq_nil`, which is
`restrictLineages_mscLineages_eq_nil` there. Import that module instead, with
`Phylogenetics.Coalescent.Times.Kingman`, `Wastral.Length.MSCTimes.Restrict`,
`Wastral.Length.MSCTimes.Induce` and `Wastral.Length.MSCTimes.Valid`, which this module imports
too. Its theorems keep their names below as deprecated aliases.
-/

deprecated_module "use Phylogenetics.MSC.Times.Basic"
  (since := "2026-12-14")

@[expose] public section

namespace Wastral

@[deprecated (since := "2026-12-14")] protected alias popSources_ofPopSources :=
  Phylogenetics.popSources_ofPopSources
@[deprecated (since := "2026-12-14")] protected alias ofPopSources_popSources :=
  Phylogenetics.ofPopSources_popSources
@[deprecated (since := "2026-12-14")] protected alias measurable_ofPopSources :=
  Phylogenetics.measurable_ofPopSources
@[deprecated (since := "2026-12-14")] protected alias measurePreserving_popSources :=
  Phylogenetics.measurePreserving_popSources
@[deprecated (since := "2026-12-14")] protected alias mscLineages_eq_popRun :=
  Phylogenetics.mscLineages_eq_popRun
@[deprecated (since := "2026-12-14")] protected alias lineageTaxa_flatMap :=
  Phylogenetics.lineageTaxa_flatMap
@[deprecated (since := "2026-12-14")] protected alias lineageTaxa_mscLineages_perm :=
  Phylogenetics.lineageTaxa_mscLineages_perm
@[deprecated (since := "2026-12-14")] protected alias validForest_enteringLineages :=
  Phylogenetics.validForest_enteringLineages
@[deprecated (since := "2026-12-14")] protected alias validForest_mscLineages :=
  Phylogenetics.validForest_mscLineages
@[deprecated (since := "2026-12-14")] protected alias restrictLineage_eq_none :=
  Phylogenetics.restrictLineage_eq_none
@[deprecated (since := "2026-12-14")] protected alias restrictForest_mscLineages_eq_nil :=
  Phylogenetics.restrictLineages_mscLineages_eq_nil
@[deprecated (since := "2026-12-14")] protected alias mscLineages_congr :=
  Phylogenetics.mscLineages_congr
@[deprecated (since := "2026-12-14")] protected alias enteringLineages_congr :=
  Phylogenetics.enteringLineages_congr
@[deprecated (since := "2026-12-14")] protected alias GoodForest.flatMap :=
  Phylogenetics.GoodForest.flatMap
@[deprecated (since := "2026-12-14")] protected alias goodForest_mscLineages :=
  Phylogenetics.goodForest_mscLineages
@[deprecated (since := "2026-12-14")] protected alias speciesHeight_eq_of_forall_subset :=
  Phylogenetics.speciesHeight_eq_of_forall_subset
@[deprecated (since := "2026-12-14")] protected alias speciesHeight_add_length :=
  Phylogenetics.speciesHeight_add_length
@[deprecated (since := "2026-12-14")] protected alias populationTop_of_mem_childClusters :=
  Phylogenetics.populationTop_of_mem_childClusters

end Wastral

end
