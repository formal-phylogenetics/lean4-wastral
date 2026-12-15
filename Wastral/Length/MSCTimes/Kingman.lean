module

public import Phylogenetics.Coalescent.Times.Kingman
public import Phylogenetics.MSC.Times.Defs
public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.MSCTimes.Induce

/-!
# `Wastral.Length.MSCTimes.Kingman`, deprecated

Its content is the module `Phylogenetics.Coalescent.Times.Kingman` of the library `Phylogenetics`
of lean4-phylogenetics, for forests on any finite set of taxa `Y`, with the same names
(`kingmanLaw`, `kingmanStep`, `kingmanLaw_eq_bind`, `popLaw_map_forestObs_popRun_eq`, …), but for
the forest of the marked lineages, which is `restrictLineages` there
(`popLaw_map_restrictLineages_popRun`, `map_forestObs_restrictLineages_popRun`,
`forestObs_restrictLineages_some`), and for `Realizable`, which is `ForestObs.Realizable`, in
`Phylogenetics.Coalescent.Times.Forest`. On `Y = Fin 4`, `kingmanLaw` is the image of
`popLaw (Fintype.card Y)`; the coalescent run from the sources `popLaw N` of a population with at
most `N + 1` lineages, `popLaw 3` for four taxa, has the same law
(`popLaw_map_restrictLineages_popRun`, `pi_map_forestObs_popRun`, …). Import that module instead,
with `Phylogenetics.MSC.Times.Defs`, `Wastral.Length.MSCTimes.Restrict` and
`Wastral.Length.MSCTimes.Induce`, which this module imports too. Its theorems keep their names
below as deprecated aliases.
-/

deprecated_module "use Phylogenetics.Coalescent.Times.Kingman"
  (since := "2026-12-14")

@[expose] public section

namespace Wastral

@[deprecated (since := "2026-12-14")] protected alias forestObs_fst_eq_treesShape :=
  Phylogenetics.forestObs_fst_eq_treesShape
@[deprecated (since := "2026-12-14")] protected alias validForest_iff :=
  Phylogenetics.validForest_iff
@[deprecated (since := "2026-12-14")] protected alias sum_ite_mem_clusters :=
  Phylogenetics.sum_ite_mem_clusters
@[deprecated (since := "2026-12-14")] protected alias forestObs_snd_of_notMem :=
  Phylogenetics.forestObs_snd_of_notMem
@[deprecated (since := "2026-12-14")] protected alias decodeForest_spec :=
  Phylogenetics.decodeForest_spec
@[deprecated (since := "2026-12-14")] protected alias card_forestObs_roots :=
  Phylogenetics.card_forestObs_roots
@[deprecated (since := "2026-12-14")] protected alias ValidForest.length_le :=
  Phylogenetics.ValidForest.length_le
@[deprecated (since := "2026-12-14")] protected alias GoodForest.decode :=
  Phylogenetics.GoodForest.decode
@[deprecated (since := "2026-12-14")] protected alias TimedTree.induceAux_some :=
  Phylogenetics.TimedTree.induceAux_some
@[deprecated (since := "2026-12-14")] protected alias forestObs_restrictForest_some :=
  Phylogenetics.forestObs_restrictLineages_some
@[deprecated (since := "2026-12-14")] protected alias sum_forestObs_mergeLineages :=
  Phylogenetics.sum_forestObs_mergeLineages
@[deprecated (since := "2026-12-14")] protected alias GoodForest.measurable_forestObs :=
  Phylogenetics.GoodForest.measurable_forestObs
@[deprecated (since := "2026-12-14")] protected alias measurable_forestObs_popRun :=
  Phylogenetics.measurable_forestObs_popRun
@[deprecated (since := "2026-12-14")] protected alias Measurable.kingmanLaw_apply :=
  Phylogenetics.Measurable.kingmanLaw_apply
@[deprecated (since := "2026-12-14")] protected alias popLaw_map_forestObs_popRun_eq :=
  Phylogenetics.popLaw_map_forestObs_popRun_eq
@[deprecated (since := "2026-12-14")] protected alias kingmanLaw_forestObs :=
  Phylogenetics.kingmanLaw_forestObs
@[deprecated (since := "2026-12-14")] protected alias forestObs_mergeLineages :=
  Phylogenetics.forestObs_mergeLineages
@[deprecated (since := "2026-12-14")] protected alias Realizable.exists_merge :=
  Phylogenetics.ForestObs.Realizable.exists_merge
@[deprecated (since := "2026-12-14")] protected alias Realizable.merge :=
  Phylogenetics.ForestObs.Realizable.merge
@[deprecated (since := "2026-12-14")] protected alias Realizable.card_merge :=
  Phylogenetics.ForestObs.Realizable.card_merge
@[deprecated (since := "2026-12-14")] protected alias measurable_forestObs_merge :=
  Phylogenetics.measurable_forestObs_merge
@[deprecated (since := "2026-12-14")] protected alias kingmanStep_apply :=
  Phylogenetics.kingmanStep_apply
@[deprecated (since := "2026-12-14")] protected alias measurable_kingmanStep_apply :=
  Phylogenetics.measurable_kingmanStep_apply
@[deprecated (since := "2026-12-14")] protected alias measurable_kingmanStep :=
  Phylogenetics.measurable_kingmanStep
@[deprecated (since := "2026-12-14")] protected alias kingmanStep_add :=
  Phylogenetics.kingmanStep_add
@[deprecated (since := "2026-12-14")] protected alias kingmanLaw_of_card_le_one :=
  Phylogenetics.kingmanLaw_of_card_le_one
@[deprecated (since := "2026-12-14")] protected alias sum_range_const_div :=
  Phylogenetics.sum_range_const_div
@[deprecated (since := "2026-12-14")] protected alias kingmanLaw_eq_bind :=
  Phylogenetics.kingmanLaw_eq_bind
@[deprecated (since := "2026-12-14")] protected alias coe_sub_lt_shiftTop_iff :=
  Phylogenetics.coe_sub_lt_shiftTop_iff
@[deprecated (since := "2026-12-14")] protected alias popLaw_map_restrictForest_popRun :=
  Phylogenetics.popLaw_map_restrictLineages_popRun
@[deprecated (since := "2026-12-14")] protected alias lintegral_kingmanLaw_kingmanLaw :=
  Phylogenetics.lintegral_kingmanLaw_kingmanLaw
@[deprecated (since := "2026-12-14")] protected alias measurable_kingmanLaw :=
  Phylogenetics.measurable_kingmanLaw
@[deprecated (since := "2026-12-14")] protected alias map_forestObs_restrictForest_popRun :=
  Phylogenetics.map_forestObs_restrictLineages_popRun

end Wastral

end
