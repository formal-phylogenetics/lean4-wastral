module

public import Phylogenetics.Coalescent.Times.Forest
public import Phylogenetics.Coalescent.Times.Sources
public import Phylogenetics.MSC.Times.Defs
public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.MSCTimes.Induce

/-!
# `Wastral.Length.MSCTimes.Forest`, deprecated

Its content is the module `Phylogenetics.Coalescent.Times.Forest` of the library `Phylogenetics` of
lean4-phylogenetics (`ForestObs`, `forestObs`, `ValidForest`, `restrictLineage`, …), where the
forest of the marked lineages, `restrictForest`, is `restrictLineages`, and the lemmas on it are
named after it (`lineageTaxa_restrictLineages`, `ValidForest.restrictLineages`,
`forestObs_restrictLineages_mergeLineages_of_some` and `_of_none`,
`sum_forestObs_restrictLineages_mergeLineages`); `joinOpt` is `TimedTree.joinOpt`, in
`Phylogenetics.Tree.GeneTree.TimedInduce`. Import that module instead, with
`Phylogenetics.Coalescent.Times.Sources`, `Phylogenetics.MSC.Times.Defs`,
`Wastral.Length.MSCTimes.Restrict` and `Wastral.Length.MSCTimes.Induce`, which this module imports
too. Its theorems keep their names below as deprecated aliases.
-/

deprecated_module "use Phylogenetics.Coalescent.Times.Forest"
  (since := "2026-12-14")

@[expose] public section

namespace Wastral

@[deprecated (since := "2026-12-14")] protected alias ForestObs.union_comm :=
  Phylogenetics.ForestObs.union_comm
@[deprecated (since := "2026-12-14")] protected alias ForestObs.union_assoc :=
  Phylogenetics.ForestObs.union_assoc
@[deprecated (since := "2026-12-14")] protected alias forestObs_nil := Phylogenetics.forestObs_nil
@[deprecated (since := "2026-12-14")] protected alias forestObs_append :=
  Phylogenetics.forestObs_append
@[deprecated (since := "2026-12-14")] protected alias forestObs_perm := Phylogenetics.forestObs_perm
@[deprecated (since := "2026-12-14")] protected alias ValidForest.perm :=
  Phylogenetics.ValidForest.perm
@[deprecated (since := "2026-12-14")] protected alias validForest_cons :=
  Phylogenetics.validForest_cons
@[deprecated (since := "2026-12-14")] protected alias ValidForest.append :=
  Phylogenetics.ValidForest.append
@[deprecated (since := "2026-12-14")] protected alias disjoint_leafSet_of_validForest_cons :=
  Phylogenetics.disjoint_leafSet_of_validForest_cons
@[deprecated (since := "2026-12-14")] protected alias forestObs_singleton :=
  Phylogenetics.forestObs_singleton
@[deprecated (since := "2026-12-14")] protected alias forestObs_append_join :=
  Phylogenetics.forestObs_append_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.induceAux_node :=
  Phylogenetics.TimedTree.induceAux_node
@[deprecated (since := "2026-12-14")] protected alias TimedTree.induce_join_joinOpt :=
  Phylogenetics.TimedTree.induce_join_joinOpt
@[deprecated (since := "2026-12-14")] protected alias TimedTree.leaves_induceAux :=
  Phylogenetics.TimedTree.leaves_induceAux
@[deprecated (since := "2026-12-14")] protected alias restrictLineage_join :=
  Phylogenetics.restrictLineage_join
@[deprecated (since := "2026-12-14")] protected alias leaves_restrictLineage :=
  Phylogenetics.leaves_restrictLineage
@[deprecated (since := "2026-12-14")] protected alias lineageTaxa_restrictForest :=
  Phylogenetics.lineageTaxa_restrictLineages
@[deprecated (since := "2026-12-14")] protected alias ValidForest.restrictForest :=
  Phylogenetics.ValidForest.restrictLineages
@[deprecated (since := "2026-12-14")]
protected alias forestObs_restrictForest_mergeLineages_of_some :=
  Phylogenetics.forestObs_restrictLineages_mergeLineages_of_some
@[deprecated (since := "2026-12-14")]
protected alias forestObs_restrictForest_mergeLineages_of_none :=
  Phylogenetics.forestObs_restrictLineages_mergeLineages_of_none
@[deprecated (since := "2026-12-14")] protected alias lineagePairs_succ :=
  Phylogenetics.lineagePairs_succ
@[deprecated (since := "2026-12-14")] protected alias length_lineagePairs :=
  Phylogenetics.length_lineagePairs
@[deprecated (since := "2026-12-14")] protected alias pairAt_succ_of_lt :=
  Phylogenetics.pairAt_succ_of_lt
@[deprecated (since := "2026-12-14")] protected alias pairAt_succ_add :=
  Phylogenetics.pairAt_succ_add
@[deprecated (since := "2026-12-14")] protected alias pairAt_lt := Phylogenetics.pairAt_lt
@[deprecated (since := "2026-12-14")] protected alias sum_range_choose_pairAt :=
  Phylogenetics.sum_range_choose_pairAt
@[deprecated (since := "2026-12-14")] protected alias ValidForest.disjoint_getElem :=
  Phylogenetics.ValidForest.disjoint_getElem
@[deprecated (since := "2026-12-14")] protected alias ValidForest.nodup_map_leafSet :=
  Phylogenetics.ValidForest.nodup_map_leafSet
@[deprecated (since := "2026-12-14")] protected alias sum_forestObs_restrictForest_mergeLineages :=
  Phylogenetics.sum_forestObs_restrictLineages_mergeLineages

end Wastral

end
