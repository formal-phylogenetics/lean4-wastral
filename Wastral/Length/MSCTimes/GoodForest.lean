module

public import Phylogenetics.Coalescent.Times.Measurable
public import Phylogenetics.MSC.Times.Defs
public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.MSCTimes.Induce

/-!
# `Wastral.Length.MSCTimes.GoodForest`, deprecated

Its content is the module `Phylogenetics.Coalescent.Times.Measurable` of the library
`Phylogenetics` of lean4-phylogenetics, with the same names (`GoodTimedTree`, `GoodForest`,
`GoodForest.popRun`, `restrictHeight`, …), but for the forest of the marked lineages, which is
`restrictLineages` there (`map_tree_restrictLineages`, `forestObs_restrictLineages_snd`,
`GoodForest.measurable_forestObs_restrictLineages`). `List.sum_map_eq_sum_range` is in
`Phylogenetics.ForMathlib.Algebra.BigOperators.List`, and the instance `Countable (GeneTree X)` in
`Phylogenetics.Tree.GeneTree.Basic`. Import that module instead, with
`Phylogenetics.MSC.Times.Defs`, `Wastral.Length.MSCTimes.Restrict` and
`Wastral.Length.MSCTimes.Induce`, which this module imports too. Its theorems keep their names
below as deprecated aliases.
-/

deprecated_module "use Phylogenetics.Coalescent.Times.Measurable"
  (since := "2026-12-14")

@[expose] public section

namespace Wastral

@[deprecated (since := "2026-12-14")] protected alias GoodForest.measurableSet_trees :=
  Phylogenetics.GoodForest.measurableSet_trees
@[deprecated (since := "2026-12-14")] protected alias GoodForest.measurableSet_length :=
  Phylogenetics.GoodForest.measurableSet_length
@[deprecated (since := "2026-12-14")] protected alias GoodForest.const :=
  Phylogenetics.GoodForest.const
@[deprecated (since := "2026-12-14")] protected alias GoodForest.comp_countable :=
  Phylogenetics.GoodForest.comp_countable
@[deprecated (since := "2026-12-14")] protected alias GoodForest.ite := Phylogenetics.GoodForest.ite
@[deprecated (since := "2026-12-14")] protected alias GoodForest.eraseIdx :=
  Phylogenetics.GoodForest.eraseIdx
@[deprecated (since := "2026-12-14")] protected alias GoodForest.append :=
  Phylogenetics.GoodForest.append
@[deprecated (since := "2026-12-14")] protected alias GoodForest.getD :=
  Phylogenetics.GoodForest.getD
@[deprecated (since := "2026-12-14")] protected alias GoodTimedTree.singleton :=
  Phylogenetics.GoodTimedTree.singleton
@[deprecated (since := "2026-12-14")] protected alias GoodTimedTree.join :=
  Phylogenetics.GoodTimedTree.join
@[deprecated (since := "2026-12-14")] protected alias GoodForest.merge :=
  Phylogenetics.GoodForest.merge
@[deprecated (since := "2026-12-14")] protected alias GoodForest.coalesceIn :=
  Phylogenetics.GoodForest.coalesceIn
@[deprecated (since := "2026-12-14")] protected alias GoodForest.coalescePopulation :=
  Phylogenetics.GoodForest.coalescePopulation
@[deprecated (since := "2026-12-14")] protected alias GoodForest.popRun :=
  Phylogenetics.GoodForest.popRun
@[deprecated (since := "2026-12-14")] protected alias TimedTree.map_tree_induceAux :=
  Phylogenetics.TimedTree.map_tree_induceAux
@[deprecated (since := "2026-12-14")] protected alias TimedTree.exists_height_induceAux :=
  Phylogenetics.TimedTree.exists_height_induceAux
@[deprecated (since := "2026-12-14")] protected alias measurable_restrictHeight :=
  Phylogenetics.measurable_restrictHeight
@[deprecated (since := "2026-12-14")] protected alias map_tree_restrictForest :=
  Phylogenetics.map_tree_restrictLineages
@[deprecated (since := "2026-12-14")] protected alias forestObs_fst := Phylogenetics.forestObs_fst
@[deprecated (since := "2026-12-14")] protected alias forestObs_restrictForest_snd :=
  Phylogenetics.forestObs_restrictLineages_snd
@[deprecated (since := "2026-12-14")] protected alias List.sum_map_eq_sum_range :=
  List.sum_map_eq_sum_range
@[deprecated (since := "2026-12-14")]
protected alias GoodForest.measurable_forestObs_restrictForest :=
  Phylogenetics.GoodForest.measurable_forestObs_restrictLineages

end Wastral

end
