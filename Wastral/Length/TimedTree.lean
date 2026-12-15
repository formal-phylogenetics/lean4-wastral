module

public import Phylogenetics.Tree.GeneTree.Timed
public import Wastral.Length.Coalescent

/-!
# `Wastral.Length.TimedTree`, deprecated

Its content is the module `Phylogenetics.Tree.GeneTree.Timed` of the library `Phylogenetics` of
lean4-phylogenetics, on its timed trees `Phylogenetics.TimedTree`, with the same names
(`TimedTree.height_join`, `TimedTree.mrcaHeight_spec`, `TimedTree.Built.sum_pair`, …). The height of
the root, `TimedTree.top`, is `TimedTree.rootHeight` there (with `rootHeight_leaf`,
`rootHeight_join`, `Built.height_le_rootHeight` and `mrcaHeight_le_rootHeight`), and
`leafSet_nonempty`, `nonempty_of_mem_clusters` and `singleton_mem_clusters` are lemmas of
`Phylogenetics.GeneTree`. Import that module instead, and `Wastral.Length.Coalescent`, which this
module imports too. Its theorems keep their names below as deprecated aliases.
-/

deprecated_module "use Phylogenetics.Tree.GeneTree.Timed"
  (since := "2026-12-14")

@[expose] public section

namespace Wastral

@[deprecated (since := "2026-12-14")] protected alias TimedTree.leafSet_nonempty :=
  Phylogenetics.GeneTree.leafSet_nonempty
@[deprecated (since := "2026-12-14")] protected alias TimedTree.nonempty_of_mem_clusters :=
  Phylogenetics.GeneTree.nonempty_of_mem_clusters
@[deprecated (since := "2026-12-14")] protected alias TimedTree.singleton_mem_clusters :=
  Phylogenetics.GeneTree.singleton_mem_clusters
@[deprecated (since := "2026-12-14")] protected alias TimedTree.tree_leaf :=
  Phylogenetics.TimedTree.tree_leaf
@[deprecated (since := "2026-12-14")] protected alias TimedTree.tree_join :=
  Phylogenetics.TimedTree.tree_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.height_leaf :=
  Phylogenetics.TimedTree.height_leaf
@[deprecated (since := "2026-12-14")] protected alias TimedTree.height_join :=
  Phylogenetics.TimedTree.height_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.clusters_join :=
  Phylogenetics.TimedTree.clusters_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.leafSet_join :=
  Phylogenetics.TimedTree.leafSet_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.union_notMem_clusters_left :=
  Phylogenetics.TimedTree.union_notMem_clusters_left
@[deprecated (since := "2026-12-14")] protected alias TimedTree.union_notMem_clusters_right :=
  Phylogenetics.TimedTree.union_notMem_clusters_right
@[deprecated (since := "2026-12-14")] protected alias TimedTree.notMem_clusters_right_of_mem_left :=
  Phylogenetics.TimedTree.notMem_clusters_right_of_mem_left
@[deprecated (since := "2026-12-14")] protected alias TimedTree.height_join_of_mem_left :=
  Phylogenetics.TimedTree.height_join_of_mem_left
@[deprecated (since := "2026-12-14")] protected alias TimedTree.height_join_of_mem_right :=
  Phylogenetics.TimedTree.height_join_of_mem_right
@[deprecated (since := "2026-12-14")] protected alias TimedTree.height_join_union :=
  Phylogenetics.TimedTree.height_join_union
@[deprecated (since := "2026-12-14")] protected alias TimedTree.mrcaHeight_spec :=
  Phylogenetics.TimedTree.mrcaHeight_spec
@[deprecated (since := "2026-12-14")] protected alias TimedTree.mrcaHeight_eq_of :=
  Phylogenetics.TimedTree.mrcaHeight_eq_of
@[deprecated (since := "2026-12-14")] protected alias TimedTree.mrcaHeight_join_left :=
  Phylogenetics.TimedTree.mrcaHeight_join_left
@[deprecated (since := "2026-12-14")] protected alias TimedTree.mrcaHeight_join_right :=
  Phylogenetics.TimedTree.mrcaHeight_join_right
@[deprecated (since := "2026-12-14")] protected alias TimedTree.mrcaHeight_join_of_not_subset :=
  Phylogenetics.TimedTree.mrcaHeight_join_of_not_subset
@[deprecated (since := "2026-12-14")] protected alias TimedTree.parentHeight_eq_of :=
  Phylogenetics.TimedTree.parentHeight_eq_of
@[deprecated (since := "2026-12-14")] protected alias TimedTree.parentHeight_spec :=
  Phylogenetics.TimedTree.parentHeight_spec
@[deprecated (since := "2026-12-14")] protected alias TimedTree.top_leaf :=
  Phylogenetics.TimedTree.rootHeight_leaf
@[deprecated (since := "2026-12-14")] protected alias TimedTree.top_join :=
  Phylogenetics.TimedTree.rootHeight_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.nodup :=
  Phylogenetics.TimedTree.Built.nodup
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.height_le_top :=
  Phylogenetics.TimedTree.Built.height_le_rootHeight
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.mrcaHeight_le_top :=
  Phylogenetics.TimedTree.mrcaHeight_le_rootHeight
@[deprecated (since := "2026-12-14")] protected alias TimedTree.parentHeight_join_of_mem_left :=
  Phylogenetics.TimedTree.parentHeight_join_of_mem_left
@[deprecated (since := "2026-12-14")] protected alias TimedTree.parentHeight_join_of_mem_right :=
  Phylogenetics.TimedTree.parentHeight_join_of_mem_right
@[deprecated (since := "2026-12-14")] protected alias TimedTree.parentHeight_join_leafSet_left :=
  Phylogenetics.TimedTree.parentHeight_join_leafSet_left
@[deprecated (since := "2026-12-14")] protected alias TimedTree.parentHeight_join_leafSet_right :=
  Phylogenetics.TimedTree.parentHeight_join_leafSet_right
@[deprecated (since := "2026-12-14")] protected alias TimedTree.erase_clusters_join :=
  Phylogenetics.TimedTree.erase_clusters_join
@[deprecated (since := "2026-12-14")] protected alias TimedTree.filter_clusters_eq_insert :=
  Phylogenetics.TimedTree.filter_clusters_eq_insert
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.sum_path :=
  Phylogenetics.TimedTree.Built.sum_path
@[deprecated (since := "2026-12-14")] protected alias TimedTree.card_inter_pair_eq_one_iff_left :=
  Phylogenetics.TimedTree.card_inter_pair_eq_one_iff_left
@[deprecated (since := "2026-12-14")] protected alias TimedTree.card_inter_pair_eq_one_iff_right :=
  Phylogenetics.TimedTree.card_inter_pair_eq_one_iff_right
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.sum_pair :=
  Phylogenetics.TimedTree.Built.sum_pair
@[deprecated (since := "2026-12-14")] protected alias TimedTree.Built.height_mono :=
  Phylogenetics.TimedTree.Built.height_mono

end Wastral

end
