module

public import Wastral.Length.Coalescent
public import Wastral.Length.Proposition3.Measurable
public import Phylogenetics.MSC.Times.Basic

/-!
# The true gene tree of the coalescent with times on `n` taxa: measurability

The gene tree `mscGeneTree σ ω` of the multispecies coalescent on a species tree `σ` on `X`
(lean4-phylogenetics, `Phylogenetics.MSC.Times.Defs`, where `Phylogenetics.MSC.Times.Basic` proves
that it is a rooted binary tree on all the taxa, built by joins at heights growing towards the
root, almost surely: `mscGeneTree_spec`, `ae_mscGeneTree_spec`).

* `goodTree_mscGeneTree`: its shape has measurable fibers and the heights of its clusters are
  measurable functions of the sources (`GoodTree`).

The proof follows the construction from the leaves up, population by population: the lineages
leaving the population of each cluster form a good random list (`goodLineages_mscLineages`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

section Measurable

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The concatenation of good lists along a fixed list is good. -/
theorem GoodLineages.flatMap [Countable X] {Ω : Type*} [MeasurableSpace Ω] {β : Type*}
    (l : List β) {F : β → Ω → List (TimedTree X)} (hF : ∀ b ∈ l, GoodLineages (F b)) :
    GoodLineages fun ω => l.flatMap fun b => F b ω := by
  induction l with
  | nil => simpa using GoodLineages.const (Ω := Ω) ([] : List (TimedTree X))
  | cons b l ih =>
    simp only [List.flatMap_cons]
    exact (hF b List.mem_cons_self).append (ih fun b' hb' => hF b' (List.mem_cons_of_mem _ hb'))

/-- The lineages leaving each population are a good random list: their shapes have measurable
fibers and their heights are measurable functions of the sources. -/
theorem goodLineages_mscLineages (σ : SpeciesTree X) (A : Finset X) :
    GoodLineages fun ω : MSCSources X => mscLineages σ ω A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  have e : (fun ω : MSCSources X => mscLineages σ ω A) = fun ω =>
      coalescePopulation (ω.wait A) (ω.pick A) (populationTop σ A) (speciesHeight σ A)
        ((if A.card = 1 then A.toList.map fun x => TimedTree.leaf x (speciesHeight σ A)
          else []) ++
          (childClusters σ.clusters A).toList.attach.flatMap fun B => mscLineages σ ω B.1) :=
    funext fun ω => mscLineages_eq σ ω A
  rw [e]
  refine GoodLineages.coalescePopulation (measurable_mscWait A) (measurableSet_mscPick A) _
    (σ.nonempty_of_mem univ σ.univ_mem).choose measurable_const
    ((GoodLineages.const _).append (GoodLineages.flatMap _ fun B _ => ?_))
  exact ih _ (hn ▸ card_lt_card (mem_childClusters.1 (mem_toList.1 B.2)).2.1) B.1 rfl

/-- **The true gene tree is a measurable function of the sources**: its shape has measurable
fibers and the heights of its clusters are measurable. -/
theorem goodTree_mscGeneTree (σ : SpeciesTree X) : GoodTree (mscGeneTree σ) :=
  (goodLineages_mscLineages σ univ).headD _

end Measurable

/-! ### Deprecated aliases of declarations of `Phylogenetics` -/

@[deprecated (since := "2026-12-14")] protected alias BuiltLineagesAt.mergeLineages :=
  Phylogenetics.BuiltLineagesAt.mergeLineages
@[deprecated (since := "2026-12-14")] protected alias coalesceIn_builtLineagesAt :=
  Phylogenetics.coalesceIn_builtLineagesAt
@[deprecated (since := "2026-12-14")] protected alias speciesHeight_mono :=
  Phylogenetics.speciesHeight_mono
@[deprecated (since := "2026-12-14")] protected alias speciesHeight_child :=
  Phylogenetics.speciesHeight_add_length
@[deprecated (since := "2026-12-14")] protected alias FitsBelow.join := Phylogenetics.FitsBelow.join
@[deprecated (since := "2026-12-14")] protected alias FitsBelow.mono := Phylogenetics.FitsBelow.mono
@[deprecated (since := "2026-12-14")] protected alias speciesHeight_le_populationTop :=
  Phylogenetics.speciesHeight_le_populationTop
@[deprecated (since := "2026-12-14")] protected alias mscLineages_eq := Phylogenetics.mscLineages_eq
@[deprecated (since := "2026-12-14")] protected alias perm_flatMap_childClusters :=
  Phylogenetics.perm_flatMap_childClusters
@[deprecated (since := "2026-12-14")] protected alias mscLineages_spec :=
  Phylogenetics.mscLineages_spec
@[deprecated (since := "2026-12-14")] protected alias lineageTaxa_coalesceIn_perm :=
  Phylogenetics.lineageTaxa_coalesceIn_perm
@[deprecated (since := "2026-12-14")] protected alias length_coalescePopulation_top :=
  Phylogenetics.length_coalescePopulation_top
@[deprecated (since := "2026-12-14")] protected alias mscGeneTree_spec :=
  Phylogenetics.mscGeneTree_spec
@[deprecated (since := "2026-12-14")] protected alias ae_mscGeneTree_spec :=
  Phylogenetics.ae_mscGeneTree_spec
@[deprecated (since := "2026-12-14")] protected alias mscGeneTree_leaves :=
  Phylogenetics.mscGeneTree_leaves
@[deprecated (since := "2026-12-14")] protected alias measurable_mscWait :=
  Phylogenetics.measurable_mscWait
@[deprecated (since := "2026-12-14")] protected alias measurableSet_mscPick :=
  Phylogenetics.measurableSet_mscPick

/-- The taxa of the lineages leaving the population of a cluster are the taxa of the cluster,
whatever the sources. -/
@[deprecated "use `(Phylogenetics.lineageTaxa_mscLineages_perm σ ω _ rfl hA).2`"
  (since := "2026-12-14")]
protected theorem mscLineages_perm {X : Type*} [Fintype X] [DecidableEq X] (σ : SpeciesTree X)
    (ω : MSCSources X) (A : Finset X) (hA : A ∈ σ.clusters) :
    (lineageTaxa (mscLineages σ ω A)).Perm A.toList :=
  (lineageTaxa_mscLineages_perm σ ω _ rfl hA).2

end Wastral
