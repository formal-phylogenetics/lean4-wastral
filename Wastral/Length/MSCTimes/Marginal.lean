module

public import Wastral.Length.MSCTimes.Restrict
public import Wastral.Length.MSCTimes.InducedForests
public import Mathlib.Probability.IdentDistrib

/-!
# Marginalization of the coalescent with coalescence times to a quartet

The law of the timed tree that the true gene tree on `X` induces on a quartet is the law of the
true gene tree of the four-taxon coalescent (`QuartetSpeciesTree.geneTree`) on the induced quartet
species tree (`marginal_quartet`, `msc-times:marginal`). The true gene tree on `X` is that of the
multispecies coalescent with coalescence times of lean4-phylogenetics (`Phylogenetics.mscGeneTree`),
which proves the marginalization along any embedding of taxa
(`Phylogenetics.SpeciesTree.IsInducedAlong.identDistrib_profile`); here it is stated and proved
with the four-taxon construction of this repository.

## Proof

Kingman's coalescent is consistent under sampling, population by population, by the lemmas of
lean4-phylogenetics on one population (`Phylogenetics.Coalescent.Times.Kingman`).

1. In one population, the lineages of the quartet leaving it, run with all the lineages, have the
   law of Kingman's coalescent run on the lineages of the quartet alone
   (`popLaw_map_restrictLineages_popRun`).
2. Two populations one above the other, with no lineage of the quartet entering in between, run the
   coalescent of a single population for the total length (`kingmanLaw_bind_kingmanLaw`).
3. The sources of distinct populations are independent (`measurePreserving_popSources`). By
   induction on the clusters of the species tree, the forest of the quartet leaving each population
   has the law of the forest of its taxa on the induced quartet species tree
   (`quartetForestLaw_eq`); above the root, this is the law of the gene tree of the four-taxon
   coalescent (`QuartetSpeciesTree.map_profile_geneTree`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Marginalization of the coalescent with coalescence times to a quartet**
(`msc-times:marginal`). Let `S` be the quartet species tree that the species tree `σ` on `X`
induces on the quartet `e 0, e 1, e 2, e 3`. Under the multispecies coalescent on `σ`, the timed
tree that the true gene tree induces on the quartet, relabelled `0, 1, 2, 3` and with its heights
measured from the node `p` of `S` (the most recent common ancestor of `e 0` and `e 1` in `σ`), has
the law of the true gene tree of the multispecies coalescent on `S`: their clusters and the
heights of their clusters (`TimedTree.profile`) are identically distributed. -/
theorem marginal_quartet (σ : SpeciesTree X) (e : Fin 4 ↪ X) (S : QuartetSpeciesTree)
    (hS : S.IsInducedBy σ e) :
    IdentDistrib
      (fun ω => (TimedTree.restrictQuartet (mscGeneTree σ ω) e
        (speciesHeight σ (({0, 1} : Finset (Fin 4)).map e))).profile)
      (fun ω => (S.geneTree ω).profile) (mscSourcesLaw X) sourcesLaw := by
  set c := speciesHeight σ (({0, 1} : Finset (Fin 4)).map e) with hc
  -- the restricted gene tree, from the sources of the populations
  have hF : (fun ω => (TimedTree.restrictQuartet (mscGeneTree σ ω) e c).profile) =
      (fun η => toProfile (forestObs (restrictLineages (quartetLabel e) c
        (mscLineages σ (ofPopSources η) univ)))) ∘ fun ω A => popSources ω A := by
    funext ω
    rw [Function.comp_apply, profile_restrictQuartet_mscGeneTree, ofPopSources_popSources]
  have hFm : Measurable fun η : Finset X → PopSources (Fintype.card X) =>
      toProfile (forestObs (restrictLineages (quartetLabel e) c
        (mscLineages σ (ofPopSources η) univ))) :=
    measurable_toProfile.comp (GoodForest.measurable_forestObs_restrictLineages
      (goodForest_mscLineages σ _ rfl σ.univ_mem).2 _ c)
  refine ⟨?_, S.measurable_profile_geneTree.aemeasurable, ?_⟩
  · rw [hF]
    exact (hFm.comp measurePreserving_popSources.measurable).aemeasurable
  · rw [hF, ← Measure.map_map hFm measurePreserving_popSources.measurable,
      measurePreserving_popSources.map_eq, S.map_profile_geneTree]
    have h := quartetForestLaw_eq σ e hS _ rfl σ.univ_mem
    rw [quartetTrace_univ, populationTop, ite_eq_left rfl] at h
    simp only [shiftTop, WithTop.map_top] at h
    rw [← h, quartetForestLaw, restrictedForestLaw, Measure.map_map measurable_toProfile
      (GoodForest.measurable_forestObs_restrictLineages
        (goodForest_mscLineages σ _ rfl σ.univ_mem).2 _ c)]
    rfl

end Wastral
