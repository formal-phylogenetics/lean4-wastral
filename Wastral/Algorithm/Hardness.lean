module

public import Wastral.Score.Defs
public import Wastral.External.Mirarab2014.NPHard

/-!
# The optimization problem is NP-hard

Zhang, Mirarab 2022, Discussion: "similar to A3, DAC is also a heuristic method addressing an
NP-hard problem". With the unweighted weights (2) and gene trees on all the species, the score (1)
of a species tree is ASTRAL's objective (`score_unweighted_eq_astral`): the number of pairs of a
gene tree and a quartet tree that both display. Its exact maximization over all binary trees is
ASTRAL's problem MQSST, whose decision version is NP-hard (`External.Mirarab2014.mqsst_npHard`:
Lafond and Scornavacca 2019, from Galil and Megiddo 1977). The weighted problems contain it: the
hybrid weights with lengths `0` and supports `1` are the unweighted ones
(`Wastral.GeneTreeData.weightHybrid_withLengthZero_withSupportOne`).
-/

@[expose] public section

open Finset Phylogenetics Cslib.Complexity
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- On a gene tree with all the species, the unweighted weight of a quartet tree is `1` exactly
when the unrooted gene tree, given by the sides of its splits, displays it. -/
theorem GeneTreeData.weightUnweighted_eq_ite (G : GeneTreeData X) (hG : G.leafSet = univ)
    (s : QuartetTree X) :
    G.weightUnweighted s = if Phylogenetics.Displays (unroot G.tree.clusters) s then 1 else 0 := by
  classical
  have key : G.Displays s ↔ Phylogenetics.Displays (unroot G.tree.clusters) s := by
    have hne : ∀ C : Finset X, C ∩ s.taxa ∈ s.val → C ≠ univ := by
      rintro C hC rfl
      have h4 := s.card_taxa
      have h2 := s.card_of_mem hC
      rw [univ_inter] at h2
      omega
    constructor
    · rintro ⟨-, C, hC, hCs⟩
      exact ⟨C, mem_unroot.2 (Or.inl ⟨hC, hne C hCs⟩), hCs⟩
    · rintro ⟨A, hA, hAs⟩
      refine ⟨by rw [hG]; exact subset_univ _, ?_⟩
      rcases mem_unroot.1 hA with ⟨hA, -⟩ | ⟨hC, -⟩
      · exact ⟨A, hA, hAs⟩
      · refine ⟨Aᶜ, hC, ?_⟩
        have h := s.sdiff_mem hAs
        have e : s.taxa \ (A ∩ s.taxa) = Aᶜ ∩ s.taxa := by
          ext x
          simp only [mem_sdiff, mem_inter, mem_compl]
          tauto
        rwa [e] at h
  unfold GeneTreeData.weightUnweighted GeneTreeData.delta
  simp only [key]

/-- **With weights (2), the score is ASTRAL's** (`disc:nphard`). For gene trees on all the species,
the score (1) of every species tree with the unweighted weights (2) is ASTRAL's objective,
`∑_{q ∈ Q(S)} w(q, 𝒯)` with `w(q, 𝒯)` the number of unrooted gene trees that display `q`. -/
theorem score_unweighted_eq_astral {k : ℕ} (𝒢 : Fin k → GeneTreeData X)
    (h𝒢 : ∀ i, (𝒢 i).leafSet = univ) (S : Finset (Finset X)) :
    score GeneTreeData.weightUnweighted 𝒢 S =
      Astral.score (fun i => unroot (𝒢 i).tree.clusters) S := by
  unfold score Astral.score Astral.geneWeight quartetSupport
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Phylogenetics.Displays S s
  · simp only [hs, ite_true, GeneTreeData.weightUnweighted_eq_ite _ (h𝒢 _), quartetCount, id]
    rw [Finset.sum_boole]
  · simp [hs]

/-- **The problem is NP-hard** (`disc:nphard`). The decision version of ASTRAL's exact problem,
MQSST, which is the exact maximization of the score with weights (2) on gene trees with all the
species (`score_unweighted_eq_astral`), is NP-hard, with polynomial-time reductions on multi-tape
Turing machines (`External.Mirarab2014.mqsst_npHard`, from lean4-astral). The instances of the
reduction have binary gene trees on all the species
(`External.LafondScornavacca2019.isBinaryTree_geneTree`), the input that wASTRAL takes. -/
theorem npHard : NPHard Astral.encMQSST Astral.mqsst := External.Mirarab2014.mqsst_npHard

end Wastral
