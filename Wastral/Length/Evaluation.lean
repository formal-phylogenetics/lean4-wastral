module

public import Wastral.Length.Model
public import Wastral.Length.GeneTrees
public import Wastral.Length.Sources

/-!
# The gene trees and their length weights, read off the sources

For the sources `ω` of one gene, the gene tree of a four-taxon species tree is the timed tree of
the explicit term `catTerm` (caterpillar) or `balTerm` (balanced tree) of `Wastral.Length.GeneTrees`;
its length weights, scenarios and the taxa that coalesce first are those of the term. Almost
surely the waiting times are positive (`ae_posClocks`), and then the term is well timed.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped Classical

namespace Wastral

/-! ### The waiting times are positive almost surely -/

/-- The six waiting times that the gene trees read are positive. -/
def PosClocks (ω : Sources) : Prop :=
  0 < ω.clock 0 0 ∧ 0 < ω.clock 1 0 ∧ 0 < ω.clock 1 1 ∧ 0 < ω.clock 2 0 ∧ 0 < ω.clock 2 1 ∧
    0 < ω.clock 2 2

theorem expMeasure_Iic_zero {r : ℝ} : expMeasure r (Set.Iic 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
  refine (setLIntegral_congr_fun_ae measurableSet_Iic ?_).trans (lintegral_zero)
  have h0 : (volume : Measure ℝ) {0} = 0 := Real.volume_singleton
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxle
  rw [gammaPDF, gammaPDFReal, ite_eq_right]
  · simp
  · intro h
    exact hx (le_antisymm hxle h)

theorem sourcesLaw_map_sixClocks : sourcesLaw.map (fun ω => sixClocks ω.1) = sixClockLaw := by
  rw [← clockLaw_map_sixClocks, sourcesLaw_eq_prod,
    show (fun ω : Sources => sixClocks ω.1) = sixClocks ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_sixClocks measurable_fst, Measure.map_fst_prod, measure_univ,
    one_smul]

/-- **Almost surely the waiting times are positive.** -/
theorem ae_posClocks : ∀ᵐ ω ∂sourcesLaw, PosClocks ω := by
  have h : ∀ᵐ v ∂sixClockLaw, ∀ i, 0 < v i := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff, sixClockLaw]
    have : {v : Fin 6 → ℝ | ¬ 0 < v i} = Set.univ.pi (Function.update (fun _ => Set.univ) i
        (Set.Iic 0)) := by
      ext v
      simp only [Set.mem_ofPred_eq, not_lt, Set.mem_univ_pi]
      constructor
      · intro hv j
        by_cases hj : j = i
        · subst hj
          simpa using hv
        · simp [Function.update_of_ne hj]
      · intro hv
        simpa using hv i
    rw [this, Measure.pi_pi]
    refine Finset.prod_eq_zero (mem_univ i) ?_
    rw [Function.update_self]
    fin_cases i <;> exact expMeasure_Iic_zero
  rw [← sourcesLaw_map_sixClocks] at h
  filter_upwards [ae_of_ae_map (measurable_sixClocks.comp measurable_fst).aemeasurable h]
    with ω hω
  exact ⟨hω 0, hω 1, hω 2, hω 3, hω 4, hω 5⟩

/-! ### The quartet trees on the four taxa -/

theorem quartetABCD_val : quartetABCD.val = {{0, 1}, {2, 3}} := rfl

theorem quartetACBD_val : quartetACBD.val = {{0, 2}, {1, 3}} := rfl

theorem quartetADBC_val : quartetADBC.val = {{0, 3}, {1, 2}} := rfl

theorem exists_cluster_quartet_iff (K : Finset (Finset (Fin 4))) {s : QuartetTree (Fin 4)}
    {P Q : Finset (Fin 4)} (hs : s.val = {P, Q}) (ht : s.taxa = univ) :
    (∃ C ∈ K, C ∩ s.taxa ∈ s.val) ↔ P ∈ K ∨ Q ∈ K := by
  rw [ht, hs]
  simp only [inter_univ, mem_insert, mem_singleton]
  constructor
  · rintro ⟨C, hC, rfl | rfl⟩
    · exact Or.inl hC
    · exact Or.inr hC
  · rintro (h | h)
    · exact ⟨P, h, Or.inl rfl⟩
    · exact ⟨Q, h, Or.inr rfl⟩

theorem quartetABCD_taxa : quartetABCD.taxa = univ := by decide

theorem quartetACBD_taxa : quartetACBD.taxa = univ := by decide

theorem quartetADBC_taxa : quartetADBC.taxa = univ := by decide

namespace HTree

variable {h : Fin 4 → ℝ} {T : HTree}

/-- The length weight of `ab|cd` under the naive model, read off a term. -/
theorem WellTimed.weight_abcd (hT : T.WellTimed h) (hl : T.leafs = univ) (lam : ℝ) :
    ((T.toTimed h).toGeneTreeData.scaleLength lam).weightLength quartetABCD =
      Real.exp (-(lam * ((2 * T.mrca h {0, 1} - h 0 - h 1) + (2 * T.mrca h {2, 3} - h 2 - h 3)))) *
        (if {0, 1} ∈ T.clusters ∨ {2, 3} ∈ T.clusters then 1 else 0) := by
  rw [hT.weightLength_scaleLength hl lam quartetABCD_val (by decide) (by decide) (by decide)]
  simp only [exists_cluster_quartet_iff T.clusters quartetABCD_val quartetABCD_taxa]

/-- The length weight of `ac|bd` under the naive model, read off a term. -/
theorem WellTimed.weight_acbd (hT : T.WellTimed h) (hl : T.leafs = univ) (lam : ℝ) :
    ((T.toTimed h).toGeneTreeData.scaleLength lam).weightLength quartetACBD =
      Real.exp (-(lam * ((2 * T.mrca h {0, 2} - h 0 - h 2) + (2 * T.mrca h {1, 3} - h 1 - h 3)))) *
        (if {0, 2} ∈ T.clusters ∨ {1, 3} ∈ T.clusters then 1 else 0) := by
  rw [hT.weightLength_scaleLength hl lam quartetACBD_val (by decide) (by decide) (by decide)]
  simp only [exists_cluster_quartet_iff T.clusters quartetACBD_val quartetACBD_taxa]

/-- The length weight of `ad|bc` under the naive model, read off a term. -/
theorem WellTimed.weight_adbc (hT : T.WellTimed h) (hl : T.leafs = univ) (lam : ℝ) :
    ((T.toTimed h).toGeneTreeData.scaleLength lam).weightLength quartetADBC =
      Real.exp (-(lam * ((2 * T.mrca h {0, 3} - h 0 - h 3) + (2 * T.mrca h {1, 2} - h 1 - h 2)))) *
        (if {0, 3} ∈ T.clusters ∨ {1, 2} ∈ T.clusters then 1 else 0) := by
  rw [hT.weightLength_scaleLength hl lam quartetADBC_val (by decide) (by decide) (by decide)]
  simp only [exists_cluster_quartet_iff T.clusters quartetADBC_val quartetADBC_taxa]

/-- The gene tree of a term displays a quartet tree `PQ` when `P` or `Q` is a cluster. -/
theorem displays_iff_of_leafs (hl : T.leafs = univ) {s : QuartetTree (Fin 4)}
    {P Q : Finset (Fin 4)} (hs : s.val = {P, Q}) (ht : s.taxa = univ) :
    (T.toTimed h).toGeneTreeData.Displays s ↔ P ∈ T.clusters ∨ Q ∈ T.clusters := by
  rw [displays_toTimed_iff, hl, ← exists_cluster_quartet_iff T.clusters hs ht]
  simp

end HTree

end Wastral
