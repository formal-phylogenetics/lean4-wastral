module

public import Wastral.Length.Model
public import Wastral.Length.GeneTrees
public import Wastral.Length.Sources

/-!
# The gene trees and their length weights, read off the sources

For the sources `ω` of one gene, the gene tree of a four-taxon species tree is the timed tree of
the explicit term `catTerm` (caterpillar) or `balTerm` (balanced tree) of
`Wastral.Length.GeneTrees`; its length weights, scenarios and the taxa that coalesce first are
those of the term. Almost surely the waiting times are positive (`ae_posClocks`), and then the
term is well timed.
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

theorem ae_clock_pos (P k : Fin 3) : ∀ᵐ ω ∂sourcesLaw, 0 < ω.clock P k := by
  have h := ae_pos_expMeasure (coalescenceRate ((k : ℕ) + 2))
  rw [← sourcesLaw_clock P k] at h
  exact ae_of_ae_map (measurable_clock P k).aemeasurable h

/-- **Almost surely the waiting times are positive.** -/
theorem ae_posClocks : ∀ᵐ ω ∂sourcesLaw, PosClocks ω := by
  filter_upwards [ae_clock_pos 0 0, ae_clock_pos 1 0, ae_clock_pos 1 1, ae_clock_pos 2 0,
    ae_clock_pos 2 1, ae_clock_pos 2 2] with ω h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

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
    ((TimedTree.toGeneTreeData (T.toTimed h)).scaleLength lam).weightLength quartetABCD =
      Real.exp (-(lam * ((2 * T.mrca h {0, 1} - h 0 - h 1) + (2 * T.mrca h {2, 3} - h 2 - h 3)))) *
        (if {0, 1} ∈ T.clusters ∨ {2, 3} ∈ T.clusters then 1 else 0) := by
  rw [hT.weightLength_scaleLength hl lam quartetABCD_val (by decide) (by decide) (by decide)]
  simp only [exists_cluster_quartet_iff T.clusters quartetABCD_val quartetABCD_taxa]

/-- The length weight of `ac|bd` under the naive model, read off a term. -/
theorem WellTimed.weight_acbd (hT : T.WellTimed h) (hl : T.leafs = univ) (lam : ℝ) :
    ((TimedTree.toGeneTreeData (T.toTimed h)).scaleLength lam).weightLength quartetACBD =
      Real.exp (-(lam * ((2 * T.mrca h {0, 2} - h 0 - h 2) + (2 * T.mrca h {1, 3} - h 1 - h 3)))) *
        (if {0, 2} ∈ T.clusters ∨ {1, 3} ∈ T.clusters then 1 else 0) := by
  rw [hT.weightLength_scaleLength hl lam quartetACBD_val (by decide) (by decide) (by decide)]
  simp only [exists_cluster_quartet_iff T.clusters quartetACBD_val quartetACBD_taxa]

/-- The length weight of `ad|bc` under the naive model, read off a term. -/
theorem WellTimed.weight_adbc (hT : T.WellTimed h) (hl : T.leafs = univ) (lam : ℝ) :
    ((TimedTree.toGeneTreeData (T.toTimed h)).scaleLength lam).weightLength quartetADBC =
      Real.exp (-(lam * ((2 * T.mrca h {0, 3} - h 0 - h 3) + (2 * T.mrca h {1, 2} - h 1 - h 2)))) *
        (if {0, 3} ∈ T.clusters ∨ {1, 2} ∈ T.clusters then 1 else 0) := by
  rw [hT.weightLength_scaleLength hl lam quartetADBC_val (by decide) (by decide) (by decide)]
  simp only [exists_cluster_quartet_iff T.clusters quartetADBC_val quartetADBC_taxa]

/-- The gene tree of a term displays a quartet tree `PQ` when `P` or `Q` is a cluster. -/
theorem displays_iff_of_leafs (hl : T.leafs = univ) {s : QuartetTree (Fin 4)}
    {P Q : Finset (Fin 4)} (hs : s.val = {P, Q}) (ht : s.taxa = univ) :
    (TimedTree.toGeneTreeData (T.toTimed h)).Displays s ↔ P ∈ T.clusters ∨ Q ∈ T.clusters := by
  rw [displays_toTimed_iff, hl, ← exists_cluster_quartet_iff T.clusters hs ht]
  simp

end HTree

/-! ### The gene trees of the species trees as terms -/

namespace HTree

/-- `x, y` coalesce first (`{x, y}` a cluster, not above `{z, w}` when that is one too). -/
def CoalFirst (T : HTree) (h : Fin 4 → ℝ) (x y z w : Fin 4) : Prop :=
  {x, y} ∈ T.clusters ∧ ({z, w} ∈ T.clusters → T.mrca h {x, y} ≤ T.mrca h {z, w})

/-- The length weight of the quartet tree with cherries `{x, y}` and `{z, w}`, with the lengths
multiplied by `lam`, read off a term. -/
def weight (T : HTree) (h : Fin 4 → ℝ) (lam : ℝ) (x y z w : Fin 4) : ℝ :=
  Real.exp (-(lam * ((2 * T.mrca h {x, y} - h x - h y) + (2 * T.mrca h {z, w} - h z - h w)))) *
    (if {x, y} ∈ T.clusters ∨ {z, w} ∈ T.clusters then 1 else 0)

end HTree

namespace QuartetSpeciesTree

/-- The term of the gene tree of the caterpillar for the sources `ω`. -/
def catTerm (f y₀ : ℝ) (ω : Sources) : HTree :=
  catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0) (ω.clock 2 1)
    (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2)

/-- The term of the gene tree of the balanced tree for the sources `ω`. -/
def balTerm (x₀ y₀ : ℝ) (ω : Sources) : HTree :=
  balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2)
    (ω.pick3 2) (ω.pick4 2)

theorem catTerm_wellTimed {f y₀ la lb lc ld : ℝ} (hS : (caterpillar f y₀ la lb lc ld).IsValid)
    {ω : Sources} (hω : PosClocks ω) :
    (catTerm f y₀ ω).WellTimed (catLeafHeight f y₀ la lb lc ld) := by
  obtain ⟨hf, hy, hla, hlb, hlc, hld⟩ := hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hω
  exact catHTree_wellTimed hf hy hla hlb hlc hld h1 h2 h3 h4 h5 h6 _ _ _

theorem balTerm_wellTimed {x₀ y₀ la lb lc ld : ℝ} (hS : (balanced x₀ y₀ la lb lc ld).IsValid)
    {ω : Sources} (hω : PosClocks ω) :
    (balTerm x₀ y₀ ω).WellTimed (balLeafHeight x₀ y₀ la lb lc ld) := by
  obtain ⟨hx, hy, hla, hlb, hlc, hld⟩ := hS
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := hω
  exact balHTree_wellTimed hx hy hla hlb hlc hld h1 h2 h4 h5 h6 _ _

section OfTerm

variable {S : QuartetSpeciesTree} {ω : Sources} {T : HTree} {h : Fin 4 → ℝ}
  (hG : S.geneTree ω = T.toTimed h) (hT : T.WellTimed h) (hl : T.leafs = univ)
include hG hT hl

theorem naiveW_of_term (lam : ℝ) : S.naiveW lam ω = T.weight h lam 0 1 2 3 := by
  rw [naiveW, naiveGeneTree, hG, hT.weight_abcd hl lam]
  rfl

theorem weight_acbd_of_term (lam : ℝ) :
    (S.naiveGeneTree lam ω).weightLength quartetACBD = T.weight h lam 0 2 1 3 := by
  rw [naiveGeneTree, hG, hT.weight_acbd hl lam]
  rfl

theorem weight_adbc_of_term (lam : ℝ) :
    (S.naiveGeneTree lam ω).weightLength quartetADBC = T.weight h lam 0 3 1 2 := by
  rw [naiveGeneTree, hG, hT.weight_adbc hl lam]
  rfl

theorem mrcaHeight_of_term {P : Finset (Fin 4)} (hP : P.Nonempty) :
    (S.geneTree ω).mrcaHeight P = T.mrca h P := by
  rw [hG, hT.mrcaHeight_toTimed (hl ▸ subset_univ P) hP]

theorem coalescesFirst01_of_term :
    TimedTree.CoalescesFirst (S.geneTree ω) {0, 1} ↔ T.CoalFirst h 0 1 2 3 := by
  rw [hG, hT.coalescesFirst_pair_iff hl (z := 2) (w := 3) (by decide) (by decide)]
  rfl

theorem coalescesFirst23_of_term :
    TimedTree.CoalescesFirst (S.geneTree ω) {2, 3} ↔ T.CoalFirst h 2 3 0 1 := by
  rw [hG, hT.coalescesFirst_pair_iff hl (z := 0) (w := 1) (by decide) (by decide)]
  rfl

omit hT in
theorem displays_abcd_of_term :
    (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetABCD ↔
      {0, 1} ∈ T.clusters ∨ {2, 3} ∈ T.clusters := by
  rw [hG]
  exact HTree.displays_iff_of_leafs hl quartetABCD_val quartetABCD_taxa

omit hT in
theorem displays_acbd_of_term :
    (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetACBD ↔
      {0, 2} ∈ T.clusters ∨ {1, 3} ∈ T.clusters := by
  rw [hG]
  exact HTree.displays_iff_of_leafs hl quartetACBD_val quartetACBD_taxa

omit hT in
theorem displays_adbc_of_term :
    (TimedTree.toGeneTreeData (S.geneTree ω)).Displays quartetADBC ↔
      {0, 3} ∈ T.clusters ∨ {1, 2} ∈ T.clusters := by
  rw [hG]
  exact HTree.displays_iff_of_leafs hl quartetADBC_val quartetADBC_taxa

end OfTerm

end QuartetSpeciesTree

end Wastral
