module

public import Wastral.Length.Identities

/-!
# Relabelling the choices of pairs

The symmetries of the supplement's proofs ("by the symmetry of all three topologies", "the two
cases must have the same PDFs") as measure-preserving maps of the sources: a permutation of the
coalescing pair among three lineages below the root and of the one among four lineages above it
relabels taxa in the gene tree; the law of the sources is invariant under it.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped Classical

namespace Wastral

/-- Apply `π₃` to the pair chosen among three lineages in population `1` and `π₄` to the pair
chosen among four lineages in the root population. -/
def permPicks (π₃ : Fin 3 → Fin 3) (π₄ : Fin 6 → Fin 6) (ω : Sources) : Sources :=
  (ω.1, Function.update ω.2.1 1 (π₃ (ω.2.1 1)), Function.update ω.2.2 2 (π₄ (ω.2.2 2)))

variable {π₃ : Fin 3 → Fin 3} {π₄ : Fin 6 → Fin 6}

@[simp] theorem clock_permPicks (ω : Sources) (P k : Fin 3) :
    (permPicks π₃ π₄ ω).clock P k = ω.clock P k := rfl

@[simp] theorem pick3_one_permPicks (ω : Sources) :
    (permPicks π₃ π₄ ω).pick3 1 = π₃ (ω.pick3 1) := by
  simp [permPicks, Sources.pick3]

@[simp] theorem pick3_two_permPicks (ω : Sources) : (permPicks π₃ π₄ ω).pick3 2 = ω.pick3 2 := by
  simp [permPicks, Sources.pick3]

@[simp] theorem pick4_two_permPicks (ω : Sources) :
    (permPicks π₃ π₄ ω).pick4 2 = π₄ (ω.pick4 2) := by
  simp [permPicks, Sources.pick4]

theorem permPicks_involutive (h₃ : Function.Involutive π₃) (h₄ : Function.Involutive π₄) :
    Function.Involutive (permPicks π₃ π₄) := by
  intro ω
  obtain ⟨c, p, q⟩ := ω
  simp only [permPicks, Function.update_self, h₃ (p 1), h₄ (q 2), Function.update_idem,
    Function.update_eq_self]

theorem measurable_permPicks : Measurable (permPicks π₃ π₄) := by
  have : permPicks π₃ π₄ = Prod.map id (fun q : (Fin 3 → Fin 3) × (Fin 3 → Fin 6) =>
      (Function.update q.1 1 (π₃ (q.1 1)), Function.update q.2 2 (π₄ (q.2 2)))) := rfl
  rw [this]
  exact measurable_id.prodMap (measurable_of_finite _)

/-- The relabelling of the choices of pairs as a measurable equivalence. -/
def permPicksEquiv (h₃ : Function.Involutive π₃) (h₄ : Function.Involutive π₄) :
    Sources ≃ᵐ Sources where
  toFun := permPicks π₃ π₄
  invFun := permPicks π₃ π₄
  left_inv := permPicks_involutive h₃ h₄
  right_inv := permPicks_involutive h₃ h₄
  measurable_toFun := measurable_permPicks
  measurable_invFun := measurable_permPicks

@[simp] theorem coe_permPicksEquiv (h₃ : Function.Involutive π₃) (h₄ : Function.Involutive π₄) :
    ⇑(permPicksEquiv h₃ h₄) = permPicks π₃ π₄ := rfl

theorem picksLaw_singleton (q : (Fin 3 → Fin 3) × (Fin 3 → Fin 6)) :
    picksLaw {q} = ((1 : ENNReal) / 3) ^ 3 * ((1 : ENNReal) / 6) ^ 3 := by
  rw [picksLaw, ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
    Measure.pi_singleton]
  simp [uniformOn_univ]

/-- **The law of the sources is invariant under a relabelling of the choices of pairs.** -/
theorem measurePreserving_permPicks (h₃ : Function.Involutive π₃) (h₄ : Function.Involutive π₄) :
    MeasurePreserving (permPicks π₃ π₄) sourcesLaw sourcesLaw := by
  set g : (Fin 3 → Fin 3) × (Fin 3 → Fin 6) → (Fin 3 → Fin 3) × (Fin 3 → Fin 6) :=
    fun q => (Function.update q.1 1 (π₃ (q.1 1)), Function.update q.2 2 (π₄ (q.2 2)))
  have hg : Function.Involutive g := fun q => by
    obtain ⟨p, r⟩ := q
    simp only [g, Function.update_self, h₃ (p 1), h₄ (r 2), Function.update_idem,
      Function.update_eq_self]
  have hgm : MeasurePreserving g picksLaw picksLaw := by
    refine ⟨measurable_of_finite g, Measure.ext_of_singleton fun q => ?_⟩
    rw [Measure.map_apply (measurable_of_finite g) (measurableSet_singleton q)]
    have : g ⁻¹' {q} = {g q} := by
      ext q'
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro rfl
        exact (hg q').symm
      · rintro rfl
        exact hg q
    rw [this, picksLaw_singleton, picksLaw_singleton]
  rw [sourcesLaw_eq_prod]
  exact (MeasurePreserving.id clocksLaw).prod hgm

theorem posClocks_permPicks {ω : Sources} (hω : PosClocks ω) : PosClocks (permPicks π₃ π₄ ω) :=
  hω

theorem involutive_id_three : Function.Involutive (id : Fin 3 → Fin 3) := fun _ => rfl

theorem involutive_symThree : Function.Involutive symThree := by
  intro x
  fin_cases x <;> rfl
theorem involutive_symFour : Function.Involutive symFour := by
  intro x
  fin_cases x <;> rfl
theorem involutive_swapThree : Function.Involutive swapThree := by
  intro x
  fin_cases x <;> rfl
theorem involutive_swapFour : Function.Involutive swapFour := by
  intro x
  fin_cases x <;> rfl
theorem involutive_rhoFour : Function.Involutive rhoFour := by
  intro x
  fin_cases x <;> rfl

end Wastral

namespace Wastral

namespace QuartetSpeciesTree

variable {f y₀ x₀ la lb lc ld : ℝ} {ω : Sources}

theorem catTerm_permPicks (π₃ : Fin 3 → Fin 3) (π₄ : Fin 6 → Fin 6) :
    catTerm f y₀ (permPicks π₃ π₄ ω) =
      catHTree f y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0) (ω.clock 2 1)
        (ω.clock 2 2) (π₃ (ω.pick3 1)) (ω.pick3 2) (π₄ (ω.pick4 2)) := by
  simp [catTerm]

theorem balTerm_permPicks (π₃ : Fin 3 → Fin 3) (π₄ : Fin 6 → Fin 6) :
    balTerm x₀ y₀ (permPicks π₃ π₄ ω) =
      balHTree x₀ y₀ (ω.clock 0 0) (ω.clock 1 0) (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2)
        (ω.pick3 2) (π₄ (ω.pick4 2)) := by
  simp [balTerm]

section Caterpillar

variable (hS : (caterpillar f y₀ la lb lc ld).IsValid) (hω : PosClocks ω)
include hS hω

theorem caterpillar_naiveW (lam : ℝ) :
    (caterpillar f y₀ la lb lc ld).naiveW lam ω =
      (catTerm f y₀ ω).weight (catLeafHeight f y₀ la lb lc ld) lam 0 1 2 3 :=
  naiveW_of_term (geneTree_caterpillar ..) (catTerm_wellTimed hS hω) (catHTree_leafs ..) lam

theorem caterpillar_weight_acbd (lam : ℝ) :
    ((caterpillar f y₀ la lb lc ld).naiveGeneTree lam ω).weightLength quartetACBD =
      (catTerm f y₀ ω).weight (catLeafHeight f y₀ la lb lc ld) lam 0 2 1 3 :=
  weight_acbd_of_term (geneTree_caterpillar ..) (catTerm_wellTimed hS hω) (catHTree_leafs ..) lam

theorem caterpillar_weight_adbc (lam : ℝ) :
    ((caterpillar f y₀ la lb lc ld).naiveGeneTree lam ω).weightLength quartetADBC =
      (catTerm f y₀ ω).weight (catLeafHeight f y₀ la lb lc ld) lam 0 3 1 2 :=
  weight_adbc_of_term (geneTree_caterpillar ..) (catTerm_wellTimed hS hω) (catHTree_leafs ..) lam

theorem caterpillar_mrcaHeight {P : Finset (Fin 4)} (hP : P.Nonempty) :
    ((caterpillar f y₀ la lb lc ld).geneTree ω).mrcaHeight P =
      (catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) P :=
  mrcaHeight_of_term (geneTree_caterpillar ..) (catTerm_wellTimed hS hω) (catHTree_leafs ..) hP

theorem caterpillar_scenarioIndicator (n : ℕ) :
    (caterpillar f y₀ la lb lc ld).scenarioIndicator n ω =
      if (if (catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} < f then 1
        else if (catTerm f y₀ ω).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} < f + y₀ then 2
        else 3) = n then 1 else 0 := by
  rw [scenarioIndicator, scenario, caterpillar_mrcaHeight hS hω (insert_nonempty _ _)]

end Caterpillar

section Balanced

variable (hS : (balanced x₀ y₀ la lb lc ld).IsValid) (hω : PosClocks ω)
include hS hω

theorem balanced_naiveW (lam : ℝ) :
    (balanced x₀ y₀ la lb lc ld).naiveW lam ω =
      (balTerm x₀ y₀ ω).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 1 2 3 :=
  naiveW_of_term (geneTree_balanced ..) (balTerm_wellTimed hS hω) (balHTree_leafs ..) lam

theorem balanced_weight_acbd (lam : ℝ) :
    ((balanced x₀ y₀ la lb lc ld).naiveGeneTree lam ω).weightLength quartetACBD =
      (balTerm x₀ y₀ ω).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 2 1 3 :=
  weight_acbd_of_term (geneTree_balanced ..) (balTerm_wellTimed hS hω) (balHTree_leafs ..) lam

theorem balanced_weight_adbc (lam : ℝ) :
    ((balanced x₀ y₀ la lb lc ld).naiveGeneTree lam ω).weightLength quartetADBC =
      (balTerm x₀ y₀ ω).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 3 1 2 :=
  weight_adbc_of_term (geneTree_balanced ..) (balTerm_wellTimed hS hω) (balHTree_leafs ..) lam

theorem balanced_mrcaHeight {P : Finset (Fin 4)} (hP : P.Nonempty) :
    ((balanced x₀ y₀ la lb lc ld).geneTree ω).mrcaHeight P =
      (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) P :=
  mrcaHeight_of_term (geneTree_balanced ..) (balTerm_wellTimed hS hω) (balHTree_leafs ..) hP

theorem balanced_scenarioIndicator (n : ℕ) :
    (balanced x₀ y₀ la lb lc ld).scenarioIndicator n ω =
      if (if (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} < x₀ then 1
        else if (balTerm x₀ y₀ ω).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀) < y₀
          then 2
        else 3) = n then 1 else 0 := by
  rw [scenarioIndicator, scenario, balanced_mrcaHeight hS hω (insert_nonempty _ _),
    balanced_mrcaHeight hS hω (insert_nonempty _ _)]

end Balanced

end QuartetSpeciesTree

/-! ### Measurability of the quantities read off the gene trees -/

namespace HTree

variable {V : Type*} [MeasurableSpace V] {F : V → HTree}

theorem MeasTerm.measurable_weight (hF : MeasTerm F) (h : Fin 4 → ℝ) (lam : ℝ) (x y z w : Fin 4) :
    Measurable fun v => (F v).weight h lam x y z w := by
  unfold HTree.weight
  refine Measurable.mul ?_ ?_
  · exact Real.measurable_exp.comp (Measurable.neg (measurable_const.mul
      (((measurable_const.mul (hF.measurable_mrca h _)).sub_const _).sub_const _ |>.add
        (((measurable_const.mul (hF.measurable_mrca h _)).sub_const _).sub_const _))))
  · exact Measurable.ite ((hF.measurableSet_mem_clusters _).union
      (hF.measurableSet_mem_clusters _)) measurable_const measurable_const

theorem MeasTerm.measurableSet_coalFirst (hF : MeasTerm F) (h : Fin 4 → ℝ) (x y z w : Fin 4) :
    MeasurableSet {v | (F v).CoalFirst h x y z w} := by
  unfold HTree.CoalFirst
  refine MeasurableSet.inter (s₁ := {v | {x, y} ∈ (F v).clusters})
    (s₂ := {v | {z, w} ∈ (F v).clusters → (F v).mrca h {x, y} ≤ (F v).mrca h {z, w}})
    (hF.measurableSet_mem_clusters _) ?_
  have : {v | {z, w} ∈ (F v).clusters → (F v).mrca h {x, y} ≤ (F v).mrca h {z, w}} =
      {v | {z, w} ∈ (F v).clusters}ᶜ ∪ {v | (F v).mrca h {x, y} ≤ (F v).mrca h {z, w}} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    tauto
  rw [this]
  exact (hF.measurableSet_mem_clusters _).compl.union
    (measurableSet_le (hF.measurable_mrca h _) (hF.measurable_mrca h _))

end HTree

namespace QuartetSpeciesTree

variable {f y₀ x₀ : ℝ}

/-- A function of the term of the gene tree of the caterpillar that is measurable in the waiting
times, for each choice of pairs, is measurable in the sources. -/
theorem measurable_catTerm {Ψ : HTree → ℝ}
    (hΨ : ∀ i j k, Measurable fun v : Fin 6 → ℝ =>
      Ψ (catHTree f y₀ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k)) :
    Measurable fun ω => Ψ (catTerm f y₀ ω) := by
  refine measurable_from_prod_countable_left fun q => ?_
  exact (hΨ (q.1 1) (q.1 2) (q.2 2)).comp measurable_sixClocks

/-- A function of the term of the gene tree of the balanced tree that is measurable in the waiting
times, for each choice of pairs, is measurable in the sources. -/
theorem measurable_balTerm {Ψ : HTree → ℝ}
    (hΨ : ∀ j k, Measurable fun v : Fin 6 → ℝ =>
      Ψ (balHTree x₀ y₀ (v 0) (v 1) (v 3) (v 4) (v 5) j k)) :
    Measurable fun ω => Ψ (balTerm x₀ y₀ ω) := by
  refine measurable_from_prod_countable_left fun q => ?_
  exact (hΨ (q.1 2) (q.2 2)).comp measurable_sixClocks

end QuartetSpeciesTree

/-! ### Both shapes at once -/

namespace HTree

theorem weight_nonneg (T : HTree) (h : Fin 4 → ℝ) (lam : ℝ) (x y z w : Fin 4) :
    0 ≤ T.weight h lam x y z w := by
  unfold HTree.weight
  positivity

theorem WellTimed.weight_le_one {T : HTree} {h : Fin 4 → ℝ} (hT : T.WellTimed h)
    (hl : T.leafs = univ) {lam : ℝ} (hlam : 0 ≤ lam) (x y z w : Fin 4) :
    T.weight h lam x y z w ≤ 1 := by
  unfold HTree.weight
  have h1 := hT.le_mrca (S := {x, y}) (mem_insert_self x {y}) (hl ▸ subset_univ _)
  have h2 := hT.le_mrca (S := {x, y}) (mem_insert_of_mem (mem_singleton_self y))
    (hl ▸ subset_univ _)
  have h3 := hT.le_mrca (S := {z, w}) (mem_insert_self z {w}) (hl ▸ subset_univ _)
  have h4 := hT.le_mrca (S := {z, w}) (mem_insert_of_mem (mem_singleton_self w))
    (hl ▸ subset_univ _)
  have hexp : Real.exp (-(lam * ((2 * T.mrca h {x, y} - h x - h y) +
      (2 * T.mrca h {z, w} - h z - h w)))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hlam (by linarith)
  split_ifs
  · simpa using hexp
  · simp

/-- The gene tree of a well-timed term displays at most one of `ab|cd` and `ac|bd`. -/
theorem WellTimed.weight_abcd_mul_acbd {T : HTree} {h : Fin 4 → ℝ} (hT : T.WellTimed h)
    (lam lam' : ℝ) : T.weight h lam 0 1 2 3 * T.weight h lam' 0 2 1 3 = 0 := by
  unfold HTree.weight
  by_cases h1 : {0, 1} ∈ T.clusters ∨ {2, 3} ∈ T.clusters
  · by_cases h2 : {0, 2} ∈ T.clusters ∨ {1, 3} ∈ T.clusters
    · exfalso
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rcases hT.laminar h1 h2 with h | h | h <;> revert h <;> decide
    · simp [h2]
  · simp [h1]

/-- The gene tree of a well-timed term displays at most one of `ab|cd` and `ad|bc`. -/
theorem WellTimed.weight_abcd_mul_adbc {T : HTree} {h : Fin 4 → ℝ} (hT : T.WellTimed h)
    (lam lam' : ℝ) : T.weight h lam 0 1 2 3 * T.weight h lam' 0 3 1 2 = 0 := by
  unfold HTree.weight
  by_cases h1 : {0, 1} ∈ T.clusters ∨ {2, 3} ∈ T.clusters
  · by_cases h2 : {0, 3} ∈ T.clusters ∨ {1, 2} ∈ T.clusters
    · exfalso
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rcases hT.laminar h1 h2 with h | h | h <;> revert h <;> decide
    · simp [h2]
  · simp [h1]

/-- The gene tree of a well-timed term displays at most one of `ac|bd` and `ad|bc`. -/
theorem WellTimed.weight_acbd_mul_adbc {T : HTree} {h : Fin 4 → ℝ} (hT : T.WellTimed h)
    (lam lam' : ℝ) : T.weight h lam 0 2 1 3 * T.weight h lam' 0 3 1 2 = 0 := by
  unfold HTree.weight
  by_cases h1 : {0, 2} ∈ T.clusters ∨ {1, 3} ∈ T.clusters
  · by_cases h2 : {0, 3} ∈ T.clusters ∨ {1, 2} ∈ T.clusters
    · exfalso
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        rcases hT.laminar h1 h2 with h | h | h <;> revert h <;> decide
    · simp [h2]
  · simp [h1]

end HTree

namespace QuartetSpeciesTree

/-- The term of the gene tree of a species tree. -/
def term : QuartetSpeciesTree → Sources → HTree
  | caterpillar f y₀ .., ω => catTerm f y₀ ω
  | balanced x₀ y₀ .., ω => balTerm x₀ y₀ ω

/-- The heights of the leaves of a species tree, from `p`. -/
def leafH : QuartetSpeciesTree → Fin 4 → ℝ
  | caterpillar f y₀ la lb lc ld => catLeafHeight f y₀ la lb lc ld
  | balanced x₀ y₀ la lb lc ld => balLeafHeight x₀ y₀ la lb lc ld

theorem geneTree_eq_term (S : QuartetSpeciesTree) (ω : Sources) :
    S.geneTree ω = (S.term ω).toTimed S.leafH := by
  cases S
  · exact geneTree_caterpillar ..
  · exact geneTree_balanced ..

theorem term_wellTimed {S : QuartetSpeciesTree} (hS : S.IsValid) {ω : Sources}
    (hω : PosClocks ω) : (S.term ω).WellTimed S.leafH := by
  cases S
  · exact catTerm_wellTimed hS hω
  · exact balTerm_wellTimed hS hω

theorem term_leafs (S : QuartetSpeciesTree) (ω : Sources) : (S.term ω).leafs = univ := by
  cases S
  · exact catHTree_leafs ..
  · exact balHTree_leafs ..

theorem measurable_term {Ψ : HTree → ℝ}
    (hΨ : ∀ {F : (Fin 6 → ℝ) → HTree}, HTree.MeasTerm F → Measurable fun v => Ψ (F v))
    (S : QuartetSpeciesTree) : Measurable fun ω => Ψ (S.term ω) := by
  cases S
  · exact measurable_catTerm fun i j k => hΨ (measTerm_catHTree _ _ i j k)
  · exact measurable_balTerm fun j k => hΨ (measTerm_balHTree _ _ j k)

section Generic

variable {S : QuartetSpeciesTree} (hS : S.IsValid)
include hS

theorem naiveW_eq_weight {ω : Sources} (hω : PosClocks ω) (lam : ℝ) :
    S.naiveW lam ω = (S.term ω).weight S.leafH lam 0 1 2 3 :=
  naiveW_of_term (S.geneTree_eq_term ω) (term_wellTimed hS hω) (S.term_leafs ω) lam

theorem weight_acbd_eq_weight {ω : Sources} (hω : PosClocks ω) (lam : ℝ) :
    (S.naiveGeneTree lam ω).weightLength quartetACBD = (S.term ω).weight S.leafH lam 0 2 1 3 :=
  weight_acbd_of_term (S.geneTree_eq_term ω) (term_wellTimed hS hω) (S.term_leafs ω) lam

theorem weight_adbc_eq_weight {ω : Sources} (hω : PosClocks ω) (lam : ℝ) :
    (S.naiveGeneTree lam ω).weightLength quartetADBC = (S.term ω).weight S.leafH lam 0 3 1 2 :=
  weight_adbc_of_term (S.geneTree_eq_term ω) (term_wellTimed hS hω) (S.term_leafs ω) lam

theorem aestronglyMeasurable_naiveW (lam : ℝ) :
    AEStronglyMeasurable (S.naiveW lam) sourcesLaw :=
  ((measurable_term (Ψ := fun T => T.weight S.leafH lam 0 1 2 3)
    (fun hF => hF.measurable_weight S.leafH lam 0 1 2 3) S).aestronglyMeasurable).congr
    (ae_posClocks.mono fun _ hω => (naiveW_eq_weight hS hω lam).symm)

theorem aestronglyMeasurable_weight_acbd (lam : ℝ) :
    AEStronglyMeasurable (fun ω => (S.naiveGeneTree lam ω).weightLength quartetACBD)
      sourcesLaw :=
  ((measurable_term (Ψ := fun T => T.weight S.leafH lam 0 2 1 3)
    (fun hF => hF.measurable_weight S.leafH lam 0 2 1 3) S).aestronglyMeasurable).congr
    (ae_posClocks.mono fun _ hω => (weight_acbd_eq_weight hS hω lam).symm)

theorem aestronglyMeasurable_weight_adbc (lam : ℝ) :
    AEStronglyMeasurable (fun ω => (S.naiveGeneTree lam ω).weightLength quartetADBC)
      sourcesLaw :=
  ((measurable_term (Ψ := fun T => T.weight S.leafH lam 0 3 1 2)
    (fun hF => hF.measurable_weight S.leafH lam 0 3 1 2) S).aestronglyMeasurable).congr
    (ae_posClocks.mono fun _ hω => (weight_adbc_eq_weight hS hω lam).symm)

theorem ae_naiveW_mem {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ᵐ ω ∂sourcesLaw, 0 ≤ S.naiveW lam ω ∧ S.naiveW lam ω ≤ 1 :=
  ae_posClocks.mono fun ω hω => by
    rw [naiveW_eq_weight hS hω]
    exact ⟨HTree.weight_nonneg .., (term_wellTimed hS hω).weight_le_one (S.term_leafs ω) hlam ..⟩

theorem ae_weight_acbd_mem {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ᵐ ω ∂sourcesLaw, 0 ≤ (S.naiveGeneTree lam ω).weightLength quartetACBD ∧
      (S.naiveGeneTree lam ω).weightLength quartetACBD ≤ 1 :=
  ae_posClocks.mono fun ω hω => by
    rw [weight_acbd_eq_weight hS hω]
    exact ⟨HTree.weight_nonneg .., (term_wellTimed hS hω).weight_le_one (S.term_leafs ω) hlam ..⟩

theorem ae_weight_adbc_mem {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ᵐ ω ∂sourcesLaw, 0 ≤ (S.naiveGeneTree lam ω).weightLength quartetADBC ∧
      (S.naiveGeneTree lam ω).weightLength quartetADBC ≤ 1 :=
  ae_posClocks.mono fun ω hω => by
    rw [weight_adbc_eq_weight hS hω]
    exact ⟨HTree.weight_nonneg .., (term_wellTimed hS hω).weight_le_one (S.term_leafs ω) hlam ..⟩

theorem mrcaHeight_eq_mrca {ω : Sources} (hω : PosClocks ω) {P : Finset (Fin 4)}
    (hP : P.Nonempty) : (S.geneTree ω).mrcaHeight P = (S.term ω).mrca S.leafH P :=
  mrcaHeight_of_term (S.geneTree_eq_term ω) (term_wellTimed hS hω) (S.term_leafs ω) hP

theorem aestronglyMeasurable_mrcaHeight (P : Finset (Fin 4)) (hP : P.Nonempty) :
    AEStronglyMeasurable (fun ω => (S.geneTree ω).mrcaHeight P) sourcesLaw :=
  ((measurable_term (Ψ := fun T => T.mrca S.leafH P)
    (fun hF => hF.measurable_mrca S.leafH P) S).aestronglyMeasurable).congr
    (ae_posClocks.mono fun _ hω => (mrcaHeight_eq_mrca hS hω hP).symm)

end Generic

/-- The scenario indicators take the values `0` and `1`, and exactly one is `1`. -/
theorem scenarioIndicator_sum (S : QuartetSpeciesTree) (ω : Sources) :
    S.scenarioIndicator 1 ω + S.scenarioIndicator 2 ω + S.scenarioIndicator 3 ω = 1 := by
  unfold scenarioIndicator
  cases S <;> simp only [scenario] <;> split_ifs <;> simp_all

/-- The indicators of the second and third scenarios add up to that of `f ≤ m`. -/
theorem ite_scenario_two_add_three {m f r : ℝ} :
    ((if (if m < f then 1 else if m < r then 2 else 3) = 2 then (1 : ℝ) else 0) +
      if (if m < f then 1 else if m < r then 2 else 3) = 3 then (1 : ℝ) else 0) =
      if f ≤ m then 1 else 0 := by
  by_cases h1 : m < f
  · have : ¬ f ≤ m := not_le.2 h1
    simp [h1, this]
  · by_cases h2 : m < r <;> simp [h1, h2, not_lt.1 h1]

/-- The indicator of the third scenario of the balanced tree. -/
theorem ite_scenario_three {m n x₀ y₀ : ℝ} :
    (if (if m < x₀ then 1 else if n < y₀ then 2 else 3) = 3 then (1 : ℝ) else 0) =
      if x₀ ≤ m ∧ y₀ ≤ n then 1 else 0 := by
  by_cases h1 : m < x₀
  · have : ¬ (x₀ ≤ m ∧ y₀ ≤ n) := fun h => (not_le.2 h1) h.1
    simp [h1, this]
  · by_cases h2 : n < y₀
    · have : ¬ (x₀ ≤ m ∧ y₀ ≤ n) := fun h => (not_le.2 h2) h.2
      simp [h1, h2, this]
    · simp [h1, h2, not_lt.1 h1, not_lt.1 h2]

theorem scenarioIndicator_mul_self (S : QuartetSpeciesTree) (n : ℕ) (ω : Sources) :
    S.scenarioIndicator n ω * S.scenarioIndicator n ω = S.scenarioIndicator n ω := by
  unfold scenarioIndicator
  split_ifs <;> simp

theorem scenarioIndicator_mul_of_ne (S : QuartetSpeciesTree) {n m : ℕ} (hnm : n ≠ m)
    (ω : Sources) : S.scenarioIndicator n ω * S.scenarioIndicator m ω = 0 := by
  unfold scenarioIndicator
  split_ifs with h1 h2 <;> simp_all

theorem scenarioIndicator_mem (S : QuartetSpeciesTree) (n : ℕ) (ω : Sources) :
    S.scenarioIndicator n ω = 0 ∨ S.scenarioIndicator n ω = 1 := by
  unfold scenarioIndicator
  split_ifs <;> simp

theorem measurable_ite_eq_one {V : Type*} [MeasurableSpace V] {s : V → ℕ} (hs : Measurable s)
    (n : ℕ) : Measurable fun v => if s v = n then (1 : ℝ) else 0 :=
  Measurable.ite (hs (measurableSet_singleton n)) measurable_const measurable_const

theorem aestronglyMeasurable_scenarioIndicator {S : QuartetSpeciesTree} (hS : S.IsValid)
    (n : ℕ) : AEStronglyMeasurable (S.scenarioIndicator n) sourcesLaw := by
  cases S with
  | caterpillar f y₀ la lb lc ld =>
    refine (measurable_catTerm (f := f) (y₀ := y₀) (Ψ := fun T =>
      if (if T.mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} < f then 1
        else if T.mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} < f + y₀ then 2 else 3) = n
      then 1 else 0) fun i j k => ?_).aestronglyMeasurable.congr
      (ae_posClocks.mono fun ω hω => (caterpillar_scenarioIndicator hS hω n).symm)
    have hm := (measTerm_catHTree f y₀ i j k).measurable_mrca (catLeafHeight f y₀ la lb lc ld)
      {0, 1}
    exact measurable_ite_eq_one (Measurable.ite (measurableSet_lt hm measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const
        measurable_const)) n
  | balanced x₀ y₀ la lb lc ld =>
    refine (measurable_balTerm (x₀ := x₀) (y₀ := y₀) (Ψ := fun T =>
      if (if T.mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} < x₀ then 1
        else if T.mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀) < y₀ then 2
        else 3) = n then 1 else 0) fun j k => ?_).aestronglyMeasurable.congr
      (ae_posClocks.mono fun ω hω => (balanced_scenarioIndicator hS hω n).symm)
    have hm := (measTerm_balHTree x₀ y₀ j k).measurable_mrca (balLeafHeight x₀ y₀ la lb lc ld)
      {0, 1}
    have hm' := (measTerm_balHTree x₀ y₀ j k).measurable_mrca (balLeafHeight x₀ y₀ la lb lc ld)
      {2, 3}
    exact measurable_ite_eq_one (Measurable.ite (measurableSet_lt hm measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt (hm'.sub_const _) measurable_const)
        measurable_const measurable_const)) n

theorem abs_scenarioIndicator_le (S : QuartetSpeciesTree) (n : ℕ) (ω : Sources) :
    |S.scenarioIndicator n ω| ≤ 1 := by
  rcases S.scenarioIndicator_mem n ω with h | h <;> simp [h]

theorem ae_abs_naiveW_le {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ᵐ ω ∂sourcesLaw, |S.naiveW lam ω| ≤ 1 :=
  (ae_naiveW_mem hS hlam).mono fun _ h => abs_le.2 ⟨by linarith [h.1], h.2⟩

theorem ae_abs_weight_acbd_le {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∀ᵐ ω ∂sourcesLaw, |(S.naiveGeneTree lam ω).weightLength quartetACBD| ≤ 1 :=
  (ae_weight_acbd_mem hS hlam).mono fun _ h => abs_le.2 ⟨by linarith [h.1], h.2⟩

/-- A function that is bounded almost surely and almost everywhere strongly measurable is
integrable against the law of the sources. -/
theorem integrable_of_ae_abs_le {F : Sources → ℝ} (hF : AEStronglyMeasurable F sourcesLaw)
    (C : ℝ) (hC : ∀ᵐ ω ∂sourcesLaw, |F ω| ≤ C) : Integrable F sourcesLaw :=
  Integrable.of_bound hF C (hC.mono fun _ h => by simpa using h)

/-- A combination of the scenario indicators times a power of the length weight of `ab|cd` is
integrable. -/
theorem integrable_scenario_mul_naiveW {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) (c₁ c₂ c₃ : ℝ) (k : ℕ) :
    Integrable (fun ω => (c₁ * S.scenarioIndicator 1 ω + c₂ * S.scenarioIndicator 2 ω +
      c₃ * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ k) sourcesLaw := by
  refine integrable_of_ae_abs_le ((((aestronglyMeasurable_scenarioIndicator hS 1).const_mul c₁).add
    ((aestronglyMeasurable_scenarioIndicator hS 2).const_mul c₂)).add
    ((aestronglyMeasurable_scenarioIndicator hS 3).const_mul c₃) |>.mul
    ((aestronglyMeasurable_naiveW hS lam).pow k)) (|c₁| + |c₂| + |c₃|) ?_
  filter_upwards [ae_abs_naiveW_le hS hlam] with ω hω
  rw [abs_mul, abs_pow]
  have h1 := S.abs_scenarioIndicator_le 1 ω
  have h2 := S.abs_scenarioIndicator_le 2 ω
  have h3 := S.abs_scenarioIndicator_le 3 ω
  have hc : |c₁ * S.scenarioIndicator 1 ω + c₂ * S.scenarioIndicator 2 ω +
      c₃ * S.scenarioIndicator 3 ω| ≤ |c₁| + |c₂| + |c₃| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      rw [abs_mul] <;> nlinarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
  have hw : |S.naiveW lam ω| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) hω
  calc _ ≤ (|c₁| + |c₂| + |c₃|) * 1 := mul_le_mul hc hw (by positivity) (by positivity)
    _ = _ := mul_one _

theorem integrable_naiveW_pow {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) (k : ℕ) : Integrable (fun ω => S.naiveW lam ω ^ k) sourcesLaw :=
  integrable_of_ae_abs_le ((aestronglyMeasurable_naiveW hS lam).pow k) 1
    ((ae_abs_naiveW_le hS hlam).mono fun _ h => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h)

theorem integrable_weight_acbd_pow {S : QuartetSpeciesTree} (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) (k : ℕ) :
    Integrable (fun ω => (S.naiveGeneTree lam ω).weightLength quartetACBD ^ k) sourcesLaw :=
  integrable_of_ae_abs_le ((aestronglyMeasurable_weight_acbd hS lam).pow k) 1
    ((ae_abs_weight_acbd_le hS hlam).mono fun _ h => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h)

/-- The gene tree displays at most one of `ab|cd` and `ac|bd`, so the product of their length
weights vanishes. -/
theorem ae_naiveW_mul_weight_acbd {S : QuartetSpeciesTree} (hS : S.IsValid) (lam : ℝ) :
    ∀ᵐ ω ∂sourcesLaw, S.naiveW lam ω * (S.naiveGeneTree lam ω).weightLength quartetACBD = 0 :=
  ae_posClocks.mono fun ω hω => by
    rw [naiveW_eq_weight hS hω, weight_acbd_eq_weight hS hω]
    exact (term_wellTimed hS hω).weight_abcd_mul_acbd lam lam

end QuartetSpeciesTree

end Wastral
