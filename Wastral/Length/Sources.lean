module

public import Wastral.Length.Coalescent
public import Wastral.Basic.MeasureTheory.Integral.PiFinThree

/-!
# Integrals against the law of the sources

The expectation of a bounded measurable function of the sources of one gene (`sourcesLaw`) as an
iterated integral against the laws of the waiting times that the gene trees on a four-taxon
species tree read, and an average over the coalescing pairs they read.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped Classical

namespace Wastral

theorem coalescenceRate_four : coalescenceRate 4 = 6 := by
  norm_num [coalescenceRate, Nat.choose]

/-- The waiting times of the sources, by population and number of lineages. -/
abbrev Clocks : Type := Fin 3 → Fin 3 → ℝ

/-- The expectation of a bounded measurable function of the sources, as an integral over the
waiting times of an integral over the choices of pairs. -/
theorem integral_sourcesLaw_eq {F : Sources → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂sourcesLaw =
      ∫ c, ∫ p3, ∫ p4, F (c, p3, p4)
          ∂(Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 6)))
        ∂(Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 3))) ∂clocksLaw := by
  rw [sourcesLaw_eq_prod, picksLaw, integral_prod_of_abs_le hF hC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  exact integral_prod_of_abs_le (F := fun q => F (c, q)) (hF.comp measurable_prodMk_left)
    (fun _ => hC _)

end Wastral

namespace Wastral

instance : IsProbabilityMeasure (expMeasure 6) := isProbabilityMeasure_expMeasure (by norm_num)

/-- The six waiting times that the gene trees on a four-taxon species tree read: two lineages in
population `0`; two and three lineages in population `1`; two, three and four lineages in the
root population `2`. -/
def sixClocks (c : Clocks) : Fin 6 → ℝ := ![c 0 0, c 1 0, c 1 1, c 2 0, c 2 1, c 2 2]

theorem measurable_sixClocks : Measurable sixClocks := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i <;> simp [sixClocks] <;> fun_prop

/-- The law of `sixClocks`: independent exponential laws of rates `1, 1, 3, 1, 3, 6`. -/
def sixClockLaw : Measure (Fin 6 → ℝ) :=
  Measure.pi ![expMeasure 1, expMeasure 1, expMeasure 3, expMeasure 1, expMeasure 3, expMeasure 6]

instance (i : Fin 6) : IsProbabilityMeasure
    (![expMeasure 1, expMeasure 1, expMeasure 3, expMeasure 1, expMeasure 3, expMeasure 6] i) := by
  fin_cases i <;> simp <;> infer_instance

theorem clocksLaw_map_sixClocks : clocksLaw.map sixClocks = sixClockLaw := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_sixClocks (MeasurableSet.univ_pi hs)]
  have : sixClocks ⁻¹' Set.univ.pi s = Set.univ.pi fun P : Fin 3 => Set.univ.pi
      (![![s 0, Set.univ, Set.univ], ![s 1, s 2, Set.univ], ![s 3, s 4, s 5]] P) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_univ_pi, sixClocks, Fin.forall_fin_succ,
      IsEmpty.forall_iff]
    simp
    tauto
  rw [this, clocksLaw, Measure.pi_pi]
  simp only [Measure.pi_pi, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [coalescenceRate_two, coalescenceRate_three, coalescenceRate_four]
  ring

/-- The average over the choices of the coalescing pairs that the gene trees read: among three
lineages in population `1` and in the root population, and among four in the root population. -/
def pickAvg (φ : Fin 3 → Fin 3 → Fin 6 → ℝ) : ℝ := (∑ i, ∑ j, ∑ k, φ i j k) / 54

/-- **The expectation of a function of the sources the gene trees read**, as an iterated integral
against the laws of the six waiting times, of the average over the three choices of pairs. -/
theorem integral_sourcesLaw_coords_clocks
    (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ)
    (hG : ∀ i j k, Measurable fun v : Fin 6 → ℝ => G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k)
    {C : ℝ} (hC : ∀ a b c d e g i j k, |G a b c d e g i j k| ≤ C) :
    ∫ ω, G (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2)
        (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) ∂sourcesLaw =
      ∫ c, pickAvg (G (sixClocks c 0) (sixClocks c 1) (sixClocks c 2) (sixClocks c 3)
        (sixClocks c 4) (sixClocks c 5)) ∂clocksLaw := by
  set F : Sources → ℝ := fun ω => G (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0)
    (ω.clock 2 1) (ω.clock 2 2) (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) with hF
  have hFm : Measurable F := by
    refine measurable_from_prod_countable_left fun q => ?_
    exact (hG (q.1 1) (q.1 2) (q.2 2)).comp measurable_sixClocks
  have hH : Measurable fun v : Fin 6 → ℝ => pickAvg (G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
    unfold pickAvg
    refine Measurable.div_const ?_ _
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun k _ => hG i j k
  have hHC : ∀ v : Fin 6 → ℝ, |pickAvg (G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))| ≤ C := by
    intro v
    unfold pickAvg
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 54), div_le_iff₀ (by norm_num)]
    calc |∑ i, ∑ j, ∑ k, G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 6, C := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          exact hC _ _ _ _ _ _ _ _ _
      _ = C * 54 := by simp; ring
  rw [integral_sourcesLaw_eq hFm (fun ω => hC _ _ _ _ _ _ _ _ _)]
  have hpick : ∀ c : Clocks, ∫ p3, ∫ p4, F (c, p3, p4)
      ∂(Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 6)))
      ∂(Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 3))) =
      pickAvg (G (sixClocks c 0) (sixClocks c 1) (sixClocks c 2) (sixClocks c 3) (sixClocks c 4)
        (sixClocks c 5)) := by
    intro c
    have h4 : ∀ p3 : Fin 3 → Fin 3, ∫ p4, F (c, p3, p4)
        ∂(Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 6))) =
        (∑ k, G (c 0 0) (c 1 0) (c 1 1) (c 2 0) (c 2 1) (c 2 2) (p3 1) (p3 2) k) / 6 := by
      intro p3
      rw [integral_pi_fin_three_of_abs_le (measurable_of_finite _) (fun _ => hC _ _ _ _ _ _ _ _ _)]
      simp [Sources.clock, Sources.pick3, Sources.pick4, integral_uniformOn_univ]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h4)]
    rw [integral_pi_fin_three_of_abs_le (measurable_of_finite _) (C := C)]
    · simp only [integral_uniformOn_univ, pickAvg, sixClocks, Finset.sum_div]
      simp only [Finset.mul_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      simp
      ring
    · intro x
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num)]
      calc |∑ k, G (c 0 0) (c 1 0) (c 1 1) (c 2 0) (c 2 1) (c 2 2) (x 1) (x 2) k|
          ≤ ∑ k : Fin 6, C :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ => hC _ _ _ _ _ _ _ _ _)
        _ = C * 6 := by simp; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpick)]

theorem measurable_pickAvg (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ)
    (hG : ∀ i j k, Measurable fun v : Fin 6 → ℝ => G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k) :
    Measurable fun v : Fin 6 → ℝ => pickAvg (G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  unfold pickAvg
  refine Measurable.div_const ?_ _
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun k _ => hG i j k

theorem abs_pickAvg_le (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ) {C : ℝ}
    (hC : ∀ a b c d e g i j k, |G a b c d e g i j k| ≤ C) (a b c d e g : ℝ) :
    |pickAvg (G a b c d e g)| ≤ C := by
  unfold pickAvg
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 54), div_le_iff₀ (by norm_num)]
  calc |∑ i, ∑ j, ∑ k, G a b c d e g i j k|
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 6, C := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact hC _ _ _ _ _ _ _ _ _
    _ = C * 54 := by simp; ring

theorem integral_sourcesLaw_coords (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ)
    (hG : ∀ i j k, Measurable fun v : Fin 6 → ℝ => G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k)
    {C : ℝ} (hC : ∀ a b c d e g i j k, |G a b c d e g i j k| ≤ C) :
    ∫ ω, G (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2)
        (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) ∂sourcesLaw =
      ∫ a, ∫ b, ∫ c, ∫ d, ∫ e, ∫ g, pickAvg (G a b c d e g) ∂expMeasure 6 ∂expMeasure 3
        ∂expMeasure 1 ∂expMeasure 3 ∂expMeasure 1 ∂expMeasure 1 := by
  have hH := measurable_pickAvg G hG
  rw [integral_sourcesLaw_coords_clocks G hG hC]
  rw [← integral_map (f := fun v : Fin 6 → ℝ => pickAvg (G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)))
    measurable_sixClocks.aemeasurable hH.aestronglyMeasurable, clocksLaw_map_sixClocks, sixClockLaw,
    integral_pi_fin_six_of_abs_le hH (fun v => abs_pickAvg_le G hC _ _ _ _ _ _)]
  simp

/-- The six waiting times that the gene trees read, the root population with four lineages before
those with two and three: the order of `integral_sourcesLaw_coords'`. -/
def sixClocks' (c : Clocks) : Fin 6 → ℝ := ![c 0 0, c 1 0, c 1 1, c 2 2, c 2 0, c 2 1]

theorem measurable_sixClocks' : Measurable sixClocks' := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i <;> simp [sixClocks'] <;> fun_prop

/-- The law of `sixClocks'`. -/
def sixClockLaw' : Measure (Fin 6 → ℝ) :=
  Measure.pi ![expMeasure 1, expMeasure 1, expMeasure 3, expMeasure 6, expMeasure 1, expMeasure 3]

instance (i : Fin 6) : IsProbabilityMeasure
    (![expMeasure 1, expMeasure 1, expMeasure 3, expMeasure 6, expMeasure 1, expMeasure 3] i) := by
  fin_cases i <;> simp <;> infer_instance

theorem clocksLaw_map_sixClocks' : clocksLaw.map sixClocks' = sixClockLaw' := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_sixClocks' (MeasurableSet.univ_pi hs)]
  have : sixClocks' ⁻¹' Set.univ.pi s = Set.univ.pi fun P : Fin 3 => Set.univ.pi
      (![![s 0, Set.univ, Set.univ], ![s 1, s 2, Set.univ], ![s 4, s 5, s 3]] P) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_univ_pi, sixClocks', Fin.forall_fin_succ,
      IsEmpty.forall_iff]
    simp
    tauto
  rw [this, clocksLaw, Measure.pi_pi]
  simp only [Measure.pi_pi, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [coalescenceRate_two, coalescenceRate_three, coalescenceRate_four]
  ring

/-- **The expectation of a function of the sources the gene trees read**, as an iterated integral
against the laws of the six waiting times, in the order: `p–q` (or `p–r`) with two lineages, `q–r`
with two and three lineages, the root population with four, two and three lineages; inside, the
average over the three choices of pairs. -/
theorem integral_sourcesLaw_coords' (G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Fin 6 → ℝ)
    (hG : ∀ i j k, Measurable fun v : Fin 6 → ℝ => G (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) i j k)
    {C : ℝ} (hC : ∀ a b c d e g i j k, |G a b c d e g i j k| ≤ C) :
    ∫ ω, G (ω.clock 0 0) (ω.clock 1 0) (ω.clock 1 1) (ω.clock 2 0) (ω.clock 2 1) (ω.clock 2 2)
        (ω.pick3 1) (ω.pick3 2) (ω.pick4 2) ∂sourcesLaw =
      ∫ a, ∫ b, ∫ c, ∫ g, ∫ d, ∫ e, pickAvg (G a b c d e g) ∂expMeasure 3 ∂expMeasure 1
        ∂expMeasure 6 ∂expMeasure 3 ∂expMeasure 1 ∂expMeasure 1 := by
  have hH := measurable_pickAvg G hG
  have hperm : Measurable fun v : Fin 6 → ℝ => (![v 0, v 1, v 2, v 4, v 5, v 3] : Fin 6 → ℝ) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i <;> simp <;> exact measurable_pi_apply _
  have hG' : ∀ i j k, Measurable fun v : Fin 6 → ℝ => G (v 0) (v 1) (v 2) (v 4) (v 5) (v 3) i j k :=
    fun i j k => (hG i j k).comp hperm
  have hH' : Measurable fun v : Fin 6 → ℝ => pickAvg (G (v 0) (v 1) (v 2) (v 4) (v 5) (v 3)) :=
    measurable_pickAvg (fun a b c d e g => G a b c e g d) hG'
  rw [integral_sourcesLaw_coords_clocks G hG hC]
  rw [show (fun c : Clocks => pickAvg (G (sixClocks c 0) (sixClocks c 1) (sixClocks c 2)
      (sixClocks c 3) (sixClocks c 4) (sixClocks c 5))) =
      (fun v : Fin 6 → ℝ => pickAvg (G (v 0) (v 1) (v 2) (v 4) (v 5) (v 3))) ∘ sixClocks' by
    funext c
    simp only [Function.comp_apply, sixClocks, sixClocks']
    rfl]
  have hmap := integral_map (μ := clocksLaw) measurable_sixClocks'.aemeasurable
    hH'.aestronglyMeasurable
  rw [Function.comp_def, ← hmap, clocksLaw_map_sixClocks', sixClockLaw',
    integral_pi_fin_six_of_abs_le hH' (fun v => abs_pickAvg_le G hC _ _ _ _ _ _)]
  simp

end Wastral
