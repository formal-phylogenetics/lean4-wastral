module

public import Wastral.Support.Model
public import Wastral.Basic.Probability.Distributions.Beta

/-!
# The claims about Figure 1

Zhang, Mirarab 2022, "Result: Weighted ASTRAL Algorithm" (the paragraphs on wASTRAL-s) and the
caption of Figure 1 (b-e), in the MSC+Error+Support model of `Wastral.Support.Model`, in the worst
case of Table 1 (`worstP β`). For a quality `α` fixed (the panels b and e), the expected scores
of the three topologies are conditional expectations given `α`: `estLaw θ p α j` for unweighted
ASTRAL and `expWeight θ p α j` for wASTRAL-s.

## Main statements

* `fig1_highlight_moderate` (`fig1:highlight`): the other highlighted grid, `β = 0.4`, `α = 0.5`.
* `fig1_highlight` (`fig1:highlight`): at `θ = 1/4`, `β = 0.6`, for `α ∈ (4/7, 8/13)` (for
  instance `α = 0.6`), the wrong topology `ac|bd` has the highest unweighted score and the species
  tree's `ab|cd` the highest weighted score.
* `fig1_beta` (`fig1:beta`): with `α ~ Beta(1/2, 1/2)`, `β = 0.4`, `θ = 1/4`, the expected
  unweighted and weighted scores, exactly.
* `fig1_darkness` (`fig1:darkness`): the expected total weight of a gene is at most `1`, equal to
  `1` at `α = 1`, and smaller for `α < 1`.
* `fig1_species_less` (`fig1:species-less`): wASTRAL-s down-weights the species tree's topology
  less than the others, per estimated occurrence, for `α` close to `1`, and more at `α = 0`.
* `fig1_band`, `fig1_band_length` (`fig1:band`, E6): the range of internal branch lengths where
  wASTRAL-s is consistent and unweighted ASTRAL is not, with neither below it and both above it.
-/

@[expose] public noncomputable section

open Finset
open MeasureTheory hiding condExp
open ProbabilityTheory
open Filter Topology

namespace Wastral

/-! ### Expected scores given the quality -/

/-- The expected weight `E[w_G(j) | α]` of the topology `j` in a gene, its expected contribution to
the score of wASTRAL-s. -/
def expWeight (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : ℝ := condExp θ p (weightEst p j) α

/-- The total weight `∑_j w_G(j)` of a gene on the quartet: the weight of its estimated topology. -/
def totalWeight (p : Fin 3 → ℝ) : ℝ → Fin 3 → Fin 3 → ℝ := fun α t e => ∑ j, weightEst p j α t e

theorem totalWeight_eq (p : Fin 3 → ℝ) (α : ℝ) (t e : Fin 3) :
    totalWeight p α t e = estProb p α t e := by
  simp [totalWeight, weightEst]

/-- The expected gap `E[δ_G(ab|cd) - δ_G(j) | α]` of unweighted ASTRAL. -/
def gapUnweighted (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : ℝ :=
  condExp θ p (deltaEst 0 - deltaEst j) α

/-- The expected gap `E[w_G(ab|cd) - w_G(j) | α]` of wASTRAL-s. -/
def gapWeighted (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : ℝ :=
  condExp θ p (weightEst p 0 - weightEst p j) α

/-- The expected weight per estimated occurrence of the topology `j`,
`E[w_G(j) | α] / E[δ_G(j) | α]`: how much wASTRAL-s down-weights the topology `j` relative to
unweighted ASTRAL. -/
def perOccurrence (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : ℝ :=
  expWeight θ p α j / estLaw θ p α j

/-- The expected frequency of the topology `j` given the quality: `(P(j) - p_j) α + p_j`. -/
theorem estLaw_eq (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) :
    estLaw θ p α j = (mscProb θ j - p j) * α + p j := by
  fin_cases j <;> simp [estLaw, condExp, deltaEst, estProb, mscProb, Fin.sum_univ_three] <;> ring

/-- The expected weight of the topology `j` given the quality, a quadratic polynomial in `α`. -/
theorem expWeight_eq (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) :
    expWeight θ p α j = (mscProb θ j * (1 - p j) ^ 2 + (1 - mscProb θ j) * p j ^ 2) * α ^ 2 +
      2 * p j * (mscProb θ j - p j) * α + p j ^ 2 := by
  fin_cases j <;> simp [expWeight, condExp, weightEst, estProb, mscProb, Fin.sum_univ_three] <;>
    ring

/-- The worst case of Table 1 has bias `β` for `β ∈ [0, 1]`. -/
theorem isBiasBounded_worstP {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    IsBiasBounded (worstP β) β := by
  obtain ⟨h0, h1⟩ := hβ
  refine ⟨fun i => ?_, ?_, fun i => ?_⟩
  · fin_cases i <;> simp [worstP] <;> linarith
  · simp [worstP, Fin.sum_univ_three]; ring
  · fin_cases i <;> refine abs_le.2 ⟨?_, ?_⟩ <;> simp [worstP] <;> linarith

/-! ### Figure 1b: the highlighted grids -/

/-- The expected scores at the highlighted point `θ = 1/4`, `β = 0.6`, `α = 0.6`: unweighted
`(53/150, 109/300, 17/60)` and weighted `(2417/11250, 4489/22500, 133/900)`. -/
theorem fig1_highlight_values :
    estLaw (1 / 4) (worstP (3 / 5)) (3 / 5) = ![53 / 150, 109 / 300, 17 / 60] ∧
      expWeight (1 / 4) (worstP (3 / 5)) (3 / 5) = ![2417 / 11250, 4489 / 22500, 133 / 900] := by
  constructor <;> funext j <;> fin_cases j <;>
    norm_num [estLaw, expWeight, condExp, deltaEst, weightEst, estProb, mscProb, worstP,
      Fin.sum_univ_three]

/-- **The highlighted grids of Figure 1b** (`fig1:highlight`). With the internal branch of
`-ln 0.75` coalescent units (`θ = 1/4`) and the high bias `β = 0.6`, for every quality
`α ∈ (4/7, 8/13)` (the highlighted `α = 0.6` among them), the score is highest for the wrong
topology `ac|bd` without weights but highest for the species tree's `ab|cd` with weights. -/
theorem fig1_highlight {α : ℝ} (hα : α ∈ Set.Ioo (4 / 7 : ℝ) (8 / 13)) :
    (∀ j ≠ 1, estLaw (1 / 4) (worstP (3 / 5)) α j < estLaw (1 / 4) (worstP (3 / 5)) α 1) ∧
      ∀ j ≠ 0, expWeight (1 / 4) (worstP (3 / 5)) α j < expWeight (1 / 4) (worstP (3 / 5)) α 0 := by
  obtain ⟨h1, h2⟩ := hα
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> fin_cases j
  · norm_num [estLaw, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    linarith
  · exact absurd rfl hj
  · norm_num [estLaw, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    linarith
  · exact absurd rfl hj
  · norm_num [expWeight, condExp, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    nlinarith
  · norm_num [expWeight, condExp, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    nlinarith

/-- **The other highlighted grid of Figure 1b** (`fig1:highlight`). With `θ = 1/4` and the moderate
bias `β = 0.4`, for every quality `α ∈ (12/25, 16/31)` (the highlighted `α = 0.5` among them, the
point of the proof of Theorem 1), the score is highest for the wrong topology `ac|bd` without
weights but highest for the species tree's `ab|cd` with weights. -/
theorem fig1_highlight_moderate {α : ℝ} (hα : α ∈ Set.Ioo (12 / 25 : ℝ) (16 / 31)) :
    (∀ j ≠ 1, estLaw (1 / 4) (worstP (2 / 5)) α j < estLaw (1 / 4) (worstP (2 / 5)) α 1) ∧
      ∀ j ≠ 0, expWeight (1 / 4) (worstP (2 / 5)) α j < expWeight (1 / 4) (worstP (2 / 5)) α 0 := by
  obtain ⟨h1, h2⟩ := hα
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> fin_cases j
  · norm_num [estLaw, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    linarith
  · exact absurd rfl hj
  · norm_num [estLaw, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    linarith
  · exact absurd rfl hj
  · norm_num [expWeight, condExp, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    nlinarith
  · norm_num [expWeight, condExp, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    nlinarith

/-! ### Figure 1c-d: a Beta law of the quality -/

/-- The support model of Figure 1c-d: `α ~ Beta(1/2, 1/2)`, an internal branch of `-ln 0.75`
coalescent units (`θ = 1/4`) and the moderate worst-case bias `β = 0.4`. -/
def fig1BetaModel : Measure (ℝ × Fin 3 × Fin 3) :=
  supportModel (betaMeasure (1 / 2) (1 / 2)) (1 / 4) (worstP (2 / 5))

/-- **Figure 1c-d** (`fig1:beta`). The quality law `Beta(1/2, 1/2)` has mean `1/2` and variance
`1/8`. The expected unweighted scores `E[δ_G(j)]` are `(7/20, 43/120, 7/24)`, highest for the
wrong `ac|bd`; the expected weighted scores `E[w_G(j)]` are `(91/400, 491/2400, 5/32)`, highest for
the species tree's `ab|cd`. With `theorem1_four_taxa`, unweighted ASTRAL is inconsistent here and
wASTRAL-s is consistent. -/
theorem fig1_beta :
    (∫ α, α ∂betaMeasure (1 / 2) (1 / 2) = 1 / 2 ∧
        variance id (betaMeasure (1 / 2) (1 / 2)) = 1 / 8) ∧
      (fun j => ∫ x, onSample (deltaEst j) x ∂fig1BetaModel) = ![7 / 20, 43 / 120, 7 / 24] ∧
      (fun j => ∫ x, onSample (weightEst (worstP (2 / 5)) j) x ∂fig1BetaModel) =
        ![91 / 400, 491 / 2400, 5 / 32] := by
  have hab : (0 : ℝ) < 1 / 2 := by norm_num
  have := isProbabilityMeasureBeta hab hab
  have hμ := betaMeasure_compl_Icc (a := 1 / 2) (b := 1 / 2)
  have hmean : ∫ α, α ∂betaMeasure (1 / 2) (1 / 2) = 1 / 2 := by
    rw [integral_id_betaMeasure hab hab]; norm_num
  have hvar : variance id (betaMeasure (1 / 2) (1 / 2)) = 1 / 8 := by
    rw [variance_id_betaMeasure hab hab]; norm_num
  have hsq : ∫ α, α ^ 2 ∂betaMeasure (1 / 2) (1 / 2) = 3 / 8 := by
    rw [integral_sq_eq_sq_integral_add_variance hμ, hmean, hvar]; norm_num
  have hθ : (1 / 4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hp := isBiasBounded_worstP (β := 2 / 5) (by norm_num)
  refine ⟨⟨hmean, hvar⟩, ?_, ?_⟩
  · funext j
    rw [fig1BetaModel, integral_onSample_supportModel hμ hθ hp fun t e => continuous_deltaEst j t e]
    have h : ∀ α, condExp (1 / 4) (worstP (2 / 5)) (deltaEst j) α =
        0 * α ^ 2 + (mscProb (1 / 4) j - worstP (2 / 5) j) * α + worstP (2 / 5) j := fun α => by
      have := estLaw_eq (1 / 4) (worstP (2 / 5)) α j
      simp only [estLaw] at this
      rw [this]
      ring
    simp_rw [h]
    rw [integral_quadratic_of_measure_compl_Icc_eq_zero hμ, hmean]
    fin_cases j <;> simp [mscProb, worstP] <;> norm_num
  · funext j
    rw [fig1BetaModel, integral_onSample_supportModel hμ hθ hp fun t e =>
      continuous_weightEst _ j t e]
    have h : ∀ α, condExp (1 / 4) (worstP (2 / 5)) (weightEst (worstP (2 / 5)) j) α =
        (mscProb (1 / 4) j * (1 - worstP (2 / 5) j) ^ 2 +
          (1 - mscProb (1 / 4) j) * worstP (2 / 5) j ^ 2) * α ^ 2 +
        2 * worstP (2 / 5) j * (mscProb (1 / 4) j - worstP (2 / 5) j) * α +
          worstP (2 / 5) j ^ 2 := fun α => by
      rw [← expWeight_eq]; rfl
    simp_rw [h]
    rw [integral_quadratic_of_measure_compl_Icc_eq_zero hμ, hmean, hsq]
    fin_cases j <;> simp [mscProb, worstP] <;> norm_num

/-! ### Figure 1b: genes of lower quality weigh less -/

/-- **Lower quality, less weight** (`fig1:darkness`). The expected total weight of a gene on a
quartet, `E[∑_j w_G(j) | α]`, is at most `1`; it is `1` when `α = 1` (a gene without error); and
it is less than `1` when `α < 1`, unless the error distribution `p` is a point mass. -/
theorem fig1_darkness {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, condExp θ p (totalWeight p) α ≤ 1) ∧
      condExp θ p (totalWeight p) 1 = 1 ∧
      ((∀ k, p k < 1) → ∀ α ∈ Set.Ico (0 : ℝ) 1, condExp θ p (totalWeight p) α < 1) := by
  have key : ∀ α, condExp θ p (totalWeight p) α =
      ∑ t, mscProb θ t * ∑ e, estProb p α t e ^ 2 := by
    intro α
    simp only [condExp, totalWeight_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => by ring
  have hsq : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ t, ∑ e, estProb p α t e ^ 2 ≤ 1 := by
    intro α hα t
    calc ∑ e, estProb p α t e ^ 2 ≤ ∑ e, estProb p α t e :=
          Finset.sum_le_sum fun e _ => by
            nlinarith [estProb_nonneg hp hα t e, estProb_le_one hp hα t e]
      _ = 1 := sum_estProb hp.sum_eq_one α t
  refine ⟨fun α hα => ?_, ?_, fun hpk α hα => ?_⟩
  · rw [key]
    calc ∑ t, mscProb θ t * ∑ e, estProb p α t e ^ 2 ≤ ∑ t, mscProb θ t * 1 :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hsq α hα t) (mscProb_nonneg hθ t)
      _ = 1 := by simp [sum_mscProb]
  · rw [key]
    simp [estProb, mscProb, Fin.sum_univ_three]
    ring
  · have hα' : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
    -- every estimated probability is below 1
    have hlt1 : ∀ t e, estProb p α t e < 1 := by
      intro t e
      have h1 := hpk e
      have h0 := hp.nonneg e
      unfold estProb
      split_ifs
      · nlinarith [hα.1, hα.2]
      · nlinarith [hα.1, hα.2]
    -- some error probability is positive
    obtain ⟨k, hk⟩ : ∃ k, 0 < p k := by
      by_contra h
      push Not at h
      have := hp.sum_eq_one
      rw [Fin.sum_univ_three] at this
      linarith [h 0, h 1, h 2]
    have hpos : 0 < estProb p α 0 k := by
      unfold estProb
      have : 0 ≤ α * (if k = 0 then 1 else 0) := mul_nonneg hα.1 (by split_ifs <;> norm_num)
      nlinarith [hα.2]
    have hS0 : ∑ e, estProb p α 0 e ^ 2 < 1 := by
      calc ∑ e, estProb p α 0 e ^ 2 < ∑ e, estProb p α 0 e :=
            Finset.sum_lt_sum (fun e _ => by
              nlinarith [estProb_nonneg hp hα' 0 e, estProb_le_one hp hα' 0 e])
              ⟨k, Finset.mem_univ k, by nlinarith [hlt1 0 k]⟩
        _ = 1 := sum_estProb hp.sum_eq_one α 0
    have hm0 : 0 < mscProb θ 0 := by simp [mscProb]; linarith [hθ.1]
    rw [key]
    calc ∑ t, mscProb θ t * ∑ e, estProb p α t e ^ 2 < ∑ t, mscProb θ t * 1 :=
          Finset.sum_lt_sum
            (fun t _ => mul_le_mul_of_nonneg_left (hsq α hα' t) (mscProb_nonneg hθ t))
            ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left hS0 hm0⟩
      _ = 1 := by simp [sum_mscProb]

/-- The expected total weight of a gene is not monotone in the quality: at `θ = 1/4`, `β = 0.6`
in the worst case, it is `31/75` at `α = 0` and `247/625` at `α = 0.2`. The colors of Figure 1b
lighten as `α` decreases from `1`, but not all the way to `0`. -/
theorem fig1_darkness_not_monotone :
    condExp (1 / 4) (worstP (3 / 5)) (totalWeight (worstP (3 / 5))) 0 = 31 / 75 ∧
      condExp (1 / 4) (worstP (3 / 5)) (totalWeight (worstP (3 / 5))) (1 / 5) = 247 / 625 := by
  constructor <;>
    norm_num [condExp, totalWeight, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]

/-! ### Figure 1b: the species tree's topology is down-weighted less -/

/-- The cross difference `e₀ lⱼ - eⱼ l₀` of the expected weights `e` and frequencies `l` of two
topologies (`estLaw_eq`, `expWeight_eq`) expanded in powers of `1 - α`. -/
theorem perOccurrence_cross_expansion (m0 mj q0 qj α : ℝ) :
    ((m0 * (1 - q0) ^ 2 + (1 - m0) * q0 ^ 2) * α ^ 2 + 2 * q0 * (m0 - q0) * α + q0 ^ 2) *
        ((mj - qj) * α + qj) -
      ((mj * (1 - qj) ^ 2 + (1 - mj) * qj ^ 2) * α ^ 2 + 2 * qj * (mj - qj) * α + qj ^ 2) *
        ((m0 - q0) * α + q0) =
    (1 - α) * ((m0 * qj - mj * q0 + 2 * m0 * mj * (q0 - qj)) +
      (1 - α) * (2 * m0 * (q0 - 1) * (qj - mj) + (m0 * (q0 - 1) ^ 2 + (1 - m0) * q0 ^ 2) * mj -
        2 * mj * (qj - 1) * (q0 - m0) - (mj * (qj - 1) ^ 2 + (1 - mj) * qj ^ 2) * m0) +
      (1 - α) ^ 2 * ((m0 * (q0 - 1) ^ 2 + (1 - m0) * q0 ^ 2) * (qj - mj) -
        (mj * (qj - 1) ^ 2 + (1 - mj) * qj ^ 2) * (q0 - m0))) := by
  ring

/-- In the worst case, for qualities below and close to `1`, wASTRAL-s down-weights each
alternative topology more than the species tree's, per estimated occurrence. -/
theorem perOccurrence_lt_eventually {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hθβ : 0 < θ ∨ 0 < β) {j : Fin 3} (hj : j ≠ 0) :
    ∀ᶠ α in 𝓝[<] (1 : ℝ),
      perOccurrence θ (worstP β) α j < perOccurrence θ (worstP β) α 0 := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m0 := mscProb θ 0 with hm0
  set mj := mscProb θ j with hmj
  set q0 := worstP β 0 with hq0
  set qj := worstP β j with hqj
  set K1 := m0 * qj - mj * q0 + 2 * m0 * mj * (q0 - qj) with hK1
  set K2 := 2 * m0 * (q0 - 1) * (qj - mj) + (m0 * (q0 - 1) ^ 2 + (1 - m0) * q0 ^ 2) * mj -
        2 * mj * (qj - 1) * (q0 - m0) - (mj * (qj - 1) ^ 2 + (1 - mj) * qj ^ 2) * m0 with hK2
  set K3 := (m0 * (q0 - 1) ^ 2 + (1 - m0) * q0 ^ 2) * (qj - mj) -
        (mj * (qj - 1) ^ 2 + (1 - mj) * qj ^ 2) * (q0 - m0) with hK3
  have hK1pos : 0 < K1 := by
    have hθβ' : 0 < θ + β := by rcases hθβ with h | h <;> linarith
    rw [hK1, hm0, hmj, hq0, hqj]
    fin_cases j
    · exact absurd rfl hj
    · simp [mscProb, worstP]
      nlinarith [mul_nonneg hθ0 hβ0, mul_nonneg (mul_nonneg hθ0 hθ0) hβ0,
        mul_nonneg hβ0 (sub_nonneg.2 hθ1)]
    · simp [mscProb, worstP]
      nlinarith [mul_nonneg hθ0 hβ0, mul_nonneg (mul_nonneg hθ0 hθ0) hβ0,
        mul_nonneg hθ0 (sub_nonneg.2 hβ1)]
  have hg : Continuous fun α : ℝ => K1 + (1 - α) * K2 + (1 - α) ^ 2 * K3 := by fun_prop
  have hev : ∀ᶠ α in 𝓝 (1 : ℝ), 0 < K1 + (1 - α) * K2 + (1 - α) ^ 2 * K3 :=
    continuousAt_const.eventually_lt hg.continuousAt (by simpa using hK1pos)
  filter_upwards [nhdsWithin_le_nhds hev, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)]
    with α hpos hα
  obtain ⟨ha0, ha1⟩ := hα
  have hl0 : 0 < estLaw θ (worstP β) α 0 := by
    rw [estLaw_eq]
    simp [mscProb, worstP]
    nlinarith [mul_nonneg (sub_nonneg.2 ha1.le) (sub_nonneg.2 hβ1)]
  have hlj : 0 < estLaw θ (worstP β) α j := by
    rw [estLaw_eq]
    fin_cases j
    · exact absurd rfl hj
    · simp [mscProb, worstP]
      nlinarith [mul_nonneg ha0.le (sub_nonneg.2 hθ1),
        mul_pos (sub_pos.2 ha1) (by linarith : (0 : ℝ) < 1 + β)]
    · simp [mscProb, worstP]
      nlinarith [mul_nonneg ha0.le (sub_nonneg.2 hθ1)]
  unfold perOccurrence
  rw [div_lt_div_iff₀ hlj hl0]
  have hD := perOccurrence_cross_expansion m0 mj q0 qj α
  rw [← hK1, ← hK2, ← hK3] at hD
  rw [expWeight_eq, expWeight_eq, estLaw_eq, estLaw_eq]
  nlinarith [mul_pos (sub_pos.2 ha1) hpos]

/-- **The species tree's topology is down-weighted less** (`fig1:species-less`). In the worst
case, unless `θ = β = 0` (where the three topologies are symmetric), the expected weight per
estimated occurrence is larger for the species tree's topology `ab|cd` than for the other two
for every quality `α` close enough to `1`; when `β > 0` it is smaller at `α = 0` ("unless gene
trees are extremely noisy"). -/
theorem fig1_species_less {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hθβ : 0 < θ ∨ 0 < β) :
    (∃ α₀ < 1, ∀ α ∈ Set.Ioo α₀ 1, ∀ j ≠ 0,
        perOccurrence θ (worstP β) α j < perOccurrence θ (worstP β) α 0) ∧
      (0 < β → ∀ j ≠ 0, perOccurrence θ (worstP β) 0 0 < perOccurrence θ (worstP β) 0 j) := by
  refine ⟨?_, fun hβ0 j hj => ?_⟩
  · have hev : ∀ᶠ α in 𝓝[<] (1 : ℝ), ∀ j ≠ 0,
        perOccurrence θ (worstP β) α j < perOccurrence θ (worstP β) α 0 := by
      filter_upwards [perOccurrence_lt_eventually hθ hβ hθβ (j := 1) (by decide),
        perOccurrence_lt_eventually hθ hβ hθβ (j := 2) (by decide)] with α h1 h2
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact h1
      · exact h2
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    exact ⟨l, hl, fun α hα => hsub hα⟩
  · have hr : ∀ k, perOccurrence θ (worstP β) 0 k = worstP β k := by
      intro k
      rw [perOccurrence, estLaw_eq, expWeight_eq]
      simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      rw [sq, mul_self_div_self]
    rw [hr, hr]
    fin_cases j
    · exact absurd rfl hj
    · simp [worstP]; linarith
    · simp [worstP]; linarith

/-! ### Figure 1e: the band of branch lengths -/

/-- The zero `θ_u = 2(1 - α)β / (3α)` of the worst-case gap of unweighted ASTRAL, as a function of
`θ`. -/
def thetaU (α β : ℝ) : ℝ := 2 * (1 - α) * β / (3 * α)

/-- The zero `θ_w = 4(1 - α)β / (α((3 + 2β)α + 6 - 2β))` of the worst-case gap of wASTRAL-s, as a
function of `θ`. -/
def thetaW (α β : ℝ) : ℝ := 4 * (1 - α) * β / (α * ((3 + 2 * β) * α + 6 - 2 * β))

/-- The worst-case gap of unweighted ASTRAL against `ac|bd`. -/
theorem gapUnweighted_worst_one (θ α β : ℝ) :
    gapUnweighted θ (worstP β) α 1 = θ * α - 2 / 3 * (1 - α) * β := by
  simp [gapUnweighted, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three]
  ring

/-- The worst-case gap of unweighted ASTRAL against `ad|bc`. -/
theorem gapUnweighted_worst_two (θ α β : ℝ) :
    gapUnweighted θ (worstP β) α 2 = θ * α - 1 / 3 * (1 - α) * β := by
  simp [gapUnweighted, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three]
  ring

/-- The worst-case gap of wASTRAL-s against `ac|bd`: the bound of Lemma 1, attained. -/
theorem gapWeighted_worst_one (θ α β : ℝ) :
    gapWeighted θ (worstP β) α 1 =
      1 / 9 * (3 * α - 2 * β + 2 * α * β + 6) * θ * α - 4 / 9 * (1 - α) * β := by
  simp [gapWeighted, condExp, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]
  ring

/-- The worst-case gap of wASTRAL-s against `ad|bc` is that against `ac|bd` plus nonnegative
terms. -/
theorem gapWeighted_worst_two (θ α β : ℝ) :
    gapWeighted θ (worstP β) α 2 = gapWeighted θ (worstP β) α 1 +
      ((1 + 2 * θ) / 3 * ((1 - α) / 3) ^ 2 * (β * (2 + β)) +
        (1 - θ) / 3 * (2 * α * ((1 - α) / 3) * β + 2 * ((1 - α) / 3) ^ 2 * (β * (2 + β)))) := by
  simp [gapWeighted, condExp, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]
  ring

/-- **The band of Figure 1e** (`fig1:band`), in `θ`. Fix the quality `α ∈ (0, 1)` and the bias
`β ∈ (0, 1]`, in the worst case. If `θ_w < 1`, then `0 < θ_w < θ_u < 1`, and for `θ ∈ [0, 1]`:
for `θ_w < θ < θ_u`, wASTRAL-s has positive gaps against both alternatives and unweighted ASTRAL
a negative gap against `ac|bd`; for `θ < θ_w` both have a negative gap against `ac|bd`; for
`θ > θ_u` both have positive gaps against both alternatives. The paper states the band for every
`α` and `β`; it needs `β > 0` and `θ_w < 1` (E6): with `β = 0` the thresholds are `0`, and
`θ_w ≥ 1` exactly when `θ_u ≥ 1`, where no `θ < 1` makes either gap positive. -/
theorem fig1_band {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hw : thetaW α β < 1) :
    0 < thetaW α β ∧ thetaW α β < thetaU α β ∧ thetaU α β < 1 ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (thetaW α β < θ → θ < thetaU α β →
            (∀ j ≠ 0, 0 < gapWeighted θ (worstP β) α j) ∧
              gapUnweighted θ (worstP β) α 1 < 0) ∧
          (θ < thetaW α β →
            gapWeighted θ (worstP β) α 1 < 0 ∧ gapUnweighted θ (worstP β) α 1 < 0) ∧
          (thetaU α β < θ →
            (∀ j ≠ 0, 0 < gapWeighted θ (worstP β) α j) ∧
              ∀ j ≠ 0, 0 < gapUnweighted θ (worstP β) α j) := by
  obtain ⟨ha0, ha1⟩ := hα
  obtain ⟨hb0, hb1⟩ := hβ
  have hden : 0 < α * ((3 + 2 * β) * α + 6 - 2 * β) := by
    apply mul_pos ha0; nlinarith
  have hden' : 0 < 3 * α := by linarith
  have hnum : 0 < 4 * (1 - α) * β := by
    have := mul_pos (sub_pos.2 ha1) hb0; linarith
  -- `θ_w < 1` says `(3 + 2β) α > 2β`
  have hX : 0 < (3 + 2 * β) * α - 2 * β := by
    rw [thetaW, div_lt_one hden] at hw
    nlinarith
  have hwu : thetaW α β < thetaU α β := by
    rw [thetaW, thetaU, div_lt_div_iff₀ hden hden']
    nlinarith [mul_pos (mul_pos (sub_pos.2 ha1) hb0) (mul_pos ha0 hX)]
  have hu1 : thetaU α β < 1 := by
    rw [thetaU, div_lt_one hden']
    nlinarith
  have hw0 : 0 < thetaW α β := div_pos hnum hden
  -- the signs of the gaps of `ac|bd` against the thresholds
  have hW : ∀ θ, gapWeighted θ (worstP β) α 1 =
      (θ * (α * ((3 + 2 * β) * α + 6 - 2 * β)) - 4 * (1 - α) * β) / 9 := by
    intro θ; rw [gapWeighted_worst_one]; ring
  have hU : ∀ θ, gapUnweighted θ (worstP β) α 1 = (θ * (3 * α) - 2 * (1 - α) * β) / 3 := by
    intro θ; rw [gapUnweighted_worst_one]; ring
  have hWpos : ∀ θ, thetaW α β < θ → 0 < gapWeighted θ (worstP β) α 1 := by
    intro θ h
    rw [thetaW, div_lt_iff₀ hden] at h
    rw [hW]; linarith
  have hWneg : ∀ θ, θ < thetaW α β → gapWeighted θ (worstP β) α 1 < 0 := by
    intro θ h
    rw [thetaW, lt_div_iff₀ hden] at h
    rw [hW]; linarith
  have hUpos : ∀ θ, thetaU α β < θ → 0 < gapUnweighted θ (worstP β) α 1 := by
    intro θ h
    rw [thetaU, div_lt_iff₀ hden'] at h
    rw [hU]; linarith
  have hUneg : ∀ θ, θ < thetaU α β → gapUnweighted θ (worstP β) α 1 < 0 := by
    intro θ h
    rw [thetaU, lt_div_iff₀ hden'] at h
    rw [hU]; linarith
  -- the gaps of `ad|bc` are at least those of `ac|bd`
  have hW2 : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      gapWeighted θ (worstP β) α 1 ≤ gapWeighted θ (worstP β) α 2 := by
    intro θ hθ
    rw [gapWeighted_worst_two]
    have h1 : 0 ≤ (1 + 2 * θ) / 3 * ((1 - α) / 3) ^ 2 * (β * (2 + β)) := by
      have : 0 ≤ (1 + 2 * θ) / 3 := by linarith [hθ.1]
      positivity
    have h2 : 0 ≤ (1 - θ) / 3 *
        (2 * α * ((1 - α) / 3) * β + 2 * ((1 - α) / 3) ^ 2 * (β * (2 + β))) := by
      have : 0 ≤ (1 - θ) / 3 := by linarith [hθ.2]
      have : 0 ≤ (1 - α) / 3 := by linarith
      positivity
    linarith
  have hU2 : ∀ θ, gapUnweighted θ (worstP β) α 1 ≤ gapUnweighted θ (worstP β) α 2 := by
    intro θ
    rw [gapUnweighted_worst_one, gapUnweighted_worst_two]
    nlinarith [mul_pos (sub_pos.2 ha1) hb0]
  have hWall : ∀ θ ∈ Set.Icc (0 : ℝ) 1, thetaW α β < θ →
      ∀ j ≠ 0, 0 < gapWeighted θ (worstP β) α j := by
    intro θ hθ h j hj
    fin_cases j
    · exact absurd rfl hj
    · exact hWpos θ h
    · exact (hWpos θ h).trans_le (hW2 θ hθ)
  refine ⟨hw0, hwu, hu1, fun θ hθ => ⟨fun h1 h2 => ⟨hWall θ hθ h1, hUneg θ h2⟩,
    fun h => ⟨hWneg θ h, hUneg θ (h.trans hwu)⟩, fun h => ⟨hWall θ hθ (hwu.trans h), ?_⟩⟩⟩
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · exact hUpos θ h
  · exact (hUpos θ h).trans_le (hU2 θ)

/-- The coalescent-unit length `d = -ln(1 - θ)` of the internal branch with `θ = 1 - e^{-d}`. -/
def lengthOfTheta (θ : ℝ) : ℝ := -Real.log (1 - θ)

/-- For `θ < 1`, `lengthOfTheta θ < d` exactly when `θ < 1 - e^{-d}`. -/
theorem lengthOfTheta_lt_iff {θ : ℝ} (hθ : θ < 1) (d : ℝ) :
    lengthOfTheta θ < d ↔ θ < External.Degnan2013.theta d := by
  rw [lengthOfTheta, External.Degnan2013.theta, neg_lt, Real.lt_log_iff_exp_lt (by linarith)]
  constructor <;> intro h <;> linarith

/-- For `θ < 1`, `d < lengthOfTheta θ` exactly when `1 - e^{-d} < θ`. -/
theorem lt_lengthOfTheta_iff {θ : ℝ} (hθ : θ < 1) (d : ℝ) :
    d < lengthOfTheta θ ↔ External.Degnan2013.theta d < θ := by
  rw [lengthOfTheta, External.Degnan2013.theta, lt_neg, Real.log_lt_iff_lt_exp (by linarith)]
  constructor <;> intro h <;> linarith

/-- `θ = 1 - e^{-d}` inverts `d = -ln(1 - θ)` for `θ < 1`. -/
theorem theta_lengthOfTheta {θ : ℝ} (hθ : θ < 1) :
    External.Degnan2013.theta (lengthOfTheta θ) = θ := by
  rw [lengthOfTheta, External.Degnan2013.theta, neg_neg, Real.exp_log (by linarith)]
  ring

/-- A positive branch length gives `θ = 1 - e^{-d} ∈ [0, 1]`. -/
theorem theta_mem_Icc {d : ℝ} (hd : 0 < d) : External.Degnan2013.theta d ∈ Set.Icc (0 : ℝ) 1 := by
  rw [External.Degnan2013.theta]
  have h1 := Real.exp_pos (-d)
  have h2 : Real.exp (-d) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  constructor <;> linarith

/-- **The band of Figure 1e** (`fig1:band`, E6), in the internal branch length `d` (coalescent
units), as the figure draws it, through `θ = 1 - e^{-d}`. Under the hypotheses of `fig1_band`, the
band is `(d_w, d_u)` with `d_w = -ln(1 - θ_w) > 0` and `d_u = -ln(1 - θ_u)`: inside it wASTRAL-s
is consistent and unweighted ASTRAL is not, below it neither, above it both. -/
theorem fig1_band_length {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hw : thetaW α β < 1) :
    0 < lengthOfTheta (thetaW α β) ∧ lengthOfTheta (thetaW α β) < lengthOfTheta (thetaU α β) ∧
      ∀ d, 0 < d →
        (lengthOfTheta (thetaW α β) < d → d < lengthOfTheta (thetaU α β) →
            (∀ j ≠ 0, 0 < gapWeighted (External.Degnan2013.theta d) (worstP β) α j) ∧
              gapUnweighted (External.Degnan2013.theta d) (worstP β) α 1 < 0) ∧
          (d < lengthOfTheta (thetaW α β) →
            gapWeighted (External.Degnan2013.theta d) (worstP β) α 1 < 0 ∧
              gapUnweighted (External.Degnan2013.theta d) (worstP β) α 1 < 0) ∧
          (lengthOfTheta (thetaU α β) < d →
            (∀ j ≠ 0, 0 < gapWeighted (External.Degnan2013.theta d) (worstP β) α j) ∧
              ∀ j ≠ 0, 0 < gapUnweighted (External.Degnan2013.theta d) (worstP β) α j) := by
  obtain ⟨hw0, hwu, hu1, hband⟩ := fig1_band hα hβ hw
  refine ⟨?_, ?_, fun d hd => ?_⟩
  · rw [lengthOfTheta, neg_pos]
    exact Real.log_neg (by linarith) (by linarith)
  · rw [lengthOfTheta_lt_iff hw, theta_lengthOfTheta hu1]
    exact hwu
  · obtain ⟨h1, h2, h3⟩ := hband _ (theta_mem_Icc hd)
    refine ⟨fun hl hu => h1 ((lengthOfTheta_lt_iff hw d).1 hl) ((lt_lengthOfTheta_iff hu1 d).1 hu),
      fun hl => h2 ((lt_lengthOfTheta_iff hw d).1 hl),
      fun hu => h3 ((lengthOfTheta_lt_iff hu1 d).1 hu)⟩

end Wastral
