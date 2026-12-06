module

public import Wastral.BranchSupport.Defs
public import Wastral.Basic.Probability.Distributions.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# How the normalized count changes localPP

Zhang, Mirarab 2022, Discussion: "One is the handling of missing data (see eq. (8)); it can be
easily shown that, all else being equal, this change will decrease the localPP"
(`disc:localpp-decrease`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory

namespace Wastral

/-! ### The integral form of `h` -/

/-- **The integral form of `h`**. For `λ > 0` and `0 ≤ x ≤ s`,
`h(x) = 2^x B(x + 1, s - x + 2λ)(1 - I_{1/3}(x + 1, s - x + 2λ))` is
`2^x ∫_{1/3}^1 t^x (1 - t)^{s - x + 2λ - 1} dt`. -/
theorem localPPWeight_eq_integral {lam s x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) (hxs : x ≤ s) :
    localPPWeight lam s x =
      2 ^ x * ∫ t in (1 / 3 : ℝ)..1, t ^ x * (1 - t) ^ (s - x + 2 * lam - 1) := by
  have ha : 0 < x + 1 := by linarith
  have hb : 0 < s - x + 2 * lam := by linarith
  have hB := ProbabilityTheory.intervalIntegral_rpow_mul_one_sub_rpow ha hb
  rw [add_sub_cancel_right] at hB
  have hBpos := ProbabilityTheory.beta_pos ha hb
  -- the integrand is integrable on `[0, 1]`, since its integral is not `0`
  have hint : IntervalIntegrable (fun t : ℝ => t ^ x * (1 - t) ^ (s - x + 2 * lam - 1))
      volume 0 1 := by
    by_contra h
    rw [intervalIntegral.integral_undef h] at hB
    exact hBpos.ne hB
  have hint' := hint.mono_set (by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl (by norm_num))
  unfold localPPWeight incBetaReg
  rw [add_sub_cancel_right, mul_assoc, mul_one_sub, mul_div_cancel₀ _ hBpos.ne', ← hB,
    intervalIntegral.integral_interval_sub_left hint hint']

/-! ### The localPP can increase -/

/-- `∫_a^b t^n (1 - t)^m dt`, expanded by the binomial theorem. -/
theorem integral_pow_mul_one_sub_pow (a b : ℝ) (n m : ℕ) :
    ∫ t in a..b, t ^ n * (1 - t) ^ m =
      ∑ k ∈ range (m + 1),
        (-1) ^ k * (m.choose k : ℝ) * ((b ^ (n + k + 1) - a ^ (n + k + 1)) / (n + k + 1)) := by
  have e : ∀ t : ℝ, t ^ n * (1 - t) ^ m =
      ∑ k ∈ range (m + 1), (-1) ^ k * (m.choose k : ℝ) * t ^ (n + k) := by
    intro t
    rw [show 1 - t = -t + 1 by ring, add_pow, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [neg_pow, one_pow, pow_add]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun k _ => (by fun_prop : Continuous fun t : ℝ =>
    (-1) ^ k * (m.choose k : ℝ) * t ^ (n + k)).intervalIntegrable a b]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

/-- For `λ = 1/2` and whole counts `x ≤ s`, `h(x)` is a rational number:
`2^x ∑_k (-1)^k C(s - x, k) (1 - (1/3)^{x+k+1}) / (x + k + 1)`. -/
theorem localPPWeight_half_natCast {s x : ℕ} (hxs : x ≤ s) :
    localPPWeight (1 / 2) s x = 2 ^ x * ∑ k ∈ range (s - x + 1),
      (-1) ^ k * ((s - x).choose k : ℝ) * ((1 - (1 / 3) ^ (x + k + 1)) / (x + k + 1)) := by
  rw [localPPWeight_eq_integral (by norm_num) (Nat.cast_nonneg _) (by exact_mod_cast hxs)]
  have e : ((s : ℝ) - x + 2 * (1 / 2) - 1) = ((s - x : ℕ) : ℝ) := by
    rw [Nat.cast_sub hxs]
    ring
  simp_rw [e, Real.rpow_natCast]
  rw [integral_pow_mul_one_sub_pow]
  simp only [one_pow]

/-- **The localPP can increase** (`disc:localpp-decrease`). The Discussion says that the
normalized count (8), "all else being equal", decreases the localPP. Read as: every gene has the
same frequencies `p₁, p₂, p₃` of the three topologies around the branch, so the count (8) scales
the counts `|𝒢| p_i` of Sayyari and Mirarab by a common factor `c ≤ 1` (`totalVote_le_card`).
This fails when the branch's own count is not the largest: with `λ = 1/2`,
`localPP(1, 2, 1) = 7/30 > 145/816 = localPP(2, 4, 2)`, and eight genes with whole quartet counts
`N_g/4, N_g/2, N_g/4` out of `N = (140, 44, 4, 4, 4, 4, 4, 4)` have counts `(1, 2, 1)` under (8)
and `(2, 4, 2)` under the definition of Sayyari and Mirarab. -/
theorem localPP_decrease_false :
    localPP (1 / 2) 1 2 1 = 7 / 30 ∧ localPP (1 / 2) 2 4 2 = 145 / 816 ∧
      ∃ N : Fin 8 → ℕ, (∀ g, 0 < N g ∧ 4 ∣ N g) ∧
        normalizedCount univ (fun g => (N g : ℝ) / 4) (fun g => (N g : ℝ)) = 1 ∧
        normalizedCount univ (fun g => (N g : ℝ) / 2) (fun g => (N g : ℝ)) = 2 ∧
        perGeneNormalizedCount univ (fun g => (N g : ℝ) / 4) (fun g => (N g : ℝ)) = 2 ∧
        perGeneNormalizedCount univ (fun g => (N g : ℝ) / 2) (fun g => (N g : ℝ)) = 4 ∧
        localPP (1 / 2)
            (perGeneNormalizedCount univ (fun g => (N g : ℝ) / 4) (fun g => (N g : ℝ)))
            (perGeneNormalizedCount univ (fun g => (N g : ℝ) / 2) (fun g => (N g : ℝ)))
            (perGeneNormalizedCount univ (fun g => (N g : ℝ) / 4) (fun g => (N g : ℝ))) <
          localPP (1 / 2)
            (normalizedCount univ (fun g => (N g : ℝ) / 4) (fun g => (N g : ℝ)))
            (normalizedCount univ (fun g => (N g : ℝ) / 2) (fun g => (N g : ℝ)))
            (normalizedCount univ (fun g => (N g : ℝ) / 4) (fun g => (N g : ℝ))) := by
  have h41 := localPPWeight_half_natCast (s := 4) (x := 1) (by norm_num)
  have h42 := localPPWeight_half_natCast (s := 4) (x := 2) (by norm_num)
  have h82 := localPPWeight_half_natCast (s := 8) (x := 2) (by norm_num)
  have h84 := localPPWeight_half_natCast (s := 8) (x := 4) (by norm_num)
  norm_num [sum_range_succ, Nat.choose] at h41 h42 h82 h84
  have e1 : localPP (1 / 2) 1 2 1 = 7 / 30 := by
    unfold localPP
    norm_num [h41, h42]
  have e2 : localPP (1 / 2) 2 4 2 = 145 / 816 := by
    unfold localPP
    norm_num [h82, h84]
  refine ⟨e1, e2, ![140, 44, 4, 4, 4, 4, 4, 4], fun g => ?_, ?_⟩
  · fin_cases g <;> norm_num
  -- `sqrt((1/8) ∑ N²) = sqrt 2704 = 52`
  have hsq : Real.sqrt (1 / (#(univ : Finset (Fin 8)) : ℝ) *
      ∑ g, ((![140, 44, 4, 4, 4, 4, 4, 4] : Fin 8 → ℕ) g : ℝ) ^ 2) = 52 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    simp [Fin.sum_univ_succ]
    norm_num
  simp only [normalizedCount, perGeneNormalizedCount, hsq]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  rw [e1, e2]
  norm_num

end Wastral
