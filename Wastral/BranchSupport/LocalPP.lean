module

public import Wastral.BranchSupport.Defs
public import Wastral.Basic.Probability.Distributions.Beta
public import Wastral.Basic.MeasureTheory.Integral.SignChange
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# How the normalized count changes localPP

Zhang, Mirarab 2022, Discussion: "One is the handling of missing data (see eq. (8)); it can be
easily shown that, all else being equal, this change will decrease the localPP"
(`disc:localpp-decrease`). The paper gives no proof.

"All else being equal" is read as: every gene has the same frequencies `p₁, p₂, p₃` of the three
topologies around the branch. The counts of Sayyari and Mirarab are then `|𝒢| p_i`, and those of
(8) are `c |𝒢| p_i` with `c = (total vote)/|𝒢| ≤ 1` (`totalVote_le_card`): the change scales the
three counts by a common factor `c ≤ 1`.

## Main statements

* `localPPWeight_eq_integral`: `h(x) = 2^x ∫_{1/3}^1 t^x (1 - t)^{s - x + 2λ - 1} dt`.
* `localPP_decrease_false`: the claim fails when the branch's own count is not the largest.
* `localPP_scale_le`, `localPP_normalizedCount_le`: the claim holds when it is the largest, for
  every `λ > 0`.

## The proof of `localPP_scale_le`

With `t = σ(u) = e^u / (e^u + 2)`, `h(c x)` at the total `c s` is, up to a factor that does not
depend on `x`, `Φ(x, c) = ∫_0^∞ e^{c G_x(u) + P(u)} du` with `G_x(u) = x u - s log((e^u + 2)/3)`
concave, `G_x(0) = 0`, and `P` the log-density of the prior (`localPPWeight_mul_eq`). It suffices
that `Φ(x₁, c) / Φ(x₂, c)` increases with `c` for `x₂ < x₁` (`lppInt_mul_le_mul`). With `v = c u`,
`c Φ(x, c) = ∫_0^∞ e^{x v} k_c(v) dv`, where the kernel `k_c = e^{κ_c}` does not depend on `x`.
For `c < c'`:

1. `c Φ(x, c) ≤ c' Φ(x, c')` (`mul_lppInt_le_mul_lppInt`): `θ = c' e^{c' G} - c e^{c G}` is
   `≥ 0` exactly where `G ≥ γ` for some `γ < 0`, which on `(0, ∞)` is an interval `(0, u₁]`;
   since `e^P / (s σ - x)` decreases where `s σ ≥ x`,
   `θ (e^P (s σ(u₁) - x) - e^{P(u₁)} (s σ - x)) ≥ 0`, and `∫_0^∞ θ (s σ - x) = 0` because
   `θ (s σ - x)` is the derivative of `e^{c G} - e^{c' G}`.
2. `κ_{c'} - κ_c` vanishes at `0` and, once positive, increases (`lppLogKernel_sub_le_sub`): its
   derivative has the sign of `(s + a/c) Q - (1/c - 1/c')` while `a σ(v/c') < 1`, with
   `a = 2λ + 1` and `Q = (σ(v/c) - σ(v/c')) / (1 - a σ(v/c'))` increasing.
3. Under the measure `e^{x₂ v} k_c(v) dv`, the ratio `k_{c'}/k_c` has mean
   `c' Φ(x₂, c') / (c Φ(x₂, c)) ≥ 1 = (k_{c'}/k_c)(0)` by 1, so by 2 it crosses its mean once,
   upwards. Its covariance with the increasing `e^{(x₁ - x₂) v}` is then `≥ 0`
   (`MeasureTheory.setIntegral_mul_nonneg_of_signChange`), which is the claim.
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
  unfold localPPWeight External.SayyariMirarab2016.incBetaReg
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

/-! ### The weights in log-odds coordinates

The substitution `t = σ(u) = e^u / (e^u + 2)` maps `u ∈ (0, ∞)` onto `t ∈ (1/3, 1)`; `u` is the
log-odds `log(2t / (1 - t))` of the branch's own topology against one of the other two. In these
coordinates, `h(c x)` at the total `c s` is `(2/3)^{cs} ∫_0^∞ e^{c G(u) + P(u)} du` with
`G(u) = x u - s log((e^u + 2)/3)` (the log-likelihood against `t = 1/3`) and
`P(u) = u + 2λ log 2 - (2λ + 1) log(e^u + 2)` (the log-density of the prior). -/

/-- `σ(u) = e^u / (e^u + 2)`, the frequency of the branch's own topology at log-odds `u`. -/
def lppSig (u : ℝ) : ℝ := Real.exp u / (Real.exp u + 2)

/-- `P(u) = u + 2λ log 2 - (2λ + 1) log(e^u + 2)`, the log-density of the prior of localPP in the
log-odds `u`. -/
def lppLogPrior (lam u : ℝ) : ℝ :=
  u + 2 * lam * Real.log 2 - (2 * lam + 1) * Real.log (Real.exp u + 2)

/-- `G(u) = x u - s log((e^u + 2)/3)`, the log-likelihood ratio of the count `x` out of `s` at
log-odds `u` against `u = 0`. -/
def lppLogLik (s x u : ℝ) : ℝ := x * u - s * Real.log ((Real.exp u + 2) / 3)

/-- `Φ(x, c) = ∫_0^∞ e^{c G(u) + P(u)} du`: up to the factor `(2/3)^{cs}`, the weight `h(c x)` at
the total `c s` (`localPPWeight_mul_eq`). -/
def lppInt (lam s x c : ℝ) : ℝ :=
  ∫ u in Set.Ioi 0, Real.exp (c * lppLogLik s x u + lppLogPrior lam u)

/-- `σ(u) > 0`. -/
theorem lppSig_pos (u : ℝ) : 0 < lppSig u := by unfold lppSig; positivity

/-- `σ` is continuous. -/
theorem continuous_lppSig : Continuous lppSig :=
  Real.continuous_exp.div (Real.continuous_exp.add continuous_const) fun u =>
    (show 0 < Real.exp u + 2 by positivity).ne'

/-- `1 - σ(u) = 2 / (e^u + 2)`. -/
theorem one_sub_lppSig (u : ℝ) : 1 - lppSig u = 2 / (Real.exp u + 2) := by
  unfold lppSig
  field_simp
  ring

/-- `1 - σ(u) > 0`. -/
theorem one_sub_lppSig_pos (u : ℝ) : 0 < 1 - lppSig u := by
  rw [one_sub_lppSig]; positivity

/-- `σ(u) < 1`. -/
theorem lppSig_lt_one (u : ℝ) : lppSig u < 1 := by linarith [one_sub_lppSig_pos u]

/-- `σ(0) = 1/3`. -/
theorem lppSig_zero : lppSig 0 = 1 / 3 := by norm_num [lppSig]

/-- `σ' = σ (1 - σ)`. -/
theorem hasDerivAt_lppSig (u : ℝ) : HasDerivAt lppSig (lppSig u * (1 - lppSig u)) u := by
  have h : HasDerivAt lppSig _ u :=
    (Real.hasDerivAt_exp u).div ((Real.hasDerivAt_exp u).add_const 2)
      (by positivity : Real.exp u + 2 ≠ 0)
  refine h.congr_deriv ?_
  rw [one_sub_lppSig]
  unfold lppSig
  field_simp
  ring

/-- `σ` is strictly increasing. -/
theorem strictMono_lppSig : StrictMono lppSig := by
  intro u w huw
  have h : lppSig u = 1 - 2 / (Real.exp u + 2) := by rw [← one_sub_lppSig]; ring
  have h' : lppSig w = 1 - 2 / (Real.exp w + 2) := by rw [← one_sub_lppSig]; ring
  rw [h, h']
  have := Real.exp_lt_exp.2 huw
  have : 2 / (Real.exp w + 2) < 2 / (Real.exp u + 2) :=
    div_lt_div_of_pos_left two_pos (by positivity) (by linarith)
  linarith

/-- `log σ(u) = u - log(e^u + 2)`. -/
theorem log_lppSig (u : ℝ) : Real.log (lppSig u) = u - Real.log (Real.exp u + 2) := by
  rw [lppSig, Real.log_div (Real.exp_pos u).ne' (by positivity), Real.log_exp]

/-- `log(1 - σ(u)) = log 2 - log(e^u + 2)`. -/
theorem log_one_sub_lppSig (u : ℝ) :
    Real.log (1 - lppSig u) = Real.log 2 - Real.log (Real.exp u + 2) := by
  rw [one_sub_lppSig, Real.log_div two_ne_zero (by positivity)]

/-- `e^{P(u)} = σ(u) (1 - σ(u))^{2λ}`. -/
theorem exp_lppLogPrior (lam u : ℝ) :
    Real.exp (lppLogPrior lam u) = lppSig u * (1 - lppSig u) ^ (2 * lam) := by
  rw [Real.rpow_def_of_pos (one_sub_lppSig_pos u), log_one_sub_lppSig,
    show ∀ Y, lppSig u * Real.exp Y = Real.exp (Real.log (lppSig u) + Y) from fun Y => by
      rw [Real.exp_add, Real.exp_log (lppSig_pos u)], log_lppSig, lppLogPrior]
  ring_nf

/-- The image of `(0, ∞)` under `σ` is `(1/3, 1)`. -/
theorem lppSig_image_Ioi : lppSig '' Set.Ioi 0 = Set.Ioo (1 / 3) 1 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨lppSig_zero ▸ strictMono_lppSig hu, lppSig_lt_one u⟩
  · rintro ⟨h1, h2⟩
    have hpos : 0 < 2 * t / (1 - t) := div_pos (by linarith) (by linarith)
    refine ⟨Real.log (2 * t / (1 - t)), ?_, ?_⟩
    · exact Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
    · rw [lppSig, Real.exp_log hpos]
      have : 1 - t ≠ 0 := by linarith
      field_simp
      ring

/-- **The weight `h` in log-odds coordinates**. For `λ > 0`, `c > 0` and `0 ≤ x ≤ s`, the weight
`h(c x)` at the total `c s` is `(2/3)^{cs} ∫_0^∞ e^{c G(u) + P(u)} du`. -/
theorem localPPWeight_mul_eq {lam s x c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hx : 0 ≤ x)
    (hxs : x ≤ s) :
    localPPWeight lam (c * s) (c * x) = (2 / 3 : ℝ) ^ (c * s) * lppInt lam s x c := by
  rw [localPPWeight_eq_integral hlam (mul_nonneg hc.le hx) (mul_le_mul_of_nonneg_left hxs hc.le),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    ← lppSig_image_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ => (hasDerivAt_lppSig u).hasDerivWithinAt) strictMono_lppSig.injective.injOn,
    lppInt, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hσ := lppSig_pos u
  have h1σ := one_sub_lppSig_pos u
  simp only [smul_eq_mul]
  rw [abs_of_pos (mul_pos hσ h1σ), Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hσ,
    Real.rpow_def_of_pos h1σ, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
    show lppSig u * (1 - lppSig u) = Real.exp (Real.log (lppSig u) + Real.log (1 - lppSig u)) by
      rw [Real.exp_add, Real.exp_log hσ, Real.exp_log h1σ]]
  simp only [← Real.exp_add]
  congr 1
  rw [log_lppSig, log_one_sub_lppSig, lppLogLik, lppLogPrior,
    Real.log_div (show Real.exp u + 2 ≠ 0 by positivity) (show (3 : ℝ) ≠ 0 by norm_num),
    Real.log_div (show (2 : ℝ) ≠ 0 by norm_num) (show (3 : ℝ) ≠ 0 by norm_num)]
  ring

/-- The exponent `c G(u) + P(u)` is at most `cs log 3 + 2λ log 2 - 2λ u` for `u ≥ 0`. -/
theorem lppExponent_le {lam s x c u : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hxs : x ≤ s) (hu : 0 ≤ u) :
    c * lppLogLik s x u + lppLogPrior lam u ≤
      c * s * Real.log 3 + 2 * lam * Real.log 2 - 2 * lam * u := by
  have hlog : u ≤ Real.log (Real.exp u + 2) := by
    have := Real.log_le_log (Real.exp_pos u) (show Real.exp u ≤ Real.exp u + 2 by linarith)
    rwa [Real.log_exp] at this
  rw [lppLogLik, lppLogPrior,
    Real.log_div (show Real.exp u + 2 ≠ 0 by positivity) (show (3 : ℝ) ≠ 0 by norm_num)]
  have hs : 0 ≤ s := hx.trans hxs
  nlinarith [mul_nonneg hc hs, mul_nonneg (mul_nonneg hc (sub_nonneg.2 hxs)) hu]

/-- `G` is continuous. -/
theorem continuous_lppLogLik (s x : ℝ) : Continuous (lppLogLik s x) := by
  unfold lppLogLik
  exact (continuous_const.mul continuous_id).sub (continuous_const.mul
    (((Real.continuous_exp.add continuous_const).div_const 3).log fun u =>
      (show (0 : ℝ) < (Real.exp u + 2) / 3 by positivity).ne'))

/-- `P` is continuous. -/
theorem continuous_lppLogPrior (lam : ℝ) : Continuous (lppLogPrior lam) := by
  unfold lppLogPrior
  exact (continuous_id.add continuous_const).sub (continuous_const.mul
    ((Real.continuous_exp.add continuous_const).log fun u =>
      (show (0 : ℝ) < Real.exp u + 2 by positivity).ne'))

/-- The integrand of `Φ` is integrable on `(0, ∞)`. -/
theorem integrableOn_lppInt {lam s x c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hxs : x ≤ s) :
    IntegrableOn (fun u => Real.exp (c * lppLogLik s x u + lppLogPrior lam u)) (Set.Ioi 0) := by
  have hb : IntegrableOn (fun u : ℝ => Real.exp (c * s * Real.log 3 + 2 * lam * Real.log 2) *
      Real.exp (-(2 * lam) * u)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by linarith)).const_mul _
  refine hb.mono' ((Real.continuous_exp.comp ((continuous_const.mul
    (continuous_lppLogLik s x)).add (continuous_lppLogPrior lam))).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u (hu : 0 < u) => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [lppExponent_le hlam.le hc hx hxs hu.le])

/-- `Φ(x, c) > 0`. -/
theorem lppInt_pos {lam s x c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxs : x ≤ s) :
    0 < lppInt lam s x c := by
  rw [lppInt, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun u => (Real.exp_pos _).le)
    (integrableOn_lppInt hlam hc hx hxs)]
  have : Function.support (fun u => Real.exp (c * lppLogLik s x u + lppLogPrior lam u)) =
      Set.univ := Set.eq_univ_of_forall fun u => (Real.exp_pos _).ne'
  rw [this, Set.univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- `G'(u) = x - s σ(u)`. -/
theorem hasDerivAt_lppLogLik (s x u : ℝ) :
    HasDerivAt (lppLogLik s x) (x - s * lppSig u) u := by
  have h1 : HasDerivAt (fun u => (Real.exp u + 2) / 3) (Real.exp u / 3) u :=
    ((Real.hasDerivAt_exp u).add_const 2).div_const 3
  have h := ((hasDerivAt_id u).const_mul x).sub
    ((h1.log (show (Real.exp u + 2) / 3 ≠ 0 by positivity)).const_mul s)
  refine h.congr_deriv ?_
  unfold lppSig
  field_simp

/-- `P'(u) = 1 - (2λ + 1) σ(u)`. -/
theorem hasDerivAt_lppLogPrior (lam u : ℝ) :
    HasDerivAt (lppLogPrior lam) (1 - (2 * lam + 1) * lppSig u) u := by
  have h := ((hasDerivAt_id u).add_const (2 * lam * Real.log 2)).sub
    ((((Real.hasDerivAt_exp u).add_const 2).log
      (show Real.exp u + 2 ≠ 0 by positivity)).const_mul (2 * lam + 1))
  refine h.congr_deriv ?_
  unfold lppSig
  field_simp

/-- `G(0) = 0`. -/
theorem lppLogLik_zero (s x : ℝ) : lppLogLik s x 0 = 0 := by norm_num [lppLogLik]

/-- `G(u) ≤ (x - s) u + s log 3`. -/
theorem lppLogLik_le {s x : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    lppLogLik s x u ≤ (x - s) * u + s * Real.log 3 := by
  have hlog : u ≤ Real.log (Real.exp u + 2) := by
    have := Real.log_le_log (Real.exp_pos u) (show Real.exp u ≤ Real.exp u + 2 by linarith)
    rwa [Real.log_exp] at this
  rw [lppLogLik,
    Real.log_div (show Real.exp u + 2 ≠ 0 by positivity) (show (3 : ℝ) ≠ 0 by norm_num)]
  nlinarith

/-- For `x < s` and `c > 0`, `e^{c G}` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_lppLogLik {s x c : ℝ} (hxs : x < s) (hs : 0 ≤ s) (hc : 0 < c) :
    IntegrableOn (fun u => Real.exp (c * lppLogLik s x u)) (Set.Ioi 0) := by
  have hb : IntegrableOn (fun u : ℝ => Real.exp (c * s * Real.log 3) *
      Real.exp (-(c * (s - x)) * u)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (mul_pos hc (by linarith))).const_mul _
  refine hb.mono' ((Real.continuous_exp.comp (continuous_const.mul
    (continuous_lppLogLik s x))).aestronglyMeasurable) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  have := lppLogLik_le (x := x) hs u
  exact Real.exp_le_exp.2 (by nlinarith)

/-- For `x < s` and `c > 0`, `e^{c G(u)} → 0` as `u → ∞`. -/
theorem tendsto_exp_lppLogLik {s x c : ℝ} (hxs : x < s) (hs : 0 ≤ s) (hc : 0 < c) :
    Filter.Tendsto (fun u => Real.exp (c * lppLogLik s x u)) Filter.atTop (nhds 0) := by
  have hb : Filter.Tendsto (fun u : ℝ => Real.exp (c * s * Real.log 3) *
      Real.exp (-(c * (s - x)) * u)) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = Real.exp (c * s * Real.log 3) * 0 by ring]
    exact (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg
      (neg_neg_iff_pos.2 (mul_pos hc (by linarith))))).const_mul _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun u => (Real.exp_pos _).le) fun u => ?_
  simp only
  rw [← Real.exp_add]
  have := lppLogLik_le (x := x) hs u
  exact Real.exp_le_exp.2 (by nlinarith)

/-- `e^{P(u)} (s σ(w) - x) ≥ e^{P(w)} (s σ(u) - x)` for `u ≤ w` and `s σ(u) ≥ x ≥ 0`: the ratio
of the prior density to `s σ - x` decreases. -/
theorem exp_lppLogPrior_mul_le {lam s x u w : ℝ} (hlam : 0 ≤ lam) (hx : 0 ≤ x) (huw : u ≤ w)
    (hu : x ≤ s * lppSig u) :
    Real.exp (lppLogPrior lam w) * (s * lppSig u - x) ≤
      Real.exp (lppLogPrior lam u) * (s * lppSig w - x) := by
  rw [exp_lppLogPrior, exp_lppLogPrior]
  have hσ : lppSig u ≤ lppSig w := strictMono_lppSig.monotone huw
  have hσu := lppSig_pos u
  have hσw := lppSig_pos w
  have hY : (1 - lppSig w) ^ (2 * lam) ≤ (1 - lppSig u) ^ (2 * lam) :=
    Real.rpow_le_rpow (one_sub_lppSig_pos w).le (by linarith) (by linarith)
  have hYw : 0 ≤ (1 - lppSig w) ^ (2 * lam) := Real.rpow_nonneg (one_sub_lppSig_pos w).le _
  have hs : 0 ≤ s * lppSig u - x := by linarith
  have k1 : 0 ≤ lppSig u * (s * lppSig w - x) - lppSig w * (s * lppSig u - x) := by nlinarith
  nlinarith [mul_nonneg (hYw.trans hY) k1, mul_nonneg (sub_nonneg.2 hY) (mul_nonneg hσw.le hs)]

/-- **`c Φ(x, c)` increases with `c`** (for `0 ≤ x < s`): in the original coordinates,
`c (3/2)^{cs} h(c x)` at the total `c s` increases with `c`. Proof: with
`θ(u) = c' e^{c' G(u)} - c e^{c G(u)}`, which is `≥ 0` exactly where `G ≥ γ` for a constant
`γ < 0`, and `u₁` the point where the concave `G` falls to `γ`,
`θ(u) (e^{P(u)} (s σ(u₁) - x) - e^{P(u₁)} (s σ(u) - x)) ≥ 0` for all `u > 0`, while
`∫_0^∞ θ (s σ - x) = 0` (an exact derivative). -/
theorem mul_lppInt_le_mul_lppInt {lam s x c c' : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) (hxs : x < s)
    (hc : 0 < c) (hcc : c ≤ c') : c * lppInt lam s x c ≤ c' * lppInt lam s x c' := by
  rcases hcc.eq_or_lt with rfl | hcc
  · exact le_rfl
  have hc' : 0 < c' := hc.trans hcc
  have hs : 0 ≤ s := by linarith
  set G := lppLogLik s x with hGdef
  set G' : ℝ → ℝ := fun u => x - s * lppSig u with hG'def
  have hG : ∀ u, HasDerivAt G (G' u) u := hasDerivAt_lppLogLik s x
  have hGc : Continuous G := continuous_lppLogLik s x
  have hG'anti : Antitone G' := fun u w huw => by
    simp only [hG'def]
    nlinarith [strictMono_lppSig.monotone huw]
  have hG0 : G 0 = 0 := lppLogLik_zero s x
  -- the level `γ` where `θ` changes sign
  set γ := (Real.log c - Real.log c') / (c' - c) with hγdef
  have hlog : Real.log c < Real.log c' := Real.log_lt_log hc hcc
  have hγ : γ < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hθpos : ∀ u, γ ≤ G u → c * Real.exp (c * G u) ≤ c' * Real.exp (c' * G u) := by
    intro u hu
    rw [← Real.exp_log hc, ← Real.exp_log hc', ← Real.exp_add, ← Real.exp_add, Real.exp_log hc,
      Real.exp_log hc']
    refine Real.exp_le_exp.2 ?_
    have : (c' - c) * γ ≤ (c' - c) * G u := mul_le_mul_of_nonneg_left hu (by linarith)
    rw [hγdef, mul_div_cancel₀ _ (by linarith : c' - c ≠ 0)] at this
    linarith
  have hθneg : ∀ u, G u ≤ γ → c' * Real.exp (c' * G u) ≤ c * Real.exp (c * G u) := by
    intro u hu
    rw [← Real.exp_log hc, ← Real.exp_log hc', ← Real.exp_add, ← Real.exp_add, Real.exp_log hc,
      Real.exp_log hc']
    refine Real.exp_le_exp.2 ?_
    have : (c' - c) * G u ≤ (c' - c) * γ := mul_le_mul_of_nonneg_left hu (by linarith)
    rw [hγdef, mul_div_cancel₀ _ (by linarith : c' - c ≠ 0)] at this
    linarith
  -- the point `u₁ > 0` with `G u₁ = γ`
  have hspos : 0 < s := by linarith
  set U := (s * Real.log 3 - γ + 1) / (s - x) with hU
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hUpos : 0 < U := div_pos (by nlinarith) (by linarith)
  have hGU : G U < γ := by
    have h1 := lppLogLik_le (x := x) hs U
    have h2 : (x - s) * U = -(s * Real.log 3 - γ + 1) := by
      rw [hU]; field_simp; ring
    linarith
  obtain ⟨u₁, ⟨hu₁0, -⟩, hGu₁⟩ := intermediate_value_Icc' hUpos.le hGc.continuousOn
    ⟨hGU.le, by rw [hG0]; exact hγ.le⟩
  have hu₁ : 0 < u₁ := lt_of_le_of_ne hu₁0 fun h => by rw [← h, hG0] at hGu₁; linarith
  -- `G' u₁ < 0`
  have hG'u₁ : G' u₁ < 0 := by
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope G G' hu₁ hGc.continuousOn
      fun u _ => hG u
    rw [hGu₁, hG0, sub_zero, sub_zero] at hξeq
    have : G' ξ < 0 := by rw [hξeq]; exact div_neg_of_neg_of_pos hγ hu₁
    exact (hG'anti hξ.2.le).trans_lt this
  -- `G ≥ γ` on `[0, u₁]` and `G ≤ γ` on `[u₁, ∞)`
  have hGleft : ∀ u, 0 ≤ u → u ≤ u₁ → γ ≤ G u := by
    intro u hu0 hu1
    by_contra hlt
    rw [not_le] at hlt
    have hu0' : 0 < u := lt_of_le_of_ne hu0 fun h => by rw [← h, hG0] at hlt; linarith
    have hu1' : u < u₁ := lt_of_le_of_ne hu1 fun h => by rw [h, hGu₁] at hlt; exact lt_irrefl _ hlt
    obtain ⟨ξ₁, hξ₁, hξ₁eq⟩ := exists_hasDerivAt_eq_slope G G' hu0' hGc.continuousOn
      fun u _ => hG u
    obtain ⟨ξ₂, hξ₂, hξ₂eq⟩ := exists_hasDerivAt_eq_slope G G' hu1' hGc.continuousOn
      fun u _ => hG u
    rw [hG0, sub_zero, sub_zero] at hξ₁eq
    have h1 : G' ξ₁ < 0 := by rw [hξ₁eq]; exact div_neg_of_neg_of_pos (by linarith) hu0'
    have h2 : 0 < G' ξ₂ := by rw [hξ₂eq, hGu₁]; exact div_pos (by linarith) (by linarith)
    have := hG'anti (hξ₁.2.trans hξ₂.1).le
    linarith
  have hGright : ∀ u, u₁ ≤ u → G u ≤ γ := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · exact hGu₁.le
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope G G' hu hGc.continuousOn fun u _ => hG u
    have h1 : G' ξ < 0 := (hG'anti hξ.1.le).trans_lt hG'u₁
    rw [hGu₁] at hξeq
    have : (G u - γ) / (u - u₁) < 0 := hξeq ▸ h1
    have := (div_neg_iff.1 this).resolve_left (fun h => by linarith [h.2])
    linarith [this.1]
  -- the pointwise inequality
  set θ : ℝ → ℝ := fun u => c' * Real.exp (c' * G u) - c * Real.exp (c * G u) with hθdef
  set P := lppLogPrior lam with hPdef
  set K := -G' u₁ with hK
  have hKpos : 0 < K := by rw [hK]; linarith
  have hx1 : x < s * lppSig u₁ := by linarith [show G' u₁ = x - s * lppSig u₁ from rfl]
  have hpt : ∀ u, 0 < u → 0 ≤ θ u * (Real.exp (P u) * K - Real.exp (P u₁) * (-G' u)) := by
    intro u hu
    simp only [hK, hG'def, neg_sub]
    rcases le_total u u₁ with h | h
    · refine mul_nonneg (sub_nonneg.2 (hθpos u (hGleft u hu.le h))) ?_
      by_cases hxu : x ≤ s * lppSig u
      · exact sub_nonneg.2 (exp_lppLogPrior_mul_le hlam.le hx h hxu)
      · rw [not_le] at hxu
        have : 0 ≤ s * lppSig u₁ - x := by linarith
        nlinarith [Real.exp_pos (P u), Real.exp_pos (P u₁)]
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hθneg u (hGright u h))) ?_
      exact sub_nonpos.2 (exp_lppLogPrior_mul_le hlam.le hx h hx1.le)
  -- integrability
  have hI : ∀ d, 0 < d → IntegrableOn (fun u => Real.exp (d * G u)) (Set.Ioi 0) :=
    fun d hd => integrableOn_exp_lppLogLik hxs hs hd
  have hIP : ∀ d, 0 < d → IntegrableOn (fun u => Real.exp (d * G u + P u)) (Set.Ioi 0) :=
    fun d hd => integrableOn_lppInt hlam hd.le hx hxs.le
  have hθint : IntegrableOn θ (Set.Ioi 0) := ((hI c' hc').const_mul c').sub ((hI c hc).const_mul c)
  have hθG'int : IntegrableOn (fun u => θ u * (-G' u)) (Set.Ioi 0) := by
    refine hθint.mul_bdd (c := s + x) ((Continuous.aestronglyMeasurable
      (continuous_const.sub (continuous_const.mul continuous_lppSig))).neg)
      (ae_of_all _ fun u => ?_)
    simp only [hG'def, neg_sub, Real.norm_eq_abs]
    have h1 := lppSig_pos u
    have h2 := lppSig_lt_one u
    rw [abs_le]
    constructor <;> nlinarith
  have hθPint : IntegrableOn (fun u => θ u * Real.exp (P u)) (Set.Ioi 0) := by
    have := ((hIP c' hc').const_mul c').sub ((hIP c hc).const_mul c)
    refine IntegrableOn.congr_fun this (fun u _ => ?_) measurableSet_Ioi
    simp only [hθdef, Real.exp_add, Pi.sub_apply]
    ring
  -- `∫ θ (-G') = 0`
  have hFTC : ∫ u in Set.Ioi 0, θ u * (-G' u) = 0 := by
    have hF : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt
        (fun u => Real.exp (c * G u) - Real.exp (c' * G u)) (θ u * (-G' u)) u := by
      intro u _
      have := (((hG u).const_mul c).exp).sub (((hG u).const_mul c').exp)
      refine this.congr_deriv ?_
      simp only [hθdef]
      ring
    have hlim : Filter.Tendsto (fun u => Real.exp (c * G u) - Real.exp (c' * G u))
        Filter.atTop (nhds 0) := by
      have := (tendsto_exp_lppLogLik hxs hs hc).sub (tendsto_exp_lppLogLik hxs hs hc')
      rwa [sub_zero] at this
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hF hθG'int hlim, hG0]
    simp
  -- conclusion
  have hmain : 0 ≤ ∫ u in Set.Ioi 0, θ u * (Real.exp (P u) * K - Real.exp (P u₁) * (-G' u)) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu => hpt u hu
  have hsplit : ∫ u in Set.Ioi 0, θ u * (Real.exp (P u) * K - Real.exp (P u₁) * (-G' u)) =
      K * (∫ u in Set.Ioi 0, θ u * Real.exp (P u)) -
        Real.exp (P u₁) * ∫ u in Set.Ioi 0, θ u * (-G' u) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hθPint.const_mul K)
      (hθG'int.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    ring
  rw [hsplit, hFTC, mul_zero, sub_zero] at hmain
  have hθP : 0 ≤ ∫ u in Set.Ioi 0, θ u * Real.exp (P u) := nonneg_of_mul_nonneg_right
    (by linarith) hKpos
  have hdiff : ∫ u in Set.Ioi 0, θ u * Real.exp (P u) =
      c' * lppInt lam s x c' - c * lppInt lam s x c := by
    rw [lppInt, lppInt, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub ((hIP c' hc').const_mul c') ((hIP c hc).const_mul c)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [hθdef, Real.exp_add]
    ring
  linarith

/-! ### The ratio of the kernels at two scales

With `v = c u`, `c Φ(x, c) = ∫_0^∞ e^{x v + κ_c(v)} dv`, where
`κ_c(v) = c G₀(v / c) + P(v / c)` and `G₀` is `G` for the count `0`: the counts enter only through
`e^{x v}`. For `c ≤ c'`, the log-ratio `κ_{c'} - κ_c` of the kernels is zero at `0`; once it is
positive, it increases (`lppLogKernel_sub_le_sub`). -/

/-- `κ_c(v) = c G₀(v / c) + P(v / c)`, the logarithm of the kernel at the scale `c`. -/
def lppLogKernel (lam s c v : ℝ) : ℝ := c * lppLogLik s 0 (c⁻¹ * v) + lppLogPrior lam (c⁻¹ * v)

/-- `κ_c(0) = P(0)` does not depend on `c`. -/
theorem lppLogKernel_zero (lam s c : ℝ) : lppLogKernel lam s c 0 = lppLogPrior lam 0 := by
  simp [lppLogKernel, lppLogLik_zero]

/-- `c G(v / c) + P(v / c) = x v + κ_c(v)`. -/
theorem mul_lppLogLik_add_lppLogPrior {lam s x c : ℝ} (hc : c ≠ 0) (v : ℝ) :
    c * lppLogLik s x (c⁻¹ * v) + lppLogPrior lam (c⁻¹ * v) = x * v + lppLogKernel lam s c v := by
  simp only [lppLogKernel, lppLogLik]
  field_simp
  ring

/-- `κ_c'(v) = -s σ(v / c) + (1 - (2λ + 1) σ(v / c)) / c`. -/
theorem hasDerivAt_lppLogKernel (lam s : ℝ) {c : ℝ} (hc : c ≠ 0) (v : ℝ) :
    HasDerivAt (lppLogKernel lam s c)
      (-s * lppSig (c⁻¹ * v) + c⁻¹ * (1 - (2 * lam + 1) * lppSig (c⁻¹ * v))) v := by
  have hl := (hasDerivAt_id v).const_mul c⁻¹
  have h := (((hasDerivAt_lppLogLik s 0 (c⁻¹ * v)).comp v hl).const_mul c).add
    ((hasDerivAt_lppLogPrior lam (c⁻¹ * v)).comp v hl)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- The derivative of `v ↦ σ(α v)` is `α σ(α v) (1 - σ(α v))`. -/
theorem hasDerivAt_lppSig_mul (α v : ℝ) :
    HasDerivAt (fun v => lppSig (α * v)) (α * (lppSig (α * v) * (1 - lppSig (α * v)))) v := by
  have := (hasDerivAt_lppSig (α * v)).comp v ((hasDerivAt_id v).const_mul α)
  refine this.congr_deriv ?_
  simp only [mul_one]
  ring

/-- The derivative `Δ(v) = (α - β)(a σ(β v) - 1) + (s + a α)(σ(α v) - σ(β v))` of the log-ratio of
the kernels (`α = 1/c ≥ β = 1/c'`, `a = 2λ + 1 ≥ 1`) is `≥ 0` from its first zero on: where
`a σ(β v) < 1`, `Δ / (1 - a σ(β v))` is `(s + a α) Q(v) - (α - β)` with
`Q = (σ(α v) - σ(β v)) / (1 - a σ(β v))` increasing. -/
theorem lppKernelDeriv_nonneg_of_le {a s α β ξ η : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s) (hβ : 0 < β)
    (hβα : β ≤ α) (hξ : 0 ≤ ξ) (hξη : ξ ≤ η)
    (h : 0 ≤ (-s * lppSig (β * ξ) + β * (1 - a * lppSig (β * ξ))) -
      (-s * lppSig (α * ξ) + α * (1 - a * lppSig (α * ξ)))) :
    0 ≤ (-s * lppSig (β * η) + β * (1 - a * lppSig (β * η))) -
      (-s * lppSig (α * η) + α * (1 - a * lppSig (α * η))) := by
  have hmono := strictMono_lppSig.monotone
  have hTT : ∀ v, 0 ≤ v → lppSig (β * v) ≤ lppSig (α * v) := fun v hv =>
    hmono (mul_le_mul_of_nonneg_right hβα hv)
  have hD : ∀ v, (-s * lppSig (β * v) + β * (1 - a * lppSig (β * v))) -
      (-s * lppSig (α * v) + α * (1 - a * lppSig (α * v))) =
      (α - β) * (a * lppSig (β * v) - 1) + (s + a * α) * (lppSig (α * v) - lppSig (β * v)) :=
    fun v => by ring
  have hα : 0 < α := hβ.trans_le hβα
  have hsa : 0 ≤ s + a * α := by nlinarith
  rw [hD] at h ⊢
  by_cases h1 : 1 ≤ a * lppSig (β * η)
  · have := hTT η (hξ.trans hξη)
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hsa (by linarith))
  rw [not_le] at h1
  -- `a σ(β v) < 1` on `[ξ, η]`
  have hreg : ∀ v ∈ Set.Icc ξ η, 0 < 1 - a * lppSig (β * v) := by
    intro v hv
    have := hmono (mul_le_mul_of_nonneg_left hv.2 hβ.le)
    nlinarith
  set Q : ℝ → ℝ := fun v => (lppSig (α * v) - lppSig (β * v)) / (1 - a * lppSig (β * v)) with hQ
  set Q' : ℝ → ℝ := fun v => ((α * (lppSig (α * v) * (1 - lppSig (α * v))) -
      β * (lppSig (β * v) * (1 - lppSig (β * v)))) * (1 - a * lppSig (β * v)) -
      (lppSig (α * v) - lppSig (β * v)) * -(a * (β * (lppSig (β * v) * (1 - lppSig (β * v)))))) /
      (1 - a * lppSig (β * v)) ^ 2 with hQ'
  have hQmono : MonotoneOn Q (Set.Icc ξ η) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := Q') (convex_Icc ξ η) ?_ (fun v hv => ?_)
      (fun v hv => ?_)
    · exact (((continuous_lppSig.comp (continuous_const.mul continuous_id)).sub
        (continuous_lppSig.comp (continuous_const.mul continuous_id))).continuousOn.div
        (continuous_const.sub (continuous_const.mul (continuous_lppSig.comp
          (continuous_const.mul continuous_id)))).continuousOn
        fun v hv => (hreg v hv).ne')
    · rw [interior_Icc] at hv
      exact (((hasDerivAt_lppSig_mul α v).sub (hasDerivAt_lppSig_mul β v)).div
        (((hasDerivAt_lppSig_mul β v).const_mul a).const_sub 1)
        (hreg v (Set.Ioo_subset_Icc_self hv)).ne').hasDerivWithinAt
    · rw [interior_Icc] at hv
      have hr := hreg v (Set.Ioo_subset_Icc_self hv)
      have hv0 : 0 ≤ v := hξ.trans hv.1.le
      have hT := lppSig_pos (α * v)
      have hT1 := one_sub_lppSig_pos (α * v)
      have hT' := lppSig_pos (β * v)
      have hT'1 := one_sub_lppSig_pos (β * v)
      have hTT' := hTT v hv0
      refine div_nonneg ?_ (sq_nonneg _)
      have e : (α * (lppSig (α * v) * (1 - lppSig (α * v))) -
            β * (lppSig (β * v) * (1 - lppSig (β * v)))) * (1 - a * lppSig (β * v)) -
          (lppSig (α * v) - lppSig (β * v)) *
            -(a * (β * (lppSig (β * v) * (1 - lppSig (β * v))))) =
          (α - β) * (lppSig (α * v) * (1 - lppSig (α * v))) * (1 - a * lppSig (β * v)) +
            β * (lppSig (α * v) - lppSig (β * v)) * ((1 - lppSig (α * v)) *
              (1 - lppSig (β * v)) + (a - 1) * (lppSig (α * v) * lppSig (β * v))) := by ring
      rw [e]
      refine add_nonneg (mul_nonneg (mul_nonneg (by linarith) (mul_pos hT hT1).le) hr.le)
        (mul_nonneg (mul_nonneg hβ.le (by linarith)) (add_nonneg (mul_pos hT1 hT'1).le
          (mul_nonneg (by linarith) (mul_pos hT hT').le)))
  have hξmem : ξ ∈ Set.Icc ξ η := ⟨le_rfl, hξη⟩
  have hηmem : η ∈ Set.Icc ξ η := ⟨hξη, le_rfl⟩
  have hQle := hQmono hξmem hηmem hξη
  have hrξ := hreg ξ hξmem
  have hrη := hreg η hηmem
  -- `Δ = (1 - a σ(β v)) ((s + a α) Q - (α - β))`
  have hfac : ∀ v, 0 < 1 - a * lppSig (β * v) →
      (α - β) * (a * lppSig (β * v) - 1) + (s + a * α) * (lppSig (α * v) - lppSig (β * v)) =
        (1 - a * lppSig (β * v)) * ((s + a * α) * Q v - (α - β)) := by
    intro v hv
    simp only [hQ]
    field_simp
    ring
  rw [hfac ξ hrξ] at h
  rw [hfac η hrη]
  have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - a * lppSig (β * ξ)) *
    ((s + a * α) * Q ξ - (α - β))) hrξ
  exact mul_nonneg hrη.le (by nlinarith)

/-- **The log-ratio of the kernels increases once positive** (`c ≤ c'`): if
`κ_{c'}(v) - κ_c(v) > 0 = κ_{c'}(0) - κ_c(0)` and `v ≤ w`, then
`κ_{c'}(v) - κ_c(v) ≤ κ_{c'}(w) - κ_c(w)`. -/
theorem lppLogKernel_sub_le_sub {lam s c c' v w : ℝ} (hlam : 0 ≤ lam) (hs : 0 ≤ s) (hc : 0 < c)
    (hcc : c ≤ c') (hv : 0 ≤ v) (hvw : v ≤ w)
    (h : 0 < lppLogKernel lam s c' v - lppLogKernel lam s c v) :
    lppLogKernel lam s c' v - lppLogKernel lam s c v ≤
      lppLogKernel lam s c' w - lppLogKernel lam s c w := by
  have hc' : 0 < c' := hc.trans_le hcc
  set L : ℝ → ℝ := fun v => lppLogKernel lam s c' v - lppLogKernel lam s c v with hL
  set D : ℝ → ℝ := fun v => (-s * lppSig (c'⁻¹ * v) + c'⁻¹ * (1 - (2 * lam + 1) *
      lppSig (c'⁻¹ * v))) - (-s * lppSig (c⁻¹ * v) + c⁻¹ * (1 - (2 * lam + 1) *
      lppSig (c⁻¹ * v))) with hDdef
  have hLD : ∀ v, HasDerivAt L (D v) v := fun v =>
    (hasDerivAt_lppLogKernel lam s hc'.ne' v).sub (hasDerivAt_lppLogKernel lam s hc.ne' v)
  have hLc : Continuous L := continuous_iff_continuousAt.2 fun v => (hLD v).continuousAt
  have hL0 : L 0 = 0 := by simp only [hL, lppLogKernel_zero, sub_self]
  have hv0 : 0 < v := lt_of_le_of_ne hv fun e => by
    rw [← e] at h
    have : L 0 = 0 := hL0
    simp only [hL] at this
    linarith
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope L D hv0 hLc.continuousOn fun u _ => hLD u
  rw [hL0, sub_zero, sub_zero] at hξeq
  have hDξ : 0 ≤ D ξ := by rw [hξeq]; exact div_nonneg h.le hv0.le
  have hβ : 0 < c'⁻¹ := inv_pos.2 hc'
  have hβα : c'⁻¹ ≤ c⁻¹ := inv_anti₀ hc hcc
  have hDη : ∀ η, ξ ≤ η → 0 ≤ D η := fun η hη =>
    lppKernelDeriv_nonneg_of_le (by linarith) hs hβ hβα hξ.1.le hη hDξ
  have hmono : MonotoneOn L (Set.Icc v w) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc v w) hLc.continuousOn
      (fun u _ => (hLD u).hasDerivWithinAt) fun u hu => by
        rw [interior_Icc] at hu
        exact hDη u (hξ.2.le.trans hu.1.le)
  exact hmono ⟨le_rfl, hvw⟩ ⟨hvw, le_rfl⟩ hvw

/-- `κ_c` is continuous. -/
theorem continuous_lppLogKernel (lam s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    Continuous (lppLogKernel lam s c) :=
  continuous_iff_continuousAt.2 fun v => (hasDerivAt_lppLogKernel lam s hc v).continuousAt

/-- `c Φ(x, c) = ∫_0^∞ e^{x v + κ_c(v)} dv`. -/
theorem mul_lppInt_eq {lam s x c : ℝ} (hc : 0 < c) :
    c * lppInt lam s x c =
      ∫ v in Set.Ioi 0, Real.exp (x * v + lppLogKernel lam s c v) := by
  have h := integral_comp_mul_left_Ioi
    (fun u => Real.exp (c * lppLogLik s x u + lppLogPrior lam u)) 0 (inv_pos.2 hc)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  rw [lppInt, ← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun v _ => by
    rw [mul_lppLogLik_add_lppLogPrior hc.ne']

/-- `e^{x v + κ_c(v)}` is integrable on `(0, ∞)`. -/
theorem integrableOn_lppKernel {lam s x c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hx : 0 ≤ x)
    (hxs : x ≤ s) :
    IntegrableOn (fun v => Real.exp (x * v + lppLogKernel lam s c v)) (Set.Ioi 0) := by
  have hb : IntegrableOn (fun v : ℝ => Real.exp (c * s * Real.log 3 + 2 * lam * Real.log 2) *
      Real.exp (-(2 * lam * c⁻¹) * v)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
  refine hb.mono' ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).add
    (continuous_lppLogKernel lam s hc.ne'))).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v (hv : 0 < v) => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add,
    ← mul_lppLogLik_add_lppLogPrior hc.ne']
  refine Real.exp_le_exp.2 ?_
  have := lppExponent_le (lam := lam) hlam.le hc.le hx hxs (by positivity : 0 ≤ c⁻¹ * v)
  linarith

/-- **Pairwise ratios** (`disc:localpp-decrease`). For `0 ≤ x₂ < x₁ ≤ s` and `0 < c ≤ c'`,
`Φ(x₁, c) / Φ(x₂, c) ≤ Φ(x₁, c') / Φ(x₂, c')`: the ratio `h(c x₁) / h(c x₂)` of the localPP weights
at the total `c s` increases with `c`. Proof: under the measure `e^{x₂ v + κ_c(v)} dv`, with `m`
the mean of `e^{κ_{c'} - κ_c}`, the function `e^{κ_{c'} - κ_c} - m` changes sign once, from `-`
to `+`, since `κ_{c'} - κ_c` is `0` at `0` and increases once positive
(`lppLogKernel_sub_le_sub`), and `m ≥ 1` (`mul_lppInt_le_mul_lppInt`); so its integral against
the increasing `e^{(x₁ - x₂) v}` is `≥ 0`. -/
theorem lppInt_mul_le_mul {lam s x₁ x₂ c c' : ℝ} (hlam : 0 < lam) (hx₂ : 0 ≤ x₂) (h21 : x₂ < x₁)
    (h1s : x₁ ≤ s) (hc : 0 < c) (hcc : c ≤ c') :
    lppInt lam s x₁ c * lppInt lam s x₂ c' ≤ lppInt lam s x₁ c' * lppInt lam s x₂ c := by
  have hc' : 0 < c' := hc.trans_le hcc
  have hx₁ : 0 ≤ x₁ := hx₂.trans h21.le
  have hs : 0 ≤ s := hx₁.trans h1s
  set κ := lppLogKernel lam s c with hκ
  set κ' := lppLogKernel lam s c' with hκ'
  set IA := ∫ v in Set.Ioi 0, Real.exp (x₂ * v + κ' v) with hIA
  set IB := ∫ v in Set.Ioi 0, Real.exp (x₂ * v + κ v) with hIB
  set J' := ∫ v in Set.Ioi 0, Real.exp (x₁ * v + κ' v) with hJ'
  set J := ∫ v in Set.Ioi 0, Real.exp (x₁ * v + κ v) with hJ
  have eIA : IA = c' * lppInt lam s x₂ c' := (mul_lppInt_eq hc').symm
  have eIB : IB = c * lppInt lam s x₂ c := (mul_lppInt_eq hc).symm
  have eJ' : J' = c' * lppInt lam s x₁ c' := (mul_lppInt_eq hc').symm
  have eJ : J = c * lppInt lam s x₁ c := (mul_lppInt_eq hc).symm
  have hIB : 0 < IB := by rw [eIB]; exact mul_pos hc (lppInt_pos hlam hc.le hx₂ (h21.le.trans h1s))
  have hAB : IB ≤ IA := by
    rw [eIA, eIB]; exact mul_lppInt_le_mul_lppInt hlam hx₂ (h21.trans_le h1s) hc hcc
  -- integrability
  have iA := integrableOn_lppKernel hlam hc' hx₂ (h21.le.trans h1s)
  have iB := integrableOn_lppKernel hlam hc hx₂ (h21.le.trans h1s)
  have iA₁ := integrableOn_lppKernel hlam hc' hx₁ h1s
  have iB₁ := integrableOn_lppKernel hlam hc hx₁ h1s
  set f : ℝ → ℝ := fun v => Real.exp ((x₁ - x₂) * v) with hf
  set φ : ℝ → ℝ := fun v => Real.exp (x₂ * v + κ' v) * IB - Real.exp (x₂ * v + κ v) * IA
    with hφ
  have hfA : ∀ v, f v * Real.exp (x₂ * v + κ' v) = Real.exp (x₁ * v + κ' v) := fun v => by
    rw [hf, ← Real.exp_add]; ring_nf
  have hfB : ∀ v, f v * Real.exp (x₂ * v + κ v) = Real.exp (x₁ * v + κ v) := fun v => by
    rw [hf, ← Real.exp_add]; ring_nf
  have iφ : IntegrableOn φ (Set.Ioi 0) := (iA.mul_const IB).sub (iB.mul_const IA)
  have ifφ : IntegrableOn (fun v => f v * φ v) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun ((iA₁.mul_const IB).sub (iB₁.mul_const IA)) (fun v _ => ?_)
      measurableSet_Ioi
    simp only [hφ, Pi.sub_apply, mul_sub, ← mul_assoc, hfA, hfB]
    rfl
  have h0 : ∫ v in Set.Ioi 0, φ v = 0 := by
    rw [integral_sub (iA.mul_const IB) (iB.mul_const IA), integral_mul_const, integral_mul_const]
    ring
  have hfφ : ∫ v in Set.Ioi 0, f v * φ v = J' * IB - J * IA := by
    rw [integral_congr_ae (g := fun v => Real.exp (x₁ * v + κ' v) * IB -
      Real.exp (x₁ * v + κ v) * IA) (Filter.Eventually.of_forall fun v => by
        simp only [hφ, mul_sub, ← mul_assoc, hfA, hfB]),
      integral_sub (iA₁.mul_const IB) (iB₁.mul_const IA), integral_mul_const, integral_mul_const]
  -- `φ` changes sign once
  have hφpos : ∀ v, 0 < φ v ↔ IA < Real.exp (κ' v - κ v) * IB := by
    intro v
    have e : φ v = Real.exp (x₂ * v + κ v) * (Real.exp (κ' v - κ v) * IB - IA) := by
      simp only [hφ]
      rw [show x₂ * v + κ' v = (x₂ * v + κ v) + (κ' v - κ v) by ring, Real.exp_add]
      ring
    rw [e]
    constructor
    · intro h; exact sub_pos.1 (pos_of_mul_pos_right h (Real.exp_pos _).le)
    · intro h; exact mul_pos (Real.exp_pos _) (sub_pos.2 h)
  have hup : ∀ v ∈ Set.Ioi (0 : ℝ), ∀ w ∈ Set.Ioi (0 : ℝ), v < w → 0 < φ v → 0 ≤ φ w := by
    intro v hv w _ hvw h
    rw [hφpos] at h
    have hL : 0 < κ' v - κ v := by
      by_contra hn
      rw [not_lt] at hn
      have := Real.exp_le_one_iff.2 hn
      nlinarith
    have := lppLogKernel_sub_le_sub hlam.le hs hc hcc (le_of_lt hv) hvw.le hL
    have hexp := Real.exp_le_exp.2 this
    exact ((hφpos w).2 (h.trans_le (mul_le_mul_of_nonneg_right hexp hIB.le))).le
  have hmono : Monotone f := fun v w hvw =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hvw (by linarith))
  have key := setIntegral_mul_nonneg_of_signChange measurableSet_Ioi bddBelow_Ioi hmono iφ ifφ h0
    hup
  rw [hfφ, eJ', eJ, eIA, eIB] at key
  have hcc' : 0 < c * c' := mul_pos hc hc'
  nlinarith

/-! ### The localPP decreases -/

/-- localPP at the counts `c x₁, c x₂, c x₃` is `Φ(x₁, c) / (Φ(x₁, c) + Φ(x₂, c) + Φ(x₃, c))`,
with `s = x₁ + x₂ + x₃`. -/
theorem localPP_mul_eq {lam x₁ x₂ x₃ c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (h1 : 0 ≤ x₁)
    (h2 : 0 ≤ x₂) (h3 : 0 ≤ x₃) :
    localPP lam (c * x₁) (c * x₂) (c * x₃) = lppInt lam (x₁ + x₂ + x₃) x₁ c /
      (lppInt lam (x₁ + x₂ + x₃) x₁ c + lppInt lam (x₁ + x₂ + x₃) x₂ c +
        lppInt lam (x₁ + x₂ + x₃) x₃ c) := by
  unfold localPP
  rw [show c * x₁ + c * x₂ + c * x₃ = c * (x₁ + x₂ + x₃) by ring,
    localPPWeight_mul_eq hlam hc h1 (by linarith), localPPWeight_mul_eq hlam hc h2 (by linarith),
    localPPWeight_mul_eq hlam hc h3 (by linarith), ← mul_add, ← mul_add,
    mul_div_mul_left _ _ (by positivity)]

/-- **The localPP decreases** (`disc:localpp-decrease`). The Discussion: "it can be easily shown
that, all else being equal, this change will decrease the localPP". Scaling the three counts by
a common factor `0 < c ≤ 1` does not increase the localPP of the branch when its own count `x₁`
is the largest, for every Yule birth rate `λ > 0`. (When `x₁` is not the largest, the localPP can
increase: `localPP_decrease_false`.) Proof: the localPP is
`1 / (1 + h(c x₂)/h(c x₁) + h(c x₃)/h(c x₁))`, and each ratio `h(c x₁)/h(c x_j)` with `x_j ≤ x₁`
increases with `c` (`lppInt_mul_le_mul`). -/
theorem localPP_scale_le {lam x₁ x₂ x₃ c : ℝ} (hlam : 0 < lam) (h2 : 0 ≤ x₂) (h3 : 0 ≤ x₃)
    (h12 : x₂ ≤ x₁) (h13 : x₃ ≤ x₁) (hc : 0 < c) (hc1 : c ≤ 1) :
    localPP lam (c * x₁) (c * x₂) (c * x₃) ≤ localPP lam x₁ x₂ x₃ := by
  have h1 : 0 ≤ x₁ := h2.trans h12
  have e1 := localPP_mul_eq hlam hc h1 h2 h3
  have e2 := localPP_mul_eq hlam one_pos h1 h2 h3
  simp only [one_mul] at e2
  rw [e1, e2]
  set s := x₁ + x₂ + x₃
  have hs1 : x₁ ≤ s := by simp only [s]; linarith
  have hs2 : x₂ ≤ s := by simp only [s]; linarith
  have hs3 : x₃ ≤ s := by simp only [s]; linarith
  have p1 := lppInt_pos hlam hc.le h1 hs1
  have p2 := lppInt_pos hlam hc.le h2 hs2
  have p3 := lppInt_pos hlam hc.le h3 hs3
  have q1 := lppInt_pos hlam zero_le_one h1 hs1
  have q2 := lppInt_pos hlam zero_le_one h2 hs2
  have q3 := lppInt_pos hlam zero_le_one h3 hs3
  -- the ratios `Φ(x₁, ·) / Φ(x_j, ·)` increase
  have r : ∀ y, 0 ≤ y → y ≤ x₁ →
      lppInt lam s x₁ c * lppInt lam s y 1 ≤ lppInt lam s x₁ 1 * lppInt lam s y c := by
    intro y hy hy1
    rcases hy1.eq_or_lt with rfl | hlt
    · rw [mul_comm]
    · exact lppInt_mul_le_mul hlam hy hlt hs1 hc hc1
  have r2 := r x₂ h2 h12
  have r3 := r x₃ h3 h13
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The localPP decreases, for the gene counts** (`disc:localpp-decrease`). If every gene `g`
has the same frequencies `p₁ ≥ p₂, p₃ ≥ 0` of the three topologies around the branch (counts
`p_i N_g` out of `N_g > 0` quartets), the localPP of the counts (8) is at most that of the counts
of Sayyari and Mirarab: the counts (8) are those of Sayyari and Mirarab times the total vote over
`|𝒢|`, which is at most `1` (`totalVote_le_card`), and `localPP_scale_le` applies. -/
theorem localPP_normalizedCount_le {ι : Type*} (𝒢 : Finset ι) (N : ι → ℝ)
    (hN : ∀ g ∈ 𝒢, 0 < N g) {lam p₁ p₂ p₃ : ℝ} (hlam : 0 < lam) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (h12 : p₂ ≤ p₁) (h13 : p₃ ≤ p₁) :
    localPP lam (normalizedCount 𝒢 (fun g => p₁ * N g) N)
        (normalizedCount 𝒢 (fun g => p₂ * N g) N) (normalizedCount 𝒢 (fun g => p₃ * N g) N) ≤
      localPP lam (perGeneNormalizedCount 𝒢 (fun g => p₁ * N g) N)
        (perGeneNormalizedCount 𝒢 (fun g => p₂ * N g) N)
        (perGeneNormalizedCount 𝒢 (fun g => p₃ * N g) N) := by
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · simp [normalizedCount, perGeneNormalizedCount]
  have hn : (0 : ℝ) < #𝒢 := by exact_mod_cast hne.card_pos
  set R := Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) with hRdef
  have hR : 0 < R := Real.sqrt_pos.2 (mul_pos (by positivity)
    (sum_pos (fun g hg => pow_pos (hN g hg) 2) hne))
  set V := ∑ g ∈ 𝒢, N g / R with hV
  have hVpos : 0 < V := sum_pos (fun g hg => div_pos (hN g hg) hR) hne
  have hVle : V ≤ #𝒢 := (totalVote_le_card 𝒢 N hN).1
  have hnew : ∀ p, normalizedCount 𝒢 (fun g => p * N g) N = V / #𝒢 * (#𝒢 * p) := by
    intro p
    rw [normalizedCount, ← hRdef, ← mul_sum, hV, ← sum_div]
    field_simp
  have hold : ∀ p, perGeneNormalizedCount 𝒢 (fun g => p * N g) N = #𝒢 * p := by
    intro p
    rw [perGeneNormalizedCount, sum_congr rfl fun g hg => mul_div_cancel_right₀ p (hN g hg).ne',
      sum_const, nsmul_eq_mul]
  rw [hnew, hnew, hnew, hold, hold, hold]
  exact localPP_scale_le hlam (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left h12 hn.le) (mul_le_mul_of_nonneg_left h13 hn.le)
    (div_pos hVpos hn) ((div_le_one hn).2 hVle)

end Wastral
