module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary bounds on the exponential function

Bounds on `e^{-x}` and `1 - e^{-x}` by polynomials, a monotonicity property of
`(e^t - 1 - t)/t²`, and an estimate of a ratio `m/sqrt v` from estimates of `m` and `v`.
-/

@[expose] public section

namespace Real

/-- `1 - e^{-x} ≤ x`. -/
theorem one_sub_exp_neg_le (x : ℝ) : 1 - exp (-x) ≤ x := by
  linarith [add_one_le_exp (-x)]

/-- For `x ≥ 0`, `e^{-x} ≤ 1 - x + x²/2`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg hx
  have h2 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos (-x), add_one_le_exp (-x), sq_nonneg x, mul_nonneg hx (sq_nonneg x)]

/-- For `x ≥ 0`, `x - x²/2 ≤ 1 - e^{-x}`. -/
theorem sub_sq_div_two_le_one_sub_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - exp (-x) := by
  linarith [exp_neg_le_one_sub_add_sq_div_two hx]

/-- For `0 ≤ t ≤ m`, `m² (e^t - 1 - t) ≤ t² (e^m - 1 - m)`. -/
theorem sq_mul_exp_sub_one_sub_le {t m : ℝ} (ht : 0 ≤ t) (htm : t ≤ m) :
    m ^ 2 * (exp t - 1 - t) ≤ t ^ 2 * (exp m - 1 - m) := by
  have key : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : ℝ))
      (exp x - 1 - x) := by
    intro x
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rw [← exp_eq_exp_ℝ] at h
    have := (hasSum_nat_add_iff' 2).2 h
    simpa [Finset.sum_range_succ, sub_sub] using this
  have h1 := (key t).mul_left (m ^ 2)
  have h2 := (key m).mul_left (t ^ 2)
  refine hasSum_le (fun n => ?_) h1 h2
  rw [mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc m ^ 2 * t ^ (n + 2) = t ^ 2 * (m ^ 2 * t ^ n) := by ring
    _ ≤ t ^ 2 * (m ^ 2 * m ^ n) := by gcongr
    _ = t ^ 2 * m ^ (n + 2) := by ring

/-- The quadratic majorant of `e^{-y}` through `m > 0`: for `y ≥ 0`,
`e^{-y} ≤ e^{-m} - e^{-m}(y - m) + (y - m)²/m²`. -/
theorem exp_neg_le_quadratic {y m : ℝ} (hy : 0 ≤ y) (hm : 0 < m) :
    exp (-y) ≤ exp (-m) - exp (-m) * (y - m) + (y - m) ^ 2 / m ^ 2 := by
  have hm2 : 0 < m ^ 2 := by positivity
  rcases le_total m y with hmy | hym
  · -- `y ≥ m`: `e^{-(y-m)} ≤ 1 - (y - m) + (y - m)²/2` and `e^{-m}/2 ≤ 1/m²`
    have h1 := exp_neg_le_one_sub_add_sq_div_two (sub_nonneg.2 hmy)
    have h3 : m ^ 2 * exp (-m) ≤ 2 := by
      have := quadratic_le_exp_of_nonneg hm.le
      have h2 : exp (-m) * exp m = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (-m), exp_pos m]
    have hsplit : exp (-y) = exp (-m) * exp (-(y - m)) := by rw [← exp_add]; ring_nf
    rw [hsplit]
    have : exp (-m) * (y - m) ^ 2 / 2 ≤ (y - m) ^ 2 / m ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) hm2]
      nlinarith [sq_nonneg (y - m)]
    nlinarith [exp_pos (-m)]
  · -- `0 ≤ y ≤ m`: with `t = m - y`, `e^{-m}(e^t - 1 - t) ≤ (t/m)² e^{-m}(e^m - 1 - m)`
    set t := m - y with ht
    have ht0 : 0 ≤ t := by rw [ht]; linarith
    have htm : t ≤ m := by rw [ht]; linarith
    have key := sq_mul_exp_sub_one_sub_le ht0 htm
    have hsplit : exp (-y) = exp (-m) * exp t := by rw [← exp_add, ht]; ring_nf
    have hem : exp (-m) * exp m = 1 := by rw [← exp_add]; simp
    have hle : exp (-m) * (exp m - 1 - m) ≤ 1 := by
      nlinarith [exp_pos (-m)]
    have hy' : y - m = -t := by rw [ht]; ring
    rw [hsplit, hy', neg_sq]
    have hem0 := exp_pos (-m)
    have : exp (-m) * (m ^ 2 * (exp t - 1 - t)) ≤ exp (-m) * (t ^ 2 * (exp m - 1 - m)) :=
      mul_le_mul_of_nonneg_left key hem0.le
    have h4 : exp (-m) * (t ^ 2 * (exp m - 1 - m)) ≤ t ^ 2 := by
      nlinarith [sq_nonneg t]
    have h5 : (exp (-m) * exp t - (exp (-m) - exp (-m) * -t)) * m ^ 2 ≤ t ^ 2 := by
      nlinarith
    have h6 : exp (-m) * exp t - (exp (-m) - exp (-m) * -t) ≤ t ^ 2 / m ^ 2 := by
      rw [le_div_iff₀ hm2]; exact h5
    linarith

/-- An estimate of a ratio `m/sqrt v`: if `|m - α f| ≤ A f²`, `|v - v₀| ≤ B f` and `B f ≤ v₀/2`,
then `|m/sqrt v - (α/sqrt v₀) f| ≤ (A + α B/v₀)/sqrt(v₀/2) f²`. -/
theorem abs_div_sqrt_sub_le {m v v₀ α A B f : ℝ} (hv₀ : 0 < v₀) (hα : 0 ≤ α) (hf : 0 ≤ f)
    (hB : 0 ≤ B) (hm : |m - α * f| ≤ A * f ^ 2) (hv : |v - v₀| ≤ B * f)
    (hBf : B * f ≤ v₀ / 2) :
    |m / sqrt v - α / sqrt v₀ * f| ≤ (A + α * B / v₀) / sqrt (v₀ / 2) * f ^ 2 := by
  have hv2 : v₀ / 2 ≤ v := by
    have := (abs_le.1 hv).1
    linarith
  have hs2 : 0 < sqrt (v₀ / 2) := sqrt_pos.2 (by positivity)
  have hsv : sqrt (v₀ / 2) ≤ sqrt v := sqrt_le_sqrt hv2
  have hsv0 : 0 < sqrt v := hs2.trans_le hsv
  have hs0 : 0 < sqrt v₀ := sqrt_pos.2 hv₀
  have hA : 0 ≤ A * f ^ 2 := (abs_nonneg _).trans hm
  -- the difference of the square roots
  have hdiff : |sqrt v₀ - sqrt v| ≤ B * f / sqrt v₀ := by
    have hsum : 0 < sqrt v₀ + sqrt v := by positivity
    have hprod : (sqrt v₀ - sqrt v) * (sqrt v₀ + sqrt v) = v₀ - v := by
      have : (sqrt v₀ - sqrt v) * (sqrt v₀ + sqrt v) = sqrt v₀ ^ 2 - sqrt v ^ 2 := by ring
      rw [this, sq_sqrt hv₀.le, sq_sqrt (by linarith)]
    have : |sqrt v₀ - sqrt v| = |v₀ - v| / (sqrt v₀ + sqrt v) := by
      rw [← hprod, abs_mul, abs_of_pos hsum, mul_div_cancel_right₀ _ hsum.ne']
    rw [this, abs_sub_comm]
    exact div_le_div₀ (by positivity) hv hs0 (by linarith [sqrt_nonneg v])
  have hsplit : m / sqrt v - α / sqrt v₀ * f =
      (m - α * f) / sqrt v + α * f * ((sqrt v₀ - sqrt v) / (sqrt v * sqrt v₀)) := by
    field_simp
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have h1 : |(m - α * f) / sqrt v| ≤ A * f ^ 2 / sqrt (v₀ / 2) := by
    rw [abs_div, abs_of_pos hsv0]
    exact div_le_div₀ hA hm hs2 hsv
  have h2 : |α * f * ((sqrt v₀ - sqrt v) / (sqrt v * sqrt v₀))| ≤
      α * B / v₀ / sqrt (v₀ / 2) * f ^ 2 := by
    have hαf : 0 ≤ α * f := mul_nonneg hα hf
    rw [abs_mul, abs_of_nonneg hαf, abs_div, abs_of_pos (mul_pos hsv0 hs0)]
    have hss : sqrt v₀ * sqrt v₀ = v₀ := mul_self_sqrt hv₀.le
    calc α * f * (|sqrt v₀ - sqrt v| / (sqrt v * sqrt v₀))
        ≤ α * f * (B * f / sqrt v₀ / (sqrt (v₀ / 2) * sqrt v₀)) := by
          gcongr
        _ = α * B * f ^ 2 / ((sqrt v₀ * sqrt v₀) * sqrt (v₀ / 2)) := by
          field_simp
        _ = α * B / v₀ / sqrt (v₀ / 2) * f ^ 2 := by
          rw [hss]
          field_simp
  calc _ ≤ A * f ^ 2 / sqrt (v₀ / 2) + α * B / v₀ / sqrt (v₀ / 2) * f ^ 2 := add_le_add h1 h2
    _ = _ := by ring

/-- `e^{-10} ≤ 1/20000`. -/
theorem exp_neg_ten_le : exp (-10) ≤ 1 / 20000 := by
  have h1 : (2.7182818283 : ℝ) ^ 10 ≤ exp 1 ^ 10 := by
    gcongr; exact exp_one_gt_d9.le
  have h2 : exp 1 ^ 10 = exp 10 := by rw [← exp_natCast_mul]; norm_num
  have h3 : (20000 : ℝ) ≤ exp 10 := by rw [← h2]; refine le_trans ?_ h1; norm_num
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h3

end Real
