module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

/-!
# The number of quartets

Zhang, Mirarab 2022, Introduction: "explicitly examining all quartets of `n` species alone will take
`Θ(n⁴)` time". The sets of four species among `n` number `C(n, 4)`, which is `Θ(n⁴)`.
-/

@[expose] public section

open Finset

namespace Wastral

/-- **The quartets of `n` species** (`intro:quartets`): there are `C(n, 4)` sets of four species,
and `n⁴/384 ≤ C(n, 4) ≤ n⁴/24` for `n ≥ 6`, so their number is `Θ(n⁴)`. -/
theorem card_quartets (n : ℕ) :
    (univ.powersetCard 4 : Finset (Finset (Fin n))).card = n.choose 4 ∧
      (6 ≤ n → (n : ℝ) ^ 4 / 384 ≤ n.choose 4 ∧ (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 / 24) := by
  refine ⟨by rw [card_powersetCard, card_univ, Fintype.card_fin], fun hn => ?_⟩
  have hd : n.descFactorial 4 = Nat.factorial 4 * n.choose 4 :=
    Nat.descFactorial_eq_factorial_mul_choose n 4
  have hd' : n.descFactorial 4 = (n - 3) * ((n - 2) * ((n - 1) * (n * 1))) := by
    simp [Nat.descFactorial_succ]
  have h24 : (n.choose 4 : ℝ) * 24 = n * (n - 1) * (n - 2) * (n - 3) := by
    have e : (Nat.factorial 4 * n.choose 4 : ℕ) = (n - 3) * ((n - 2) * ((n - 1) * (n * 1))) := by
      rw [← hd, hd']
    have e' := congrArg (fun x : ℕ => (x : ℝ)) e
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega)] at e'
    norm_num [Nat.factorial] at e'
    linarith
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have h1 : (n : ℝ) / 2 ≤ n - 3 := by linarith
    have : ((n : ℝ) / 2) ^ 4 ≤ n * (n - 1) * (n - 2) * (n - 3) := by
      have a1 : (n : ℝ) / 2 ≤ n := by linarith
      have a2 : (n : ℝ) / 2 ≤ n - 1 := by linarith
      have a3 : (n : ℝ) / 2 ≤ n - 2 := by linarith
      have p : (0 : ℝ) ≤ n / 2 := by linarith
      have b1 := mul_le_mul a1 a2 p (by linarith)
      have b2 := mul_le_mul b1 a3 p (by nlinarith)
      have b3 := mul_le_mul b2 h1 p (by nlinarith)
      calc ((n : ℝ) / 2) ^ 4 = (n / 2) * (n / 2) * (n / 2) * (n / 2) := by ring
        _ ≤ n * (n - 1) * (n - 2) * (n - 3) := b3
    nlinarith
  · have : (n : ℝ) * (n - 1) * (n - 2) * (n - 3) ≤ (n : ℝ) ^ 4 := by
      have p1 : (0 : ℝ) ≤ n - 3 := by linarith
      calc (n : ℝ) * (n - 1) * (n - 2) * (n - 3) ≤ n * n * n * n := by gcongr <;> linarith
        _ = (n : ℝ) ^ 4 := by ring
    nlinarith

end Wastral
