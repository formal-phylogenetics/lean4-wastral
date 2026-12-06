module

public import Wastral.Length.Evaluation

/-!
# Identities between the gene trees, case by case

Identities between the quantities that the proofs of the supplement read off the gene trees (the
heights of the most recent common ancestors, the taxa that coalesce first, the displayed quartet
trees and the length weights), checked on each case of the explicit terms `catHTree` and
`balHTree`, for positive waiting times.
-/

@[expose] public noncomputable section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace Wastral

open HTree

set_option hygiene false in
/-- Run a tactic on every case of `catHTree f y₀ a b c d e g i j k`. -/
macro "cat_cases" " => " t:tacticSeq : tactic => `(tactic|
  (by_cases h1 : a < f
   · by_cases h2 : b < y₀
     · $t
     · fin_cases j <;> ($t)
   · by_cases h3 : c < y₀
     · by_cases h4 : c + b < y₀
       · fin_cases i <;> ($t)
       · fin_cases i <;> fin_cases j <;> ($t)
     · fin_cases k <;> fin_cases j <;> ($t)))

set_option hygiene false in
/-- Close an arithmetic case. -/
macro "case_close" : tactic => `(tactic|
  (try split_ifs) <;> (try simp only [not_lt, not_le] at *) <;>
  first
  | done
  | rfl
  | linarith
  | (intro; linarith)
  | (intro _ _; linarith)
  | (exfalso; linarith)
  | (rintro (_ | _) <;> exfalso <;> linarith)
  | (refine ⟨?_, ?_⟩ <;> linarith)
  | (rintro ⟨_, _⟩ <;> exfalso <;> linarith)
  | (left; linarith)
  | (right; linarith)
  | (congr 1; ring_nf; done)
  | (ring_nf; done)
  | (congr 2; ring_nf; done))

/-! ### Permutations of the choices of pairs -/

/-- Among `a, b, c` in this order, exchange the pairs `ab` and `ac` (relabel `b ↔ c`). -/
def symThree : Fin 3 → Fin 3 := ![1, 0, 2]

/-- Among `a, b, c, d`, relabel `b ↔ c`: exchange `ab ↔ ac` and `bd ↔ cd`. -/
def symFour : Fin 6 → Fin 6 := ![1, 0, 2, 3, 5, 4]

/-- Among `a, b, c` in this order, relabel `a ↔ b`: exchange `ac ↔ bc`. -/
def swapThree : Fin 3 → Fin 3 := ![0, 2, 1]

/-- Among `a, b, c, d`, relabel `a ↔ b`: exchange `ac ↔ bc` and `ad ↔ bd`. -/
def swapFour : Fin 6 → Fin 6 := ![0, 2, 1, 4, 3, 5]

/-- Among `a, b, c, d`, exchange the first pairs `ab ↔ cd`. -/
def rhoFour : Fin 6 → Fin 6 := ![5, 1, 2, 3, 4, 0]

/-- The integrand of the densities of the unbalanced case, case by case: `h(x, z)` on the event
that `a` and `b` coalesce first, `x` the height of their ancestor and `z` that of the ancestor of
`c` and `d` above the root. -/
def catFX (hh : ℝ → ℝ → ℝ) (f y₀ a b c d e g : ℝ) (i j : Fin 3) (k : Fin 6) : ℝ :=
  if a < f then (if b < y₀ then hh a d else if j = 2 then hh a e else hh a (e + d))
  else if c < y₀ then
    (if i = 0 then
      (if c + b < y₀ then hh (f + c) d else if j = 1 then hh (f + c) e else hh (f + c) (e + d))
    else 0)
  else if k = 0 then (if j = 0 then hh (f + y₀ + g) (g + e) else hh (f + y₀ + g) (g + e + d))
  else 0

section Caterpillar

variable {f y₀ la lb lc ld : ℝ} (hf : 0 ≤ f) (hy : 0 ≤ y₀) (hla : 0 ≤ la) (hlb : 0 ≤ lb)
  (hlc : 0 ≤ lc) (hld : 0 ≤ ld) {a b c d e g : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
  (hd : 0 < d) (he : 0 < e) (hg : 0 < g) (i j : Fin 3) (k : Fin 6)

/-- The case evaluation: unfold the terms and compute. -/
local macro "cat_eval" : tactic => `(tactic|
  (simp +decide [catHTree, rootThree, mergeThree, rootFour, mergeFour, HTree.CoalFirst,
    HTree.weight, catLeafHeight, *] <;> case_close))

include ha hb hc hd he hg hf hy

theorem cat_mrca01_pos :
    0 < (catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} := by
  cat_cases => cat_eval

theorem cat_mrca23_gt :
    f + y₀ < (catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {2, 3} := by
  cat_cases => cat_eval

theorem cat_displays_abcd :
    ({0, 1} ∈ (catHTree f y₀ a b c d e g i j k).clusters ∨
        {2, 3} ∈ (catHTree f y₀ a b c d e g i j k).clusters) ↔
      ((catHTree f y₀ a b c d e g i j k).CoalFirst (catLeafHeight f y₀ la lb lc ld) 0 1 2 3 ∨
        (catHTree f y₀ a b c d e g i j k).CoalFirst (catLeafHeight f y₀ la lb lc ld) 2 3 0 1) := by
  cat_cases => cat_eval

theorem cat_not_both :
    ¬ ((catHTree f y₀ a b c d e g i j k).CoalFirst (catLeafHeight f y₀ la lb lc ld) 0 1 2 3 ∧
        (catHTree f y₀ a b c d e g i j k).CoalFirst (catLeafHeight f y₀ la lb lc ld) 2 3 0 1) := by
  cat_cases => cat_eval

theorem cat_coalFirst23_le :
    (catHTree f y₀ a b c d e g i j k).CoalFirst (catLeafHeight f y₀ la lb lc ld) 2 3 0 1 →
      f + y₀ ≤ (catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} := by
  cat_cases => cat_eval

theorem cat_coalFirst01_of_lt :
    (catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} < f →
      (catHTree f y₀ a b c d e g i j k).CoalFirst (catLeafHeight f y₀ la lb lc ld) 0 1 2 3 := by
  cat_cases => cat_eval

theorem cat_fX (hh : ℝ → ℝ → ℝ) :
    (if (catHTree f y₀ a b c d e g i j k).CoalFirst (catLeafHeight f y₀ la lb lc ld) 0 1 2 3 then
      hh ((catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1})
        ((catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {2, 3} - (f + y₀))
      else 0) = catFX hh f y₀ a b c d e g i j k := by
  cat_cases => (simp +decide [catHTree, rootThree, mergeThree, rootFour, mergeFour,
    HTree.CoalFirst, catFX, *] <;> case_close)

theorem cat_sym (lam : ℝ) :
    (catHTree f y₀ a b c d e g (symThree i) j (symFour k)).weight
        (catLeafHeight f y₀ la lb lc ld) lam 0 2 1 3 =
      if f ≤ (catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} then
        (catHTree f y₀ a b c d e g i j k).weight (catLeafHeight f y₀ la lb lc ld) lam 0 1 2 3
      else 0 := by
  cat_cases => (simp +decide [catHTree, rootThree, mergeThree, rootFour, mergeFour,
    HTree.weight, catLeafHeight, symThree, symFour, *] <;> case_close)

theorem cat_swap (lam : ℝ) :
    (catHTree f y₀ a b c d e g (swapThree i) j (swapFour k)).weight
        (catLeafHeight f y₀ la lb lc ld) lam 0 1 2 3 =
      (catHTree f y₀ a b c d e g i j k).weight (catLeafHeight f y₀ la lb lc ld) lam 0 1 2 3 ∧
    (catHTree f y₀ a b c d e g (swapThree i) j (swapFour k)).weight
        (catLeafHeight f y₀ la lb lc ld) lam 0 2 1 3 =
      (catHTree f y₀ a b c d e g i j k).weight (catLeafHeight f y₀ la lb lc ld) lam 0 3 1 2 := by
  cat_cases => (simp +decide [catHTree, rootThree, mergeThree, rootFour, mergeFour,
    HTree.weight, catLeafHeight, swapThree, swapFour, *] <;> case_close)

theorem cat_rho (Φ : ℝ → ℝ) :
    (if (catHTree f y₀ a b c d e g i j (rhoFour k)).CoalFirst (catLeafHeight f y₀ la lb lc ld)
        2 3 0 1 ∧ f + y₀ ≤ (catHTree f y₀ a b c d e g i j (rhoFour k)).mrca
          (catLeafHeight f y₀ la lb lc ld) {0, 1} then
      Φ ((catHTree f y₀ a b c d e g i j (rhoFour k)).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} +
        (catHTree f y₀ a b c d e g i j (rhoFour k)).mrca (catLeafHeight f y₀ la lb lc ld) {2, 3})
      else 0) =
    (if (catHTree f y₀ a b c d e g i j k).CoalFirst (catLeafHeight f y₀ la lb lc ld)
        0 1 2 3 ∧ f + y₀ ≤ (catHTree f y₀ a b c d e g i j k).mrca
          (catLeafHeight f y₀ la lb lc ld) {0, 1} then
      Φ ((catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {0, 1} +
        (catHTree f y₀ a b c d e g i j k).mrca (catLeafHeight f y₀ la lb lc ld) {2, 3})
      else 0) := by
  cat_cases => (simp +decide [catHTree, rootThree, mergeThree, rootFour, mergeFour,
    HTree.CoalFirst, rhoFour, ha.le, hb.le, hc.le, hd.le, he.le, hg.le, *] <;> case_close)

end Caterpillar

set_option hygiene false in
/-- Run a tactic on every case of `balHTree x₀ y₀ a b d e g j k`. -/
macro "bal_cases" " => " t:tacticSeq : tactic => `(tactic|
  (by_cases h1 : a < x₀
   · by_cases h2 : b < y₀
     · $t
     · fin_cases j <;> ($t)
   · by_cases h2 : b < y₀
     · fin_cases j <;> ($t)
     · fin_cases k <;> fin_cases j <;> ($t)))

/-- The integrand of the densities of the balanced case, shallow scenarios, case by case:
`h(x, y)` on the event that `a, b` coalesce below the root or `c, d` do, `x` and `y` the heights
of their ancestors above `p` and `q`. -/
def balShallow (hh : ℝ → ℝ → ℝ) (x₀ y₀ a b d e : ℝ) (j : Fin 3) : ℝ :=
  if a < x₀ then (if b < y₀ then hh a b else if j = 2 then hh a (y₀ + e) else hh a (y₀ + e + d))
  else if b < y₀ then (if j = 0 then hh (x₀ + e) b else hh (x₀ + e + d) b)
  else 0

/-- The integrand of the densities of the balanced case, deep scenario, case by case: `h(x, y)` on
the event that no coalescence happens below the root and `a, b` coalesce first. -/
def balDeep (hh : ℝ → ℝ → ℝ) (x₀ y₀ a b d e g : ℝ) (j : Fin 3) (k : Fin 6) : ℝ :=
  if a < x₀ then 0 else if b < y₀ then 0
  else if k = 0 then (if j = 0 then hh (x₀ + g) (y₀ + g + e) else hh (x₀ + g) (y₀ + g + e + d))
  else 0

section Balanced

variable {x₀ y₀ la lb lc ld : ℝ} (hx : 0 ≤ x₀) (hy : 0 ≤ y₀) {a b d e g : ℝ} (ha : 0 < a)
  (hb : 0 < b) (hd : 0 < d) (he : 0 < e) (hg : 0 < g) (j : Fin 3) (k : Fin 6)

/-- The case evaluation: unfold the terms and compute. -/
local macro "bal_eval" : tactic => `(tactic|
  (simp +decide [balHTree, rootThree, mergeThree, rootFour, mergeFour, HTree.CoalFirst,
    HTree.weight, balLeafHeight, ha.le, hb.le, hd.le, he.le, hg.le, *] <;> case_close))

include ha hb hd he hg hx hy

theorem bal_mrca01_pos :
    0 < (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} := by
  bal_cases => bal_eval

theorem bal_mrca23_gt :
    x₀ - y₀ < (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} := by
  bal_cases => bal_eval

theorem bal_shallow (hh : ℝ → ℝ → ℝ) :
    (if (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} < x₀ ∨
        (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀) <
          y₀ then
      hh ((balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1})
        ((balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀))
      else 0) = balShallow hh x₀ y₀ a b d e j := by
  bal_cases => (simp +decide [balHTree, rootThree, mergeThree, rootFour, mergeFour,
    balShallow, ha.le, hb.le, hd.le, he.le, hg.le, *] <;> case_close)

theorem bal_deep (hh : ℝ → ℝ → ℝ) :
    (if (balHTree x₀ y₀ a b d e g j k).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld) 0 1 2 3 ∧
        x₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
        y₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} -
          (x₀ - y₀) then
      hh ((balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1})
        ((balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀))
      else 0) = balDeep hh x₀ y₀ a b d e g j k := by
  bal_cases => (simp +decide [balHTree, rootThree, mergeThree, rootFour, mergeFour,
    HTree.CoalFirst, balDeep, ha.le, hb.le, hd.le, he.le, hg.le, *] <;> case_close)

theorem bal_displays_shallow :
    ((balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} < x₀ ∨
        (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} - (x₀ - y₀) <
          y₀) →
      ({0, 1} ∈ (balHTree x₀ y₀ a b d e g j k).clusters ∨
        {2, 3} ∈ (balHTree x₀ y₀ a b d e g j k).clusters) := by
  bal_cases => bal_eval

theorem bal_displays_deep :
    (x₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
        y₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} -
          (x₀ - y₀)) →
      ((({0, 1} ∈ (balHTree x₀ y₀ a b d e g j k).clusters ∨
        {2, 3} ∈ (balHTree x₀ y₀ a b d e g j k).clusters) ↔
      ((balHTree x₀ y₀ a b d e g j k).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld) 0 1 2 3 ∨
        (balHTree x₀ y₀ a b d e g j k).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld) 2 3 0 1)) ∧
      ¬ ((balHTree x₀ y₀ a b d e g j k).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld) 0 1 2 3 ∧
        (balHTree x₀ y₀ a b d e g j k).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld) 2 3 0 1)) := by
  bal_cases => bal_eval

theorem bal_sym (lam : ℝ) :
    (balHTree x₀ y₀ a b d e g j (symFour k)).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 2 1 3 =
      if x₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
          y₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3} -
            (x₀ - y₀) then
        (balHTree x₀ y₀ a b d e g j k).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 1 2 3
      else 0 := by
  bal_cases => (simp +decide [balHTree, rootThree, mergeThree, rootFour, mergeFour,
    HTree.weight, balLeafHeight, symFour, ha.le, hb.le, hd.le, he.le, hg.le, *] <;> case_close)

theorem bal_swap (lam : ℝ) :
    (balHTree x₀ y₀ a b d e g j (swapFour k)).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 1 2 3 =
      (balHTree x₀ y₀ a b d e g j k).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 1 2 3 ∧
    (balHTree x₀ y₀ a b d e g j (swapFour k)).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 2 1 3 =
      (balHTree x₀ y₀ a b d e g j k).weight (balLeafHeight x₀ y₀ la lb lc ld) lam 0 3 1 2 := by
  bal_cases => (simp +decide [balHTree, rootThree, mergeThree, rootFour, mergeFour,
    HTree.weight, balLeafHeight, swapFour, ha.le, hb.le, hd.le, he.le, hg.le, *] <;> case_close)

theorem bal_rho (Φ : ℝ → ℝ) :
    (if (balHTree x₀ y₀ a b d e g j (rhoFour k)).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld)
        2 3 0 1 ∧ x₀ ≤ (balHTree x₀ y₀ a b d e g j (rhoFour k)).mrca
          (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
        y₀ ≤ (balHTree x₀ y₀ a b d e g j (rhoFour k)).mrca (balLeafHeight x₀ y₀ la lb lc ld)
          {2, 3} - (x₀ - y₀) then
      Φ ((balHTree x₀ y₀ a b d e g j (rhoFour k)).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} +
        (balHTree x₀ y₀ a b d e g j (rhoFour k)).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3})
      else 0) =
    (if (balHTree x₀ y₀ a b d e g j k).CoalFirst (balLeafHeight x₀ y₀ la lb lc ld)
        0 1 2 3 ∧ x₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca
          (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} ∧
        y₀ ≤ (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld)
          {2, 3} - (x₀ - y₀) then
      Φ ((balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {0, 1} +
        (balHTree x₀ y₀ a b d e g j k).mrca (balLeafHeight x₀ y₀ la lb lc ld) {2, 3})
      else 0) := by
  bal_cases => (simp +decide [balHTree, rootThree, mergeThree, rootFour, mergeFour,
    HTree.CoalFirst, rhoFour, ha.le, hb.le, hd.le, he.le, hg.le, *] <;> case_close)

end Balanced

end Wastral
