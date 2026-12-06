module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Measurability of interval integrals with measurable bounds

`(x, y) ↦ ∫ h in a x..b x, g y h` is measurable when `a`, `b` and `g` are.
-/

@[expose] public section

open MeasureTheory Set

/-- An interval integral of a jointly measurable function between measurable bounds depends
measurably on the parameters. -/
theorem measurable_intervalIntegral_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) {g : β → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun p : α × β => ∫ h in a p.1..b p.1, g p.2 h := by
  have key : ∀ {c d : α → ℝ}, Measurable c → Measurable d →
      Measurable fun p : α × β => ∫ h in Ioc (c p.1) (d p.1), g p.2 h := by
    intro c d hc hd
    have hF : Measurable fun q : (α × β) × ℝ =>
        if c q.1.1 < q.2 ∧ q.2 ≤ d q.1.1 then g q.1.2 q.2 else 0 := by
      refine Measurable.ite ?_ (hg.comp ((measurable_snd.comp measurable_fst).prodMk
        measurable_snd)) measurable_const
      exact (measurableSet_lt (hc.comp (by fun_prop)) measurable_snd).inter
        (measurableSet_le measurable_snd (hd.comp (by fun_prop)))
    have := (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    convert this using 2 with p
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext h
    simp [Set.indicator, Set.mem_Ioc]
  exact (key ha hb).sub (key hb ha)
