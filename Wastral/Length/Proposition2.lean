module

public import Wastral.Length.Moments
public import Wastral.Basic.Analysis.SpecialFunctions.ExpBounds
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Proposition 2: the naive model

Zhang, Mirarab 2022, Proposition 2 ("Weighting by length", "Naive Model"), proved in the
Supplementary Material, pp. 31-35.

The printed statement: for a true quartet species tree `S*` with topology `ab|cd` and input gene
trees generated under the naive model with any multiplier `λ`, with `f` the distance between the
anchors of `S*`, as `f → 0`, given `k = Θ(f^{-2})` gene trees, `Var[X_G] = Θ_f(1)` and
`E[X_G]/sqrt(Var[X_G]) = (1+4λ)/(1+2λ) sqrt(3/2) f + O(f²)`.

The printed constant is false for every `λ > 0` (`prop2_printed_false`). The proof computes
`E[X_G] = e^{-λL} f/(1+2λ) + O(f²)` and `Var[X_G] = 2e^{-2λL}/((1+4λ)(3+4λ)) + O(f)` and concludes
with the constant `sqrt(1 + (4λ+4λ²)/(3(1+2λ)²)) sqrt(3/2) = sqrt((1+4λ)(3+4λ)/2)/(1+2λ)`
(`prop2Const`), which is the correct one (`prop2`). The two agree only at `λ = 0`.

The number `k = Θ(f^{-2})` of gene trees plays no role in the statement about one gene; it is the
regime of Theorem 2. The statements here hold uniformly over the shapes, the root positions and
the terminal lengths (the ratio depends on `λ` and `f` only, the variance on `λ`, `L` and `f`
only).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace Wastral

open QuartetSpeciesTree

/-- The constant of Proposition 2 that the proof computes:
`sqrt(1 + (4λ + 4λ²)/(3(1+2λ)²)) sqrt(3/2)`, equal to `sqrt((1+4λ)(3+4λ)/2)/(1+2λ)`. -/
def prop2Const (lam : ℝ) : ℝ :=
  Real.sqrt (1 + (4 * lam + 4 * lam ^ 2) / (3 * (1 + 2 * lam) ^ 2)) * Real.sqrt (3 / 2)

/-- The constant of Proposition 2 as printed: `(1+4λ)/(1+2λ) sqrt(3/2)`. -/
def prop2PrintedConst (lam : ℝ) : ℝ := (1 + 4 * lam) / (1 + 2 * lam) * Real.sqrt (3 / 2)

/-! ### The moments of `X_G` under the naive model, without their factors in `L` -/

/-- `E[X_G]` under the naive model without its factor `e^{-λL}`:
`(1 - e^{-(1+2λ)f})/(1+2λ)²`. -/
def naiveMeanCore (lam f : ℝ) : ℝ := (1 - exp (-(1 + 2 * lam) * f)) / (1 + 2 * lam) ^ 2

/-- `Var[X_G]` under the naive model without its factor `e^{-2λL}`. -/
def naiveVarCore (lam f : ℝ) : ℝ :=
  (1 - exp (-(1 + 4 * lam) * f)) / (1 + 4 * lam) ^ 2 +
    2 * exp (-(1 + 4 * lam) * f) / ((1 + 4 * lam) * (3 + 4 * lam)) - naiveMeanCore lam f ^ 2

/-- The limit `2/((1+4λ)(3+4λ))` of `naiveVarCore λ f` as `f → 0`. -/
def naiveVarLimit (lam : ℝ) : ℝ := 2 / ((1 + 4 * lam) * (3 + 4 * lam))

/-- `E[X_G] = e^{-λL} naiveMeanCore λ f` under the naive model. -/
theorem naiveMean_eq (lam L f : ℝ) :
    naiveMean lam L f = exp (-lam * L) * naiveMeanCore lam f := by
  unfold naiveMean naiveMeanCore; ring

/-- `Var[X_G] = e^{-2λL} naiveVarCore λ f` under the naive model. -/
theorem naiveSecondMoment_sub_eq (lam L f : ℝ) :
    naiveSecondMoment lam L f - naiveMean lam L f ^ 2 =
      exp (-lam * L) ^ 2 * naiveVarCore lam f := by
  have : exp (-2 * lam * L) = exp (-lam * L) ^ 2 := by rw [← exp_natCast_mul]; ring_nf
  unfold naiveSecondMoment naiveVarCore; rw [naiveMean_eq, this]; ring

/-- The limit of the variance is positive. -/
theorem naiveVarLimit_pos {lam : ℝ} (hlam : 0 ≤ lam) : 0 < naiveVarLimit lam := by
  unfold naiveVarLimit; positivity

/-- `|(1 - e^{-(1+2λ)f})/(1+2λ)² - f/(1+2λ)| ≤ f²/2` for `f ≥ 0`. -/
theorem abs_naiveMeanCore_sub_le {lam f : ℝ} (hlam : 0 ≤ lam) (hf : 0 ≤ f) :
    |naiveMeanCore lam f - 1 / (1 + 2 * lam) * f| ≤ 1 / 2 * f ^ 2 := by
  have ha : 0 < 1 + 2 * lam := by linarith
  have hx : 0 ≤ (1 + 2 * lam) * f := by positivity
  have h1 := one_sub_exp_neg_le ((1 + 2 * lam) * f)
  have h2 := sub_sq_div_two_le_one_sub_exp_neg hx
  have e : -(1 + 2 * lam) * f = -((1 + 2 * lam) * f) := by ring
  unfold naiveMeanCore
  rw [e, abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← sub_eq_neg_add, le_div_iff₀ (by positivity)]
    have h3 : (1 / (1 + 2 * lam) * f - 1 / 2 * f ^ 2) * (1 + 2 * lam) ^ 2 =
        (1 + 2 * lam) * f - ((1 + 2 * lam) * f) ^ 2 / 2 := by field_simp
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have : 0 ≤ 1 / 2 * f ^ 2 * (1 + 2 * lam) ^ 2 := by positivity
    have h3 : 1 / (1 + 2 * lam) * f * (1 + 2 * lam) ^ 2 = (1 + 2 * lam) * f := by
      field_simp
    nlinarith

/-- `naiveMeanCore λ f ≥ 0` for `f ≥ 0`. -/
theorem naiveMeanCore_nonneg {lam f : ℝ} (hlam : 0 ≤ lam) (hf : 0 ≤ f) :
    0 ≤ naiveMeanCore lam f := by
  unfold naiveMeanCore
  have : exp (-(1 + 2 * lam) * f) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have : 0 ≤ 1 - exp (-(1 + 2 * lam) * f) := by linarith
  positivity

/-- `naiveMeanCore λ f ≤ f` for `f ≥ 0`. -/
theorem naiveMeanCore_le {lam f : ℝ} (hlam : 0 ≤ lam) (hf : 0 ≤ f) :
    naiveMeanCore lam f ≤ f := by
  unfold naiveMeanCore
  have ha : 1 ≤ 1 + 2 * lam := by linarith
  have h1 := one_sub_exp_neg_le ((1 + 2 * lam) * f)
  have e : -(1 + 2 * lam) * f = -((1 + 2 * lam) * f) := by ring
  rw [e, div_le_iff₀ (by positivity)]
  have : (1 + 2 * lam) * f ≤ f * (1 + 2 * lam) ^ 2 := by
    have : 0 ≤ (1 + 2 * lam) * (2 * lam) * f := by positivity
    nlinarith
  linarith

/-- `|naiveVarCore λ f - 2/((1+4λ)(3+4λ))| ≤ 3f` for `0 ≤ f ≤ 1`. -/
theorem abs_naiveVarCore_sub_le {lam f : ℝ} (hlam : 0 ≤ lam) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    |naiveVarCore lam f - naiveVarLimit lam| ≤ 3 * f := by
  have hb : 1 ≤ 1 + 4 * lam := by linarith
  have hc : 3 ≤ 3 + 4 * lam := by linarith
  set E := exp (-(1 + 4 * lam) * f) with hE
  have hE1 : 1 - E ≤ (1 + 4 * lam) * f := by
    have := one_sub_exp_neg_le ((1 + 4 * lam) * f); rw [hE]; ring_nf at this ⊢; linarith
  have hE0 : 0 ≤ 1 - E := by
    have : E ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    linarith
  have hm0 := naiveMeanCore_nonneg hlam hf
  have hm1 := naiveMeanCore_le hlam hf
  have hdiff : naiveVarCore lam f - naiveVarLimit lam =
      (1 - E) * (1 / (1 + 4 * lam) ^ 2 - 2 / ((1 + 4 * lam) * (3 + 4 * lam))) -
        naiveMeanCore lam f ^ 2 := by
    unfold naiveVarCore naiveVarLimit; rw [← hE]; field_simp; ring
  rw [hdiff]
  have k1 : 1 / (1 + 4 * lam) ^ 2 ≤ 1 / (1 + 4 * lam) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have k2 : 2 / ((1 + 4 * lam) * (3 + 4 * lam)) ≤ 2 / (3 * (1 + 4 * lam)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have k3 : (1 - E) * (1 / (1 + 4 * lam)) ≤ f := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have k4 : (1 - E) * (2 / (3 * (1 + 4 * lam))) ≤ f := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have k5 : 0 ≤ 1 / (1 + 4 * lam) ^ 2 := by positivity
  have k6 : 0 ≤ 2 / ((1 + 4 * lam) * (3 + 4 * lam)) := by positivity
  have k7 : naiveMeanCore lam f ^ 2 ≤ f := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left k1 hE0, mul_le_mul_of_nonneg_left k2 hE0,
    mul_nonneg hE0 k5, mul_nonneg hE0 k6, sq_nonneg (naiveMeanCore lam f)]

/-- `E[X_G] > 0` under the naive model when `f > 0`. -/
theorem naiveMean_pos {lam L f : ℝ} (hlam : 0 ≤ lam) (hf : 0 < f) : 0 < naiveMean lam L f := by
  unfold naiveMean
  have : exp (-(1 + 2 * lam) * f) < 1 := exp_lt_one_iff.2 (by nlinarith)
  have : 0 < 1 - exp (-(1 + 2 * lam) * f) := by linarith
  positivity

/-- `E[X_G²] > 0` under the naive model. -/
theorem naiveSecondMoment_pos {lam L f : ℝ} (hlam : 0 ≤ lam) (hf : 0 ≤ f) :
    0 < naiveSecondMoment lam L f := by
  unfold naiveSecondMoment
  have : exp (-(1 + 4 * lam) * f) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have : 0 ≤ 1 - exp (-(1 + 4 * lam) * f) := by linarith
  positivity

/-- Under the naive model with `f > 0`, `X_G` is square integrable. -/
theorem memLp_naiveX (S : QuartetSpeciesTree) (hS : S.IsValid) (hf : 0 < S.f) {lam : ℝ}
    (hlam : 0 ≤ lam) : MemLp (S.naiveX lam) 2 sourcesLaw := by
  have hint : Integrable (S.naiveX lam) sourcesLaw := by
    by_contra h
    have := naive_mean S hS hlam
    rw [integral_undef h] at this
    linarith [naiveMean_pos (L := S.L) hlam hf]
  have hsq : Integrable (fun ω => S.naiveX lam ω ^ 2) sourcesLaw := by
    by_contra h
    have := naive_second_moment S hS hlam
    rw [integral_undef h] at this
    linarith [naiveSecondMoment_pos (L := S.L) hlam hf.le]
  exact (memLp_two_iff_integrable_sq hint.1).2 hsq

/-- Under the naive model `E[X_G]/sqrt(Var[X_G])` depends on `λ` and `f` only. -/
theorem standardizedMean_naiveX (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    standardizedMean (S.naiveX lam) sourcesLaw =
      naiveMeanCore lam S.f / sqrt (naiveVarCore lam S.f) := by
  unfold standardizedMean
  rw [naive_mean S hS hlam, naive_variance S hS hlam, naiveSecondMoment_sub_eq, naiveMean_eq,
    sqrt_mul (by positivity), sqrt_sq (exp_pos _).le, mul_div_mul_left _ _ (exp_pos _).ne']

/-- `c(λ) = (1/(1+2λ))/sqrt(2/((1+4λ)(3+4λ)))`. -/
theorem prop2Const_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    prop2Const lam = 1 / (1 + 2 * lam) / sqrt (naiveVarLimit lam) := by
  have ha : 0 < 1 + 2 * lam := by linarith
  have hv := naiveVarLimit_pos hlam
  unfold prop2Const
  rw [← sqrt_mul (by positivity)]
  rw [show 1 / (1 + 2 * lam) = sqrt ((1 / (1 + 2 * lam)) ^ 2) from
    (sqrt_sq (by positivity)).symm, ← sqrt_div' _ hv.le]
  congr 1
  unfold naiveVarLimit
  field_simp
  ring


/-- **Proposition 2** (`prop:2`), corrected. Under the naive model with multiplier `λ ≥ 0`:

* `Var[X_G] = Θ_f(1)`: for every `L ≥ 0` there are constants `0 < c₁ ≤ c₂` such that
  `c₁ ≤ Var[X_G] ≤ c₂` for every species tree with `L(S) = L` and `f` small enough;
* `E[X_G]/sqrt(Var[X_G]) = c(λ) f + O(f²)` as `f → 0`, with
  `c(λ) = sqrt(1 + (4λ+4λ²)/(3(1+2λ)²)) sqrt(3/2)` (`prop2Const`), uniformly over the species
  trees.

The printed constant `(1+4λ)/(1+2λ) sqrt(3/2)` is false for `λ > 0` (`prop2_printed_false`);
`c(λ)` is the value the proof computes (the last display of the proof, p. 35). -/
theorem prop2 {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ L, 0 ≤ L → ∃ c₁ > 0, ∃ c₂ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid →
      S.L = L → 0 < S.f → S.f < f₀ →
        c₁ ≤ variance (S.naiveX lam) sourcesLaw ∧ variance (S.naiveX lam) sourcesLaw ≤ c₂) ∧
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → 0 < S.f → S.f < f₀ →
      |standardizedMean (S.naiveX lam) sourcesLaw - prop2Const lam * S.f| ≤ C * S.f ^ 2 := by
  have hv := naiveVarLimit_pos hlam
  have ha : 0 < 1 + 2 * lam := by linarith
  -- for `0 ≤ f ≤ min 1 (v₀/6)`, `|naiveVarCore λ f - v₀| ≤ 3f ≤ v₀/2`
  have hcore : ∀ f, 0 ≤ f → f < min 1 (naiveVarLimit lam / 6) →
      |naiveVarCore lam f - naiveVarLimit lam| ≤ 3 * f ∧ 3 * f ≤ naiveVarLimit lam / 2 := by
    intro f hf hf₀
    have h1 : f < 1 := hf₀.trans_le (min_le_left _ _)
    have h2 : f < naiveVarLimit lam / 6 := hf₀.trans_le (min_le_right _ _)
    exact ⟨abs_naiveVarCore_sub_le hlam hf h1.le, by linarith⟩
  refine ⟨fun L hL => ?_, ?_⟩
  · refine ⟨exp (-lam * L) ^ 2 * (naiveVarLimit lam / 2), by positivity,
      exp (-lam * L) ^ 2 * (2 * naiveVarLimit lam), by positivity,
      min 1 (naiveVarLimit lam / 6), by positivity, fun S hS hSL hf hf₀ => ?_⟩
    rw [naive_variance S hS hlam, naiveSecondMoment_sub_eq, hSL]
    obtain ⟨h1, h2⟩ := hcore S.f hf.le hf₀
    have h3 := abs_le.1 h1
    have hE : 0 < exp (-lam * L) ^ 2 := by positivity
    constructor
    · exact mul_le_mul_of_nonneg_left (by linarith) hE.le
    · exact mul_le_mul_of_nonneg_left (by linarith) hE.le
  · refine ⟨(1 / 2 + 1 / (1 + 2 * lam) * 3 / naiveVarLimit lam) /
        sqrt (naiveVarLimit lam / 2), by positivity, min 1 (naiveVarLimit lam / 6),
      by positivity, fun S hS hf hf₀ => ?_⟩
    rw [standardizedMean_naiveX S hS hlam, prop2Const_eq hlam]
    obtain ⟨h1, h2⟩ := hcore S.f hf.le hf₀
    exact abs_div_sqrt_sub_le hv (by positivity) hf.le (by norm_num)
      (abs_naiveMeanCore_sub_le hlam hf.le) h1 h2

/-- The corrected constant differs from the printed one for every `λ > 0`, and is larger than the
constant `sqrt(3/2)` of unweighted ASTRAL (equation (16)). -/
theorem prop2Const_lt_printed {lam : ℝ} (hlam : 0 < lam) :
    Real.sqrt (3 / 2) < prop2Const lam ∧ prop2Const lam < prop2PrintedConst lam := by
  have ha : 0 < 1 + 2 * lam := by linarith
  have hs : 0 < Real.sqrt (3 / 2) := by positivity
  unfold prop2Const prop2PrintedConst
  constructor
  · rw [lt_mul_iff_one_lt_left hs, lt_sqrt zero_le_one, one_pow]
    have : 0 < (4 * lam + 4 * lam ^ 2) / (3 * (1 + 2 * lam) ^ 2) := by positivity
    linarith
  · refine mul_lt_mul_of_pos_right ?_ hs
    rw [sqrt_lt' (by positivity), div_pow, lt_div_iff₀ (by positivity)]
    field_simp
    nlinarith

/-- **Proposition 2 as printed is false** (`prop:2`, E1). For every `λ > 0` and every family of
species trees `S f` with internal branch of length `f`, the printed asymptotics
`E[X_G]/sqrt(Var[X_G]) = (1+4λ)/(1+2λ) sqrt(3/2) f + O(f²)` fail as `f → 0⁺`. -/
theorem prop2_printed_false {lam : ℝ} (hlam : 0 < lam) (S : ℝ → QuartetSpeciesTree)
    (hS : ∀ f, 0 < f → (S f).IsValid ∧ (S f).f = f) :
    ¬ ∃ C, ∀ᶠ f in 𝓝[>] 0,
      |standardizedMean ((S f).naiveX lam) sourcesLaw - prop2PrintedConst lam * f| ≤ C * f ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨C', -, f₀, hf₀, h'⟩ := (prop2 hlam.le).2
  set δ := prop2PrintedConst lam - prop2Const lam with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith [(prop2Const_lt_printed hlam).2]
  have hlim : Tendsto (fun f : ℝ => (|C| + |C'|) * f) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun f : ℝ => (|C| + |C'|) * f) (𝓝 0) (𝓝 ((|C| + |C'|) * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ f in 𝓝[>] 0, (|C| + |C'|) * f < δ := hlim.eventually (gt_mem_nhds hδ0)
  have hpos : ∀ᶠ f in 𝓝[>] (0 : ℝ), 0 < f ∧ f < f₀ := Ioo_mem_nhdsGT hf₀
  obtain ⟨f, hCf, hsf, hf0, hff⟩ := (hC.and (hsmall.and hpos)).exists
  obtain ⟨hSv, hSf⟩ := hS f hf0
  have h2 := h' (S f) hSv (by rw [hSf]; exact hf0) (by rw [hSf]; exact hff)
  rw [hSf] at h2
  -- `δ f ≤ (|C| + |C'|) f²`
  have h3 : δ * f ≤ (|C| + |C'|) * f ^ 2 := by
    have : δ * f = |(standardizedMean ((S f).naiveX lam) sourcesLaw - prop2Const lam * f) -
        (standardizedMean ((S f).naiveX lam) sourcesLaw - prop2PrintedConst lam * f)| := by
      rw [hδ, abs_of_nonneg (by nlinarith)]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    have := le_abs_self C
    have := le_abs_self C'
    nlinarith [sq_nonneg f]
  have : δ ≤ (|C| + |C'|) * f := by
    rw [pow_two, ← mul_assoc] at h3
    exact le_of_mul_le_mul_right h3 hf0
  linarith


end Wastral
