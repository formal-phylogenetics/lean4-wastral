module

public import Wastral.Length.Proposition3
public import Wastral.External.BerryEsseen.Statement
public import Wastral.Basic.Probability.IdentDistrib
public import Wastral.Basic.Probability.Moments.Variance

/-!
# Theorem 2: weighting by length needs fewer gene trees

Zhang, Mirarab 2022, Theorem 2 ("Weighting by length"), proved in the Supplementary Material,
pp. 42-43.

The printed statement: under the conditions of Proposition 2 or Proposition 3,
`P(∑_{G∈𝒢} w_G(ab|cd) ≤ ∑_{G∈𝒢} w_G(ac|bd)) ≤ P(∑_{G∈𝒢} δ_G(ab|cd) ≤ ∑_{G∈𝒢} δ_G(ac|bd))`.
The conditions include `f → 0` with `k = Θ(f^{-2})` gene trees, and the proof is asymptotic (the
Berry-Esseen theorem, `External.BerryEsseen.berryEsseen`, with errors `O(f)`), so the statement
read here is: for all `0 < c₁`, `c₂`, for `f` small enough and every `k` with
`c₁/f² ≤ k ≤ c₂/f²`, the inequality holds. Gene trees are independent and identically distributed
(`probLengthWrong`, `probDeltaWrong`: the product law over `Fin k`); the length weights are those
of the input gene tree `G`, whose topology is that of the true gene tree.

* `theorem2_naive`: under the naive model (the conditions of Proposition 2), for every `λ ≥ 0`;
  `theorem2_naive_gap`: for `λ > 0` the difference of the two probabilities is at least a positive
  constant (`length:gap`: the gap is `Θ(1)`).
* `theorem2_variable`, `theorem2_segment`: under the variable-rate model with the `ε` of the proof
  of Proposition 3 (`proofEps`); `theorem2_variable_gap`.
* `theorem2_printed_false`: under the printed conditions of Proposition 3 the theorem fails (the
  counterexample of `prop3_printed_false`): the weighted probability is strictly larger, for all
  small `f` and `1/f² ≤ k ≤ 2/f²`.

The proof's equation (15) has a wrong sign and quotes the constant of Proposition 3 for the naive
model; with the constants of `prop2` and `prop3`, both larger than the `sqrt(3/2)` of equation
(16) when `λ > 0`, the argument goes through (E3).

## Proof

For a gap `Z` bounded by `1` with variance `σ² > 0` (`X_G` or `Y_G`), the Berry-Esseen theorem
gives `|P(∑_{i<k} Z_i ≤ 0) - Φ(-sqrt k E[Z]/σ)| ≤ 60/(σ sqrt k)`
(`abs_measureReal_pi_sum_nonpos_sub_cdf_le`), an error `O(f)` when `k ≥ c₁/f²`. Propositions 2
and 3 and equation (16) give `E[Z]/σ = c f + O(f²)` with `c_X > c_Y = sqrt(3/2)` for `λ > 0`, so on
`c₁/f² ≤ k ≤ c₂/f²` the arguments of `Φ` differ by at least a constant inside a bounded interval,
where `Φ` grows at least at a constant rate (`exists_gap_of_standardizedMean`). For `λ = 0` the
two constants agree and the theorem holds with equality: all lengths of the input gene tree
vanish (almost surely under the variable-rate model, whose rates are nonnegative with mean `0`),
so the length weights are the indicators `δ_G`. `theorem2_printed_false` is the same comparison
the other way; there the variance of `X_G` under the two-point multiplier is at least `1 - q`
times its variance under the naive model with the multiplier `λ/(1 - q)`
(`integral_prod_twoPointMultiplier_ge`), which Proposition 2 bounds below.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Real

namespace Wastral

open QuartetSpeciesTree

universe u

/-! ### The standard normal distribution function -/

open External.BerryEsseen in
/-- The standard normal density decreases with `|x|`: `φ(M) ≤ φ(c)` when `|c| ≤ M`. -/
theorem gaussianPDFReal_le_of_abs_le {c M : ℝ} (h : |c| ≤ M) : φ M ≤ φ c := by
  have hM : c ^ 2 ≤ M ^ 2 := by
    have := abs_le.1 h
    nlinarith
  simp only [φ, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  gcongr

open External.BerryEsseen in
/-- On `[-M, M]` the standard normal distribution function grows at least at the rate `φ(M)`. -/
theorem mul_gaussianPDFReal_le_cdf_sub {x y M : ℝ} (hxy : x ≤ y) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    (y - x) * φ M ≤ cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) x := by
  rcases hxy.lt_or_eq with h | h
  · obtain ⟨c, hc, hderiv⟩ := exists_hasDerivAt_eq_slope Φ φ h continuous_Φ.continuousOn
      (fun t _ => hasDerivAt_Φ t)
    have hcM : |c| ≤ M := abs_le.2 ⟨by linarith [(abs_le.1 hx).1, hc.1],
      by linarith [(abs_le.1 hy).2, hc.2]⟩
    have hyx : 0 < y - x := by linarith
    rw [eq_div_iff hyx.ne'] at hderiv
    calc (y - x) * φ M ≤ (y - x) * φ c :=
          mul_le_mul_of_nonneg_left (gaussianPDFReal_le_of_abs_le hcM) hyx.le
      _ = Φ y - Φ x := by rw [mul_comm]; exact hderiv
  · subst h
    simp

/-! ### The Berry-Esseen theorem for a sample of bounded gaps -/

/-- The Berry-Esseen step of the proof (p. 42): for `Z` bounded by `1` with variance `σ² > 0`,
`|P(∑_{i<k} Z_i ≤ 0) - Φ(-sqrt k E[Z]/σ)| ≤ 60/(σ sqrt k)` for `k` independent copies `Z_i`. -/
theorem abs_measureReal_pi_sum_nonpos_sub_cdf_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : AEMeasurable Z μ)
    (hZb : ∀ᵐ ω ∂μ, |Z ω| ≤ 1) (hσ : 0 < variance Z μ) {k : ℕ} (hk : 0 < k) :
    |(Measure.pi fun _ : Fin k => μ).real {g | ∑ i, Z (g i) ≤ 0} -
        cdf (gaussianReal 0 1) (-(Real.sqrt k * standardizedMean Z μ))| ≤
      60 / (Real.sqrt (variance Z μ) * Real.sqrt k) := by
  set Z' := hZm.mk Z with hZ'def
  have hZ'm : Measurable Z' := hZm.measurable_mk
  have hZZ' : Z =ᵐ[μ] Z' := hZm.ae_eq_mk
  set P := Measure.pi fun _ : Fin k => μ with hP
  have hb' : ∀ᵐ ω ∂μ, |Z' ω| ≤ 1 := by
    filter_upwards [hZb, hZZ'] with ω h1 h2
    rwa [← h2]
  have hvar : variance Z' μ = variance Z μ := (variance_congr hZZ').symm
  have hmean : ∫ ω, Z' ω ∂μ = ∫ ω, Z ω ∂μ := (integral_congr_ae hZZ').symm
  have hσ' : 0 < variance Z' μ := hvar ▸ hσ
  have hstd : standardizedMean Z μ = (∫ ω, Z' ω ∂μ) / Real.sqrt (variance Z' μ) := by
    rw [standardizedMean, hvar, hmean]
  rw [hstd, ← hvar]
  set m := ∫ ω, Z' ω ∂μ with hm
  set σ := Real.sqrt (variance Z' μ) with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.2 hσ'
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
  -- the coordinates of the sample are independent copies of `Z'`
  set X : Fin k → (Fin k → Ω) → ℝ := fun i g => Z' (g i) with hXdef
  have hXm : ∀ i, Measurable (X i) := fun i => hZ'm.comp (measurable_pi_apply i)
  have hind : iIndepFun X P := iIndepFun_pi (X := fun _ => Z') fun _ => hZ'm.aemeasurable
  have hident : ∀ i, IdentDistrib (X i) Z' P μ := fun i =>
    identDistrib_comp_of_measurePreserving (measurePreserving_eval (fun _ => μ) i)
      hZ'm.aemeasurable
  have hZ3 : MemLp Z' 3 μ := MemLp.of_bound hZ'm.aestronglyMeasurable 1 (by simpa using hb')
  have hBE := External.BerryEsseen.berryEsseen hk hXm hind hident hZ3 hσ'
    (-(Real.sqrt k * (m / σ)))
  -- the event `{(S_k - k m)/(σ sqrt k) ≤ -sqrt k m/σ}` is `{S_k ≤ 0}`
  set T : (Fin k → Ω) → ℝ := fun g => (∑ i, X i g - k * m) / (σ * Real.sqrt k) with hT
  have hTm : Measurable T := by
    simp only [hT]
    exact ((Finset.measurable_sum _ fun i _ => hXm i).sub_const _).div_const _
  have hcdf : cdf (P.map T) (-(Real.sqrt k * (m / σ))) = P.real {g | ∑ i, Z' (g i) ≤ 0} := by
    rw [cdf_eq_real, map_measureReal_apply hTm measurableSet_Iic]
    congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, hT, hXdef]
    rw [div_le_iff₀ (mul_pos hσpos hsk)]
    have : -(Real.sqrt k * (m / σ)) * (σ * Real.sqrt k) = -(k * m) := by
      calc -(Real.sqrt k * (m / σ)) * (σ * Real.sqrt k)
          = -((Real.sqrt k * Real.sqrt k) * m * (σ / σ)) := by ring
        _ = -(k * m) := by rw [Real.mul_self_sqrt hkpos.le, div_self hσpos.ne']; ring
    rw [this]
    constructor <;> intro h <;> linarith
  -- the third absolute central moment is at most `2σ²`
  have hmabs : |m| ≤ 1 := by
    calc |m| ≤ ∫ ω, |Z' ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, (1 : ℝ) ∂μ :=
          integral_mono_ae (hZ3.integrable (by norm_num)).abs (integrable_const 1) hb'
      _ = 1 := by simp
  have hthird : ∫ ω, |Z' ω - m| ^ 3 ∂μ ≤ 2 * variance Z' μ := by
    rw [variance_eq_integral hZ'm.aemeasurable, ← integral_const_mul]
    apply integral_mono_ae
    · apply Integrable.of_bound (C := 8) (by fun_prop)
      filter_upwards [hb'] with ω hω
      have h2 : |Z' ω - m| ≤ 2 := (abs_sub _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_pow, abs_abs]
      calc |Z' ω - m| ^ 3 ≤ 2 ^ 3 := by gcongr
        _ = 8 := by norm_num
    · exact ((hZ3.mono_exponent (by norm_num)).sub (memLp_const m)).integrable_sq.const_mul 2
    · filter_upwards [hb'] with ω hω
      have h2 : |Z' ω - m| ≤ 2 := (abs_sub _ _).trans (by linarith)
      have : |Z' ω - m| ^ 3 = |Z' ω - m| * (Z' ω - m) ^ 2 := by
        rw [pow_succ, mul_comm, sq_abs]
      rw [this]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hrhs : 30 * (∫ y, |Z' y - ∫ y', Z' y' ∂μ| ^ 3 ∂μ) /
        (Real.sqrt (variance Z' μ) ^ 3 * Real.sqrt k) ≤ 60 / (σ * Real.sqrt k) := by
    have hσ2 : σ ^ 2 = variance Z' μ := Real.sq_sqrt hσ'.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← hσ2] at hthird
    calc 30 * (∫ y, |Z' y - m| ^ 3 ∂μ) * (σ * Real.sqrt k)
        ≤ 30 * (2 * σ ^ 2) * (σ * Real.sqrt k) := by gcongr
      _ = 60 * (σ ^ 3 * Real.sqrt k) := by ring
  have hae : P.real {g | ∑ i, Z' (g i) ≤ 0} = P.real {g | ∑ i, Z (g i) ≤ 0} := by
    apply measureReal_congr
    have : ∀ᵐ g ∂P, ∀ i, Z (g i) = Z' (g i) :=
      ae_all_iff.2 fun i => (measurePreserving_eval (fun _ => μ) i).quasiMeasurePreserving.ae hZZ'
    filter_upwards [this] with g hg
    simp only [hg]
  rw [← hae, ← hcdf]
  exact hBE.trans hrhs

/-! ### The comparison of the two normal approximations -/

open External.BerryEsseen in
/-- The comparison that ends the proof (p. 43): probabilities within `60/(σ sqrt k)` of
`Φ(-sqrt k r)`, with `r_V ≥ a f - C f²`, `r_U ≤ b f + C f²` and `b < a`, satisfy
`P_V + δ ≤ P_U` for `f` small and `c₁/f² ≤ k ≤ c₂/f²`. -/
theorem exists_gap_of_standardizedMean {a b C sU sV c₁ c₂ : ℝ} (hba : b < a) (hC : 0 ≤ C)
    (hsU : 0 < sU) (hsV : 0 < sV) (hc₁ : 0 < c₁) :
    ∃ δ > 0, ∃ f₀ > 0, ∀ f : ℝ, 0 < f → f < f₀ → ∀ k : ℕ, c₁ / f ^ 2 ≤ k →
      (k : ℝ) ≤ c₂ / f ^ 2 →
      ∀ rU rV PU PV σU σV : ℝ, sU ≤ σU → sV ≤ σV → rU ≤ b * f + C * f ^ 2 →
        a * f - C * f ^ 2 ≤ rV →
        |PU - cdf (gaussianReal 0 1) (-(Real.sqrt k * rU))| ≤ 60 / (σU * Real.sqrt k) →
        |PV - cdf (gaussianReal 0 1) (-(Real.sqrt k * rV))| ≤ 60 / (σV * Real.sqrt k) →
        PV + δ ≤ PU := by
  have hab : 0 < a - b := sub_pos.2 hba
  set M := Real.sqrt c₂ * (|a| + |b| + (a - b)) with hM
  have hφM : 0 < φ M := gaussianPDFReal_pos 0 1 M one_ne_zero
  have hsc₁ : 0 < Real.sqrt c₁ := Real.sqrt_pos.2 hc₁
  set g₀ := Real.sqrt c₁ * (a - b) / 2 * φ M with hg₀
  have hg₀pos : 0 < g₀ := by positivity
  set E := 60 * (1 / sU + 1 / sV) / Real.sqrt c₁ with hE
  have hEnn : 0 ≤ E := by positivity
  refine ⟨g₀ / 2, by positivity, min ((a - b) / (4 * (C + 1))) (g₀ / (2 * E + 1)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro f hf hf₀ k hk₁ hk₂ rU rV PU PV σU σV hσU hσV hrU hrV hPU hPV
  have hf₁ : f < (a - b) / (4 * (C + 1)) := lt_of_lt_of_le hf₀ (min_le_left _ _)
  have hf₂ : f < g₀ / (2 * E + 1) := lt_of_lt_of_le hf₀ (min_le_right _ _)
  have hf2 : 0 < f ^ 2 := by positivity
  have hkf₁ : c₁ ≤ k * f ^ 2 := (div_le_iff₀ hf2).1 hk₁
  have hkf₂ : k * f ^ 2 ≤ c₂ := (le_div_iff₀ hf2).1 hk₂
  have hkpos : (0 : ℝ) < k := by
    have : 0 < c₁ / f ^ 2 := div_pos hc₁ hf2
    linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hkpos
  -- `t = sqrt k f` stays in `[sqrt c₁, sqrt c₂]`
  set t := Real.sqrt k * f with ht
  have htpos : 0 < t := by positivity
  have htsq : t ^ 2 = k * f ^ 2 := by rw [ht, mul_pow, Real.sq_sqrt hkpos.le]
  have ht₁ : Real.sqrt c₁ ≤ t := by
    rw [show t = Real.sqrt (t ^ 2) from (Real.sqrt_sq htpos.le).symm, htsq]
    exact Real.sqrt_le_sqrt hkf₁
  have ht₂ : t ≤ Real.sqrt c₂ := by
    rw [show t = Real.sqrt (t ^ 2) from (Real.sqrt_sq htpos.le).symm, htsq]
    exact Real.sqrt_le_sqrt hkf₂
  have hCf : C * f ≤ (a - b) / 4 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C + 1))] at hf₁
    nlinarith
  have hCf0 : 0 ≤ C * f := mul_nonneg hC hf.le
  -- the arguments of `Φ`
  set xU := -(t * (b + C * f)) with hxU
  set xV := -(t * (a - C * f)) with hxV
  have hU : xU ≤ -(Real.sqrt k * rU) := by
    have h1 : Real.sqrt k * rU ≤ Real.sqrt k * (b * f + C * f ^ 2) :=
      mul_le_mul_of_nonneg_left hrU hsk.le
    have h2 : Real.sqrt k * (b * f + C * f ^ 2) = t * (b + C * f) := by rw [ht]; ring
    linarith
  have hV : -(Real.sqrt k * rV) ≤ xV := by
    have h1 : Real.sqrt k * (a * f - C * f ^ 2) ≤ Real.sqrt k * rV :=
      mul_le_mul_of_nonneg_left hrV hsk.le
    have h2 : Real.sqrt k * (a * f - C * f ^ 2) = t * (a - C * f) := by rw [ht]; ring
    linarith
  have hgap : Real.sqrt c₁ * (a - b) / 2 ≤ xU - xV := by
    have h1 : xU - xV = t * (a - b - 2 * (C * f)) := by rw [hxU, hxV]; ring
    rw [h1]
    have h2 : (a - b) / 2 ≤ a - b - 2 * (C * f) := by linarith
    calc Real.sqrt c₁ * (a - b) / 2 = Real.sqrt c₁ * ((a - b) / 2) := by ring
      _ ≤ t * (a - b - 2 * (C * f)) := mul_le_mul ht₁ h2 (by positivity) htpos.le
  have hsc₂ : 0 ≤ Real.sqrt c₂ := Real.sqrt_nonneg _
  have hxUM : |xU| ≤ M := by
    rw [hxU, abs_neg, abs_mul, abs_of_pos htpos]
    have h1 : |b + C * f| ≤ |b| + (a - b) / 4 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg hCf0]; linarith)
    calc t * |b + C * f| ≤ Real.sqrt c₂ * (|b| + (a - b) / 4) :=
          mul_le_mul ht₂ h1 (abs_nonneg _) hsc₂
      _ ≤ M := by
          rw [hM]
          apply mul_le_mul_of_nonneg_left _ hsc₂
          have := abs_nonneg a
          linarith
  have hxVM : |xV| ≤ M := by
    rw [hxV, abs_neg, abs_mul, abs_of_pos htpos]
    have h1 : |a - C * f| ≤ |a| + (a - b) / 4 :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg hCf0]; linarith)
    calc t * |a - C * f| ≤ Real.sqrt c₂ * (|a| + (a - b) / 4) :=
          mul_le_mul ht₂ h1 (abs_nonneg _) hsc₂
      _ ≤ M := by
          rw [hM]
          apply mul_le_mul_of_nonneg_left _ hsc₂
          have := abs_nonneg b
          linarith
  have hxUV : xV ≤ xU := by
    have : 0 ≤ Real.sqrt c₁ * (a - b) / 2 := by positivity
    linarith
  -- `Φ(xU) - Φ(xV) ≥ g₀`
  have hΦ := mul_gaussianPDFReal_le_cdf_sub hxUV hxVM hxUM
  have hΦU : cdf (gaussianReal 0 1) xU ≤ cdf (gaussianReal 0 1) (-(Real.sqrt k * rU)) :=
    monotone_cdf _ hU
  have hΦV : cdf (gaussianReal 0 1) (-(Real.sqrt k * rV)) ≤ cdf (gaussianReal 0 1) xV :=
    monotone_cdf _ hV
  have hgφ : g₀ ≤ (xU - xV) * φ M := by
    rw [hg₀]; exact mul_le_mul_of_nonneg_right hgap hφM.le
  -- the errors are at most `E f < g₀/2`
  have herr : ∀ {s σ : ℝ}, 0 < s → s ≤ σ →
      60 / (σ * Real.sqrt k) ≤ 60 * f / (s * Real.sqrt c₁) := by
    intro s σ hs hsσ
    calc 60 / (σ * Real.sqrt k) ≤ 60 / (s * Real.sqrt k) := by gcongr
      _ ≤ 60 * f / (s * Real.sqrt c₁) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : Real.sqrt c₁ ≤ f * Real.sqrt k := by rw [mul_comm]; exact ht₁
          nlinarith
  have heU := herr hsU hσU
  have heV := herr hsV hσV
  have hEf : 60 * f / (sU * Real.sqrt c₁) + 60 * f / (sV * Real.sqrt c₁) = E * f := by
    rw [hE]; ring
  have hEf2 : E * f < g₀ / 2 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * E + 1)] at hf₂
    have : f * (2 * E + 1) = 2 * (E * f) + f := by ring
    linarith
  have h1 := (abs_le.1 hPU).1
  have h2 := (abs_le.1 hPV).2
  linarith

/-! ### The gaps are bounded -/

/-- `δ_G(s)` is `0` or `1`. -/
theorem delta_nonneg_le_one (G : GeneTreeData (Fin 4)) (s : Phylogenetics.QuartetTree (Fin 4)) :
    0 ≤ G.delta s ∧ G.delta s ≤ 1 := by
  unfold GeneTreeData.delta
  split_ifs <;> norm_num

/-- On a gene tree with nonnegative lengths, the length weights lie in `[0, 1]`. -/
theorem weightLength_nonneg_le_one (G : GeneTreeData (Fin 4)) (h : ∀ C ∈ G.edges, 0 ≤ G.len C)
    (s : Phylogenetics.QuartetTree (Fin 4)) :
    0 ≤ G.weightLength s ∧ G.weightLength s ≤ 1 := by
  have hc : 0 ≤ G.cherryLength s :=
    Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun C hC => h C (Finset.mem_filter.1 hC).1
  have he : Real.exp (-G.cherryLength s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  obtain ⟨h0, h1⟩ := delta_nonneg_le_one G s
  unfold GeneTreeData.weightLength
  exact ⟨by positivity, by nlinarith [Real.exp_pos (-G.cherryLength s)]⟩

/-- On a gene tree with nonnegative lengths, `|X_G| ≤ 1`. -/
theorem abs_lengthGap_le_one (G : GeneTreeData (Fin 4)) (h : ∀ C ∈ G.edges, 0 ≤ G.len C) :
    |lengthGap G| ≤ 1 := by
  obtain ⟨h0, h1⟩ := weightLength_nonneg_le_one G h quartetABCD
  obtain ⟨h2, h3⟩ := weightLength_nonneg_le_one G h quartetACBD
  unfold lengthGap
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `|Y_G| ≤ 1`. -/
theorem abs_deltaGap_le_one (G : GeneTreeData (Fin 4)) : |deltaGap G| ≤ 1 := by
  obtain ⟨h0, h1⟩ := delta_nonneg_le_one G quartetABCD
  obtain ⟨h2, h3⟩ := delta_nonneg_le_one G quartetACBD
  unfold deltaGap
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- On a gene tree whose lengths are all `0`, `X_G = Y_G`. -/
theorem lengthGap_eq_deltaGap_of_len_eq_zero (G : GeneTreeData (Fin 4))
    (h : ∀ C, G.len C = 0) : lengthGap G = deltaGap G := by
  have hc : ∀ s, G.cherryLength s = 0 := fun s =>
    Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun C _ => h C
  simp [lengthGap, deltaGap, GeneTreeData.weightLength, hc]

/-- Under the naive model with `λ ≥ 0`, `|X_G| ≤ 1` almost surely. -/
theorem ae_abs_naiveX_le_one (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) : ∀ᵐ ω ∂sourcesLaw, |S.naiveX lam ω| ≤ 1 := by
  filter_upwards [(geneTree_isValid S hS).2] with ω hω
  exact abs_lengthGap_le_one _ fun C hC => mul_nonneg hlam (hω.len_nonneg C hC)

/-- Under the variable-rate model with nonnegative rates, `|X_G| ≤ 1` almost surely. -/
theorem ae_abs_variableX_le_one (S : QuartetSpeciesTree) (hS : S.IsValid) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] {ρ : Ω' → RateField}
    (hρ : ∀ᵐ ω ∂ν, ∀ D h, 0 ≤ ρ ω D h) :
    ∀ᵐ p ∂(sourcesLaw.prod ν), |S.variableX ρ p| ≤ 1 := by
  have h1 : ∀ᵐ p ∂(sourcesLaw.prod ν), (S.geneTree p.1).toGeneTreeData.IsValid :=
    Measure.quasiMeasurePreserving_fst.ae (geneTree_isValid S hS).2
  have h2 : ∀ᵐ p ∂(sourcesLaw.prod ν), ∀ D h, 0 ≤ ρ p.2 D h :=
    Measure.quasiMeasurePreserving_snd.ae hρ
  filter_upwards [h1, h2] with p hp1 hp2
  refine abs_lengthGap_le_one _ fun C hC => ?_
  have hl := hp1.len_nonneg C hC
  simp only [TimedTree.toGeneTreeData, sub_nonneg] at hl
  exact intervalIntegral.integral_nonneg hl fun u _ => hp2 _ _

/-! ### Samples of independent genes -/

/-- `probLengthWrong` is the probability that the sum of the gaps `X_G` of the sample is
nonpositive. -/
theorem probLengthWrong_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : Ω → GeneTreeData (Fin 4)) (k : ℕ) :
    probLengthWrong μ G k =
      (Measure.pi fun _ : Fin k => μ).real {g | ∑ i, lengthGap (G (g i)) ≤ 0} := by
  unfold probLengthWrong
  congr 1
  ext g
  simp [lengthGap, Finset.sum_sub_distrib]

/-- `probDeltaWrong` is the probability that the sum of the gaps `Y_G` of the sample is
nonpositive. -/
theorem probDeltaWrong_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : Ω → GeneTreeData (Fin 4)) (k : ℕ) :
    probDeltaWrong μ G k =
      (Measure.pi fun _ : Fin k => μ).real {g | ∑ i, deltaGap (G (g i)) ≤ 0} := by
  unfold probDeltaWrong
  congr 1
  ext g
  simp [deltaGap, Finset.sum_sub_distrib]

/-- The probability that the sum over a sample is nonpositive depends on the summand only up to
almost sure equality. -/
theorem measureReal_pi_sum_nonpos_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F₁ F₂ : Ω → ℝ} (h : F₁ =ᵐ[μ] F₂) (k : ℕ) :
    (Measure.pi fun _ : Fin k => μ).real {g | ∑ i, F₁ (g i) ≤ 0} =
      (Measure.pi fun _ : Fin k => μ).real {g | ∑ i, F₂ (g i) ≤ 0} := by
  apply measureReal_congr
  have : ∀ᵐ g ∂(Measure.pi fun _ : Fin k => μ), ∀ i, F₁ (g i) = F₂ (g i) :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ => μ) i).quasiMeasurePreserving.ae h
  filter_upwards [this] with g hg
  simp only [hg]

/-- A random variable with positive standardized mean is integrable. -/
theorem integrable_of_standardizedMean_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (h : 0 < standardizedMean X μ) : Integrable X μ := by
  apply Integrable.of_integral_ne_zero
  intro h0
  simp [standardizedMean, h0] at h

/-! ### Rates of mean zero -/

/-- Rates of mean `0` vanish almost everywhere along every branch, almost surely. -/
theorem IsRateLaw.ae_ae_eq_zero {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {ρ : Ω' → RateField} {ε : ℝ} (hρ : IsRateLaw ν ρ 0 ε) :
    ∀ᵐ ω ∂ν, ∀ D, ∀ᵐ h, ρ ω D h = 0 := by
  rw [ae_all_iff]
  intro D
  have hpt : ∀ h, ∀ᵐ ω ∂ν, ρ ω D h = 0 := by
    intro h
    have hint : Integrable (fun ω => ρ ω D h) ν := (hρ.memLp D h).integrable one_le_two
    have hnn : 0 ≤ᵐ[ν] fun ω => ρ ω D h := hρ.nonneg.mono fun ω hω => hω D h
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 (hρ.mean D h)
  have hmeas : MeasurableSet {x : ℝ × Ω' | ρ x.2 D x.1 = 0} :=
    ((hρ.measurable D).comp measurable_swap) (measurableSet_singleton 0)
  exact (Measure.ae_ae_comm hmeas).1 (ae_of_all _ hpt)

/-- A rate field that vanishes almost everywhere on every branch gives SU lengths `0`. -/
theorem suLength_eq_zero (S : QuartetSpeciesTree) {r : RateField} (hr : ∀ D, ∀ᵐ h, r D h = 0)
    (T : TimedTree (Fin 4)) (C : Finset (Fin 4)) : S.suLength r T C = 0 := by
  unfold suLength
  have : ∀ᵐ h, ∀ D, r D h = 0 := ae_all_iff.2 hr
  apply intervalIntegral.integral_zero_ae
  filter_upwards [this] with h hh _
  exact hh _

/-! ### The moments of `Y_G` -/

/-- `Y_G` is integrable for `f > 0` (its mean `1 - e^{-f}` is not `0`). -/
theorem integrable_topoY (S : QuartetSpeciesTree) (hS : S.IsValid) (hf : 0 < S.f) :
    Integrable S.topoY sourcesLaw := by
  apply Integrable.of_integral_ne_zero
  rw [topoY_mean S hS]
  have : Real.exp (-S.f) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

/-- `Var[Y_G] = (5/3) e^{-f} - e^{-2f} ≥ 1/3` for `f < 1/2`. -/
theorem variance_topoY_ge (S : QuartetSpeciesTree) (hS : S.IsValid) (hf : 0 < S.f)
    (hf' : S.f < 1 / 2) : 1 / 3 ≤ variance S.topoY sourcesLaw := by
  rw [topoY_variance S hS]
  have hu1 : Real.exp (-S.f) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hu2 : 1 / 2 ≤ Real.exp (-S.f) := by
    have := Real.add_one_le_exp (-S.f)
    linarith
  have h2 : Real.exp (-2 * S.f) = Real.exp (-S.f) * Real.exp (-S.f) := by
    rw [← Real.exp_add]; ring_nf
  rw [h2]
  nlinarith

/-- Under the variable-rate model, `Y_G` depends on the coalescent only: it has the law of `Y_G`
under `sourcesLaw`. -/
theorem identDistrib_topoY_fst (S : QuartetSpeciesTree) (hS : S.IsValid) (hf : 0 < S.f)
    {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν] :
    IdentDistrib (fun p : Sources × Ω' => S.topoY p.1) S.topoY (sourcesLaw.prod ν) sourcesLaw :=
  identDistrib_comp_of_measurePreserving measurePreserving_fst
    (integrable_topoY S hS hf).aemeasurable

/-! ### The two-point multiplier -/

/-- Under the two-point multiplier, the expectation of a nonnegative function is at least
`1 - q` times its expectation at the multiplier `λ/(1 - q)`. -/
theorem integral_prod_twoPointMultiplier_ge {lam ε : ℝ} {F : Sources × ℝ → ℝ}
    (hF0 : ∀ p, 0 ≤ F p) (hFi : Integrable F (sourcesLaw.prod (twoPointMultiplier lam ε))) :
    (1 - twoPointQ lam ε).toNNReal • ∫ ω, F (ω, lam / (1 - twoPointQ lam ε)) ∂sourcesLaw ≤
      ∫ p, F p ∂(sourcesLaw.prod (twoPointMultiplier lam ε)) := by
  set b := (1 - twoPointQ lam ε).toNNReal
  set M := lam / (1 - twoPointQ lam ε)
  have hle : b • sourcesLaw.map (fun ω => (ω, M)) ≤
      sourcesLaw.prod (twoPointMultiplier lam ε) := by
    rw [twoPointMultiplier, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
      Measure.prod_dirac, Measure.prod_dirac]
    exact Measure.le_add_left le_rfl
  calc b • ∫ ω, F (ω, M) ∂sourcesLaw = ∫ p, F p ∂(b • sourcesLaw.map (fun ω => (ω, M))) := by
        rw [integral_smul_nnreal_measure, (measurableEmbedding_prod_mk_right M).integral_map]
    _ ≤ _ := integral_mono_measure hle (ae_of_all _ hF0) hFi

/-! ### Theorem 2 -/

/-- **Theorem 2** (`thm:2`, `length:gap`) under the naive model, the gap: for `λ > 0` and
`0 < c₁ ≤ c₂`, the probability that weighting by length fails to rank `ab|cd` above `ac|bd` is
smaller than for unweighted ASTRAL by at least a constant `δ > 0`, for `f` small enough and
`c₁/f² ≤ k ≤ c₂/f²` (the proof's `Φ(-sqrt(3/2) f sqrt k) - Φ(-c f sqrt k) = Θ(1)`). -/
theorem theorem2_naive_gap {lam L c₁ c₂ : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) :
    ∃ δ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
        probLengthWrong sourcesLaw (S.naiveGeneTree lam) k + δ ≤
          probDeltaWrong sourcesLaw (S.naiveGeneTree lam) k := by
  -- the argument does not use `c₁ ≤ c₂` (when `c₂ < c₁`, no `k` qualifies)
  have _ : c₁ ≤ c₂ := hc₂
  obtain ⟨hvar, CX, hCX, fX, hfX, hX⟩ := prop2 hlam.le
  obtain ⟨v₁, hv₁, _, _, fV, hfV, hvarX⟩ := hvar L hL
  obtain ⟨CY, hCY, fY, hfY, hY⟩ := topoY_standardizedMean
  have hcmp := (prop2Const_lt_printed hlam).1
  have hc0 : 0 < prop2Const lam := lt_trans (Real.sqrt_pos.2 (by norm_num)) hcmp
  obtain ⟨δ, hδ, f₁, hf₁, hgap⟩ := exists_gap_of_standardizedMean (c₂ := c₂) hcmp
    (le_max_of_le_left hCX.le : 0 ≤ max CX CY) (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 3))
    (Real.sqrt_pos.2 hv₁) hc₁
  refine ⟨δ, hδ, min (min (min fX fV) (min fY f₁)) (min (1 / 2) (prop2Const lam / (2 * CX))),
    by positivity, ?_⟩
  intro S hS hSL hf hf₀ k hk₁ hk₂
  simp only [lt_min_iff] at hf₀
  obtain ⟨⟨⟨hfX', hfV'⟩, hfY', hf₁'⟩, hf12, hfc⟩ := hf₀
  have hkpos : 0 < k := by
    have : (0 : ℝ) < k := lt_of_lt_of_le (div_pos hc₁ (by positivity)) hk₁
    exact_mod_cast this
  have hf2 : 0 ≤ S.f ^ 2 := sq_nonneg _
  -- the unweighted gap `Y_G`, equations (16) and (18)
  have hYv := variance_topoY_ge S hS hf hf12
  have hBY := abs_measureReal_pi_sum_nonpos_sub_cdf_le (integrable_topoY S hS hf).aemeasurable
    (ae_of_all _ fun ω => abs_deltaGap_le_one _) (by linarith) hkpos
  have hrY : standardizedMean S.topoY sourcesLaw ≤
      Real.sqrt (3 / 2) * S.f + max CX CY * S.f ^ 2 := by
    have := (abs_le.1 (hY S hS hf hfY')).2
    have := mul_le_mul_of_nonneg_right (le_max_right CX CY) hf2
    linarith
  -- the length gap `X_G`, Proposition 2 and equation (17)
  have hrX : prop2Const lam * S.f - max CX CY * S.f ^ 2 ≤
      standardizedMean (S.naiveX lam) sourcesLaw := by
    have := (abs_le.1 (hX S hS hf hfX')).1
    have := mul_le_mul_of_nonneg_right (le_max_left CX CY) hf2
    linarith
  have hXpos : 0 < standardizedMean (S.naiveX lam) sourcesLaw := by
    have h1 := (abs_le.1 (hX S hS hf hfX')).1
    rw [lt_div_iff₀ (by positivity)] at hfc
    have h2 : CX * S.f ^ 2 < prop2Const lam / 2 * S.f := by
      have := mul_lt_mul_of_pos_right hfc hf
      nlinarith
    nlinarith
  have hXv := (hvarX S hS hSL hf hfV').1
  have hBX := abs_measureReal_pi_sum_nonpos_sub_cdf_le
    (integrable_of_standardizedMean_pos hXpos).aemeasurable (ae_abs_naiveX_le_one S hS hlam.le)
    (by linarith) hkpos
  rw [probLengthWrong_eq, probDeltaWrong_eq]
  exact hgap S.f hf hf₁' k hk₁ hk₂ _ _ _ _ _ _ (Real.sqrt_le_sqrt hYv) (Real.sqrt_le_sqrt hXv)
    hrY hrX hBY hBX

/-- **Theorem 2** (`thm:2`) under the conditions of Proposition 2 (the naive model with multiplier
`λ ≥ 0`). For every `c₁ > 0` and `c₂`, there is `f₀ > 0` such that for every species tree with
`L(S) = L` and `0 < f < f₀`, and every number `k` of independent gene trees with
`c₁/f² ≤ k ≤ c₂/f²`, `P(∑ w_G(ab|cd) ≤ ∑ w_G(ac|bd)) ≤ P(∑ δ_G(ab|cd) ≤ ∑ δ_G(ac|bd))`. -/
theorem theorem2_naive {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
        probLengthWrong sourcesLaw (S.naiveGeneTree lam) k ≤
          probDeltaWrong sourcesLaw (S.naiveGeneTree lam) k := by
  rcases hlam.eq_or_lt with h0 | hpos
  · -- `λ = 0`: the length weights are the indicators `δ_G`
    subst h0
    refine ⟨1, one_pos, fun S _ _ _ _ k _ _ => le_of_eq ?_⟩
    have hgap : ∀ ω, lengthGap (S.naiveGeneTree 0 ω) = deltaGap (S.naiveGeneTree 0 ω) :=
      fun ω => lengthGap_eq_deltaGap_of_len_eq_zero _ fun _ => zero_mul _
    rw [probLengthWrong_eq, probDeltaWrong_eq]
    simp only [hgap]
  · by_cases hc : c₁ ≤ c₂
    · obtain ⟨δ, hδ, f₀, hf₀, h⟩ := theorem2_naive_gap hpos hL hc₁ hc
      exact ⟨f₀, hf₀, fun S hS hSL hf hf' k hk₁ hk₂ => by
        linarith [h S hS hSL hf hf' k hk₁ hk₂]⟩
    · refine ⟨1, one_pos, fun S _ _ hf _ k hk₁ hk₂ => absurd ?_ hc⟩
      exact (div_le_div_iff_of_pos_right (by positivity)).1 (hk₁.trans hk₂)

/-- **Theorem 2** (`thm:2`, `length:gap`) under the conditions of Proposition 3 with the proof's
`ε`, the gap: for `λ > 0` and `0 < c₁ ≤ c₂`, the difference of the two probabilities is at least a
constant `δ > 0`, for `f` small enough, uniformly over the laws of the rates. -/
theorem theorem2_variable_gap {lam L c₁ c₂ : ℝ} (hlam : 0 < lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁)
    (hc₂ : c₁ ≤ c₂) :
    ∃ δ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → RateField), IsRateLaw ν ρ lam (proofEps lam L) →
        ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
          probLengthWrong (sourcesLaw.prod ν) (S.variableGeneTree ρ) k + δ ≤
            probDeltaWrong (sourcesLaw.prod ν) (S.variableGeneTree ρ) k := by
  -- the argument does not use `c₁ ≤ c₂` (when `c₂ < c₁`, no `k` qualifies)
  have _ : c₁ ≤ c₂ := hc₂
  obtain ⟨⟨v₁, hv₁, _, _, fV, hfV, hvarX⟩, CX, hCX, fX, hfX, hX⟩ := prop3.{u} hlam.le hL
  obtain ⟨CY, hCY, fY, hfY, hY⟩ := topoY_standardizedMean
  have hcmp := (prop3Const_bounds hlam).1
  have hc0 : 0 < prop3Const lam := lt_trans (Real.sqrt_pos.2 (by norm_num)) hcmp
  obtain ⟨δ, hδ, f₁, hf₁, hgap⟩ := exists_gap_of_standardizedMean (c₂ := c₂) hcmp
    (le_max_of_le_left hCX.le : 0 ≤ max CX CY) (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 3))
    (Real.sqrt_pos.2 hv₁) hc₁
  refine ⟨δ, hδ, min (min (min fX fV) (min fY f₁)) (min (1 / 2) (prop3Const lam / (2 * CX))),
    by positivity, ?_⟩
  intro S hS hSL hf hf₀ Ω' _ ν _ ρ hρ k hk₁ hk₂
  simp only [lt_min_iff] at hf₀
  obtain ⟨⟨⟨hfX', hfV'⟩, hfY', hf₁'⟩, hf12, hfc⟩ := hf₀
  have hkpos : 0 < k := by
    have : (0 : ℝ) < k := lt_of_lt_of_le (div_pos hc₁ (by positivity)) hk₁
    exact_mod_cast this
  have hf2 : 0 ≤ S.f ^ 2 := sq_nonneg _
  -- the unweighted gap `Y_G` depends on the coalescent only
  have hid := identDistrib_topoY_fst S hS hf ν
  have hvY : variance (fun p : Sources × Ω' => S.topoY p.1) (sourcesLaw.prod ν) =
      variance S.topoY sourcesLaw := hid.variance_eq
  have hsY : standardizedMean (fun p : Sources × Ω' => S.topoY p.1) (sourcesLaw.prod ν) =
      standardizedMean S.topoY sourcesLaw := by
    simp only [standardizedMean, hvY, hid.integral_eq]
  have hYv := variance_topoY_ge S hS hf hf12
  have hBY := abs_measureReal_pi_sum_nonpos_sub_cdf_le hid.aemeasurable_fst
    (ae_of_all _ fun p => abs_deltaGap_le_one (S.geneTree p.1).toGeneTreeData)
    (by rw [hvY]; linarith) hkpos
  rw [hvY, hsY] at hBY
  have hrY : standardizedMean S.topoY sourcesLaw ≤
      Real.sqrt (3 / 2) * S.f + max CX CY * S.f ^ 2 := by
    have := (abs_le.1 (hY S hS hf hfY')).2
    have := mul_le_mul_of_nonneg_right (le_max_right CX CY) hf2
    linarith
  -- the length gap `X_G`, Proposition 3
  have hrX0 := hX S hS hSL hf hfX' Ω' ν ρ hρ
  have hrX : prop3Const lam * S.f - max CX CY * S.f ^ 2 ≤
      standardizedMean (S.variableX ρ) (sourcesLaw.prod ν) := by
    have := mul_le_mul_of_nonneg_right (le_max_left CX CY) hf2
    linarith
  have hXpos : 0 < standardizedMean (S.variableX ρ) (sourcesLaw.prod ν) := by
    rw [lt_div_iff₀ (by positivity)] at hfc
    have h2 : CX * S.f ^ 2 < prop3Const lam / 2 * S.f := by
      have := mul_lt_mul_of_pos_right hfc hf
      nlinarith
    nlinarith
  have hXv := (hvarX S hS hSL hf hfV' Ω' ν ρ hρ).1
  have hBX := abs_measureReal_pi_sum_nonpos_sub_cdf_le
    (integrable_of_standardizedMean_pos hXpos).aemeasurable (ae_abs_variableX_le_one S hS hρ.nonneg)
    (by linarith) hkpos
  rw [probLengthWrong_eq, probDeltaWrong_eq]
  exact hgap S.f hf hf₁' k hk₁ hk₂ _ _ _ _ _ _ (Real.sqrt_le_sqrt hYv) (Real.sqrt_le_sqrt hXv)
    hrY hrX hBY hBX

/-- **Theorem 2** (`thm:2`) under the conditions of Proposition 3, with the proof's `ε`
(`proofEps`): the variable-rate model with any random rate field whose multipliers have mean
`λ ≥ 0` and variance at most `ε²`, drawn independently for each gene. The printed `ε` makes the
theorem false (`theorem2_printed_false`). -/
theorem theorem2_variable {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → RateField), IsRateLaw ν ρ lam (proofEps lam L) →
        ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
          probLengthWrong (sourcesLaw.prod ν) (S.variableGeneTree ρ) k ≤
            probDeltaWrong (sourcesLaw.prod ν) (S.variableGeneTree ρ) k := by
  rcases hlam.eq_or_lt with h0 | hpos
  · -- `λ = 0`: the rates vanish almost surely, and the length weights are the indicators `δ_G`
    subst h0
    refine ⟨1, one_pos, fun S _ _ _ _ Ω' _ ν _ ρ hρ k _ _ => le_of_eq ?_⟩
    rw [probLengthWrong_eq, probDeltaWrong_eq]
    refine measureReal_pi_sum_nonpos_congr (F₁ := fun p => lengthGap (S.variableGeneTree ρ p))
      (F₂ := fun p => deltaGap (S.variableGeneTree ρ p)) ?_ k
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hρ.ae_ae_eq_zero] with p hp
    exact lengthGap_eq_deltaGap_of_len_eq_zero _ fun C => suLength_eq_zero S hp _ C
  · by_cases hc : c₁ ≤ c₂
    · obtain ⟨δ, hδ, f₀, hf₀, h⟩ := theorem2_variable_gap.{u} hpos hL hc₁ hc
      exact ⟨f₀, hf₀, fun S hS hSL hf hf' Ω' _ ν _ ρ hρ k hk₁ hk₂ => by
        linarith [h S hS hSL hf hf' Ω' ν ρ hρ k hk₁ hk₂]⟩
    · refine ⟨1, one_pos, fun S _ _ hf _ Ω' _ ν _ ρ _ k hk₁ hk₂ => absurd ?_ hc⟩
      exact (div_le_div_iff_of_pos_right (by positivity)).1 (hk₁.trans hk₂)

/-- **Theorem 2** (`thm:2`) for the paper's segment model, with the proof's `ε`: the multipliers
`Λ D n` of the segments (the branches cut at the heights `cuts D`) jointly drawn from any law under
which each has mean `λ ≥ 0` and variance at most `ε²`. -/
theorem theorem2_segment {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type u) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (cuts : Finset (Fin 4) → Finset ℝ) (Λ : Ω' → Finset (Fin 4) → ℕ → ℝ),
        IsSegmentLaw ν Λ lam (proofEps lam L) →
        ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
          probLengthWrong (sourcesLaw.prod ν)
              (S.variableGeneTree fun ω => segmentRate cuts (Λ ω)) k ≤
            probDeltaWrong (sourcesLaw.prod ν)
              (S.variableGeneTree fun ω => segmentRate cuts (Λ ω)) k := by
  obtain ⟨f₀, hf₀, h⟩ := theorem2_variable.{u} (c₂ := c₂) hlam hL hc₁
  exact ⟨f₀, hf₀, fun S hS hSL hf hf' Ω' _ ν _ cuts Λ hΛ k hk₁ hk₂ =>
    h S hS hSL hf hf' Ω' ν (fun ω => segmentRate cuts (Λ ω)) (hΛ.isRateLaw cuts) k hk₁ hk₂⟩

/-- **Theorem 2 under the printed conditions of Proposition 3 is false** (`thm:2`, E3). With
`λ = 1`, `L = 10`, the printed `ε` and the two-point global multiplier of
`prop3_printed_false` (which satisfies the printed hypotheses), for every species tree with
`L = 10` and `f` small enough and every `k` with `1/f² ≤ k ≤ 2/f²`, weighting by length fails to
rank `ab|cd` above `ac|bd` with a strictly larger probability than unweighted ASTRAL:
`P(∑ δ_G(ab|cd) ≤ ∑ δ_G(ac|bd)) < P(∑ w_G(ab|cd) ≤ ∑ w_G(ac|bd))`. -/
theorem theorem2_printed_false :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = 10 → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, 1 / S.f ^ 2 ≤ k → (k : ℝ) ≤ 2 / S.f ^ 2 →
        probDeltaWrong (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))))
            (S.variableGeneTree globalRate) k <
          probLengthWrong (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))))
            (S.variableGeneTree globalRate) k := by
  set ε := Real.sqrt (printedEpsSq 1 10) with hε
  set ν := twoPointMultiplier 1 ε with hν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPointMultiplier one_pos ε
  set q := twoPointQ 1 ε with hq
  set M := 1 / (1 - q) with hM
  have hq1 : 0 < 1 - q := by
    have : 0 ≤ ε ^ 2 := sq_nonneg ε
    rw [hq, twoPointQ, sub_pos, div_lt_one (by positivity)]
    linarith
  have hM0 : 0 ≤ M := by positivity
  -- the two-point multiplier satisfies the printed hypotheses of Proposition 3
  have hrate : IsRateLaw ν globalRate 1 ε := prop3_printed_false.1.isRateLaw fun _ => ∅
  obtain ⟨fC, hfC, hC⟩ := prop3_counterexample
  -- the variance of `X_G` under the naive model with the multiplier `M`
  obtain ⟨hvarM, CM, hCM, fM, hfM, hratM⟩ := prop2 hM0
  obtain ⟨w₁, hw₁, _, _, fW, hfW, hvarW⟩ := hvarM 10 (by norm_num)
  have hcM : 0 < prop2Const M := by unfold prop2Const; positivity
  obtain ⟨CY, hCY, fY, hfY, hY⟩ := topoY_standardizedMean
  have hba : (1 : ℝ) / 4 < Real.sqrt (3 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  obtain ⟨δ, hδ, f₁, hf₁, hgap⟩ := exists_gap_of_standardizedMean (c₁ := 1) (c₂ := 2) hba
    hCY.le (Real.sqrt_pos.2 (mul_pos hq1 hw₁)) (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 3))
    one_pos
  refine ⟨min (min (min fC fW) (min fY f₁)) (min (1 / 2) (min fM (prop2Const M / (2 * CM)))),
    by positivity, ?_⟩
  intro S hS hSL hf hf₀ k hk₁ hk₂
  simp only [lt_min_iff] at hf₀
  obtain ⟨⟨⟨hfC', hfW'⟩, hfY', hf₁'⟩, hf12, hfM', hfc⟩ := hf₀
  have hkpos : 0 < k := by
    have : (0 : ℝ) < k := lt_of_lt_of_le (div_pos one_pos (by positivity)) hk₁
    exact_mod_cast this
  have hf2 : 0 ≤ S.f ^ 2 := sq_nonneg _
  -- the unweighted gap `Y_G`
  have hid := identDistrib_topoY_fst S hS hf ν
  have hvY : variance (fun p : Sources × ℝ => S.topoY p.1) (sourcesLaw.prod ν) =
      variance S.topoY sourcesLaw := hid.variance_eq
  have hsY : standardizedMean (fun p : Sources × ℝ => S.topoY p.1) (sourcesLaw.prod ν) =
      standardizedMean S.topoY sourcesLaw := by
    simp only [standardizedMean, hvY, hid.integral_eq]
  have hYv := variance_topoY_ge S hS hf hf12
  have hBY := abs_measureReal_pi_sum_nonpos_sub_cdf_le hid.aemeasurable_fst
    (ae_of_all _ fun p => abs_deltaGap_le_one (S.geneTree p.1).toGeneTreeData)
    (by rw [hvY]; linarith) hkpos
  rw [hvY, hsY] at hBY
  have hrY : Real.sqrt (3 / 2) * S.f - CY * S.f ^ 2 ≤ standardizedMean S.topoY sourcesLaw := by
    have := (abs_le.1 (hY S hS hf hfY')).1
    linarith
  -- the length gap `X_G` under the two-point multiplier
  have hrX : standardizedMean (S.variableX globalRate) (sourcesLaw.prod ν) ≤
      1 / 4 * S.f + CY * S.f ^ 2 := by
    have := hC S hS hSL hf hfC'
    have : 0 ≤ CY * S.f ^ 2 := mul_nonneg hCY.le hf2
    linarith
  have hXi : Integrable (S.variableX globalRate) (sourcesLaw.prod ν) := by
    apply Integrable.of_integral_ne_zero
    have hmean := prop3_mean_ge S hS (by norm_num : (0 : ℝ) ≤ 1) hrate
    have h1 : 0 < 1 - Real.exp (-(1 + 2 * 1) * S.f) := by
      have := Real.exp_lt_one_iff.2 (by nlinarith : -(1 + 2 * (1 : ℝ)) * S.f < 0)
      linarith
    have hnm : 0 < naiveMean 1 S.L S.f :=
      div_pos (mul_pos (Real.exp_pos _) h1) (by positivity)
    linarith
  have hXb := ae_abs_variableX_le_one S hS hrate.nonneg
  -- `Var[X_G] ≥ (1 - q) Var_naive[X_G]` at the multiplier `M`
  have hNpos : 0 < standardizedMean (S.naiveX M) sourcesLaw := by
    have h1 := (abs_le.1 (hratM S hS hf hfM')).1
    rw [lt_div_iff₀ (by positivity)] at hfc
    have h2 : CM * S.f ^ 2 < prop2Const M / 2 * S.f := by
      have := mul_lt_mul_of_pos_right hfc hf
      nlinarith
    nlinarith
  have hNi := integrable_of_standardizedMean_pos hNpos
  have hvar : (1 - q) * w₁ ≤ variance (S.variableX globalRate) (sourcesLaw.prod ν) := by
    set m := ∫ p, S.variableX globalRate p ∂(sourcesLaw.prod ν)
    have hX2 : MemLp (S.variableX globalRate) 2 (sourcesLaw.prod ν) :=
      MemLp.of_bound hXi.aestronglyMeasurable 1 (by simpa using hXb)
    rw [variance_eq_integral hXi.aemeasurable]
    have hle : (1 - q).toNNReal • ∫ ω, (S.variableX globalRate (ω, M) - m) ^ 2 ∂sourcesLaw ≤
        ∫ p, (S.variableX globalRate p - m) ^ 2 ∂(sourcesLaw.prod ν) :=
      integral_prod_twoPointMultiplier_ge (fun p => sq_nonneg _)
        (hX2.sub (memLp_const m)).integrable_sq
    have hid : ∀ ω, S.variableX globalRate (ω, M) = S.naiveX M ω := fun ω => by
      have := S.variableGeneTree_const M (ω, M)
      simp only [variableX, naiveX]
      rw [← this]
      rfl
    simp only [hid] at hle
    have hw := (hvarW S hS hSL hf hfW').1
    have hv := variance_le_integral_sub_sq hNi.aestronglyMeasurable m
    rw [NNReal.smul_def, Real.coe_toNNReal _ hq1.le, smul_eq_mul] at hle
    calc (1 - q) * w₁ ≤ (1 - q) * ∫ ω, (S.naiveX M ω - m) ^ 2 ∂sourcesLaw :=
          mul_le_mul_of_nonneg_left (hw.trans hv) hq1.le
      _ ≤ _ := hle
  have hBX := abs_measureReal_pi_sum_nonpos_sub_cdf_le hXi.aemeasurable hXb
    (lt_of_lt_of_le (mul_pos hq1 hw₁) hvar) hkpos
  rw [probLengthWrong_eq, probDeltaWrong_eq]
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (hgap S.f hf hf₁' k hk₁ hk₂ _ _ _ _ _ _
    (Real.sqrt_le_sqrt hvar) (Real.sqrt_le_sqrt hYv) hrX hrY hBX hBY)

end Wastral
