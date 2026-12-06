module

public import Wastral.Defs
public import Wastral.Challenge.Bridge
public import Wastral.Score.Defs
public import Wastral.Support.Model
public import Wastral.Support.Theorem1
public import Wastral.Support.Consistency
public import Wastral.Length.Coalescent
public import Wastral.Length.Model
public import Wastral.Length.Moments
public import Wastral.Length.Proposition2
public import Wastral.Length.Proposition3
public import Wastral.Length.Theorem2

/-! # wASTRAL (Zhang, Mirarab 2022): the proofs of the statements of record

Restates each theorem of `Wastral.Challenge` word for word, in the namespace `WastralChallenge`,
and proves it from the library's corresponding theorem (formalize-math-paper, Phase 6), through the
agreement of the Challenge's definitions with those of the library (`Wastral.Challenge.Bridge`). It
is the entry point of the library's results on weighting.

* `prop1_unweighted`, `prop1_weighted`, `prop1_weighted_false`: `Wastral.prop1_unweighted`,
  `Wastral.prop1_weighted`, `Wastral.prop1_weighted_false` (`Wastral.Support.Model`).
* `theorem1`: `Wastral.theorem1` (`Wastral.Support.Theorem1`).
* `theorem1_four_taxa`: `Wastral.theorem1_four_taxa` (`Wastral.Support.Consistency`), which states
  the optimality of the species tree `01|23` for the score of each sample. On four taxa every binary
  tree displays one of the three quartet trees, so `01|23` is an optimum when its total weight is
  the largest, and its total weight is strictly the largest when it is the unique optimum.
* `quartet_probabilities`: `Wastral.QuartetSpeciesTree.prob_displays_abcd`, `prob_displays_acbd`,
  `prob_displays_adbc` (`Wastral.Length.Coalescent`).
* `prop2`, `prop2_printed_false`: `Wastral.prop2`, `Wastral.prop2_printed_false`
  (`Wastral.Length.Proposition2`).
* `prop3`, `prop3_printed_false`: `Wastral.prop3`, `Wastral.prop3_printed_false`
  (`Wastral.Length.Proposition3`). The library states the hypothesis of the counterexample for the
  paper's segment multipliers (`IsSegmentLaw`); `IsSegmentLaw.isRateLaw` gives the rate field of a
  single multiplier shared by all the segments (`globalRate`), which is the Challenge's
  `fun m _ _ => m`.
* `theorem2_naive`, `theorem2_variable`, `theorem2_printed_false`: `Wastral.theorem2_naive`,
  `Wastral.theorem2_variable`, `Wastral.theorem2_printed_false` (`Wastral.Length.Theorem2`).
-/

@[expose] public noncomputable section

namespace WastralChallenge

open Finset MeasureTheory ProbabilityTheory Filter Topology

/-! ### Weighting by support -/

/-- **Proposition 1, unweighted.** For each alternative topology `j`,
`E[δ_G(ab|cd) - δ_G(j)] ≥ θ ᾱ - (2/3)(1 - ᾱ) β`. -/
theorem prop1_unweighted {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0)
    {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) {j : Fin 3}
    (hj : j ≠ 0) :
    θ * (∫ α, α ∂μ) - 2 / 3 * (1 - ∫ α, α ∂μ) * β ≤
      ∫ x, (deltaEst 0 x - deltaEst j x) ∂supportModel μ θ p := by
  rw [deltaEst_sub_eq, supportModel_eq]
  exact Wastral.prop1_unweighted hμ hθ ((isBiasBounded_iff p β).1 hp) hj

/-- **Proposition 1, weighted** (bias at most `1`). For each alternative topology `j`,
`E[w_G(ab|cd) - w_G(j)] ≥ (1/9) θ (3 + 2β)(ᾱ² + σ²) + (2/9)(3 - β) θ ᾱ - (4/9)(1 - ᾱ) β`. -/
theorem prop1_weighted {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0)
    {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ} (hp : IsBiasBounded p β) (hβ : β ≤ 1)
    {j : Fin 3} (hj : j ≠ 0) :
    1 / 9 * θ * (3 + 2 * β) * ((∫ α, α ∂μ) ^ 2 + variance id μ) +
        2 / 9 * (3 - β) * θ * (∫ α, α ∂μ) - 4 / 9 * (1 - ∫ α, α ∂μ) * β ≤
      ∫ x, (weightEst p 0 x - weightEst p j x) ∂supportModel μ θ p := by
  rw [weightEst_sub_eq, supportModel_eq]
  exact Wastral.prop1_weighted hμ hθ ((isBiasBounded_iff p β).1 hp) hβ hj

/-- **Proposition 1, weighted, is false for a bias `β ∈ (1, 2]`.** With the quality `0` and the
bias vector `(0, (1 + β)/3, (2 - β)/3)`, whose bias is `β`, the expected gap is below the bound. -/
theorem prop1_weighted_false {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hβ : 1 < β) (hβ2 : β ≤ 2) :
    IsBiasBounded ![0, (1 + β) / 3, (2 - β) / 3] β ∧
      ∫ x, (weightEst ![0, (1 + β) / 3, (2 - β) / 3] 0 x -
            weightEst ![0, (1 + β) / 3, (2 - β) / 3] 1 x)
          ∂supportModel (Measure.dirac 0) θ ![0, (1 + β) / 3, (2 - β) / 3] <
        1 / 9 * θ * (3 + 2 * β) * ((∫ α, α ∂(Measure.dirac (0 : ℝ))) ^ 2 +
            variance id (Measure.dirac (0 : ℝ))) +
          2 / 9 * (3 - β) * θ * (∫ α, α ∂(Measure.dirac (0 : ℝ))) -
          4 / 9 * (1 - ∫ α, α ∂(Measure.dirac (0 : ℝ))) * β := by
  obtain ⟨hp, hlt⟩ := Wastral.prop1_weighted_false hθ hβ hβ2
  refine ⟨(isBiasBounded_iff _ β).2 hp, ?_⟩
  rw [weightEst_sub_eq, supportModel_eq]
  exact hlt

/-- **Theorem 1.** For a nonempty set `ι` of quartets, `D' ⊊ D`: the reverse inclusion fails, and
some parameters guarantee wASTRAL-s a nonnegative gap on every quartet but not unweighted
ASTRAL. -/
theorem theorem1 (ι : Type*) [Nonempty ι] : Dprime ι ⊂ D ι := by
  rw [Dprime_eq, D_eq]
  exact Wastral.theorem1 ι

/-- **Theorem 1 on four taxa.** Independent genes with the law of the MSC+Error+Support model at
`θ = 1/4`, a quality law on `[0, 1]` of mean `1/2` and the worst-case bias `2/5`: the probability
that the species topology `ab|cd` has the largest unweighted score after `k` genes tends to `0`,
and the probability that it has the strictly largest support-weighted score tends to `1`. -/
theorem theorem1_four_taxa {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hmean : ∫ α, α ∂μ = 1 / 2)
    {g : ℕ → Ω → ℝ × Fin 3 × Fin 3} (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g P)
    (hlaw : ∀ i, P.map (g i) = supportModel μ (1 / 4) (worstP (2 / 5))) :
    Tendsto (fun k => P {ω | ∀ j, ∑ i ∈ range k, deltaEst j (g i ω) ≤
        ∑ i ∈ range k, deltaEst 0 (g i ω)}) atTop (𝓝 0) ∧
      Tendsto (fun k => P {ω | ∀ j ≠ 0, ∑ i ∈ range k, weightEst (worstP (2 / 5)) j (g i ω) <
        ∑ i ∈ range k, weightEst (worstP (2 / 5)) 0 (g i ω)}) atTop (𝓝 1) := by
  obtain ⟨h1, h2⟩ := Wastral.theorem1_four_taxa hμ hmean hg hind hlaw
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun k => measure_mono fun ω hω => ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds
      (fun k => measure_mono fun ω hω => ?_) fun _ => prob_le_one⟩
  · refine isWQCOptimal_speciesTree4 fun j => ?_
    rw [sampleScore_quartet4, sampleScore_quartet4]
    exact hω j
  · intro j hj
    have hlt := lt_of_isUniqueOptimum_speciesTree4 hω hj
    rw [sampleScore_quartet4, sampleScore_quartet4] at hlt
    simpa only [weightEst_eq, worstP_eq] using hlt

/-! ### Weighting by length -/

/-- **The coalescent construction gives the multispecies coalescent's quartet probabilities.**
For a valid species tree with internal branch `f > 0`, the true gene tree displays `ab|cd` with
probability `1 - (2/3) e^{-f}` and each of `ac|bd`, `ad|bc` with probability `(1/3) e^{-f}`. -/
theorem quartet_probabilities (S : QuartetSpeciesTree) (hS : S.IsValid) (hf : 0 < S.f) :
    sourcesLaw.real {ω | (S.geneTree ω).tree.Displays {0, 1} {2, 3}} =
        1 - 2 / 3 * Real.exp (-S.f) ∧
      sourcesLaw.real {ω | (S.geneTree ω).tree.Displays {0, 2} {1, 3}} =
        1 / 3 * Real.exp (-S.f) ∧
      sourcesLaw.real {ω | (S.geneTree ω).tree.Displays {0, 3} {1, 2}} =
        1 / 3 * Real.exp (-S.f) := by
  -- `0 < f` is not needed: the library's probabilities hold for `f = 0` too
  have _ := hf
  have hv := (QuartetSpeciesTree.isValid_iff S).1 hS
  have hG : ∀ ω, (S.toLib.geneTree ω).toGeneTreeData.tree = (S.geneTree ω).tree.toGeneTree :=
    fun ω => by rw [← QuartetSpeciesTree.geneTree_toLib]; rfl
  have h1 : {ω | (S.geneTree ω).tree.Displays {0, 1} {2, 3}} =
      {ω | (S.toLib.geneTree ω).toGeneTreeData.Displays Wastral.quartetABCD} :=
    Set.ext fun ω => RootedTree.displays_abcd (hG ω)
  have h2 : {ω | (S.geneTree ω).tree.Displays {0, 2} {1, 3}} =
      {ω | (S.toLib.geneTree ω).toGeneTreeData.Displays Wastral.quartetACBD} :=
    Set.ext fun ω => RootedTree.displays_acbd (hG ω)
  have h3 : {ω | (S.geneTree ω).tree.Displays {0, 3} {1, 2}} =
      {ω | (S.toLib.geneTree ω).toGeneTreeData.Displays Wastral.quartetADBC} :=
    Set.ext fun ω => RootedTree.displays_adbc (hG ω)
  rw [h1, h2, h3, sourcesLaw_eq, QuartetSpeciesTree.f_eq]
  exact ⟨Wastral.QuartetSpeciesTree.prob_displays_abcd S.toLib hv,
    Wastral.QuartetSpeciesTree.prob_displays_acbd S.toLib hv,
    Wastral.QuartetSpeciesTree.prob_displays_adbc S.toLib hv⟩

/-- **Proposition 2**, corrected. Under the naive model with multiplier `λ ≥ 0`: for each `L ≥ 0`
the variance of `X_G` is bounded above and below by positive constants for the species trees with
`L(S) = L` and `f` small enough, and `E[X_G]/sqrt(Var[X_G]) = c(λ) f + O(f²)` uniformly. -/
theorem prop2 {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ L, 0 ≤ L → ∃ c₁ > 0, ∃ c₂ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid →
      S.L = L → 0 < S.f → S.f < f₀ →
        c₁ ≤ variance (S.naiveX lam) sourcesLaw ∧ variance (S.naiveX lam) sourcesLaw ≤ c₂) ∧
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → 0 < S.f → S.f < f₀ →
      |standardizedMean (S.naiveX lam) sourcesLaw - prop2Const lam * S.f| ≤ C * S.f ^ 2 := by
  obtain ⟨h1, C, hC, f₀, hf₀, h2⟩ := Wastral.prop2 hlam
  refine ⟨fun L hL => ?_, C, hC, f₀, hf₀, fun S hS hf hf₀' => ?_⟩
  · obtain ⟨c₁, hc₁, c₂, hc₂, f₁, hf₁, h⟩ := h1 L hL
    refine ⟨c₁, hc₁, c₂, hc₂, f₁, hf₁, fun S hS hSL hf hf₁' => ?_⟩
    rw [QuartetSpeciesTree.naiveX_eq, sourcesLaw_eq]
    rw [QuartetSpeciesTree.f_eq] at hf hf₁'
    rw [QuartetSpeciesTree.L_eq] at hSL
    exact h S.toLib ((QuartetSpeciesTree.isValid_iff S).1 hS) hSL hf hf₁'
  · rw [QuartetSpeciesTree.naiveX_eq, sourcesLaw_eq, standardizedMean_eq, prop2Const_eq,
      QuartetSpeciesTree.f_eq]
    rw [QuartetSpeciesTree.f_eq] at hf hf₀'
    exact h2 S.toLib ((QuartetSpeciesTree.isValid_iff S).1 hS) hf hf₀'

/-- **Proposition 2 as printed is false.** For every `λ > 0` and every family of species trees
`S f` with internal branch `f`, the printed asymptotics
`E[X_G]/sqrt(Var[X_G]) = (1 + 4λ)/(1 + 2λ) sqrt(3/2) f + O(f²)` fail as `f → 0⁺`. -/
theorem prop2_printed_false {lam : ℝ} (hlam : 0 < lam) (S : ℝ → QuartetSpeciesTree)
    (hS : ∀ f, 0 < f → (S f).IsValid ∧ (S f).f = f) :
    ¬ ∃ C, ∀ᶠ f in 𝓝[>] 0,
      |standardizedMean ((S f).naiveX lam) sourcesLaw - prop2PrintedConst lam * f| ≤
        C * f ^ 2 := by
  have h := Wastral.prop2_printed_false hlam (fun f => (S f).toLib) fun f hf =>
    ⟨(QuartetSpeciesTree.isValid_iff _).1 (hS f hf).1,
      (QuartetSpeciesTree.f_eq _).symm.trans (hS f hf).2⟩
  simpa only [QuartetSpeciesTree.naiveX_eq, sourcesLaw_eq, standardizedMean_eq,
    prop2PrintedConst_eq] using h

/-- **Proposition 3**, with the `ε` of the paper's proof. Under the variable-rate model, for rate
laws with mean `λ ≥ 0` and variances at most `ε² = proofEps λ L ^ 2`: the variance of `X_G` is
bounded above and below by positive constants, and
`E[X_G]/sqrt(Var[X_G]) ≥ sqrt(3/2)(1 - 4λ²/(1 + 4λ)²)^{-1/2} f + O(f²)`, uniformly over the species
trees with `L(S) = L` and over the rate laws. -/
theorem prop3 {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) :
    (∃ c₁ > 0, ∃ c₂ > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f →
      S.f < f₀ → ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ), IsRateLaw ν ρ lam (proofEps lam L) →
          c₁ ≤ variance (S.variableX ρ) (sourcesLaw.prod ν) ∧
            variance (S.variableX ρ) (sourcesLaw.prod ν) ≤ c₂) ∧
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ), IsRateLaw ν ρ lam (proofEps lam L) →
          prop3Const lam * S.f - C * S.f ^ 2 ≤
            standardizedMean (S.variableX ρ) (sourcesLaw.prod ν) := by
  obtain ⟨⟨c₁, hc₁, c₂, hc₂, f₀, hf₀, h1⟩, C, hC, f₁, hf₁, h2⟩ := Wastral.prop3.{0} hlam hL
  refine ⟨⟨c₁, hc₁, c₂, hc₂, f₀, hf₀, fun S hS hSL hf hf₀' Ω' _ ν _ ρ hρ => ?_⟩, C, hC, f₁, hf₁,
    fun S hS hSL hf hf₁' Ω' _ ν _ ρ hρ => ?_⟩
  · rw [QuartetSpeciesTree.variableX_eq, sourcesLaw_eq]
    rw [QuartetSpeciesTree.f_eq] at hf hf₀'
    rw [QuartetSpeciesTree.L_eq] at hSL
    exact h1 S.toLib ((QuartetSpeciesTree.isValid_iff S).1 hS) hSL hf hf₀' Ω' ν ρ
      ((isRateLaw_iff ν ρ lam _).1 hρ)
  · rw [QuartetSpeciesTree.variableX_eq, sourcesLaw_eq, standardizedMean_eq, prop3Const_eq,
      QuartetSpeciesTree.f_eq]
    rw [QuartetSpeciesTree.f_eq] at hf hf₁'
    rw [QuartetSpeciesTree.L_eq] at hSL
    exact h2 S.toLib ((QuartetSpeciesTree.isValid_iff S).1 hS) hSL hf hf₁' Ω' ν ρ
      ((isRateLaw_iff ν ρ lam _).1 hρ)

/-- **Proposition 3 as printed is false.** Take `λ = 1`, `L = 10` and the printed bound
`ε² = printedEpsSq 1 10`. One multiplier shared by all branches, with the two-point law
`twoPointMultiplier 1 ε`, satisfies the printed hypotheses, and for every family of species trees
`S f` with internal branch `f` and `L = 10` the printed conclusion fails as `f → 0⁺`. -/
theorem prop3_printed_false :
    IsRateLaw (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))) (fun m _ _ => m) 1
        (Real.sqrt (printedEpsSq 1 10)) ∧
    ∀ S : ℝ → QuartetSpeciesTree, (∀ f, 0 < f → (S f).IsValid ∧ (S f).f = f ∧ (S f).L = 10) →
      ¬ ∃ C, ∀ᶠ f in 𝓝[>] 0, prop3Const 1 * f - C * f ^ 2 ≤
        standardizedMean ((S f).variableX fun m _ _ => m)
          (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10)))) := by
  obtain ⟨h1, h2⟩ := Wastral.prop3_printed_false
  refine ⟨?_, fun S hS => ?_⟩
  · have hrate : Wastral.IsRateLaw (Wastral.twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10)))
        Wastral.globalRate 1 (Real.sqrt (printedEpsSq 1 10)) := h1.isRateLaw fun _ => ∅
    rw [globalRate_eq] at hrate
    exact (isRateLaw_iff _ _ _ _).2 hrate
  · have h := h2 (fun f => (S f).toLib) fun f hf =>
      ⟨(QuartetSpeciesTree.isValid_iff _).1 (hS f hf).1,
        (QuartetSpeciesTree.f_eq _).symm.trans (hS f hf).2.1,
        (QuartetSpeciesTree.L_eq _).symm.trans (hS f hf).2.2⟩
    rw [globalRate_eq] at h
    simpa only [QuartetSpeciesTree.variableX_eq, sourcesLaw_eq, standardizedMean_eq,
      prop3Const_eq, twoPointMultiplier_eq, printedEpsSq_eq] using h

/-- **Theorem 2** under the naive model. For `λ ≥ 0`, `L ≥ 0` and `0 < c₁`, there is `f₀ > 0` such
that for every valid species tree with `L(S) = L` and `0 < f < f₀`, and every number of genes `k`
with `c₁/f² ≤ k ≤ c₂/f²`, `P(∑ w_G(ab|cd) ≤ ∑ w_G(ac|bd)) ≤ P(∑ δ_G(ab|cd) ≤ ∑ δ_G(ac|bd))`. -/
theorem theorem2_naive {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
        probLengthWrong sourcesLaw (fun ω => (S.geneTree ω).tree)
            (fun ω C => lam * (S.geneTree ω).branchLength C) k ≤
          probDeltaWrong sourcesLaw (fun ω => (S.geneTree ω).tree) k := by
  obtain ⟨f₀, hf₀, h⟩ := Wastral.theorem2_naive (c₂ := c₂) hlam hL hc₁
  refine ⟨f₀, hf₀, fun S hS hSL hf hf₀' k hk₁ hk₂ => ?_⟩
  rw [probLengthWrong_eq,
    probDeltaWrong_eq sourcesLaw _ fun ω C => lam * (S.geneTree ω).branchLength C]
  simp only [QuartetSpeciesTree.naiveGeneTree_eq]
  rw [QuartetSpeciesTree.f_eq] at hf hf₀' hk₁ hk₂
  rw [QuartetSpeciesTree.L_eq] at hSL
  exact h S.toLib ((QuartetSpeciesTree.isValid_iff S).1 hS) hSL hf hf₀' k hk₁ hk₂

/-- **Theorem 2** under the variable-rate model, with the `ε` of the paper's proof of
Proposition 3. -/
theorem theorem2_variable {lam L c₁ c₂ : ℝ} (hlam : 0 ≤ lam) (hL : 0 ≤ L) (hc₁ : 0 < c₁) :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = L → 0 < S.f → S.f < f₀ →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') [IsProbabilityMeasure ν]
        (ρ : Ω' → Finset (Fin 4) → ℝ → ℝ), IsRateLaw ν ρ lam (proofEps lam L) →
        ∀ k : ℕ, c₁ / S.f ^ 2 ≤ k → (k : ℝ) ≤ c₂ / S.f ^ 2 →
          probLengthWrong (sourcesLaw.prod ν) (fun p => (S.geneTree p.1).tree)
              (fun p => S.suLength (ρ p.2) (S.geneTree p.1)) k ≤
            probDeltaWrong (sourcesLaw.prod ν) (fun p => (S.geneTree p.1).tree) k := by
  obtain ⟨f₀, hf₀, h⟩ := Wastral.theorem2_variable.{0} (c₂ := c₂) hlam hL hc₁
  refine ⟨f₀, hf₀, fun S hS hSL hf hf₀' Ω' _ ν _ ρ hρ k hk₁ hk₂ => ?_⟩
  rw [probLengthWrong_eq,
    probDeltaWrong_eq (sourcesLaw.prod ν) _ fun p => S.suLength (ρ p.2) (S.geneTree p.1)]
  simp only [QuartetSpeciesTree.variableGeneTree_eq]
  rw [QuartetSpeciesTree.f_eq] at hf hf₀' hk₁ hk₂
  rw [QuartetSpeciesTree.L_eq] at hSL
  exact h S.toLib ((QuartetSpeciesTree.isValid_iff S).1 hS) hSL hf hf₀' Ω' ν ρ
    ((isRateLaw_iff ν ρ lam _).1 hρ) k hk₁ hk₂

/-- **Theorem 2 is false under the printed hypotheses of Proposition 3.** With `λ = 1`, `L = 10`
and the shared two-point multiplier of `prop3_printed_false`, for `f` small enough and
`1/f² ≤ k ≤ 2/f²`, unweighted ASTRAL ranks the alternative at least as high as the species topology
with strictly smaller probability than weighting by length does. -/
theorem theorem2_printed_false :
    ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → S.L = 10 → 0 < S.f → S.f < f₀ →
      ∀ k : ℕ, 1 / S.f ^ 2 ≤ k → (k : ℝ) ≤ 2 / S.f ^ 2 →
        probDeltaWrong (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))))
            (fun p => (S.geneTree p.1).tree) k <
          probLengthWrong (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10))))
            (fun p => (S.geneTree p.1).tree)
            (fun p => S.suLength (fun _ _ => p.2) (S.geneTree p.1)) k := by
  obtain ⟨f₀, hf₀, h⟩ := Wastral.theorem2_printed_false
  refine ⟨f₀, hf₀, fun S hS hSL hf hf₀' k hk₁ hk₂ => ?_⟩
  rw [probLengthWrong_eq,
    probDeltaWrong_eq (sourcesLaw.prod (twoPointMultiplier 1 (Real.sqrt (printedEpsSq 1 10)))) _
      fun p => S.suLength (fun _ _ => p.2) (S.geneTree p.1)]
  simp only [QuartetSpeciesTree.suGeneTree_eq, QuartetSpeciesTree.geneTree_toLib]
  rw [QuartetSpeciesTree.f_eq] at hf hf₀' hk₁ hk₂
  rw [QuartetSpeciesTree.L_eq] at hSL
  have hlt := h S.toLib ((QuartetSpeciesTree.isValid_iff S).1 hS) hSL hf hf₀' k hk₁ hk₂
  rw [globalRate_eq] at hlt
  exact hlt

end WastralChallenge
