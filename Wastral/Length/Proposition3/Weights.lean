module

public import Wastral.Length.Proposition3.Rates

/-!
# The length weights of the variable-rate model against those of the naive model

Integrated over the rate field, the length weight `w = e^{-s} δ` of a quartet tree under the
variable-rate model compares with its naive counterpart `e^{-λℓ} δ` (`ℓ` the CU length of the
cherry paths): `E[w] ≥ e^{-λℓ} δ` (Jensen), `E[w²] ≥ e^{-2λℓ} δ` and
`E[w²] ≤ e^{-2λℓ} δ + (ε²/λ²) δ`. Integrated against the coalescent, with a weight `F` of the
gene tree, these give `integral_mul_variableWeight_ge` and its companions. The quartet trees
`ab|cd` and `ac|bd` are never displayed together (`delta_mul_delta_eq_zero`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped Classical

namespace Wastral

/-- Two clusters of a gene tree with distinct leaf labels are nested or disjoint. -/
theorem clusters_laminar_of_nodup {X : Type*} [DecidableEq X] {t : GeneTree X}
    (ht : t.leaves.Nodup) {A B : Finset X} (hA : A ∈ t.clusters) (hB : B ∈ t.clusters) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  induction t with
  | leaf x =>
    simp only [GeneTree.clusters, Finset.mem_singleton] at hA hB
    subst hA hB
    exact Or.inl subset_rfl
  | node l r ihl ihr =>
    simp only [GeneTree.leaves, List.nodup_append] at ht
    obtain ⟨hl, hr, hlr⟩ := ht
    have hdisj : Disjoint l.leafSet r.leafSet := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact hlr a (GeneTree.mem_leafSet.1 ha) a (GeneTree.mem_leafSet.1 hb) rfl
    have hsub : ∀ C ∈ (GeneTree.node l r).clusters, C ⊆ l.leafSet ∪ r.leafSet := fun C hC => by
      have := GeneTree.subset_leafSet_of_mem_clusters hC
      rwa [GeneTree.leafSet_node] at this
    have hA' := hA
    have hB' := hB
    simp only [GeneTree.clusters, Finset.mem_insert, Finset.mem_union] at hA hB
    rcases hA with rfl | hA | hA
    · exact Or.inr (Or.inl (hsub B hB'))
    · rcases hB with rfl | hB | hB
      · exact Or.inl (hsub A hA')
      · exact ihl hl hA hB
      · exact Or.inr (Or.inr (hdisj.mono (GeneTree.subset_leafSet_of_mem_clusters hA)
          (GeneTree.subset_leafSet_of_mem_clusters hB)))
    · rcases hB with rfl | hB | hB
      · exact Or.inl (hsub A hA')
      · exact Or.inr (Or.inr (hdisj.symm.mono (GeneTree.subset_leafSet_of_mem_clusters hA)
          (GeneTree.subset_leafSet_of_mem_clusters hB)))
      · exact ihr hr hA hB

/-- A gene tree with distinct leaf labels does not display both `ab|cd` and `ac|bd`. -/
theorem delta_mul_delta_eq_zero (G : GeneTreeData (Fin 4)) (hG : G.tree.leaves.Nodup) :
    G.delta quartetABCD * G.delta quartetACBD = 0 := by
  unfold GeneTreeData.delta
  by_cases h1 : G.Displays quartetABCD
  · by_cases h2 : G.Displays quartetACBD
    · exfalso
      obtain ⟨-, C, hC, hCq⟩ := h1
      obtain ⟨-, D, hD, hDq⟩ := h2
      have ht1 : quartetABCD.taxa = Finset.univ := by decide
      have ht2 : quartetACBD.taxa = Finset.univ := by decide
      rw [ht1, Finset.inter_univ] at hCq
      rw [ht2, Finset.inter_univ] at hDq
      have hlam := clusters_laminar_of_nodup hG hC hD
      have hq1 : quartetABCD.val = {{0, 1}, {2, 3}} := rfl
      have hq2 : quartetACBD.val = {{0, 2}, {1, 3}} := rfl
      rw [hq1] at hCq
      rw [hq2] at hDq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hCq hDq
      rcases hCq with rfl | rfl <;> rcases hDq with rfl | rfl <;> revert hlam <;> decide
    · simp [h2]
  · simp [h1]

/-- `δ` is `0` or `1`. -/
theorem delta_nonneg (G : GeneTreeData (Fin 4)) (q : QuartetTree (Fin 4)) : 0 ≤ G.delta q := by
  unfold GeneTreeData.delta; split_ifs <;> norm_num

theorem delta_le_one (G : GeneTreeData (Fin 4)) (q : QuartetTree (Fin 4)) : G.delta q ≤ 1 := by
  unfold GeneTreeData.delta; split_ifs <;> norm_num

theorem delta_sq (G : GeneTreeData (Fin 4)) (q : QuartetTree (Fin 4)) :
    G.delta q ^ 2 = G.delta q := by
  unfold GeneTreeData.delta; split_ifs <;> norm_num

namespace QuartetSpeciesTree

variable (S : QuartetSpeciesTree)

/-- The length weight of the variable-rate model: `e^{-s} δ`, with `s` the SU length of the
cherry paths. -/
theorem variableWeight_eq {Ω' : Type*} (ρ : Ω' → RateField) (p : Sources × Ω')
    (q : QuartetTree (Fin 4)) :
    (S.variableGeneTree ρ p).weightLength q =
      Real.exp (-(S.suGeneTree (ρ p.2) (S.geneTree p.1)).cherryLength q) *
        (TimedTree.toGeneTreeData (S.geneTree p.1)).delta q := rfl

/-- The length weight of the naive model: `e^{-λℓ} δ`, with `ℓ` the CU length of the cherry
paths. -/
theorem naiveWeight_eq (lam : ℝ) (ω : Sources) (q : QuartetTree (Fin 4)) :
    (S.naiveGeneTree lam ω).weightLength q =
      Real.exp (-(lam * (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength q)) *
        (TimedTree.toGeneTreeData (S.geneTree ω)).delta q := by
  unfold naiveGeneTree GeneTreeData.weightLength GeneTreeData.cherryLength
    GeneTreeData.pairLength GeneTreeData.scaleLength
  simp only [← Finset.mul_sum]
  rfl

/-- Almost surely the heights of the gene tree increase along its edges. -/
theorem ae_height_le_parentHeight (hS : S.IsValid) (q : QuartetTree (Fin 4)) :
    ∀ᵐ ω ∂sourcesLaw, ∀ x ∈ cherryEdges (S.geneTree ω) q,
      (S.geneTree ω).height x.2 ≤ (S.geneTree ω).parentHeight x.2 := by
  filter_upwards [(S.geneTree_isValid hS).2] with ω hω x hx
  have hx2 : x.2 ∈ (TimedTree.toGeneTreeData (S.geneTree ω)).edges := by
    unfold cherryEdges at hx
    exact (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2
  have := hω.len_nonneg x.2 hx2
  simp only [TimedTree.toGeneTreeData] at this
  linarith

/-- The CU length of the cherry paths is almost surely nonnegative. -/
theorem ae_cherryLength_nonneg (hS : S.IsValid) (q : QuartetTree (Fin 4)) :
    ∀ᵐ ω ∂sourcesLaw, 0 ≤ (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength q := by
  filter_upwards [S.ae_height_le_parentHeight hS q] with ω hω
  rw [cherryLength_toGeneTreeData]
  exact Finset.sum_nonneg fun x hx => by linarith [hω x hx]

section Integrated

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {ρ : Ω' → RateField} {lam ε : ℝ}

omit [IsProbabilityMeasure ν] in
/-- Almost surely the SU length of the cherry paths is nonnegative. -/
theorem ae_suCherryLength_nonneg (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε)
    (q : QuartetTree (Fin 4)) :
    ∀ᵐ p ∂(sourcesLaw.prod ν), 0 ≤ (S.suGeneTree (ρ p.2) (S.geneTree p.1)).cherryLength q := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S.ae_height_le_parentHeight hS q),
    Measure.quasiMeasurePreserving_snd.ae hρ.nonneg] with p h1 h2
  rw [cherryLength_suGeneTree]
  exact Finset.sum_nonneg fun x hx =>
    intervalIntegral.integral_nonneg (h1 x hx) fun h _ => h2 _ _

omit [IsProbabilityMeasure ν] in
/-- Almost surely the length weight of the variable-rate model lies between `0` and `δ`. -/
theorem ae_variableWeight_bounds (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε)
    (q : QuartetTree (Fin 4)) :
    ∀ᵐ p ∂(sourcesLaw.prod ν), 0 ≤ (S.variableGeneTree ρ p).weightLength q ∧
      (S.variableGeneTree ρ p).weightLength q ≤
        (TimedTree.toGeneTreeData (S.geneTree p.1)).delta q := by
  filter_upwards [S.ae_suCherryLength_nonneg hS hρ q] with p hp
  rw [variableWeight_eq]
  have h1 : Real.exp (-(S.suGeneTree (ρ p.2) (S.geneTree p.1)).cherryLength q) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  have h0 := delta_nonneg (TimedTree.toGeneTreeData (S.geneTree p.1)) q
  have he := Real.exp_pos (-(S.suGeneTree (ρ p.2) (S.geneTree p.1)).cherryLength q)
  exact ⟨mul_nonneg he.le h0, by nlinarith⟩

/-- `F(ω) w(ω, ω')^k` is integrable for a measurable `F` with values in `[0, 1]`. -/
theorem integrable_mul_variableWeight_pow (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε)
    (q : QuartetTree (Fin 4)) {F : Sources → ℝ} (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω)
    (hF1 : ∀ ω, F ω ≤ 1) (k : ℕ) :
    Integrable (fun p => F p.1 * (S.variableGeneTree ρ p).weightLength q ^ k)
      (sourcesLaw.prod ν) := by
  refine Integrable.of_bound (C := 1) ((hF.comp measurable_fst).mul
    ((S.measurable_variableWeight q hρ.measurable).pow_const k)).aestronglyMeasurable ?_
  filter_upwards [S.ae_variableWeight_bounds hS hρ q] with p ⟨h0, h1⟩
  have hd := delta_le_one (TimedTree.toGeneTreeData (S.geneTree p.1)) q
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 _) (pow_nonneg h0 k))]
  calc F p.1 * (S.variableGeneTree ρ p).weightLength q ^ k ≤ 1 * 1 ^ k := by
        gcongr
        · exact hF1 _
        · linarith
    _ = 1 := by simp

/-- `F(ω) w_naive(ω)^k` is integrable for a measurable `F` with values in `[0, 1]`. -/
theorem integrable_mul_naiveWeight_pow (hS : S.IsValid) (hlam : 0 ≤ lam)
    (q : QuartetTree (Fin 4)) {F : Sources → ℝ} (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω)
    (hF1 : ∀ ω, F ω ≤ 1) (k : ℕ) :
    Integrable (fun ω => F ω * (S.naiveGeneTree lam ω).weightLength q ^ k) sourcesLaw := by
  refine Integrable.of_bound (C := 1) (hF.mul
    ((S.measurable_naiveWeight lam q).pow_const k)).aestronglyMeasurable ?_
  filter_upwards [S.ae_cherryLength_nonneg hS q] with ω hω
  rw [naiveWeight_eq]
  have hd0 := delta_nonneg (TimedTree.toGeneTreeData (S.geneTree ω)) q
  have hd1 := delta_le_one (TimedTree.toGeneTreeData (S.geneTree ω)) q
  have he : Real.exp (-(lam * (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength q)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have hw0 : 0 ≤ Real.exp (-(lam * (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength q)) *
      (TimedTree.toGeneTreeData (S.geneTree ω)).delta q := mul_nonneg (Real.exp_pos _).le hd0
  have hep := Real.exp_pos (-(lam * (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength q))
  have hw1 : Real.exp (-(lam * (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength q)) *
      (TimedTree.toGeneTreeData (S.geneTree ω)).delta q ≤ 1 := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 _) (pow_nonneg hw0 k))]
  calc F ω * (Real.exp (-(lam * (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength q)) *
        (TimedTree.toGeneTreeData (S.geneTree ω)).delta q) ^ k ≤ 1 * 1 ^ k := by
        gcongr
        exact hF1 _
    _ = 1 := by simp

/-- `F(ω) δ(ω)` is integrable for a measurable `F` with values in `[0, 1]`. -/
theorem integrable_mul_delta (q : QuartetTree (Fin 4)) {F : Sources → ℝ} (hF : Measurable F)
    (hF0 : ∀ ω, 0 ≤ F ω) (hF1 : ∀ ω, F ω ≤ 1) :
    Integrable (fun ω => F ω * (TimedTree.toGeneTreeData (S.geneTree ω)).delta q) sourcesLaw := by
  refine Integrable.of_bound (C := 1) (hF.mul (S.measurable_delta q)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hd0 := delta_nonneg (TimedTree.toGeneTreeData (S.geneTree ω)) q
  have hd1 := delta_le_one (TimedTree.toGeneTreeData (S.geneTree ω)) q
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF0 _) hd0)]
  nlinarith [hF0 ω, hF1 ω]

/-- **The mean of the length weight under the variable-rate model** (Jensen's inequality, the
step of the proof of Proposition 3, p. 37): `E[F w_naive] ≤ E[F w]` for `F ∈ [0, 1]`. -/
theorem integral_mul_naiveWeight_le (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) (hlam : 0 ≤ lam)
    (q : QuartetTree (Fin 4)) {F : Sources → ℝ} (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω)
    (hF1 : ∀ ω, F ω ≤ 1) :
    ∫ ω, F ω * (S.naiveGeneTree lam ω).weightLength q ∂sourcesLaw ≤
      ∫ p, F p.1 * (S.variableGeneTree ρ p).weightLength q ∂(sourcesLaw.prod ν) := by
  have hint := S.integrable_mul_variableWeight_pow hS hρ q hF hF0 hF1 1
  simp only [pow_one] at hint
  have hnaive := S.integrable_mul_naiveWeight_pow hS hlam q hF hF0 hF1 1
  simp only [pow_one] at hnaive
  rw [integral_prod _ hint]
  refine integral_mono_ae hnaive hint.integral_prod_left ?_
  filter_upwards [S.ae_height_le_parentHeight hS q] with ω hω
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hF0 ω)
  rw [naiveWeight_eq]
  simp_rw [variableWeight_eq]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (delta_nonneg _ _)
  have := S.exp_neg_le_integral_cherry hρ (S.geneTree ω) q hω (c := 1) zero_le_one
  simpa using this

/-- `E[F w] ≤ E[F δ]` for `F ∈ [0, 1]`. -/
theorem integral_mul_variableWeight_le_delta (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε)
    (q : QuartetTree (Fin 4)) {F : Sources → ℝ} (hF : Measurable F) (hF0 : ∀ ω, 0 ≤ F ω)
    (hF1 : ∀ ω, F ω ≤ 1) :
    ∫ p, F p.1 * (S.variableGeneTree ρ p).weightLength q ∂(sourcesLaw.prod ν) ≤
      ∫ ω, F ω * (TimedTree.toGeneTreeData (S.geneTree ω)).delta q ∂sourcesLaw := by
  have hint := S.integrable_mul_variableWeight_pow hS hρ q hF hF0 hF1 1
  simp only [pow_one] at hint
  have hd := S.integrable_mul_delta q hF hF0 hF1
  have hd' : Integrable
      (fun p : Sources × Ω' => F p.1 * (TimedTree.toGeneTreeData (S.geneTree p.1)).delta q)
      (sourcesLaw.prod ν) := hd.comp_fst ν
  calc ∫ p, F p.1 * (S.variableGeneTree ρ p).weightLength q ∂(sourcesLaw.prod ν)
      ≤ ∫ p, F p.1 * (TimedTree.toGeneTreeData (S.geneTree p.1)).delta q ∂(sourcesLaw.prod ν) := by
        refine integral_mono_ae hint hd' ?_
        filter_upwards [S.ae_variableWeight_bounds hS hρ q] with p hp
        exact mul_le_mul_of_nonneg_left hp.2 (hF0 _)
    _ = ∫ ω, F ω * (TimedTree.toGeneTreeData (S.geneTree ω)).delta q ∂sourcesLaw := by
        rw [integral_prod _ hd']
        simp

/-- **The second moment of the length weight, from below** (Jensen's inequality):
`E[F w_naive²] ≤ E[F w²]` for `F ∈ [0, 1]`. -/
theorem integral_mul_naiveWeight_sq_le (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε)
    (hlam : 0 ≤ lam) (q : QuartetTree (Fin 4)) {F : Sources → ℝ} (hF : Measurable F)
    (hF0 : ∀ ω, 0 ≤ F ω) (hF1 : ∀ ω, F ω ≤ 1) :
    ∫ ω, F ω * (S.naiveGeneTree lam ω).weightLength q ^ 2 ∂sourcesLaw ≤
      ∫ p, F p.1 * (S.variableGeneTree ρ p).weightLength q ^ 2 ∂(sourcesLaw.prod ν) := by
  have hint := S.integrable_mul_variableWeight_pow hS hρ q hF hF0 hF1 2
  have hnaive := S.integrable_mul_naiveWeight_pow hS hlam q hF hF0 hF1 2
  rw [integral_prod _ hint]
  refine integral_mono_ae hnaive hint.integral_prod_left ?_
  filter_upwards [S.ae_height_le_parentHeight hS q] with ω hω
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hF0 ω)
  rw [naiveWeight_eq]
  simp_rw [variableWeight_eq, mul_pow, delta_sq]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ?_ (delta_nonneg _ _)
  have := S.exp_neg_le_integral_cherry hρ (S.geneTree ω) q hω (c := 2) zero_le_two
  simp_rw [← Real.exp_natCast_mul] at this ⊢
  convert this using 2
  · push_cast; ring_nf
  · funext ω'; push_cast; ring_nf

/-- **The second moment of the length weight, from above** (the bound that replaces the paper's
bound by quantiles): `E[F w²] ≤ E[F (w_naive² + (ε²/λ²) δ)]` for `F ∈ [0, 1]` and `λ > 0`. -/
theorem integral_mul_variableWeight_sq_le (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε)
    (hlam : 0 < lam) (q : QuartetTree (Fin 4)) {F : Sources → ℝ} (hF : Measurable F)
    (hF0 : ∀ ω, 0 ≤ F ω) (hF1 : ∀ ω, F ω ≤ 1) :
    ∫ p, F p.1 * (S.variableGeneTree ρ p).weightLength q ^ 2 ∂(sourcesLaw.prod ν) ≤
      ∫ ω, F ω * (S.naiveGeneTree lam ω).weightLength q ^ 2 ∂sourcesLaw +
        ε ^ 2 / lam ^ 2 *
          ∫ ω, F ω * (TimedTree.toGeneTreeData (S.geneTree ω)).delta q ∂sourcesLaw := by
  have hint := S.integrable_mul_variableWeight_pow hS hρ q hF hF0 hF1 2
  have hnaive := S.integrable_mul_naiveWeight_pow hS hlam.le q hF hF0 hF1 2
  have hd := S.integrable_mul_delta q hF hF0 hF1
  rw [integral_prod _ hint, ← integral_const_mul, ← integral_add hnaive (hd.const_mul _)]
  refine integral_mono_ae hint.integral_prod_left (hnaive.add (hd.const_mul _)) ?_
  filter_upwards [S.ae_height_le_parentHeight hS q, S.ae_cherryLength_nonneg hS q]
    with ω hω hℓ
  rw [integral_const_mul, naiveWeight_eq]
  simp_rw [variableWeight_eq, mul_pow, delta_sq]
  rw [integral_mul_const]
  have := S.integral_exp_neg_two_cherry_le hρ hlam (S.geneTree ω) q hω hℓ
  have hexp : ∀ x : ℝ, Real.exp (-x) ^ 2 = Real.exp (-(2 * x)) := by
    intro x; rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  simp_rw [hexp]
  have hd0 := delta_nonneg (TimedTree.toGeneTreeData (S.geneTree ω)) q
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hd0) (hF0 ω)
  calc _ ≤ _ := this
    _ = _ := by ring

omit [MeasurableSpace Ω'] [IsProbabilityMeasure ν] in
/-- `X_G² = w_G(ab|cd)² + w_G(ac|bd)²`: the two quartet trees are never displayed together. -/
theorem variableX_sq (hS : S.IsValid) (p : Sources × Ω') :
    S.variableX ρ p ^ 2 = (S.variableGeneTree ρ p).weightLength quartetABCD ^ 2 +
      (S.variableGeneTree ρ p).weightLength quartetACBD ^ 2 := by
  have h := delta_mul_delta_eq_zero (TimedTree.toGeneTreeData (S.geneTree p.1))
    ((S.geneTree_isValid hS).1 p.1).2
  unfold variableX lengthGap
  rw [variableWeight_eq, variableWeight_eq]
  have : Real.exp (-(S.suGeneTree (ρ p.2) (S.geneTree p.1)).cherryLength quartetABCD) *
      (TimedTree.toGeneTreeData (S.geneTree p.1)).delta quartetABCD *
      (Real.exp (-(S.suGeneTree (ρ p.2) (S.geneTree p.1)).cherryLength quartetACBD) *
      (TimedTree.toGeneTreeData (S.geneTree p.1)).delta quartetACBD) = 0 := by
    rw [mul_mul_mul_comm, h, mul_zero]
  nlinarith [this]

/-- `X_G² = w_G(ab|cd)² + w_G(ac|bd)²` under the naive model. -/
theorem naiveX_sq (hS : S.IsValid) (lam : ℝ) (ω : Sources) :
    S.naiveX lam ω ^ 2 = (S.naiveGeneTree lam ω).weightLength quartetABCD ^ 2 +
      (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2 := by
  have h := delta_mul_delta_eq_zero (TimedTree.toGeneTreeData (S.geneTree ω))
    ((S.geneTree_isValid hS).1 ω).2
  unfold naiveX lengthGap
  rw [naiveWeight_eq, naiveWeight_eq]
  have : Real.exp (-(lam * (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength quartetABCD)) *
      (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetABCD *
      (Real.exp (-(lam * (TimedTree.toGeneTreeData (S.geneTree ω)).cherryLength quartetACBD)) *
      (TimedTree.toGeneTreeData (S.geneTree ω)).delta quartetACBD) = 0 := by
    rw [mul_mul_mul_comm, h, mul_zero]
  nlinarith [this]

/-- The length weights of the variable-rate model are integrable, and so are their squares. -/
theorem integrable_variableWeight_pow (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε)
    (q : QuartetTree (Fin 4)) (k : ℕ) :
    Integrable (fun p => (S.variableGeneTree ρ p).weightLength q ^ k) (sourcesLaw.prod ν) := by
  have := S.integrable_mul_variableWeight_pow hS hρ q (F := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl) k
  simpa using this

/-- `X_G` of the variable-rate model is square integrable. -/
theorem memLp_variableX (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) :
    MemLp (S.variableX ρ) 2 (sourcesLaw.prod ν) := by
  refine memLp_of_bounded (a := -1) (b := 1) ?_
    (S.measurable_variableX hρ.measurable).aestronglyMeasurable 2
  filter_upwards [S.ae_variableWeight_bounds hS hρ quartetABCD,
    S.ae_variableWeight_bounds hS hρ quartetACBD] with p h1 h2
  have d1 := delta_le_one (TimedTree.toGeneTreeData (S.geneTree p.1)) quartetABCD
  have d2 := delta_le_one (TimedTree.toGeneTreeData (S.geneTree p.1)) quartetACBD
  unfold variableX lengthGap
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `E[X_G] = E[w_G(ab|cd)] - E[w_G(ac|bd)]` under the variable-rate model. -/
theorem integral_variableX (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) :
    ∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν) =
      ∫ p, (S.variableGeneTree ρ p).weightLength quartetABCD ∂(sourcesLaw.prod ν) -
        ∫ p, (S.variableGeneTree ρ p).weightLength quartetACBD ∂(sourcesLaw.prod ν) := by
  have h1 := S.integrable_variableWeight_pow hS hρ quartetABCD 1
  have h2 := S.integrable_variableWeight_pow hS hρ quartetACBD 1
  simp only [pow_one] at h1 h2
  unfold variableX lengthGap
  exact integral_sub h1 h2

/-- `Var[X_G] = E[w_G(ab|cd)²] + E[w_G(ac|bd)²] - E[X_G]²` under the variable-rate model. -/
theorem variance_variableX (hS : S.IsValid) (hρ : IsRateLaw ν ρ lam ε) :
    variance (S.variableX ρ) (sourcesLaw.prod ν) =
      ∫ p, (S.variableGeneTree ρ p).weightLength quartetABCD ^ 2 ∂(sourcesLaw.prod ν) +
        ∫ p, (S.variableGeneTree ρ p).weightLength quartetACBD ^ 2 ∂(sourcesLaw.prod ν) -
          (∫ p, S.variableX ρ p ∂(sourcesLaw.prod ν)) ^ 2 := by
  have h1 := S.integrable_variableWeight_pow hS hρ quartetABCD 2
  have h2 := S.integrable_variableWeight_pow hS hρ quartetACBD 2
  rw [variance_eq_sub (S.memLp_variableX hS hρ), ← integral_add h1 h2]
  congr 2
  funext p
  exact S.variableX_sq hS p

end Integrated

/-- The three scenarios are exhaustive and disjoint: `δ₁ + δ₂ + δ₃ = 1`. -/
theorem scenarioIndicator_add (ω : Sources) :
    S.scenarioIndicator 1 ω + S.scenarioIndicator 2 ω + S.scenarioIndicator 3 ω = 1 := by
  unfold scenarioIndicator
  cases S <;> simp only [scenario] <;> split_ifs <;> simp_all

theorem scenarioIndicator_nonneg (i : ℕ) (ω : Sources) : 0 ≤ S.scenarioIndicator i ω := by
  unfold scenarioIndicator; split_ifs <;> norm_num

theorem scenarioIndicator_le_one (i : ℕ) (ω : Sources) : S.scenarioIndicator i ω ≤ 1 := by
  unfold scenarioIndicator; split_ifs <;> norm_num

end QuartetSpeciesTree

end Wastral
