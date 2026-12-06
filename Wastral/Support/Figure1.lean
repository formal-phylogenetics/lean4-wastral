module

public import Wastral.Support.Model
public import Wastral.Basic.Probability.Distributions.Beta

/-!
# The claims about Figure 1

Zhang, Mirarab 2022, "Result: Weighted ASTRAL Algorithm" (the paragraphs on wASTRAL-s) and the
caption of Figure 1 (b-e), in the MSC+Error+Support model of `Wastral.Support.Model`, in the worst
case of Table 1 (`worstP β`). For a quality `α` fixed (the panels b and e), the expected scores
of the three topologies are conditional expectations given `α`: `estLaw θ p α j` for unweighted
ASTRAL and `expWeight θ p α j` for wASTRAL-s.

## Main statements

* `fig1_highlight` (`fig1:highlight`): at `θ = 1/4`, `β = 0.6`, for `α ∈ (4/7, 8/13)` (for
  instance `α = 0.6`), the wrong topology `ac|bd` has the highest unweighted score and the species
  tree's `ab|cd` the highest weighted score.
* `fig1_beta` (`fig1:beta`): with `α ~ Beta(1/2, 1/2)`, `β = 0.4`, `θ = 1/4`, the expected
  unweighted and weighted scores, exactly.
* `fig1_darkness` (`fig1:darkness`): the expected total weight of a gene is at most `1`, equal to
  `1` at `α = 1`, and smaller for `α < 1`.
* `fig1_species_less` (`fig1:species-less`): wASTRAL-s down-weights the species tree's topology
  less than the others, per estimated occurrence, for `α` close to `1`, and more at `α = 0`.
* `fig1_band`, `fig1_band_length` (`fig1:band`, E6): the range of internal branch lengths where
  wASTRAL-s is consistent and unweighted ASTRAL is not, with neither below it and both above it.
-/

@[expose] public noncomputable section

open Finset
open MeasureTheory hiding condExp
open ProbabilityTheory

namespace Wastral

/-! ### Expected scores given the quality -/

/-- The expected weight `E[w_G(j) | α]` of the topology `j` in a gene, its expected contribution to
the score of wASTRAL-s. -/
def expWeight (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : ℝ := condExp θ p (weightEst p j) α

/-- The total weight `∑_j w_G(j)` of a gene on the quartet: the weight of its estimated topology. -/
def totalWeight (p : Fin 3 → ℝ) : ℝ → Fin 3 → Fin 3 → ℝ := fun α t e => ∑ j, weightEst p j α t e

theorem totalWeight_eq (p : Fin 3 → ℝ) (α : ℝ) (t e : Fin 3) :
    totalWeight p α t e = estProb p α t e := by
  simp [totalWeight, weightEst]

/-- The expected gap `E[δ_G(ab|cd) - δ_G(j) | α]` of unweighted ASTRAL. -/
def gapUnweighted (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : ℝ :=
  condExp θ p (deltaEst 0 - deltaEst j) α

/-- The expected gap `E[w_G(ab|cd) - w_G(j) | α]` of wASTRAL-s. -/
def gapWeighted (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : ℝ :=
  condExp θ p (weightEst p 0 - weightEst p j) α

/-- The expected weight per estimated occurrence of the topology `j`,
`E[w_G(j) | α] / E[δ_G(j) | α]`: how much wASTRAL-s down-weights the topology `j` relative to
unweighted ASTRAL. -/
def perOccurrence (θ : ℝ) (p : Fin 3 → ℝ) (α : ℝ) (j : Fin 3) : ℝ :=
  expWeight θ p α j / estLaw θ p α j

/-! ### Figure 1b: the highlighted grids -/

/-- The expected scores at the highlighted point `θ = 1/4`, `β = 0.6`, `α = 0.6`: unweighted
`(53/150, 109/300, 17/60)` and weighted `(2417/11250, 4489/22500, 133/900)`. -/
theorem fig1_highlight_values :
    estLaw (1 / 4) (worstP (3 / 5)) (3 / 5) = ![53 / 150, 109 / 300, 17 / 60] ∧
      expWeight (1 / 4) (worstP (3 / 5)) (3 / 5) = ![2417 / 11250, 4489 / 22500, 133 / 900] := by
  constructor <;> funext j <;> fin_cases j <;>
    norm_num [estLaw, expWeight, condExp, deltaEst, weightEst, estProb, mscProb, worstP,
      Fin.sum_univ_three]

/-- **The highlighted grids of Figure 1b** (`fig1:highlight`). With the internal branch of
`-ln 0.75` coalescent units (`θ = 1/4`) and the high bias `β = 0.6`, for every quality
`α ∈ (4/7, 8/13)` (the highlighted `α = 0.6` among them), the score is highest for the wrong
topology `ac|bd` without weights but highest for the species tree's `ab|cd` with weights. -/
theorem fig1_highlight {α : ℝ} (hα : α ∈ Set.Ioo (4 / 7 : ℝ) (8 / 13)) :
    (∀ j ≠ 1, estLaw (1 / 4) (worstP (3 / 5)) α j < estLaw (1 / 4) (worstP (3 / 5)) α 1) ∧
      ∀ j ≠ 0, expWeight (1 / 4) (worstP (3 / 5)) α j < expWeight (1 / 4) (worstP (3 / 5)) α 0 := by
  obtain ⟨h1, h2⟩ := hα
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> fin_cases j
  · norm_num [estLaw, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    linarith
  · exact absurd rfl hj
  · norm_num [estLaw, condExp, deltaEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    linarith
  · exact absurd rfl hj
  · norm_num [expWeight, condExp, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    nlinarith
  · norm_num [expWeight, condExp, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]
    nlinarith

/-! ### Figure 1c-d: a Beta law of the quality -/

/-- The support model of Figure 1c-d: `α ~ Beta(1/2, 1/2)`, an internal branch of `-ln 0.75`
coalescent units (`θ = 1/4`) and the moderate worst-case bias `β = 0.4`. -/
def fig1BetaModel : Measure (ℝ × Fin 3 × Fin 3) :=
  supportModel (betaMeasure (1 / 2) (1 / 2)) (1 / 4) (worstP (2 / 5))

/-- **Figure 1c-d** (`fig1:beta`). The quality law `Beta(1/2, 1/2)` has mean `1/2` and variance
`1/8`. The expected unweighted scores `E[δ_G(j)]` are `(7/20, 43/120, 7/24)`, highest for the
wrong `ac|bd`; the expected weighted scores `E[w_G(j)]` are `(91/400, 491/2400, 5/32)`, highest for
the species tree's `ab|cd`. With `theorem1_four_taxa`, unweighted ASTRAL is inconsistent here and
wASTRAL-s is consistent. -/
theorem fig1_beta :
    (∫ α, α ∂betaMeasure (1 / 2) (1 / 2) = 1 / 2 ∧
        variance id (betaMeasure (1 / 2) (1 / 2)) = 1 / 8) ∧
      (fun j => ∫ x, onSample (deltaEst j) x ∂fig1BetaModel) = ![7 / 20, 43 / 120, 7 / 24] ∧
      (fun j => ∫ x, onSample (weightEst (worstP (2 / 5)) j) x ∂fig1BetaModel) =
        ![91 / 400, 491 / 2400, 5 / 32] := by
  sorry

/-! ### Figure 1b: genes of lower quality weigh less -/

/-- **Lower quality, less weight** (`fig1:darkness`). The expected total weight of a gene on a
quartet, `E[∑_j w_G(j) | α]`, is at most `1`; it is `1` when `α = 1` (a gene without error); and
it is less than `1` when `α < 1`, unless the error distribution `p` is a point mass. -/
theorem fig1_darkness {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1, condExp θ p (totalWeight p) α ≤ 1) ∧
      condExp θ p (totalWeight p) 1 = 1 ∧
      ((∀ k, p k < 1) → ∀ α ∈ Set.Ico (0 : ℝ) 1, condExp θ p (totalWeight p) α < 1) := by
  sorry

/-- The expected total weight of a gene is not monotone in the quality: at `θ = 1/4`, `β = 0.6`
in the worst case, it is `31/75` at `α = 0` and `247/625` at `α = 0.2`. The colors of Figure 1b
lighten as `α` decreases from `1`, but not all the way to `0`. -/
theorem fig1_darkness_not_monotone :
    condExp (1 / 4) (worstP (3 / 5)) (totalWeight (worstP (3 / 5))) 0 = 31 / 75 ∧
      condExp (1 / 4) (worstP (3 / 5)) (totalWeight (worstP (3 / 5))) (1 / 5) = 247 / 625 := by
  constructor <;>
    norm_num [condExp, totalWeight, weightEst, estProb, mscProb, worstP, Fin.sum_univ_three]

/-! ### Figure 1b: the species tree's topology is down-weighted less -/

/-- **The species tree's topology is down-weighted less** (`fig1:species-less`). In the worst
case, unless `θ = β = 0` (where the three topologies are symmetric), the expected weight per
estimated occurrence is larger for the species tree's topology `ab|cd` than for the other two
for every quality `α` close enough to `1`; when `β > 0` it is smaller at `α = 0` ("unless gene
trees are extremely noisy"). -/
theorem fig1_species_less {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hθβ : 0 < θ ∨ 0 < β) :
    (∃ α₀ < 1, ∀ α ∈ Set.Ioo α₀ 1, ∀ j ≠ 0,
        perOccurrence θ (worstP β) α j < perOccurrence θ (worstP β) α 0) ∧
      (0 < β → ∀ j ≠ 0, perOccurrence θ (worstP β) 0 0 < perOccurrence θ (worstP β) 0 j) := by
  sorry

/-! ### Figure 1e: the band of branch lengths -/

/-- The zero `θ_u = 2(1 - α)β / (3α)` of the worst-case gap of unweighted ASTRAL, as a function of
`θ`. -/
def thetaU (α β : ℝ) : ℝ := 2 * (1 - α) * β / (3 * α)

/-- The zero `θ_w = 4(1 - α)β / (α((3 + 2β)α + 6 - 2β))` of the worst-case gap of wASTRAL-s, as a
function of `θ`. -/
def thetaW (α β : ℝ) : ℝ := 4 * (1 - α) * β / (α * ((3 + 2 * β) * α + 6 - 2 * β))

/-- **The band of Figure 1e** (`fig1:band`), in `θ`. Fix the quality `α ∈ (0, 1)` and the bias
`β ∈ (0, 1]`, in the worst case. If `θ_w < 1`, then `0 < θ_w < θ_u < 1`, and for `θ ∈ [0, 1]`:
for `θ_w < θ < θ_u`, wASTRAL-s has positive gaps against both alternatives and unweighted ASTRAL
a negative gap against `ac|bd`; for `θ < θ_w` both have a negative gap against `ac|bd`; for
`θ > θ_u` both have positive gaps against both alternatives. The paper states the band for every
`α` and `β`; it needs `β > 0` and `θ_w < 1` (E6): with `β = 0` the thresholds are `0`, and
`θ_w ≥ 1` exactly when `θ_u ≥ 1`, where no `θ < 1` makes either gap positive. -/
theorem fig1_band {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hw : thetaW α β < 1) :
    0 < thetaW α β ∧ thetaW α β < thetaU α β ∧ thetaU α β < 1 ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (thetaW α β < θ → θ < thetaU α β →
            (∀ j ≠ 0, 0 < gapWeighted θ (worstP β) α j) ∧
              gapUnweighted θ (worstP β) α 1 < 0) ∧
          (θ < thetaW α β →
            gapWeighted θ (worstP β) α 1 < 0 ∧ gapUnweighted θ (worstP β) α 1 < 0) ∧
          (thetaU α β < θ →
            (∀ j ≠ 0, 0 < gapWeighted θ (worstP β) α j) ∧
              ∀ j ≠ 0, 0 < gapUnweighted θ (worstP β) α j) := by
  sorry

/-- The coalescent-unit length `d = -ln(1 - θ)` of the internal branch with `θ = 1 - e^{-d}`. -/
def lengthOfTheta (θ : ℝ) : ℝ := -Real.log (1 - θ)

/-- **The band of Figure 1e** (`fig1:band`, E6), in the internal branch length `d` (coalescent
units), as the figure draws it, through `θ = 1 - e^{-d}`. Under the hypotheses of `fig1_band`, the
band is `(d_w, d_u)` with `d_w = -ln(1 - θ_w) > 0` and `d_u = -ln(1 - θ_u)`: inside it wASTRAL-s
is consistent and unweighted ASTRAL is not, below it neither, above it both. -/
theorem fig1_band_length {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hβ : β ∈ Set.Ioc (0 : ℝ) 1)
    (hw : thetaW α β < 1) :
    0 < lengthOfTheta (thetaW α β) ∧ lengthOfTheta (thetaW α β) < lengthOfTheta (thetaU α β) ∧
      ∀ d, 0 < d →
        (lengthOfTheta (thetaW α β) < d → d < lengthOfTheta (thetaU α β) →
            (∀ j ≠ 0, 0 < gapWeighted (External.Degnan2013.theta d) (worstP β) α j) ∧
              gapUnweighted (External.Degnan2013.theta d) (worstP β) α 1 < 0) ∧
          (d < lengthOfTheta (thetaW α β) →
            gapWeighted (External.Degnan2013.theta d) (worstP β) α 1 < 0 ∧
              gapUnweighted (External.Degnan2013.theta d) (worstP β) α 1 < 0) ∧
          (lengthOfTheta (thetaU α β) < d →
            (∀ j ≠ 0, 0 < gapWeighted (External.Degnan2013.theta d) (worstP β) α j) ∧
              ∀ j ≠ 0, 0 < gapUnweighted (External.Degnan2013.theta d) (worstP β) α j) := by
  sorry

end Wastral
