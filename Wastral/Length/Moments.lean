module

public import Wastral.Length.Model
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib

/-!
# Densities and moments of the length weights under the naive model

Zhang, Mirarab 2022, Supplementary Material, proof of Proposition 2 (pp. 31-35) and of Theorem 2
(p. 42): the densities of the coalescence heights, the symmetry between the discordant topology
and the deep scenarios, equations (11)-(14), the closed forms of the expectations they need, the
moments of `Y_G`, and the claim that gene trees matching the species tree have shorter terminal
branches.

Notation (heights in CU from `p`): `x = heightAB` is the height of `p'`, the most recent common
ancestor of `a` and `b` in the gene tree; `heightCD` is the height of the most recent common
ancestor of `c` and `d` above the species node where `c` and `d` meet (the paper's `z`, the height
of `r'` above `r`, for the caterpillar; its `y`, the height of `q'` above `q`, for the balanced
tree). `w = naiveW λ S = w_G(ab|cd)`, `δ_i = scenarioIndicator S i`.

All the closed forms here are exact. For both shapes, `E[X_G]` and `E[X_G²]` depend only on `λ`,
`L` and `f` (`naiveMean`, `naiveSecondMoment`).
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics Real
open scoped Classical

namespace Wastral

namespace QuartetSpeciesTree

/-- `x`: the height of `p'`, the most recent common ancestor of `a` and `b` in the gene tree, above
`p`. -/
def heightAB (S : QuartetSpeciesTree) (ω : Sources) : ℝ := (S.geneTree ω).mrcaHeight {0, 1}

/-- The height of the most recent common ancestor of `c` and `d` in the gene tree above the node
of the species tree where `c` and `d` meet: the paper's `z` (above `r`) for the caterpillar, its
`y` (above `q`) for the balanced tree. -/
def heightCD (S : QuartetSpeciesTree) (ω : Sources) : ℝ :=
  (S.geneTree ω).mrcaHeight {2, 3} - S.nodeHeight {2, 3}

end QuartetSpeciesTree

open QuartetSpeciesTree

/-! ### The densities (`supp:fX`) -/

/-- The paper's `f_X(x)` (unbalanced case): the density of the event that `a` and `b` coalesce
first, at the height `x` above `p`: `e^{-x}` on `[0, f]`, `e^{-3x + 2f}` on `[f, f + y₀]`,
`e^{-6x + 5f + 3y₀}` above `f + y₀`. -/
def densityX (f y₀ x : ℝ) : ℝ :=
  if x < 0 then 0 else if x ≤ f then exp (-x) else if x ≤ f + y₀ then exp (-3 * x + 2 * f)
  else exp (-6 * x + 5 * f + 3 * y₀)

/-- The paper's `f_{Z|X}(z; x)` (unbalanced case): the conditional density of the height `z` of
`r'` above `r` given that `a` and `b` coalesce first at the height `x`: `e^{-z}` when
`x ≤ f + y₀`, `e^{-z + x - f - y₀}` for `z ≥ x - f - y₀` when `x ≥ f + y₀`. -/
def densityZGivenX (f y₀ x z : ℝ) : ℝ :=
  if z < 0 then 0 else if x ≤ f + y₀ then exp (-z)
  else if x - f - y₀ ≤ z then exp (-z + x - f - y₀) else 0

/-- **The densities of the unbalanced case** (`supp:fX`). For the caterpillar, the joint
(sub)density of the height `x` of `p'` and the height `z` of `r'` above `r`, on the event that `a`
and `b` coalesce first, is `f_X(x) f_{Z|X}(z; x)`: for every bounded measurable `h`,
`E[1{a, b coalesce first} h(x, z)] = ∫∫ h(x, z) f_X(x) f_{Z|X}(z; x) dz dx`. -/
theorem supp_fX_caterpillar {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) (h : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry h)) (hb : ∃ M, ∀ x z, |h x z| ≤ M) :
    ∫ ω, (if (S.geneTree ω).CoalescesFirst {0, 1} then h (S.heightAB ω) (S.heightCD ω) else 0)
        ∂sourcesLaw =
      ∫ x in Set.Ioi 0, ∫ z in Set.Ioi 0, h x z * densityX f y₀ x * densityZGivenX f y₀ x z := by
  sorry

/-- **The densities of the balanced case, shallow scenarios** (`supp:fX`, the integrands of the
balanced case of Proposition 2). For the balanced tree, on the scenarios `δ₁` and `δ₂` (`a`, `b`
coalesce in `p–r`, or `c`, `d` coalesce in `q–r`) the heights `x` of `p'` above `p` and `y` of `q'`
above `q` have the joint density `e^{-x} e^{-y}`. -/
theorem supp_fX_balanced_shallow {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) (h : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry h)) (hb : ∃ M, ∀ x z, |h x z| ≤ M) :
    ∫ ω, (if S.heightAB ω < x₀ ∨ S.heightCD ω < y₀ then h (S.heightAB ω) (S.heightCD ω) else 0)
        ∂sourcesLaw =
      ∫ x in Set.Ioi 0, ∫ y in Set.Ioi 0,
        (if x < x₀ ∨ y < y₀ then h x y * exp (-x) * exp (-y) else 0) := by
  sorry

/-- **The densities of the balanced case, deep scenario** (`supp:fX`, the integrand of `δ₃` in the
balanced case of Proposition 2). For the balanced tree, on the event that no coalescence happens
below the root and `a`, `b` coalesce first, the heights `x` of `p'` above `p` and `y` of `q'` above
`q` have the joint density `e^{-x₀} e^{-y₀} e^{-6(x - x₀)} e^{-((y - y₀) - (x - x₀))}` on
`x₀ ≤ x`, `y - y₀ ≥ x - x₀` (the paper's integrand is twice this: the case where `c`, `d`
coalesce first is symmetric). -/
theorem supp_fX_balanced_deep {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) (h : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry h)) (hb : ∃ M, ∀ x z, |h x z| ≤ M) :
    ∫ ω, (if (S.geneTree ω).CoalescesFirst {0, 1} ∧ x₀ ≤ S.heightAB ω ∧ y₀ ≤ S.heightCD ω then
          h (S.heightAB ω) (S.heightCD ω) else 0) ∂sourcesLaw =
      ∫ x in Set.Ioi x₀, ∫ y in Set.Ioi (y₀ + (x - x₀)),
        h x y * exp (-x₀ - y₀) * exp (-6 * (x - x₀)) * exp (-((y - y₀) - (x - x₀))) := by
  sorry

/-! ### Symmetry and equations (11)-(14) -/

/-- **The two alternative topologies have the same law** (the "w.l.o.g." of the supplement's
unbalanced case). Under the naive model, `(w_G(ab|cd), w_G(ac|bd))` and `(w_G(ab|cd), w_G(ad|bc))`
have the same joint law, for both shapes: `a` and `b` are exchangeable once they have not
coalesced below `q` (caterpillar) or `r` (balanced tree). -/
theorem alternatives_identDistrib (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    IdentDistrib
      (fun ω => ((S.naiveGeneTree lam ω).weightLength quartetABCD,
        (S.naiveGeneTree lam ω).weightLength quartetACBD))
      (fun ω => ((S.naiveGeneTree lam ω).weightLength quartetABCD,
        (S.naiveGeneTree lam ω).weightLength quartetADBC)) sourcesLaw sourcesLaw := by
  sorry

/-- **Symmetry of the deep scenarios, unbalanced case** (`supp:sym`). For the caterpillar, only
the scenarios `δ₂`, `δ₃` have deep coalescences, and the three topologies are exchangeable under
them: `E[w_G(ac|bd)] = E[(δ₂ + δ₃) w_G(ab|cd)]` and `E[w_G²(ac|bd)] = E[(δ₂ + δ₃) w_G²(ab|cd)]`
(naive model). -/
theorem supp_sym_caterpillar {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ∂sourcesLaw =
        ∫ ω, (S.scenarioIndicator 2 ω + S.scenarioIndicator 3 ω) * S.naiveW lam ω ∂sourcesLaw ∧
      ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2 ∂sourcesLaw =
        ∫ ω, (S.scenarioIndicator 2 ω + S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ 2
          ∂sourcesLaw := by
  sorry

/-- **Symmetry of the deep scenario, balanced case** (`supp:sym`). For the balanced tree, only the
scenario `δ₃` has deep coalescences: `E[w_G(ac|bd)] = E[δ₃ w_G(ab|cd)]` and
`E[w_G²(ac|bd)] = E[δ₃ w_G²(ab|cd)]` (naive model). -/
theorem supp_sym_balanced {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ∂sourcesLaw =
        ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ∂sourcesLaw ∧
      ∫ ω, (S.naiveGeneTree lam ω).weightLength quartetACBD ^ 2 ∂sourcesLaw =
        ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw := by
  sorry

/-- **Equation (11)** (`eq:11`): for the caterpillar, `E[X_G] = E[δ₁ w_G(ab|cd)]` (naive
model). -/
theorem eq11 {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveX lam ω ∂sourcesLaw =
      ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ∂sourcesLaw := by
  sorry

/-- **Equation (12)** (`eq:12`): for the caterpillar,
`Var[X_G] = E[(δ₁ + 2δ₂ + 2δ₃) w_G²(ab|cd)] - E²[X_G]` (naive model). -/
theorem eq12 {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    variance (S.naiveX lam) sourcesLaw =
      ∫ ω, (S.scenarioIndicator 1 ω + 2 * S.scenarioIndicator 2 ω +
          2 * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ 2 ∂sourcesLaw -
        (∫ ω, S.naiveX lam ω ∂sourcesLaw) ^ 2 := by
  sorry

/-- **Equation (13)** (`eq:13`): for the balanced tree, `E[X_G] = E[(δ₁ + δ₂) w_G(ab|cd)]` (naive
model). -/
theorem eq13 {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveX lam ω ∂sourcesLaw =
      ∫ ω, (S.scenarioIndicator 1 ω + S.scenarioIndicator 2 ω) * S.naiveW lam ω ∂sourcesLaw := by
  sorry

/-- **Equation (14)** (`eq:14`): for the balanced tree,
`Var[X_G] = E[(δ₁ + δ₂ + 2δ₃) w_G²(ab|cd)] - E²[X_G]` (naive model). -/
theorem eq14 {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    variance (S.naiveX lam) sourcesLaw =
      ∫ ω, (S.scenarioIndicator 1 ω + S.scenarioIndicator 2 ω +
          2 * S.scenarioIndicator 3 ω) * S.naiveW lam ω ^ 2 ∂sourcesLaw -
        (∫ ω, S.naiveX lam ω ∂sourcesLaw) ^ 2 := by
  sorry

/-! ### The closed forms (`supp:prop2:integrals`) -/

/-- **The expectations of the unbalanced case** (`supp:prop2:integrals`, pp. 32-33), naive model,
caterpillar, with `L = la + lb + lc + y₀ + ld`:
* `E[δ₁ w] = e^{-λL}(1 - e^{-(1+2λ)f})/(1+2λ)²`;
* `E[δ₁ w²] = e^{-2λL}(1 - e^{-(1+4λ)f})/(1+4λ)²` (the paper bounds it by `E[δ₁ w] = O(f)`);
* `E[δ₂ w²] = (1 - e^{-(3+4λ)y₀}) e^{-(1+4λ)f - 2λL}/((1+4λ)(3+4λ))`;
* `E[δ₃ w²] = e^{-(1+4λ)f - (3+4λ)y₀ - 2λL}/((3+4λ)(1+4λ))`. -/
theorem integrals_caterpillar {f y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hcat : S = .caterpillar f y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ∂sourcesLaw =
        exp (-lam * S.L) * (1 - exp (-(1 + 2 * lam) * f)) / (1 + 2 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-2 * lam * S.L) * (1 - exp (-(1 + 4 * lam) * f)) / (1 + 4 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 2 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        (1 - exp (-(3 + 4 * lam) * y₀)) * exp (-(1 + 4 * lam) * f - 2 * lam * S.L) /
          ((1 + 4 * lam) * (3 + 4 * lam)) ∧
      ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-(1 + 4 * lam) * f - (3 + 4 * lam) * y₀ - 2 * lam * S.L) /
          ((3 + 4 * lam) * (1 + 4 * lam)) := by
  sorry

/-- **The expectations of the balanced case** (`supp:prop2:integrals`, pp. 34-35), naive model,
balanced tree, with `L = la + lb + lc + ld` and `f = x₀ + y₀`:
* `E[δ₁ w] = e^{-λL}(1 - e^{-(1+2λ)x₀})/(1+2λ)²`;
* `E[δ₂ w] = e^{-λL}(1 - e^{-(1+2λ)y₀}) e^{-(1+2λ)x₀}/(1+2λ)²`;
* `E[δ₁ w²] = e^{-2λL}(1 - e^{-(1+4λ)x₀})/(1+4λ)²`,
  `E[δ₂ w²] = e^{-2λL} e^{-(1+4λ)x₀}(1 - e^{-(1+4λ)y₀})/(1+4λ)²` (the paper bounds them by
  `E[δ_i w] = O(f)`);
* `E[δ₃ w²] = e^{-(1+4λ)f - 2λL}/((3+4λ)(1+4λ))`. -/
theorem integrals_balanced {x₀ y₀ la lb lc ld : ℝ} (S : QuartetSpeciesTree)
    (hbal : S = .balanced x₀ y₀ la lb lc ld) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ∂sourcesLaw =
        exp (-lam * S.L) * (1 - exp (-(1 + 2 * lam) * x₀)) / (1 + 2 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 2 ω * S.naiveW lam ω ∂sourcesLaw =
        exp (-lam * S.L) * (1 - exp (-(1 + 2 * lam) * y₀)) * exp (-(1 + 2 * lam) * x₀) /
          (1 + 2 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 1 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-2 * lam * S.L) * (1 - exp (-(1 + 4 * lam) * x₀)) / (1 + 4 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 2 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-2 * lam * S.L) * exp (-(1 + 4 * lam) * x₀) * (1 - exp (-(1 + 4 * lam) * y₀)) /
          (1 + 4 * lam) ^ 2 ∧
      ∫ ω, S.scenarioIndicator 3 ω * S.naiveW lam ω ^ 2 ∂sourcesLaw =
        exp (-(1 + 4 * lam) * S.f - 2 * lam * S.L) / ((3 + 4 * lam) * (1 + 4 * lam)) := by
  sorry

/-- `E[X_G]` under the naive model, for both shapes:
`e^{-λL}(1 - e^{-(1+2λ)f})/(1+2λ)² = e^{-λL} f/(1+2λ) + O(f²)`. -/
def naiveMean (lam L f : ℝ) : ℝ :=
  exp (-lam * L) * (1 - exp (-(1 + 2 * lam) * f)) / (1 + 2 * lam) ^ 2

/-- `E[X_G²]` under the naive model, for both shapes:
`e^{-2λL}((1 - e^{-(1+4λ)f})/(1+4λ)² + 2 e^{-(1+4λ)f}/((1+4λ)(3+4λ)))`, which tends to
`2 e^{-2λL}/((1+4λ)(3+4λ))` as `f → 0`. -/
def naiveSecondMoment (lam L f : ℝ) : ℝ :=
  exp (-2 * lam * L) * ((1 - exp (-(1 + 4 * lam) * f)) / (1 + 4 * lam) ^ 2 +
    2 * exp (-(1 + 4 * lam) * f) / ((1 + 4 * lam) * (3 + 4 * lam)))

/-- **The mean of `X_G` under the naive model** (proof of Proposition 2, (11) and (13) with
`supp:prop2:integrals`), for both shapes: `E[X_G] = e^{-λL}(1 - e^{-(1+2λ)f})/(1+2λ)²`. -/
theorem naive_mean (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveX lam ω ∂sourcesLaw = naiveMean lam S.L S.f := by
  sorry

/-- **The second moment of `X_G` under the naive model** (proof of Proposition 2, (12) and (14)
with `supp:prop2:integrals`), for both shapes. -/
theorem naive_second_moment (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, S.naiveX lam ω ^ 2 ∂sourcesLaw = naiveSecondMoment lam S.L S.f := by
  sorry

/-- **The variance of `X_G` under the naive model**, for both shapes:
`Var[X_G] = E[X_G²] - E[X_G]²` with the closed forms above. -/
theorem naive_variance (S : QuartetSpeciesTree) (hS : S.IsValid) {lam : ℝ} (hlam : 0 ≤ lam) :
    variance (S.naiveX lam) sourcesLaw =
      naiveSecondMoment lam S.L S.f - naiveMean lam S.L S.f ^ 2 := by
  sorry

/-! ### The moments of `Y_G` (`thm2:Y`) -/

/-- **The mean of `Y_G`** (`thm2:Y`, proof of Theorem 2):
`E[Y_G] = E[δ_G(ab|cd) - δ_G(ac|bd)] = 1 - e^{-f}`. -/
theorem topoY_mean (S : QuartetSpeciesTree) (hS : S.IsValid) :
    ∫ ω, S.topoY ω ∂sourcesLaw = 1 - exp (-S.f) := by
  sorry

/-- **The variance of `Y_G`** (`thm2:Y`, proof of Theorem 2):
`Var[Y_G] = (5/3) e^{-f} - e^{-2f}`. -/
theorem topoY_variance (S : QuartetSpeciesTree) (hS : S.IsValid) :
    variance S.topoY sourcesLaw = 5 / 3 * exp (-S.f) - exp (-2 * S.f) := by
  sorry

/-- **Equation (16)** (`thm2:Y`): `E[Y_G]/sqrt(Var[Y_G]) = sqrt(3/2) f + O(f²)` as `f → 0`,
uniformly over the species trees. -/
theorem topoY_standardizedMean :
    ∃ C > 0, ∃ f₀ > 0, ∀ S : QuartetSpeciesTree, S.IsValid → 0 < S.f → S.f < f₀ →
      |standardizedMean S.topoY sourcesLaw - Real.sqrt (3 / 2) * S.f| ≤ C * S.f ^ 2 := by
  sorry

/-! ### Matching gene trees have shorter terminal branches (`length:shorter`) -/

/-- **Gene trees that match the species tree have shorter CU terminal branch lengths on average**
(`length:shorter`, "Weighting by length"). In coalescent units, the expected total length
`l_G(a,b) + l_G(c,d)` of the terminal branches of a true gene tree with topology `ab|cd` (the
species tree's) is smaller than the expected total length `l_G(a,c) + l_G(b,d)` of one with
topology `ac|bd`, and than `l_G(a,d) + l_G(b,c)` of one with topology `ad|bc`, when `f > 0`. -/
theorem length_shorter (S : QuartetSpeciesTree) (hS : S.IsValid) (hf : 0 < S.f) :
    ∫ ω, (S.geneTree ω).toGeneTreeData.cherryLength quartetABCD
        ∂(cond sourcesLaw {ω | (S.geneTree ω).toGeneTreeData.Displays quartetABCD}) <
      ∫ ω, (S.geneTree ω).toGeneTreeData.cherryLength quartetACBD
        ∂(cond sourcesLaw {ω | (S.geneTree ω).toGeneTreeData.Displays quartetACBD}) ∧
    ∫ ω, (S.geneTree ω).toGeneTreeData.cherryLength quartetABCD
        ∂(cond sourcesLaw {ω | (S.geneTree ω).toGeneTreeData.Displays quartetABCD}) <
      ∫ ω, (S.geneTree ω).toGeneTreeData.cherryLength quartetADBC
        ∂(cond sourcesLaw {ω | (S.geneTree ω).toGeneTreeData.Displays quartetADBC}) := by
  sorry

end Wastral
