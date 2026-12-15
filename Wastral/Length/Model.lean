module

public import Wastral.Length.Coalescent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The naive and the variable-rate models of substitution-unit lengths

Zhang, Mirarab 2022, Material and Methods, "Weighting by length": "Naive Model", "Variable Rate
Model", the random variables `X_G` and `Y_G`; Supplementary Material, the scenarios `δ₁, δ₂, δ₃`
of the proofs of Propositions 2 and 3.

The true gene tree `G*` (`QuartetSpeciesTree.geneTree`) has branch lengths in coalescent units
(CU); the input gene tree `G` has the same topology and lengths in substitution units (SU).

* **Naive model** (`model:naive`): every branch of `G` is the CU branch of `G*` times a fixed
  multiplier `λ ≥ 0` (`naiveGeneTree`, with `GeneTreeData.scaleLength`).
* **Variable-rate model** (`model:variable`): for each gene, a species tree in SU units `S†` is
  drawn from a fixed distribution, independently of `G*`: the branches of `S*` are cut into
  segments, and the SU length of each segment is its CU length times a random multiplier
  `Λ^I`; the multipliers are jointly distributed by any law with `E[Λ^I] = λ`. Each branch of `G*`
  is cut at the same heights as the species tree, and each piece is multiplied by the multiplier of
  the segment it runs along. Here a *rate field* `ρ : RateField` gives the multiplier `ρ D h` on
  the branch of `S*` above its node with cluster `D`, at height `h`; the SU length of the edge of
  `G*` above its node with cluster `C` is the integral of the rate along the path of that lineage
  through the species tree (`suLength`). The paper's segments are the piecewise constant fields
  `segmentRate cuts Λ` (a multiplier `Λ D n` on the `n`-th segment of the branch above `D`, the
  segments of that branch being cut at the heights `cuts D`; the last segment of the root branch
  is unbounded). A random rate field is a map `ρ : Ω' → RateField` on a probability space
  `(Ω', ν)`; it is drawn independently of the coalescent by taking the product law
  `sourcesLaw.prod ν`. `IsRateLaw ν ρ λ ε`: the multiplier at each point has mean `λ` and
  variance at most `ε²`; `IsSegmentLaw`: the same for the paper's segment multipliers, and
  `IsSegmentLaw.isRateLaw` shows the segment model is an instance. The naive model is the constant
  field (`variableGeneTree_const`).

* `lengthGap G = X_G = w_G(ab|cd) - w_G(ac|bd)` for the length weights (4), and
  `deltaGap G = Y_G = δ_G(ab|cd) - δ_G(ac|bd)`.
* `QuartetSpeciesTree.scenario`: the scenarios `δ₁, δ₂, δ₃` of the supplement (where `a` and `b`
  coalesce, relative to the species tree).
* `standardizedMean X μ = E[X] / sqrt(Var[X])`.
* `probLengthWrong μ G k`, `probDeltaWrong μ G k`: for `k` independent genes with gene trees
  `G ω`, the probabilities that the total length weight (equation (4)), or the total number
  (equation (2)), of the quartet tree `ab|cd` is at most that of `ac|bd`. The `k` genes are the
  coordinates of the product space `Fin k → Ω` with the product law `Measure.pi`.
-/

@[expose] public noncomputable section

open Finset MeasureTheory ProbabilityTheory Phylogenetics
open scoped Classical

namespace Wastral

/-! ### The gaps `X_G` and `Y_G` -/

/-- `X_G = w_G(ab|cd) - w_G(ac|bd)` for the weighting by length, equation (4). -/
def lengthGap (G : GeneTreeData (Fin 4)) : ℝ :=
  G.weightLength quartetABCD - G.weightLength quartetACBD

/-- `Y_G = δ_G(ab|cd) - δ_G(ac|bd)`: the same gap for unweighted ASTRAL, equation (2). -/
def deltaGap (G : GeneTreeData (Fin 4)) : ℝ :=
  G.delta quartetABCD - G.delta quartetACBD

/-- `E[X] / sqrt(Var[X])`, the ratio of Propositions 2 and 3. -/
def standardizedMean {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, X ω ∂μ) / Real.sqrt (variance X μ)

/-! ### Samples of independent genes -/

/-- `P(∑_{G ∈ 𝒢} w_G(ab|cd) ≤ ∑_{G ∈ 𝒢} w_G(ac|bd))` for weighting by length (equation (4)),
where `𝒢` is a sample of `k` independent genes, each with the gene tree `G ω`, `ω ∼ μ`. -/
def probLengthWrong {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : Ω → GeneTreeData (Fin 4)) (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin k => μ).real
    {g | ∑ i, (G (g i)).weightLength quartetABCD ≤ ∑ i, (G (g i)).weightLength quartetACBD}

/-- `P(∑_{G ∈ 𝒢} δ_G(ab|cd) ≤ ∑_{G ∈ 𝒢} δ_G(ac|bd))` for unweighted ASTRAL (equation (2)), where
`𝒢` is a sample of `k` independent genes, each with the gene tree `G ω`, `ω ∼ μ`. -/
def probDeltaWrong {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (G : Ω → GeneTreeData (Fin 4)) (k : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin k => μ).real
    {g | ∑ i, (G (g i)).delta quartetABCD ≤ ∑ i, (G (g i)).delta quartetACBD}

namespace QuartetSpeciesTree

/-! ### The naive model -/

/-- **The naive model** (`model:naive`): the input gene tree `G = λ G*`, all CU branches of the
true gene tree multiplied by `λ`. -/
def naiveGeneTree (lam : ℝ) (S : QuartetSpeciesTree) (ω : Sources) : GeneTreeData (Fin 4) :=
  (TimedTree.toGeneTreeData (S.geneTree ω)).scaleLength lam

/-- `X_G` under the naive model. -/
def naiveX (lam : ℝ) (S : QuartetSpeciesTree) (ω : Sources) : ℝ :=
  lengthGap (S.naiveGeneTree lam ω)

/-- `Y_G` of the true gene tree (the input gene tree has the same topology). -/
def topoY (S : QuartetSpeciesTree) (ω : Sources) : ℝ :=
  deltaGap (TimedTree.toGeneTreeData (S.geneTree ω))

/-- `w_G(ab|cd)` under the naive model. -/
def naiveW (lam : ℝ) (S : QuartetSpeciesTree) (ω : Sources) : ℝ :=
  (S.naiveGeneTree lam ω).weightLength quartetABCD

/-! ### The scenarios -/

/-- The scenarios of the supplement, by the height `x` of `p'`, the most recent common ancestor of
`a` and `b` in the gene tree (heights from `p`).

* Caterpillar: `δ₁` (`1`) when `0 ≤ x < f` (`a`, `b` coalesce in `p–q`); `δ₂` (`2`) when
  `f ≤ x < f + y₀` (in `q–r`); `δ₃` (`3`) when `f + y₀ ≤ x` (above the root).
* Balanced, with `y` the height of `q'`, the most recent common ancestor of `c` and `d`, above
  `q`: `δ₁` when `x < x₀` (`a`, `b` coalesce in `p–r`); `δ₂` when `x₀ ≤ x` and `y < y₀` (`c`, `d`
  coalesce in `q–r` and `a`, `b` do not coalesce in `p–r`); `δ₃` when `x₀ ≤ x` and `y₀ ≤ y`. -/
def scenario : QuartetSpeciesTree → TimedTree (Fin 4) → ℕ
  | caterpillar f y₀ .., T =>
    if T.mrcaHeight {0, 1} < f then 1 else if T.mrcaHeight {0, 1} < f + y₀ then 2 else 3
  | balanced x₀ y₀ .., T =>
    if T.mrcaHeight {0, 1} < x₀ then 1
    else if T.mrcaHeight {2, 3} - (x₀ - y₀) < y₀ then 2 else 3

/-- The indicator `δ_i` of the scenario `i` for the gene tree of the sources `ω`. -/
def scenarioIndicator (S : QuartetSpeciesTree) (i : ℕ) (ω : Sources) : ℝ :=
  if S.scenario (S.geneTree ω) = i then 1 else 0

/-! ### The variable-rate model -/

end QuartetSpeciesTree

/-- A rate field on a four-taxon species tree: `ρ D h` is the multiplier (SU per CU) on the branch
above the species node with cluster `D`, at the height `h` (CU from `p`). -/
abbrev RateField : Type := Finset (Fin 4) → ℝ → ℝ

namespace QuartetSpeciesTree

/-- The branch of the species tree in which the lineage of the gene node with cluster `C` lies at
height `h`: the branch above the highest species node at or below `h` whose cluster contains `C`
(these nodes form a chain, so this is the union of their clusters). -/
def branchAt (S : QuartetSpeciesTree) (C : Finset (Fin 4)) (h : ℝ) : Finset (Fin 4) :=
  (S.clusters.filter fun D => C ⊆ D ∧ S.nodeHeight D ≤ h).sup id

/-- The SU length of the edge of the gene tree `T` above its node with cluster `C`: the integral of
the rate along the lineage of that node, from its height to the height of its parent. -/
def suLength (S : QuartetSpeciesTree) (ρ : RateField) (T : TimedTree (Fin 4))
    (C : Finset (Fin 4)) : ℝ :=
  ∫ h in T.height C..T.parentHeight C, ρ (S.branchAt C h) h

/-- **The variable-rate model** (`model:variable`): the input gene tree `G`, with the topology of
the true gene tree `T = G*` and the SU lengths given by the rate field `ρ`. -/
def suGeneTree (S : QuartetSpeciesTree) (ρ : RateField) (T : TimedTree (Fin 4)) :
    GeneTreeData (Fin 4) where
  tree := T.tree
  len := S.suLength ρ T
  supp _ := 0

/-- The input gene tree of the variable-rate model for the coalescent sources `p.1` and the rate
field `ρ p.2`, drawn independently. -/
def variableGeneTree {Ω' : Type*} (S : QuartetSpeciesTree) (ρ : Ω' → RateField)
    (p : Sources × Ω') : GeneTreeData (Fin 4) :=
  S.suGeneTree (ρ p.2) (S.geneTree p.1)

/-- `X_G` under the variable-rate model. -/
def variableX {Ω' : Type*} (S : QuartetSpeciesTree) (ρ : Ω' → RateField) (p : Sources × Ω') :
    ℝ :=
  lengthGap (S.variableGeneTree ρ p)

/-- `w_G(ab|cd)` under the variable-rate model. -/
def variableW {Ω' : Type*} (S : QuartetSpeciesTree) (ρ : Ω' → RateField) (p : Sources × Ω') :
    ℝ :=
  (S.variableGeneTree ρ p).weightLength quartetABCD

/-- The naive model is the variable-rate model with the constant rate field `λ`. -/
theorem variableGeneTree_const {Ω' : Type*} (S : QuartetSpeciesTree) (lam : ℝ)
    (p : Sources × Ω') :
    S.variableGeneTree (fun _ _ _ => lam) p = S.naiveGeneTree lam p.1 := by
  simp only [variableGeneTree, naiveGeneTree, suGeneTree, GeneTreeData.scaleLength,
    TimedTree.toGeneTreeData]
  congr 1
  funext C
  rw [suLength, intervalIntegral.integral_const, smul_eq_mul]
  ring

end QuartetSpeciesTree

/-- The paper's segments: the branch above the species node with cluster `D` is cut at the
heights `cuts D`, and its `n`-th segment (from `0`) is the part between its `n`-th and its
`(n + 1)`-th cut, so that the segment at height `h` is numbered by the cuts at or below `h`. The
segment field gives the multiplier `Λ D n` on the `n`-th segment of the branch above `D`. -/
def segmentRate (cuts : Finset (Fin 4) → Finset ℝ) (Λ : Finset (Fin 4) → ℕ → ℝ) : RateField :=
  fun D h => Λ D ((cuts D).filter (· ≤ h)).card

/-- A law of random rate fields for the variable-rate model with mean multiplier `λ` and variance
at most `ε²`: `ρ` is jointly measurable in the randomness and the height, its multipliers are
nonnegative almost surely and square integrable, and at every point of the species tree the
multiplier has mean `λ` and variance at most `ε²`. The values at different points may be
dependent in any way. -/
structure IsRateLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω') (ρ : Ω' → RateField)
    (lam ε : ℝ) : Prop where
  measurable : ∀ D, Measurable fun p : Ω' × ℝ => ρ p.1 D p.2
  nonneg : ∀ᵐ ω ∂ν, ∀ D h, 0 ≤ ρ ω D h
  memLp : ∀ D h, MemLp (fun ω => ρ ω D h) 2 ν
  mean : ∀ D h, ∫ ω, ρ ω D h ∂ν = lam
  variance_le : ∀ D h, variance (fun ω => ρ ω D h) ν ≤ ε ^ 2

/-- The paper's assumptions on the segment multipliers `Λ^I` of the variable-rate model: they are
jointly drawn from any law under which each one is nonnegative, square integrable, of mean `λ`
(`E_{S†}[Λ^I_{S†}] = λ`) and of variance at most `ε²` (`Var(Λ^I_{S†}) ≤ ε²`, the hypothesis of
Proposition 3). -/
structure IsSegmentLaw {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    (Λ : Ω' → Finset (Fin 4) → ℕ → ℝ) (lam ε : ℝ) : Prop where
  measurable : ∀ D n, Measurable fun ω => Λ ω D n
  nonneg : ∀ D n, ∀ᵐ ω ∂ν, 0 ≤ Λ ω D n
  memLp : ∀ D n, MemLp (fun ω => Λ ω D n) 2 ν
  mean : ∀ D n, ∫ ω, Λ ω D n ∂ν = lam
  variance_le : ∀ D n, variance (fun ω => Λ ω D n) ν ≤ ε ^ 2

/-- The segment model is an instance of the rate-field model. -/
theorem IsSegmentLaw.isRateLaw {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {Λ : Ω' → Finset (Fin 4) → ℕ → ℝ} {lam ε : ℝ} (h : IsSegmentLaw ν Λ lam ε)
    (cuts : Finset (Fin 4) → Finset ℝ) :
    IsRateLaw ν (fun ω => segmentRate cuts (Λ ω)) lam ε where
  measurable D := by
    have hn : Measurable fun x : ℝ => ((cuts D).filter (· ≤ x)).card := by
      simp only [Finset.card_filter]
      refine Finset.measurable_sum _ fun y _ => ?_
      exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    have hΛ : Measurable fun q : Ω' × ℕ => Λ q.1 D q.2 :=
      measurable_from_prod_countable_left fun n => h.measurable D n
    exact hΛ.comp (measurable_fst.prodMk (hn.comp measurable_snd))
  nonneg := by
    have h' : ∀ᵐ ω ∂ν, ∀ D n, 0 ≤ Λ ω D n :=
      ae_all_iff.2 fun D => ae_all_iff.2 fun n => h.nonneg D n
    filter_upwards [h'] with ω hω D x using hω D _
  memLp D x := h.memLp D _
  mean D x := h.mean D _
  variance_le D x := h.variance_le D _

end Wastral
