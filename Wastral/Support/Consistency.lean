module

public import Wastral.Support.Model
public import Wastral.Support.Theorem1
public import Phylogenetics.Tree.Splits
public import Mathlib.Probability.IdentDistrib

/-!
# Statistical consistency of weighted quartet estimators

Zhang, Mirarab 2022, the proof of Theorem 1 (supplement p. 29, equation (9)), Theorem 4's
condition (6) and Remark 1.

The proof of Theorem 1 reads "(3) guarantees a statistically consistent estimator of `S*`" as:
for every quartet `Q = {a, b, c, d}` with `S*↾Q = ab|cd`, the expected weight of `ab|cd` in a gene
exceeds that of `ac|bd` and that of `ad|bc`. This file states what this gives for the estimator
that maximizes the score (1), `W(S, 𝒢) = ∑_{G ∈ 𝒢} ∑_{Q ∈ Q(S)} w_G(S↾Q)`, when the genes are
independent and identically distributed.

* `IsIIDWeightSample P w`: the quartet weights `w i ω : QuartetTree X → ℝ` of the genes
  `i = 0, 1, 2, …` are independent, identically distributed and bounded by `1`.
* `sampleScore w k ω`: the total weight of each quartet tree over the first `k` genes; the score
  (1) of a tree `S` is `quartetSupport (sampleScore w k ω) S`.
* `IsUniqueOptimum c B`: `B` is the only binary tree of largest score.
* `Condition6 c S`: equation (6), `c(ab|cd) > max(c(ac|bd), c(ad|bc))` for every quartet tree
  `ab|cd` that `S` displays.

## Main statements

* `consistent_of_gap` (`eq:9`, `rem:1`): strict expected gaps for every quartet make `S*` the
  unique optimum, and make it satisfy (6), with probability tending to `1`.
* `inconsistent_of_reversed_gap` (`eq:9`): on four taxa, a reversed expected gap makes the
  probability that `S*` is optimal tend to `0`.
* `theorem1_four_taxa` (`thm:1`): at the point of the proof of Theorem 1 (`θ = 1/4`, `ᾱ = 1/2`,
  `β = 2/5`, worst-case bias), unweighted ASTRAL is inconsistent and wASTRAL-s is consistent.
* `theorem1_consistency` (`thm:1`): whenever the parameters of every quartet are in the strict
  `D'`, they are in the strict `D` and wASTRAL-s is consistent.
-/

@[expose] public noncomputable section

open Finset Phylogenetics Filter Topology
open MeasureTheory hiding condExp
open ProbabilityTheory

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Samples of quartet weights and the optimum of the score -/

/-- A sample of gene weights: the quartet weights `w i ω` of the genes `i = 0, 1, 2, …` are
measurable, independent, identically distributed, and bounded by `1` in absolute value (as the
weights (2)-(5) are). -/
structure IsIIDWeightSample (P : Measure Ω) (w : ℕ → Ω → QuartetTree X → ℝ) : Prop where
  measurable : ∀ i, Measurable (w i)
  indep : iIndepFun w P
  ident : ∀ i, IdentDistrib (w i) (w 0) P P
  bounded : ∀ i ω s, |w i ω s| ≤ 1

/-- The total weight `∑_{i < k} w_i(s)` of each quartet tree `s` over the first `k` genes. The
score (1) of a species tree `S` against these genes is `quartetSupport (sampleScore w k ω) S`. -/
def sampleScore (w : ℕ → Ω → QuartetTree X → ℝ) (k : ℕ) (ω : Ω) : QuartetTree X → ℝ :=
  fun s => ∑ i ∈ range k, w i ω s

/-- `B` is the unique optimum of the score for the quartet weights `c`: a binary tree whose
quartet support is larger than that of every other binary tree. -/
def IsUniqueOptimum (c : QuartetTree X → ℝ) (B : Finset (Finset X)) : Prop :=
  IsBinaryTree B ∧ ∀ T, IsBinaryTree T → T ≠ B → quartetSupport c T < quartetSupport c B

/-- **Condition (6)** of Theorem 4: for every quartet tree `ab|cd` displayed by `S`, its total
weight exceeds those of both alternatives, `c(ab|cd) > max(c(ac|bd), c(ad|bc))`. -/
def Condition6 (c : QuartetTree X → ℝ) (S : Finset (Finset X)) : Prop :=
  ∀ s, Displays S s → ∀ r ∈ s.alternatives, c r < c s

/-! ### Consistency from the expected gaps -/

/-- **Sufficiency of the quartet gaps** (`eq:9`; `rem:1`, first part). If `S*` is binary and, for
every quartet tree `s` that `S*` displays, the expected weight of `s` in a gene exceeds that of
each alternative, then with probability tending to `1` as the number `k` of genes grows, `S*` is
the unique optimum of the score and satisfies condition (6). The paper states the gaps with `≥`;
consistency needs them strict (E4). -/
theorem consistent_of_gap {P : Measure Ω} [IsProbabilityMeasure P]
    {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w) {S : Finset (Finset X)}
    (hS : IsBinaryTree S)
    (hgap : ∀ s, Displays S s → ∀ r ∈ s.alternatives, ∫ ω, w 0 ω r ∂P < ∫ ω, w 0 ω s ∂P) :
    Tendsto (fun k => P {ω | IsUniqueOptimum (sampleScore w k ω) S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | Condition6 (sampleScore w k ω) S}) atTop (𝓝 1) := by
  sorry

/-- **Necessity of the quartet gaps on four taxa** (`eq:9`). On four taxa, if `S*` is binary and
some alternative `r` of its quartet tree `s` has a strictly larger expected weight, then the
probability that `S*` is an optimum of the score tends to `0`: the estimator is inconsistent. -/
theorem inconsistent_of_reversed_gap (hX : Fintype.card X = 4) {P : Measure Ω}
    [IsProbabilityMeasure P] {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w)
    {S : Finset (Finset X)} (hS : IsBinaryTree S) {s r : QuartetTree X} (hs : Displays S s)
    (hr : r ∈ s.alternatives) (hgap : ∫ ω, w 0 ω s ∂P < ∫ ω, w 0 ω r ∂P) :
    Tendsto (fun k => P {ω | IsWQCOptimal (sampleScore w k ω) S}) atTop (𝓝 0) := by
  sorry

/-! ### Theorem 1 on four taxa -/

/-- The species tree `01|23` on the four taxa `Fin 4`, given by the sides of its splits. -/
def speciesTree4 : Finset (Finset (Fin 4)) :=
  unroot {univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}

/-- The three quartet trees on `Fin 4`, labelled as in `Wastral.Support.Model`: `0` is the
species tree's `01|23`, `1` is `02|13`, `2` is `03|12`. -/
def quartet4 : Fin 3 → QuartetTree (Fin 4) :=
  ![quartetTree 0 1 2 3 (by decide), quartetTree 0 2 1 3 (by decide),
    quartetTree 0 3 1 2 (by decide)]

/-- The quartet weights of a gene on `Fin 4` from an outcome `x = (α, t, e)` of the support model:
the quartet tree `quartet4 j` gets `f j α t e` (`deltaEst j` for unweighted ASTRAL,
`weightEst p j` for wASTRAL-s). -/
def quartetWeights4 (f : Fin 3 → ℝ → Fin 3 → Fin 3 → ℝ) (x : ℝ × Fin 3 × Fin 3) :
    QuartetTree (Fin 4) → ℝ :=
  fun s => ∑ j, if s = quartet4 j then onSample (f j) x else 0

/-- **Theorem 1 on four taxa** (`thm:1`, "there exist conditions where (3) guarantee a
statistically consistent estimator of `S*` but (2) does not"). Let the genes be independent, each
with the law of the MSC+Error+Support model for the species tree `01|23` with `θ = 1/4` (an
internal branch of `-ln 0.75` coalescent units), a quality `α` of mean `1/2` (any law on
`[0, 1]`, for instance `Beta(1/2, 1/2)`) and the worst-case bias `β = 2/5`, the point of the proof
of Theorem 1. Then the probability that the species tree is an optimum of the unweighted score
(2) tends to `0`, and the probability that it is the unique optimum of the score weighted by
support (3) tends to `1`. -/
theorem theorem1_four_taxa {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hmean : ∫ α, α ∂μ = 1 / 2)
    {g : ℕ → Ω → ℝ × Fin 3 × Fin 3} (hg : ∀ i, Measurable (g i)) (hind : iIndepFun g P)
    (hlaw : ∀ i, P.map (g i) = supportModel μ (1 / 4) (worstP (2 / 5))) :
    Tendsto (fun k => P {ω | IsWQCOptimal
        (sampleScore (fun i ω => quartetWeights4 deltaEst (g i ω)) k ω) speciesTree4})
        atTop (𝓝 0) ∧
      Tendsto (fun k => P {ω | IsUniqueOptimum
        (sampleScore (fun i ω => quartetWeights4 (weightEst (worstP (2 / 5))) (g i ω)) k ω)
          speciesTree4}) atTop (𝓝 1) := by
  sorry

/-- The genes of `theorem1_four_taxa` exist: for every valid set of parameters, some probability
space carries an independent sequence of outcomes of the support model. -/
theorem exists_supportModel_sample {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) {θ β : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) {p : Fin 3 → ℝ}
    (hp : IsBiasBounded p β) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (g : ℕ → Ω' → ℝ × Fin 3 × Fin 3),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (g i)) ∧ iIndepFun g P ∧
        ∀ i, P.map (g i) = supportModel μ θ p := by
  sorry

/-! ### Theorem 1 on any number of taxa -/

/-- The parameters `(θ_Q, ᾱ_Q, σ_α, β_Q)` of the quartet of a quartet tree `s`, with `ᾱ_Q` the mean
and `σ_α` the standard deviation of the quality law `μ s`. -/
def quartetParams (μ : QuartetTree X → Measure ℝ) (θ β : QuartetTree X → ℝ) (s : QuartetTree X) :
    ℝ × ℝ × ℝ × ℝ :=
  (θ s, ∫ α, α ∂μ s, √(variance id (μ s)), β s)

/-- The weights of a sample follow the support model on every quartet of `S`: for each quartet
tree `s` that `S` displays, with its alternatives labelled `lab s 1`, `lab s 2` (and `lab s 0 = s`),
the law of the weights `(w_0(lab s j))_j` of a gene is that of `(w_G(j))_j` under
`supportModel (μ s) (θ s) (p s)`. Each `p s` is a bias vector with bias at most `β s`, and each
`μ s` is a probability measure on `[0, 1]`. -/
structure FollowsSupportModel (P : Measure Ω) (w : ℕ → Ω → QuartetTree X → ℝ)
    (S : Finset (Finset X)) (lab : QuartetTree X → Fin 3 → QuartetTree X)
    (μ : QuartetTree X → Measure ℝ) (θ β : QuartetTree X → ℝ) (p : QuartetTree X → Fin 3 → ℝ) :
    Prop where
  lab_zero : ∀ s, Displays S s → lab s 0 = s
  lab_alt : ∀ s, Displays S s → lab s 1 ∈ s.alternatives ∧ lab s 2 ∈ s.alternatives
  lab_ne : ∀ s, Displays S s → lab s 1 ≠ lab s 2
  prob : ∀ s, Displays S s → IsProbabilityMeasure (μ s)
  support : ∀ s, Displays S s → μ s (Set.Icc 0 1)ᶜ = 0
  bias : ∀ s, Displays S s → IsBiasBounded (p s) (β s)
  law : ∀ s, Displays S s →
    P.map (fun ω j => w 0 ω (lab s j)) =
      (supportModel (μ s) (θ s) (p s)).map fun x j => onSample (weightEst (p s) j) x

/-- **Theorem 1 on any number of taxa** (`thm:1`, "the reverse is not true", with the strict sets
of E4). Let `S*` be binary and let the support weights of independent, identically distributed
genes follow the support model on every quartet. If the parameters of every quartet are in the
strict `D'` (Proposition 1 guarantees unweighted ASTRAL a positive gap), then they are in the
strict `D`, and with probability tending to `1`, `S*` is the unique optimum of the score weighted
by support (3) and satisfies condition (6). -/
theorem theorem1_consistency {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset (Finset X)}
    (hS : IsBinaryTree S) {w : ℕ → Ω → QuartetTree X → ℝ} (hw : IsIIDWeightSample P w)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : FollowsSupportModel P w S lab μ θ β p)
    (hD' : (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DprimeStrict _) :
    (fun s : {s // Displays S s} => quartetParams μ θ β s) ∈ DStrict _ ∧
      Tendsto (fun k => P {ω | IsUniqueOptimum (sampleScore w k ω) S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | Condition6 (sampleScore w k ω) S}) atTop (𝓝 1) := by
  sorry

/-- The samples of `theorem1_consistency` exist: for a binary `S`, a labelling of the quartet
trees as in `FollowsSupportModel` and valid parameters for each quartet, some probability space
carries an independent, identically distributed sample of weights that follows the support model
on every quartet. -/
theorem exists_followsSupportModel {S : Finset (Finset X)} (hS : IsBinaryTree S)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} (hlab0 : ∀ s, Displays S s → lab s 0 = s)
    (hlab : ∀ s, Displays S s → lab s 1 ∈ s.alternatives ∧ lab s 2 ∈ s.alternatives)
    (hlab12 : ∀ s, Displays S s → lab s 1 ≠ lab s 2) {μ : QuartetTree X → Measure ℝ}
    (hμ : ∀ s, Displays S s → IsProbabilityMeasure (μ s))
    (hμ1 : ∀ s, Displays S s → μ s (Set.Icc 0 1)ᶜ = 0) {θ β : QuartetTree X → ℝ}
    (hθ : ∀ s, Displays S s → θ s ∈ Set.Icc (0 : ℝ) 1) {p : QuartetTree X → Fin 3 → ℝ}
    (hp : ∀ s, Displays S s → IsBiasBounded (p s) (β s)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (w : ℕ → Ω' → QuartetTree X → ℝ),
      IsProbabilityMeasure P ∧ IsIIDWeightSample P w ∧ FollowsSupportModel P w S lab μ θ β p := by
  sorry

end Wastral
