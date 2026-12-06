module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Theorem 1: weighting by support is consistent on a strictly larger set of parameters

Zhang, Mirarab 2022, Material and Methods, Theorem 1; its proof in the supplement, pp. 29-30.

Proposition 1 bounds the expected gap between the species tree's topology and an alternative,
for one quartet `Q`, from below by `boundUnweighted θ_Q ᾱ_Q β_Q` for unweighted ASTRAL and by
`boundWeighted θ_Q ᾱ_Q σ_α β_Q` for wASTRAL-s. The proof of Theorem 1 reads "guaranteed
statistical consistency" as these bounds being nonnegative for every quartet: the parameter
families `(θ_Q, ᾱ_Q, σ_α, β_Q) ∈ [0, 1]⁴`, one per quartet `Q : ι`, form the sets `Dprime ι`
(unweighted) and `D ι` (weighted), and the theorem is `Dprime ι ⊊ D ι`.

Consistency needs the strict inequalities (E5): a zero gap leaves the species tree tied with an
alternative. The strict sets `DprimeStrict ι ⊊ DStrict ι` nest in the same way
(`theorem1_strict`); `Wastral.Support.Consistency` turns them into statements about estimators.

## Main statements

* `theorem1_identity`: the identity of the supplement, p. 30.
* `theorem1_point`: the values `-1/120` and `7/720 + 19σ²/180` at `θ = 0.25`, `ᾱ = 0.5`,
  `β = 0.4`.
* `theorem1`: `Dprime ι ⊂ D ι` for a nonempty set of quartets; `theorem1_strict`: the same for
  the strict sets.
-/

@[expose] public noncomputable section

namespace Wastral

/-- The cube `[0, 1]⁴` of the parameters `(θ_Q, ᾱ_Q, σ_α, β_Q)`. -/
def unitCube4 : Set (ℝ × ℝ × ℝ × ℝ) :=
  Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- The lower bound of Proposition 1 for unweighted ASTRAL: `θ ᾱ - (2/3)(1 - ᾱ) β`. -/
def boundUnweighted (θ α β : ℝ) : ℝ := θ * α - 2 / 3 * (1 - α) * β

/-- The lower bound of Proposition 1 for wASTRAL-s, with `σ` the standard deviation `σ_α`:
`(1/9) θ (3 + 2β)(ᾱ² + σ²) + (2/9)(3 - β) θ ᾱ - (4/9)(1 - ᾱ) β`. -/
def boundWeighted (θ α σ β : ℝ) : ℝ :=
  1 / 9 * θ * (3 + 2 * β) * (α ^ 2 + σ ^ 2) + 2 / 9 * (3 - β) * θ * α - 4 / 9 * (1 - α) * β

/-- `D'`: the families of parameters `(θ_Q, ᾱ_Q, σ_α, β_Q) ∈ [0, 1]⁴`, one for each quartet
`Q : ι`, under which Proposition 1 guarantees a nonnegative expected gap for unweighted ASTRAL. -/
def Dprime (ι : Type*) : Set (ι → ℝ × ℝ × ℝ × ℝ) :=
  {x | ∀ Q, x Q ∈ unitCube4 ∧ 0 ≤ boundUnweighted (x Q).1 (x Q).2.1 (x Q).2.2.2}

/-- `D`: the families of parameters `(θ_Q, ᾱ_Q, σ_α, β_Q) ∈ [0, 1]⁴`, one for each quartet
`Q : ι`, under which Proposition 1 guarantees a nonnegative expected gap for wASTRAL-s. -/
def D (ι : Type*) : Set (ι → ℝ × ℝ × ℝ × ℝ) :=
  {x | ∀ Q, x Q ∈ unitCube4 ∧ 0 ≤ boundWeighted (x Q).1 (x Q).2.1 (x Q).2.2.1 (x Q).2.2.2}

/-- The strict version of `Dprime` (E5): the bound of unweighted ASTRAL is positive for every
quartet. -/
def DprimeStrict (ι : Type*) : Set (ι → ℝ × ℝ × ℝ × ℝ) :=
  {x | ∀ Q, x Q ∈ unitCube4 ∧ 0 < boundUnweighted (x Q).1 (x Q).2.1 (x Q).2.2.2}

/-- The strict version of `D` (E5): the bound of wASTRAL-s is positive for every quartet. -/
def DStrict (ι : Type*) : Set (ι → ℝ × ℝ × ℝ × ℝ) :=
  {x | ∀ Q, x Q ∈ unitCube4 ∧ 0 < boundWeighted (x Q).1 (x Q).2.1 (x Q).2.2.1 (x Q).2.2.2}

/-- **The identity in the proof of Theorem 1** (`thm:1`, supplement p. 30):
`boundWeighted θ ᾱ σ β = (1/9) θ (3 + 2β) σ² + (1/3) θ (1 - θ) ᾱ² + ((1/3) θ ᾱ + 2/3) ·
boundUnweighted θ ᾱ β`. -/
theorem theorem1_identity (θ α σ β : ℝ) :
    boundWeighted θ α σ β =
      1 / 9 * θ * (3 + 2 * β) * σ ^ 2 + 1 / 3 * θ * (1 - θ) * α ^ 2 +
        (1 / 3 * θ * α + 2 / 3) * boundUnweighted θ α β := by
  unfold boundWeighted boundUnweighted
  ring

/-- **The point of the proof of Theorem 1** (`thm:1`, supplement p. 30). At `θ = 0.25`,
`ᾱ = 0.5`, `β = 0.4`, the bound of unweighted ASTRAL is `-1/120 < 0` and that of wASTRAL-s is
`7/720 + 19σ²/180 > 0`. -/
theorem theorem1_point :
    boundUnweighted (1 / 4) (1 / 2) (2 / 5) = -1 / 120 ∧
      ∀ σ : ℝ, boundWeighted (1 / 4) (1 / 2) σ (2 / 5) = 7 / 720 + 19 / 180 * σ ^ 2 := by
  refine ⟨by norm_num [boundUnweighted], fun σ => ?_⟩
  unfold boundWeighted
  ring

/-- The bound of wASTRAL-s is nonnegative wherever that of unweighted ASTRAL is, on `[0, 1]⁴`. -/
theorem boundWeighted_nonneg {θ α σ β : ℝ} (h : (θ, α, σ, β) ∈ unitCube4)
    (hu : 0 ≤ boundUnweighted θ α β) : 0 ≤ boundWeighted θ α σ β := by
  obtain ⟨⟨hθ0, hθ1⟩, ⟨hα0, -⟩, -, ⟨hβ0, -⟩⟩ := h
  rw [theorem1_identity]
  have h1 : 0 ≤ 1 / 9 * θ * (3 + 2 * β) * σ ^ 2 := by positivity
  have h2 : 0 ≤ 1 / 3 * θ * (1 - θ) * α ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 3 * θ * α + 2 / 3) * boundUnweighted θ α β :=
    mul_nonneg (by positivity) hu
  linarith

/-- The bound of wASTRAL-s is positive wherever that of unweighted ASTRAL is, on `[0, 1]⁴`. -/
theorem boundWeighted_pos {θ α σ β : ℝ} (h : (θ, α, σ, β) ∈ unitCube4)
    (hu : 0 < boundUnweighted θ α β) : 0 < boundWeighted θ α σ β := by
  obtain ⟨⟨hθ0, hθ1⟩, ⟨hα0, -⟩, -, ⟨hβ0, -⟩⟩ := h
  rw [theorem1_identity]
  have h1 : 0 ≤ 1 / 9 * θ * (3 + 2 * β) * σ ^ 2 := by positivity
  have h2 : 0 ≤ 1 / 3 * θ * (1 - θ) * α ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have h3 : 0 < (1 / 3 * θ * α + 2 / 3) * boundUnweighted θ α β :=
    mul_pos (by positivity) hu
  linarith

/-- The parameters of `theorem1_point` with `σ_α = 0`, for every quartet, are in `D` (even in
`DStrict`) and not in `D'`. -/
theorem theorem1_point_mem (ι : Type*) [Nonempty ι] :
    (fun _ : ι => ((1 / 4 : ℝ), (1 / 2 : ℝ), (0 : ℝ), (2 / 5 : ℝ))) ∈ DStrict ι \ Dprime ι := by
  refine ⟨fun _ => ⟨?_, ?_⟩, fun h => ?_⟩
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num
  · norm_num [boundWeighted]
  · obtain ⟨Q⟩ := ‹Nonempty ι›
    have := (h Q).2
    norm_num [boundUnweighted] at this

/-- **Theorem 1** (`thm:1`). For a nonempty set `ι` of quartets, the parameters under which
unweighted ASTRAL is guaranteed to be consistent form a proper subset of those under which
wASTRAL-s is: `D' ⊊ D`. The inclusion is "the reverse is not true"; a family in `D \ D'` gives
"conditions where (3) guarantee a statistically consistent estimator of `S*` but (2) does not". -/
theorem theorem1 (ι : Type*) [Nonempty ι] : Dprime ι ⊂ D ι := by
  refine ⟨fun x hx Q => ⟨(hx Q).1, ?_⟩, fun h => ?_⟩
  · obtain ⟨hc, hu⟩ := hx Q
    exact boundWeighted_nonneg hc hu
  · have hmem := theorem1_point_mem ι
    obtain ⟨Q⟩ := ‹Nonempty ι›
    have h1 := h (fun Q' => ⟨(hmem.1 Q').1, (hmem.1 Q').2.le⟩)
    exact hmem.2 h1

/-- **Theorem 1, strict version** (`thm:1`, E5). The strict sets nest in the same way:
`DprimeStrict ι ⊊ DStrict ι` for a nonempty set `ι` of quartets. -/
theorem theorem1_strict (ι : Type*) [Nonempty ι] : DprimeStrict ι ⊂ DStrict ι := by
  refine ⟨fun x hx Q => ⟨(hx Q).1, ?_⟩, fun h => ?_⟩
  · obtain ⟨hc, hu⟩ := hx Q
    exact boundWeighted_pos hc hu
  · have hmem := theorem1_point_mem ι
    obtain ⟨Q⟩ := ‹Nonempty ι›
    have h1 := h hmem.1 Q
    have := h1.2
    norm_num [boundUnweighted] at this

end Wastral
