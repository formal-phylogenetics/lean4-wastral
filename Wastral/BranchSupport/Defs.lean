module

public import Wastral.Score.Defs
public import Phylogenetics.Tree.Splits
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Branch support: the normalized quartet counts and localPP

Zhang, Mirarab 2022, Material and Methods, "Branch Support", and the Discussion.

Removing an internal branch `e` of a binary species tree and its four adjacent branches leaves a
quadripartition `A|B|C|D` of the species, with `(A ∪ B)|(C ∪ D)` the bipartition of `e`
(`IsQuadripartitionAt`). Every `(a, b, c, d) ∈ A × B × C × D` gives a quartet tree `ab|cd` whose
internal branch is `e` (`quadripartition_quartet`).

For the gene trees `𝒢` with a leaf in each of `A`, `B`, `C`, `D` (`genesAround`), equation (7)
defines the normalized quartet count of `e`,
`x₁ = ∑_G n_G / sqrt((1/|𝒢|) ∑_G N_G²)`, where `n_G = ∑_{A×B×C×D} w_G(ab|cd)` and
`N_G = ∑_{A×B×C×D} (w_G(ab|cd) + w_G(ac|bd) + w_G(ad|bc))` (`normalizedCount`, `x1`); `x₂`, `x₃`
are the counts of `(A ∪ C)|(B ∪ D)` and `(A ∪ D)|(B ∪ C)`. The definition of Sayyari and Mirarab
(2016) is `∑_G n_G / N_G` (`perGeneNormalizedCount`). The localPP support of `e` is
`h(x₁) / (h(x₁) + h(x₂) + h(x₃))` with
`h(x) = 2^x B(x + 1, x₁ + x₂ + x₃ - x + 2λ)(1 - I_{1/3}(x + 1, x₁ + x₂ + x₃ - x + 2λ))`
(`localPP`), `B` the beta function, `I` the regularized incomplete beta function and `λ` the birth
rate of the Yule prior (default `1/2`).

## Main statements

* `quadripartition_quartet` (`bs:quadripartition`).
* `x1_unweighted` (`bs:reduce`): with all weights `1`, (7) is (8).
* `normalizedCount_eq_perGene_of_const`, `x1_unweighted_eq_perGene` (`bs:identical`): without
  missing data, (8) agrees with the definition of Sayyari and Mirarab.
* `normalizedCount_eq_perGene_iff` (`bs:only-when`).
* `perGeneNormalizedCount_votes` (`bs:old-votes`), `normalizedCount_votes` (`bs:new-votes`).
* `totalVote_le_card` (`disc:localpp-decrease`, the part about counts).
-/

@[expose] public noncomputable section

open Finset Phylogenetics
open scoped Classical

namespace Wastral

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The quadripartition around an internal branch -/

/-- `A|B|C|D` is the quadripartition at the edge with sides `U`, `Uᶜ` of the unrooted tree `T`
(given by the sides of its splits): `A`, `B` are the sides, away from the edge, of the two edges
adjacent to it on the side `U`, which partition `U`, and `C`, `D` those on the side `Uᶜ`. -/
def IsQuadripartitionAt (T : Finset (Finset X)) (U A B C D : Finset X) : Prop :=
  U ∈ T ∧ A ∈ T ∧ B ∈ T ∧ C ∈ T ∧ D ∈ T ∧ Disjoint A B ∧ A ∪ B = U ∧ Disjoint C D ∧
    C ∪ D = Uᶜ

/-- Every internal edge of a binary tree has a quadripartition. -/
theorem exists_isQuadripartitionAt {T : Finset (Finset X)} (hT : IsBinaryTree T) {U : Finset X}
    (hU : U ∈ internalSides T) : ∃ A B C D, IsQuadripartitionAt T U A B C D := by
  sorry

/-- **The quartets around a branch** (`bs:quadripartition`). Let `A|B|C|D` be the quadripartition
at the edge `e` with sides `U = A ∪ B` and `Uᶜ = C ∪ D` of a binary tree `T`. For every
`(a, b, c, d) ∈ A × B × C × D`, `T` displays the quartet tree `ab|cd`, and `e` is the only edge of
`T` separating `{a, b}` from `{c, d}`: the sides of `T` that meet `{a, b, c, d}` in `{a, b}` or in
`{c, d}` are `U` and `Uᶜ`. -/
theorem quadripartition_quartet {T : Finset (Finset X)} (hT : IsBinaryTree T)
    {U A B C D : Finset X} (h : IsQuadripartitionAt T U A B C D) {a b c d : X} (ha : a ∈ A)
    (hb : b ∈ B) (hc : c ∈ C) (hd : d ∈ D) :
    ∃ s : QuartetTree X, s.val = {{a, b}, {c, d}} ∧ Displays T s ∧
      ∀ V ∈ T, (V ∩ s.taxa ∈ s.val ↔ V = U ∨ V = Uᶜ) := by
  sorry

/-! ### The normalized quartet counts -/

/-- The weight `w(ab|cd)` of the quartet tree with cherries `{a, b}` and `{c, d}`; `0` when
`a, b, c, d` are not distinct. -/
def pairWeight (w : QuartetTree X → ℝ) (a b c d : X) : ℝ :=
  ∑ s : QuartetTree X, if s.val = {{a, b}, {c, d}} then w s else 0

/-- `∑_{(a, b, c, d) ∈ A × B × C × D} w(ab|cd)`: the weight of the quartets around the branch that
agree with `(A ∪ B)|(C ∪ D)`. -/
def quadWeight (w : QuartetTree X → ℝ) (A B C D : Finset X) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, pairWeight w a b c d

/-- `∑_{(a, b, c, d) ∈ A × B × C × D} (w(ab|cd) + w(ac|bd) + w(ad|bc))`: the weight of all the
quartets around the branch. -/
def quadTotal (w : QuartetTree X → ℝ) (A B C D : Finset X) : ℝ :=
  quadWeight w A B C D + quadWeight w A C B D + quadWeight w A D B C

/-- The normalized count `(∑_{g ∈ 𝒢} n_g) / sqrt((1/|𝒢|) ∑_{g ∈ 𝒢} N_g²)`, the form of equations
(7) and (8). -/
def normalizedCount {ι : Type*} (𝒢 : Finset ι) (n N : ι → ℝ) : ℝ :=
  (∑ g ∈ 𝒢, n g) / Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2)

/-- The normalized count of Sayyari and Mirarab (2016), `∑_{g ∈ 𝒢} n_g / N_g`. -/
def perGeneNormalizedCount {ι : Type*} (𝒢 : Finset ι) (n N : ι → ℝ) : ℝ := ∑ g ∈ 𝒢, n g / N g

/-- The gene trees of `𝒢` with at least one leaf in each of `A`, `B`, `C`, `D`. -/
def genesAround {ι : Type*} (𝒢 : Finset ι) (G : ι → GeneTreeData X) (A B C D : Finset X) :
    Finset ι :=
  𝒢.filter fun g => (A ∩ (G g).leafSet).Nonempty ∧ (B ∩ (G g).leafSet).Nonempty ∧
    (C ∩ (G g).leafSet).Nonempty ∧ (D ∩ (G g).leafSet).Nonempty

/-- **Equation (7)** (`eq:7`): the normalized quartet count `x₁` of the branch with quadripartition
`A|B|C|D`, for the gene trees `G g`, `g ∈ 𝒢`, and a weighting `wt` (one of equations (2)-(5)).
The counts `x₂` and `x₃` of `(A ∪ C)|(B ∪ D)` and `(A ∪ D)|(B ∪ C)` are `x1 wt 𝒢 G A C B D` and
`x1 wt 𝒢 G A D B C`. -/
def x1 (wt : GeneTreeData X → QuartetTree X → ℝ) {ι : Type*} (𝒢 : Finset ι)
    (G : ι → GeneTreeData X) (A B C D : Finset X) : ℝ :=
  normalizedCount (genesAround 𝒢 G A B C D) (fun g => quadWeight (wt (G g)) A B C D)
    (fun g => quadTotal (wt (G g)) A B C D)

/-- `n_g`: the number of the quartets `(a, b, c, d) ∈ A × B × C × D` that the gene tree displays
as `ab|cd`, compatible with `(A ∪ B)|(C ∪ D)`. -/
def compatibleCount (G : GeneTreeData X) (A B C D : Finset X) : ℕ :=
  #((A ×ˢ B ×ˢ C ×ˢ D).filter fun x =>
    ∃ s : QuartetTree X, s.val = {{x.1, x.2.1}, {x.2.2.1, x.2.2.2}} ∧ G.Displays s)

/-- `N_g = |A ∩ L_g| × |B ∩ L_g| × |C ∩ L_g| × |D ∩ L_g|`: the number of the quartets around the
branch present in the gene tree. -/
def presentCount (G : GeneTreeData X) (A B C D : Finset X) : ℕ :=
  #(A ∩ G.leafSet) * #(B ∩ G.leafSet) * #(C ∩ G.leafSet) * #(D ∩ G.leafSet)

/-- **All weights `1`** (`bs:reduce`; `eq:8`). For unweighted ASTRAL (weights (2)) and valid gene
trees, equation (7) becomes equation (8), `x₁ = ∑_g n_g / sqrt((1/|𝒢|) ∑_g N_g²)`, with `n_g`
the number of quartets around the branch compatible with `(A ∪ B)|(C ∪ D)` and `N_g` the number of
quartets around the branch present in the gene tree `g`. -/
theorem x1_unweighted {ι : Type*} (𝒢 : Finset ι) (G : ι → GeneTreeData X)
    (hG : ∀ g ∈ 𝒢, (G g).IsValid) {A B C D : Finset X} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    x1 GeneTreeData.weightUnweighted 𝒢 G A B C D =
      normalizedCount (genesAround 𝒢 G A B C D) (fun g => (compatibleCount (G g) A B C D : ℝ))
        (fun g => (presentCount (G g) A B C D : ℝ)) := by
  sorry

/-- **No missing data, counts** (`bs:identical`). When every gene has the same positive number
`N` of quartets around the branch, the normalized count (8) is the count of Sayyari and Mirarab,
`∑_g n_g / N_g`. -/
theorem normalizedCount_eq_perGene_of_const {ι : Type*} (𝒢 : Finset ι) (n N : ι → ℝ) {N₀ : ℝ}
    (hN : ∀ g ∈ 𝒢, N g = N₀) (hN₀ : 0 < N₀) :
    normalizedCount 𝒢 n N = perGeneNormalizedCount 𝒢 n N := by
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · simp [normalizedCount, perGeneNormalizedCount]
  · have hc : (0 : ℝ) < #𝒢 := by exact_mod_cast hne.card_pos
    have hs : ∑ g ∈ 𝒢, N g ^ 2 = #𝒢 * N₀ ^ 2 := by
      rw [sum_congr rfl (fun g hg => by rw [hN g hg]), sum_const, nsmul_eq_mul]
    simp only [normalizedCount, perGeneNormalizedCount]
    rw [hs, show 1 / (#𝒢 : ℝ) * (#𝒢 * N₀ ^ 2) = N₀ ^ 2 by field_simp, Real.sqrt_sq hN₀.le,
      sum_div]
    exact sum_congr rfl fun g hg => by rw [hN g hg]

/-- **No missing data** (`bs:identical`). "When all weights are set to 1, as in ASTRAL-III, the new
definition is identical to the original one in the absence of missing data": if every gene tree
has all the species of `A`, `B`, `C`, `D`, the count (7) with weights (2) is
`∑_g n_g / N_g`. -/
theorem x1_unweighted_eq_perGene {ι : Type*} (𝒢 : Finset ι) (G : ι → GeneTreeData X)
    (hG : ∀ g ∈ 𝒢, (G g).IsValid) {A B C D : Finset X} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hfull : ∀ g ∈ 𝒢, A ∪ B ∪ C ∪ D ⊆ (G g).leafSet) :
    x1 GeneTreeData.weightUnweighted 𝒢 G A B C D =
      perGeneNormalizedCount (genesAround 𝒢 G A B C D)
        (fun g => (compatibleCount (G g) A B C D : ℝ))
        (fun g => (presentCount (G g) A B C D : ℝ)) := by
  sorry

/-- **Only when all `N_g` are equal** (`bs:only-when`). For positive numbers `N_g` of quartets
around the branch, the count (8) agrees with `∑_g n_g / N_g` for every count vector
`0 ≤ n_g ≤ N_g` exactly when all the `N_g` are equal. -/
theorem normalizedCount_eq_perGene_iff {ι : Type*} (𝒢 : Finset ι) (N : ι → ℝ)
    (hN : ∀ g ∈ 𝒢, 0 < N g) :
    (∀ n : ι → ℝ, (∀ g ∈ 𝒢, 0 ≤ n g ∧ n g ≤ N g) →
        normalizedCount 𝒢 n N = perGeneNormalizedCount 𝒢 n N) ↔
      ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, N g = N g' := by
  sorry

/-- **Votes under the count of Sayyari and Mirarab** (`bs:old-votes`). Each gene votes `1`:
when the counts `n¹_g, n²_g, n³_g` of the three topologies add up to `N_g ≠ 0`,
`x₁ + x₂ + x₃ = |𝒢|`. -/
theorem perGeneNormalizedCount_votes {ι : Type*} (𝒢 : Finset ι) (n₁ n₂ n₃ N : ι → ℝ)
    (h : ∀ g ∈ 𝒢, n₁ g + n₂ g + n₃ g = N g) (hN : ∀ g ∈ 𝒢, N g ≠ 0) :
    perGeneNormalizedCount 𝒢 n₁ N + perGeneNormalizedCount 𝒢 n₂ N +
      perGeneNormalizedCount 𝒢 n₃ N = #𝒢 := by
  simp only [perGeneNormalizedCount, ← sum_add_distrib]
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_congr rfl fun g hg => ?_
  rw [← add_div, ← add_div, h g hg, div_self (hN g hg)]

/-- **Votes under the normalized count** (`bs:new-votes`). With (8) (or (7)), each gene votes in
proportion to its number (or weight) `N_g` of quartets around the branch: when the counts of the
three topologies add up to `N_g`, `x₁ + x₂ + x₃ = ∑_g N_g / sqrt((1/|𝒢|) ∑_g N_g²)`. -/
theorem normalizedCount_votes {ι : Type*} (𝒢 : Finset ι) (n₁ n₂ n₃ N : ι → ℝ)
    (h : ∀ g ∈ 𝒢, n₁ g + n₂ g + n₃ g = N g) :
    normalizedCount 𝒢 n₁ N + normalizedCount 𝒢 n₂ N + normalizedCount 𝒢 n₃ N =
      ∑ g ∈ 𝒢, N g / Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) := by
  simp only [normalizedCount, ← add_div, ← sum_add_distrib, ← sum_div]
  congr 1
  exact sum_congr rfl h

/-- **The total vote decreases** (`disc:localpp-decrease`, the part about counts). The Discussion
says that "all else being equal, this change will decrease the localPP". What the counts show:
for positive numbers `N_g` of quartets around the branch, the total vote of the genes under (8),
`∑_g N_g / sqrt((1/|𝒢|) ∑_g N_g²)`, is at most their total vote `|𝒢|` under the count of Sayyari
and Mirarab, with equality exactly when all the `N_g` are equal. -/
theorem totalVote_le_card {ι : Type*} (𝒢 : Finset ι) (N : ι → ℝ) (hN : ∀ g ∈ 𝒢, 0 < N g) :
    ∑ g ∈ 𝒢, N g / Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) ≤ #𝒢 ∧
      (∑ g ∈ 𝒢, N g / Real.sqrt (1 / (#𝒢 : ℝ) * ∑ g ∈ 𝒢, N g ^ 2) = #𝒢 ↔
        ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, N g = N g') := by
  sorry

/-! ### localPP -/

/-- The regularized incomplete beta function
`I_x(a, b) = (1 / B(a, b)) ∫_0^x t^{a-1} (1 - t)^{b-1} dt`. -/
def incBetaReg (x a b : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..x, t ^ (a - 1) * (1 - t) ^ (b - 1)) / ProbabilityTheory.beta a b

/-- For `a, b > 0` and `x ∈ [0, 1]`, `I_x(a, b)` is the distribution function of the beta law
`Beta(a, b)` at `x`. -/
theorem incBetaReg_eq_betaMeasure {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    incBetaReg x a b = (ProbabilityTheory.betaMeasure a b (Set.Iic x)).toReal := by
  sorry

/-- The function `h(x) = 2^x B(x + 1, s - x + 2λ)(1 - I_{1/3}(x + 1, s - x + 2λ))` of localPP, with
`s = x₁ + x₂ + x₃` and `λ` the birth rate of the Yule prior. -/
def localPPWeight (lam s x : ℝ) : ℝ :=
  (2 : ℝ) ^ x * ProbabilityTheory.beta (x + 1) (s - x + 2 * lam) *
    (1 - incBetaReg (1 / 3) (x + 1) (s - x + 2 * lam))

/-- **localPP** (`localpp`): the support `h(x₁) / (h(x₁) + h(x₂) + h(x₃))` of the branch whose
quartet counts are `x₁` (its own topology), `x₂`, `x₃`, for the Yule birth rate `λ = lam`. -/
def localPP (lam x₁ x₂ x₃ : ℝ) : ℝ :=
  localPPWeight lam (x₁ + x₂ + x₃) x₁ /
    (localPPWeight lam (x₁ + x₂ + x₃) x₁ + localPPWeight lam (x₁ + x₂ + x₃) x₂ +
      localPPWeight lam (x₁ + x₂ + x₃) x₃)

/-- localPP with the default birth rate `λ = 1/2`. -/
def localPPDefault (x₁ x₂ x₃ : ℝ) : ℝ := localPP (1 / 2) x₁ x₂ x₃

end Wastral
