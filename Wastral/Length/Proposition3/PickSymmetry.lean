module

public import Wastral.Length.Proposition3.Measurable
public import Mathlib.Probability.ConditionalProbability

/-!
# Exchanging the choices of the coalescing pairs preserves the law of the sources

The choices of the coalescing pairs are uniform and independent of the waiting times, so a map of
the sources that keeps the waiting times and acts on the choices by an involution (depending
measurably on the waiting times) preserves their law (`measurePreserving_of_pickInvolution`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace Wastral

/-- The law of the choices of the coalescing pairs. -/
def picksLaw : Measure ((Fin 3 → Fin 3) × (Fin 3 → Fin 6)) :=
  (Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 3))).prod
    (Measure.pi fun _ : Fin 3 => uniformOn (Set.univ : Set (Fin 6)))

instance : IsProbabilityMeasure picksLaw := by
  unfold picksLaw; infer_instance

theorem sourcesLaw_eq : sourcesLaw = (Measure.pi fun _ : Fin 3 => Measure.pi fun k : Fin 3 =>
    expMeasure (coalescenceRate ((k : ℕ) + 2))).prod picksLaw := rfl

theorem uniformOn_univ_singleton {n : ℕ} [NeZero n] (a : Fin n) :
    uniformOn (Set.univ : Set (Fin n)) {a} = (Measure.count (Set.univ : Set (Fin n)))⁻¹ := by
  rw [uniformOn, cond_apply MeasurableSet.univ, Set.univ_inter, Measure.count_singleton, mul_one]

/-- The law of the choices gives the same mass to every outcome. -/
theorem picksLaw_singleton (x y : (Fin 3 → Fin 3) × (Fin 3 → Fin 6)) :
    picksLaw {x} = picksLaw {y} := by
  unfold picksLaw
  rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
    Measure.pi_singleton]
  simp only [uniformOn_univ_singleton]

/-- The law of the choices is invariant under every bijection of the choices. -/
theorem picksLaw_preimage {β : (Fin 3 → Fin 3) × (Fin 3 → Fin 6) →
    (Fin 3 → Fin 3) × (Fin 3 → Fin 6)} (hβ : Function.Involutive β)
    (E : Set ((Fin 3 → Fin 3) × (Fin 3 → Fin 6))) : picksLaw (β ⁻¹' E) = picksLaw E := by
  have hmap : picksLaw.map β = picksLaw := by
    refine Measure.ext_of_singleton fun x => ?_
    rw [Measure.map_apply (measurable_of_countable β) (measurableSet_singleton x)]
    have : β ⁻¹' {x} = {β x} := by
      ext p; simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h; rw [← h, hβ p]
      · intro h; rw [h, hβ x]
    rw [this, picksLaw_singleton]
  have := congrArg (fun μ => μ E) hmap
  rwa [Measure.map_apply (measurable_of_countable β) (Set.Finite.measurableSet (Set.toFinite E))]
    at this

/-- **A map of the sources that keeps the waiting times and acts on the choices of the pairs by
an involution preserves the law of the sources.** -/
theorem measurePreserving_of_pickInvolution {τ : Sources → Sources} (hτ : Measurable τ)
    (h1 : ∀ ω, (τ ω).1 = ω.1) (hinv : ∀ ω, τ (τ ω) = ω) :
    MeasurePreserving τ sourcesLaw sourcesLaw := by
  refine ⟨hτ, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hτ hs, sourcesLaw_eq, Measure.prod_apply (hτ hs), Measure.prod_apply hs]
  refine lintegral_congr fun c => ?_
  -- the action on the choices at the waiting times `c`
  set β : (Fin 3 → Fin 3) × (Fin 3 → Fin 6) → (Fin 3 → Fin 3) × (Fin 3 → Fin 6) :=
    fun p => (τ (c, p)).2 with hβ_def
  have hτc : ∀ p, τ (c, p) = (c, β p) := fun p => Prod.ext (h1 (c, p)) rfl
  have hβ : Function.Involutive β := by
    intro p
    have := hinv (c, p)
    rw [hτc, hτc] at this
    exact (Prod.ext_iff.1 this).2
  have : Prod.mk c ⁻¹' (τ ⁻¹' s) = β ⁻¹' (Prod.mk c ⁻¹' s) := by
    ext p; simp only [mem_preimage, hτc]
  rw [this, picksLaw_preimage hβ]

end Wastral
