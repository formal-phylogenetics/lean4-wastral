module

public import Mathlib.Probability.IdentDistrib

/-!
# Composition with a measure-preserving map

If `f` carries the measure `μ` to `ν`, then `Z ∘ f` under `μ` has the law of `Z` under `ν`.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- If `f` is measure preserving from `μ` to `ν`, then `Z ∘ f` under `μ` and `Z` under `ν` are
identically distributed. -/
theorem identDistrib_comp_of_measurePreserving {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) {Z : β → γ} (hZ : AEMeasurable Z ν) :
    IdentDistrib (fun x => Z (f x)) Z μ ν where
  aemeasurable_fst := hZ.comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  aemeasurable_snd := hZ
  map_eq := by
    rw [show (fun x => Z (f x)) = Z ∘ f from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (hf.map_eq ▸ hZ) hf.measurable.aemeasurable,
      hf.map_eq]

end ProbabilityTheory
