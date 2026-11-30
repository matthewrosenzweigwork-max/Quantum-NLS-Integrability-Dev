import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# MO-06 helper: from the fixed-point conclusion to the almost-every-point conclusion

proof:MO-06, second paragraph: for a jointly Borel event, "for every fixed `x`, almost surely"
gives "almost surely, for Lebesgue-almost every `x`" (Tonelli).  Generic; the Gaussian input
(DEF-GAUSSIAN-CLASS, MO-17) is not used here.
-/

open MeasureTheory

namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem ae_ae_of_forall_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    {p : Ω → ℝ → Prop} (hmeas : MeasurableSet {z : Ω × ℝ | p z.1 z.2})
    (h : ∀ x : ℝ, ∀ᵐ ω ∂P, p ω x) : ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure ℝ), p ω x := by
  exact (Measure.ae_ae_comm hmeas).mpr (ae_of_all _ h)

end NlsGge.InfiniteVolume.PositiveEnergy
