import NlsGge.InfiniteVolume.Nls.BorelClassBorel
import NlsGge.InfiniteVolume.Nls.BorelClassInjective

/-!
# NS-07: conditional assembly (PB-14 conclusions as explicit hypotheses)

CONDITIONAL INTERMEDIATE RESULT, not the certified NS-07 declaration.  The two hypotheses are
conjuncts 1 and 6 of the approved PB-14 statement

`MeasurableSet {μ | μ.1 ≪ volume}`).  The final declaration
`measurableSet_canonicalPathClass_and_shift_invariant` in `BorelClass.lean` is to be obtained from
this theorem by feeding in the certified PB-14 theorem, after which this file carries no hypotheses.
-/

noncomputable section
open scoped ENNReal
open MeasureTheory NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

open Probability

theorem measurableSet_canonicalPathClass_and_shift_invariant_of_pb14
    (hPolish : Nonempty (PolishSpace LocalPositiveMeasure))
    (hAC : MeasurableSet {μ : LocalPositiveMeasure | μ.1 ≪ (volume : Measure ℝ)})
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1) :
    MeasurableSet (borelPathClass p a b) ∧
    (∀ s y θ : ℝ, pathShift s y θ ⁻¹' borelPathClass p a b = borelPathClass p a b) ∧
    (∀ s y θ : ℝ, pathShift s y θ '' borelPathClass p a b = borelPathClass p a b) ∧
    (∀ u ∈ borelPathClass p a b, InAveragedEnergyClass p a b u) ∧
    (∀ t : ℝ, Set.InjOn (evaluate t) (borelPathClass p a b)) := by
  obtain ⟨hP⟩ := hPolish
  refine ⟨?_, pathShift_preimage_borelPathClass p a b, pathShift_image_borelPathClass p a b,
    mem_borelPathClass_inAveragedEnergyClass p a b, evaluate_injOn_borelPathClass p a b hp hb ha₀ ha₁⟩
  haveI := hP
  exact measurableSet_borelPathClass_of_pb14 hAC p a b

end NlsGge.InfiniteVolume.Nls
