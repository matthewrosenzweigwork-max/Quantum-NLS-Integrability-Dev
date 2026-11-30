import NlsGge.InfiniteVolume.Nls.BorelClassConditional
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasures

/-!
# NS-07: Borel and shift-invariant NLS path class


`measurableSet_canonicalPathClass_and_shift_invariant_of_pb14` with the certified PB-14 theorem
(conjuncts 1 and 6: Polish vague topology, Borel absolute-continuity locus).
-/

noncomputable section
open NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

theorem measurableSet_canonicalPathClass_and_shift_invariant
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1) :
    MeasurableSet (borelPathClass p a b) ∧
    (∀ s y θ : ℝ, pathShift s y θ ⁻¹' borelPathClass p a b = borelPathClass p a b) ∧
    (∀ s y θ : ℝ, pathShift s y θ '' borelPathClass p a b = borelPathClass p a b) ∧
    (∀ u ∈ borelPathClass p a b, InAveragedEnergyClass p a b u) ∧
    (∀ t : ℝ, Set.InjOn (evaluate t) (borelPathClass p a b)) :=
  measurableSet_canonicalPathClass_and_shift_invariant_of_pb14
    (NlsGge.InfiniteVolume.Probability.polish_localPositiveMeasures_and_borel_ac).1
    (NlsGge.InfiniteVolume.Probability.polish_localPositiveMeasures_and_borel_ac).2.2.2.2.2.1
    p a b hp hb ha₀ ha₁

end NlsGge.InfiniteVolume.Nls
