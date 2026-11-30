import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedRemainderTails
import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05.WithMO17

/-!


* the certified MO-17 theorem `physicalGaussian_absolute_localized_trace` (via `WithMO17.lean`), and
* conjunct (1) of the certified MO-15 theorem `localized_scalar_remainder_tails`
  (`LocalizedRemainderTails.lean`, integration commit 76549ce6).
`MO15ScalarTailStatement` is conjunct (1) with the plain definitions `weightedRemainder` /
`localizedRemainder` unfolded to `remainderIntegral ∘ convexFieldOfCoeffs`; the bridge is definitional.
-/
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Specification
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The certified MO-15 conjunct (1) has the type recorded in `MO05.MO15ScalarTailStatement`. -/
theorem mo15ScalarTailStatement : MO05.MO15ScalarTailStatement :=
  fun p b hp hb sc hS s hs1 hs2 σ hσ1 hσ2 φ hφ hφc hφG B a ha0 haB =>
    (localized_scalar_remainder_tails p b hp hb sc hS s hs1 hs2 σ hσ1 hσ2 φ hφ hφc hφG
      B a ha0 haB).1

theorem absolute_coefficient_interval_divergence
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hP : LocallyGaussianAC p b hp hb sc hsc P) :
    ∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
      ∀ u ∈ E, ∀ I : Set ℝ, I.OrdConnected → 0 < volume I →
        ∀ J₀ : ℕ, ∫⁻ x in I, absoluteEnergy β 0 J₀ u x = ⊤ :=
  MO05.absolute_coefficient_interval_divergence_of_MO15 mo15ScalarTailStatement
    p b hp hb sc hsc β hβ P hP

end NlsGge.InfiniteVolume.PositiveEnergy
