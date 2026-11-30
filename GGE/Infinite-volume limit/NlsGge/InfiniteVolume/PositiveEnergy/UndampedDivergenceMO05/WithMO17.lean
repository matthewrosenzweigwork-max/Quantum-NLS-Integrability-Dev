import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05.IntervalDivergence
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianDivergence

/-!
# MO-05 (hard-chain): discharge of the MO-17 hypothesis by the CERTIFIED MO-17 theorem

MO-17 certified at integration commit c24952b5 (`physicalGaussian_absolute_localized_trace`,
GaussianDivergence.lean, byte-identical in q1).  The remaining hypothesis is MO-15 conjunct (1) only.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO05

open NlsGge.Specification NlsGge.Signed NlsGge.InfiniteVolume

/-- The certified MO-17 command has the type recorded in `MO17AbsoluteTraceStatement`. -/
theorem mo17AbsoluteTraceStatement : MO17AbsoluteTraceStatement :=
  fun p b hp hb sc hsc β hβ L hL χ hχ hχper hχne J₀ =>
    physicalGaussian_absolute_localized_trace p b hp hb sc hsc β hβ L hL χ hχ hχper hχne J₀

/-- MO-05, conditional ONLY on conjunct (1) of the approved MO-15 statement. -/
theorem absolute_coefficient_interval_divergence_of_MO15
    (H15 : MO15ScalarTailStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hP : LocallyGaussianAC p b hp hb sc hsc P) :
    ∃ E : Set SmoothLocal, MeasurableSet E ∧ P E = 1 ∧
      ∀ u ∈ E, ∀ I : Set ℝ, I.OrdConnected → 0 < volume I →
        ∀ J₀ : ℕ, ∫⁻ x in I, absoluteEnergy β 0 J₀ u x = ⊤ :=
  absolute_coefficient_interval_divergence_of_MO15_MO17 H15 mo17AbsoluteTraceStatement
    p b hp hb sc hsc β hβ P hP

end NlsGge.InfiniteVolume.PositiveEnergy.MO05
