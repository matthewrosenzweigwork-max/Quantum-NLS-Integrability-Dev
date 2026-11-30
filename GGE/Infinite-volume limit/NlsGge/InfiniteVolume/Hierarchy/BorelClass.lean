import NlsGge.InfiniteVolume.Hierarchy.BorelClassShift
import NlsGge.InfiniteVolume.Hierarchy.BorelClassInjective

/-!
# `thm:HI-12` — `measurableSet_canonicalPathClass_and_shift_invariant` (hard-chain, round 74)


`measurableSet_mixedJetClass`, `measurableSet_canonicalPathClass` (BorelClassGrowth/Energy), `shift_image_canonicalPathClass`
(BorelClassShift), `mem_canonicalPathClass_iff` (BorelClassEquiv) and `injOn_evaluateZero_canonicalPathClass`
(BorelClassInjective, via the HI-08 production theorem).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

/-- **`thm:HI-12`** -/
theorem measurableSet_canonicalPathClass_and_shift_invariant :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (aH : ℝ), 2 < aH →
      MeasurableSet mixedJetClass ∧
      MeasurableSet (canonicalPathClass c aH) ∧
      (∀ (h : FiniteTimes) (y : ℝ), shift h y '' canonicalPathClass c aH = canonicalPathClass c aH) ∧
      (∀ f : CompatiblePath, f ∈ canonicalPathClass c aH ↔
        f ∈ mixedJetClass ∧
        ∀ (n : ℕ) (T : ℝ), 0 < T → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L →
          (⨆ t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-T) T},
            ∫⁻ x in Icc (-L) L, positiveEnergy c aH (1 / 2) (levelSlice f n t) x) ≤
            ENNReal.ofReal (C * L ^ (1 + ε))) ∧
      Set.InjOn evaluateZero (canonicalPathClass c aH) :=
  fun c cminus cplus hcm hc aH haH =>
    ⟨measurableSet_mixedJetClass, measurableSet_canonicalPathClass c aH,
      shift_image_canonicalPathClass c aH, mem_canonicalPathClass_iff c aH,
      injOn_evaluateZero_canonicalPathClass c cminus cplus hcm hc aH haH⟩

end NlsGge.InfiniteVolume.Hierarchy
