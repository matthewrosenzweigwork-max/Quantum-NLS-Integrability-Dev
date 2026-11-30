import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Windows
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.WeightComparison

set_option autoImplicit false

open scoped ENNReal NNReal ContDiff
open MeasureTheory

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Consequence: MO-08 (certified) applies to every coefficient sequence with `StrongWindows`, with a constant
chosen before the sequence.  MO-07 may call this lemma; no copy of MO-08's hypotheses is needed. -/
theorem strongWindows_comparison {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (hlam : 0 < lam) (D δ₀ δ ε : ℝ) (hpar : StrongWindowParams D δ₀ δ ε) (j₀ : ℕ) :
    ∃ C : ℝ, ∀ c : ℕ → ℝ≥0, StrongWindows c D δ₀ δ ε j₀ →
      ∀ (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        completedSum p a b lam y u ≤
          ENNReal.ofReal C * (chiMass lam + sparseEnergy c p a b lam y u) := by
  obtain ⟨hD, hδ₀, hδ, hε⟩ := hpar
  obtain ⟨C, hC⟩ := positive_spatial_weight_comparison hp hb ha hlam D δ₀ δ ε hD hδ₀ hδ hε j₀
  exact ⟨C, fun c hc => hC c hc⟩

end NlsGge.InfiniteVolume.PositiveEnergy
