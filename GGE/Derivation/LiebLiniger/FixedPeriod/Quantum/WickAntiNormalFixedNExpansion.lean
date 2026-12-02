import LiebLiniger.FixedPeriod.Quantum.FixedNHusimiBalancedAntiNormal
import LiebLiniger.FixedPeriod.Quantum.Q2014FixedNWordExpansion

/-! Actual balanced word component from the same full physical state. The
normal-order expansion is imported from its exact split core. -/
noncomputable section
open MeasureTheory
open scoped DirectSum InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- Actual balanced complete-sector anti-normal operator is the SAME physical
core word product; this is a literal source-word sector calculation. -/
theorem sourceFixedNFiniteParticleExpectation_balanced_words (ε : ℝ)
    (N r : ℕ) (gs hs : Fin r → Lp ℂ 2 μ) (ψ : SymmetricSector μ N) :
    sourceFixedNFiniteParticleExpectation μ N ψ
      (sourceFiniteParticleAnnihilationWord μ ε r gs *
        sourceFiniteParticleCreationWord μ ε r hs) =
      inner ℂ ψ (sourceWickBalancedAntiNormalSector μ ε N r gs hs ψ) := by
  change inner ℂ ψ
    (DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) N
      (sourceFiniteParticleAnnihilationWord μ ε r gs
        (sourceFiniteParticleCreationWord μ ε r hs
          (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) N ψ)))) = _
  rw [sourceFiniteParticleCreationWord_lof, sourceFiniteParticleAnnihilationWord_lof,
    DirectSum.component.lof_self]
  rfl

end LiebLiniger.FixedPeriod.Quantum
