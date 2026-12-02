import LiebLiniger.FixedPeriod.Quantum.Q4001FirstContractionReal

/-! Compatibility of the actual real and complex L² inner products. Their
literal instances need not be definitionally identical: prove equality through
the actual integrals, with integrability before taking real parts. -/
noncomputable section
open MeasureTheory
open scoped ClosedSubmodule ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- The real L² inner product is the real part of the complex L² inner
product, with both sides interpreted through their actual existing instances. -/
theorem q4001Lp_real_inner_eq_re (u v : Lp ℂ 2 μ) :
    inner ℝ u v = (inner ℂ u v).re := by
  calc
    _ = ∫ x, inner ℝ (u x) (v x) ∂μ := MeasureTheory.L2.inner_def u v
    _ = ∫ x, (inner ℂ (u x) (v x)).re ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [Complex.inner, RCLike.inner_apply, mul_comm]
    _ = (inner ℂ u v).re := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u v)

end LiebLiniger.FixedPeriod.Quantum
