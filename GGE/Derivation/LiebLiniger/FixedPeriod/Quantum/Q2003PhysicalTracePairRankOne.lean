import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalTracePairNamedRoot

/-! Actual physical positive finite-trace rank-one trace-pair identity using
the accepted named square root and the same genuine all-sector state. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Every rank-one test on the actual positive finite-trace Fock operator
is its actual off-diagonal matrix element. -/
theorem intrinsicPositiveTracePair_rankOne {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) (hfinite : intrinsicOccupationTraceENN μ e he rho < ⊤)
    (x y : IntrinsicFiniteModeFock μ e) :
    positiveOperatorTracePair (intrinsicAllOccupationBasis μ e he) rho
      (InnerProductSpace.rankOne ℂ x y) = inner ℂ y (rho x) := by
  have hS := (intrinsicOccupationTraceENN_finite_iff_sqrt_HS μ e he rho hrho).mp hfinite
  exact positiveOperatorTracePair_rankOne (intrinsicAllOccupationBasis μ e he)
    rho hrho hS x y

end LiebLiniger.FixedPeriod.Quantum

end
