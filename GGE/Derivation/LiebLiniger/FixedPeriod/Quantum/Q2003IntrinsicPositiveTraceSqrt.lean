import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimi

/-! The actual positive square root is named in an abstract Hilbert context,
so concrete all-sector trace identities do not repeatedly synthesize the CFC
instances through the expanded physical carrier. No operator or trace is assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- The same actual CFC positive square root, evaluated in a generic Hilbert carrier. -/
def q2003PositiveSquareRoot {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rho : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt rho

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

theorem intrinsicOccupationTraceENN_eq_HS_sqrt {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) :
    intrinsicOccupationTraceENN μ e he rho =
      NlsGge.Pilot.complexHilbertSchmidtEnergy (q2003PositiveSquareRoot rho) :=
  positiveOperator_diagonal_eq_HS_sqrt (intrinsicAllOccupationBasis μ e he) rho hrho

theorem intrinsicOccupationTraceENN_finite_iff_sqrt_HS {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) :
    intrinsicOccupationTraceENN μ e he rho < ⊤ ↔
      NlsGge.Pilot.IsComplexHilbertSchmidt (q2003PositiveSquareRoot rho) := by
  rw [intrinsicOccupationTraceENN_eq_HS_sqrt μ e he rho hrho]
  exact lt_top_iff_ne_top

end LiebLiniger.FixedPeriod.Quantum

end
