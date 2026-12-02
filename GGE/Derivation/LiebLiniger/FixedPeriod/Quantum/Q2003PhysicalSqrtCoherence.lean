import LiebLiniger.FixedPeriod.Quantum.Q2003IntrinsicPositiveTraceSqrt

/-! Checked mathematical identification of the named generic square root,
including its actual full finite-mode Fock quadratic form. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- The named operation is literally the existing continuous-functional-calculus square root. -/
theorem q2003PositiveSquareRoot_eq_CFC {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rho : H →L[ℂ] H) : q2003PositiveSquareRoot rho = CFC.sqrt rho := rfl

/-- For every positive operator the named root is positive. -/
theorem q2003PositiveSquareRoot_isPositive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rho : H →L[ℂ] H) : (q2003PositiveSquareRoot rho).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg rho)

/-- For every positive operator the named root squares to the original operator. -/
theorem q2003PositiveSquareRoot_sq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rho : H →L[ℂ] H) (hrho : rho.IsPositive) :
    q2003PositiveSquareRoot rho * q2003PositiveSquareRoot rho = rho :=
  CFC.sqrt_mul_sqrt_self rho (ContinuousLinearMap.nonneg_iff_isPositive.mpr hrho)

/-- Any positive square root in the same operator C-star algebra is this one. -/
theorem q2003PositiveSquareRoot_unique {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (rho T : H →L[ℂ] H) (hT : T.IsPositive) (hT_sq : T * T = rho) :
    T = q2003PositiveSquareRoot rho :=
  (CFC.sqrt_unique hT_sq (ContinuousLinearMap.nonneg_iff_isPositive.mpr hT)).symm

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Exact positive quadratic form for the actual full all-sector Fock state. -/
theorem intrinsicPositiveSquareRoot_norm_sq {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) (x : IntrinsicFiniteModeFock μ e) :
    (inner ℂ x (rho x)).re = ‖q2003PositiveSquareRoot rho x‖ ^ 2 :=
  positiveOperator_sqrt_norm_sq rho hrho x

/-- The named root is positive on the actual full finite-mode Fock carrier. -/
theorem intrinsicPositiveSquareRoot_isPositive {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) :
    (q2003PositiveSquareRoot rho).IsPositive :=
  q2003PositiveSquareRoot_isPositive rho

/-- For a positive actual state, its named root squares to that same state. -/
theorem intrinsicPositiveSquareRoot_sq {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ)
    (rho : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) :
    q2003PositiveSquareRoot rho * q2003PositiveSquareRoot rho = rho :=
  q2003PositiveSquareRoot_sq rho hrho

/-- Uniqueness for the same actual full finite-mode Fock operator carrier. -/
theorem intrinsicPositiveSquareRoot_unique {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ)
    (rho T : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hT : T.IsPositive) (hT_sq : T * T = rho) :
    T = q2003PositiveSquareRoot rho :=
  q2003PositiveSquareRoot_unique rho T hT hT_sq

end LiebLiniger.FixedPeriod.Quantum

end
