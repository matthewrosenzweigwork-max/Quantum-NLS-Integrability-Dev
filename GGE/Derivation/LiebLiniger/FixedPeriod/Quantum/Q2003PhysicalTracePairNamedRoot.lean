import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalSqrtCoherence
import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveOperatorTracePair

/-! Same finite-mode all-sector physical state in the qualified generic trace
pair and in the accepted named positive-root columns. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Finite positive trace earns absolute summability of the actual named-root
columns for every bounded observable on the same physical Fock carrier. -/
theorem intrinsicPositiveTracePair_named_columns_summable {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (rho A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) (hfinite : intrinsicOccupationTraceENN μ e he rho < ⊤) :
    Summable (fun a : AllModeOccupation d =>
      ‖inner ℂ (q2003PositiveSquareRoot rho (intrinsicAllOccupationBasis μ e he a))
        (A (q2003PositiveSquareRoot rho (intrinsicAllOccupationBasis μ e he a)))‖) := by
  have hS := (intrinsicOccupationTraceENN_finite_iff_sqrt_HS μ e he rho hrho).mp hfinite
  exact positiveOperatorTracePair_summable_norm (intrinsicAllOccupationBasis μ e he) rho A hS

/-- On this same positive finite-trace state the qualified trace pair is the
actual named-root column sum; the preceding theorem earns absolute convergence. -/
theorem intrinsicPositiveTracePair_eq_named_columns {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (rho A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e)
    (hrho : rho.IsPositive) (hfinite : intrinsicOccupationTraceENN μ e he rho < ⊤) :
    positiveOperatorTracePair (intrinsicAllOccupationBasis μ e he) rho A =
      ∑' a : AllModeOccupation d,
        inner ℂ (q2003PositiveSquareRoot rho (intrinsicAllOccupationBasis μ e he a))
          (A (q2003PositiveSquareRoot rho (intrinsicAllOccupationBasis μ e he a))) := rfl

end LiebLiniger.FixedPeriod.Quantum

end
