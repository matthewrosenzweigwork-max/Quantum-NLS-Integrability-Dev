import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalTracePairNamedRoot
import LiebLiniger.FixedPeriod.Quantum.Q2003IntrinsicPositiveTraceSqrt
import LiebLiniger.FixedPeriod.Quantum.Q2003CompletedTensorObservableColumns
import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveNuclearTracePair

/-! Actual bounded lifted observables and their trace duality for the
constructed finite-trace reduced operator. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Actual kept A tensorId observable on the original full spatial Fock,
transported by the independently earned actual spatial occupation unitary. -/
def intrinsicKeptObservableLift {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (A : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) :
    IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E :=
  (intrinsicNestedFockTensorEquiv μ E hE).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((completedTensorLeftObservable A).comp
      (intrinsicNestedFockTensorEquiv μ E hE).toLinearIsometry.toContinuousLinearMap)

/-- TRUE all-bounded trace duality for the CONSTRUCTED reduced operator. The
actual nuclear columns are absolutely summable before both complex tsums;
actual completed tensor cross-Parseval proves the lifted quadratic identity. -/
theorem intrinsicPositivePartialTraceOperator_trace_duality {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (hfinite : intrinsicOccupationTraceENN μ E hE rho < ⊤)
    (A : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) :
    positiveOperatorTracePair
      (intrinsicAllOccupationBasis μ (nestedKeptFrame μ E)
        (nestedKeptFrame_orthonormal μ E hE))
      (intrinsicPositivePartialTraceOperator μ E hE rho hrho hfinite) A =
    positiveOperatorTracePair (intrinsicAllOccupationBasis μ E hE) rho
      (intrinsicKeptObservableLift μ E hE A) := by
  let bD := intrinsicAllOccupationBasis μ (nestedKeptFrame μ E)
    (nestedKeptFrame_orthonormal μ E hE)
  let bC := intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
    (nestedAddedFrame_orthonormal μ E hE)
  let bE := intrinsicAllOccupationBasis μ E hE
  let U := intrinsicNestedFockTensorEquiv μ E hE
  let v := intrinsicPartialTraceColumn μ E hE rho
  have hv := intrinsicPartialTraceColumn_summable μ E hE rho hrho hfinite
  have habs := positiveNuclearSynthesis_columnPair_summable_norm v hv A
  have hcomplex := habs.of_norm
  have hfullabs := intrinsicPositiveTracePair_named_columns_summable μ E hE rho
    (intrinsicKeptObservableLift μ E hE A) hrho hfinite
  change positiveOperatorTracePair bD (positiveNuclearSynthesis v) A = _
  rw [positiveNuclearSynthesis_tracePair_eq_columns bD v hv A,
    hcomplex.tsum_prod' hcomplex.prod_factor]
  rw [intrinsicPositiveTracePair_eq_named_columns μ E hE rho
    (intrinsicKeptObservableLift μ E hE A) hrho hfinite]
  apply tsum_congr
  intro a
  calc
    _ = inner ℂ (U (q2003PositiveSquareRoot rho (bE a)))
        (completedTensorLeftObservable A (U (q2003PositiveSquareRoot rho (bE a)))) :=
      (completedTensorLeftObservable_inner_eq_columns bD bC A _).symm
    _ = _ := U.inner_map_eq_flip _ _

end LiebLiniger.FixedPeriod.Quantum

end
