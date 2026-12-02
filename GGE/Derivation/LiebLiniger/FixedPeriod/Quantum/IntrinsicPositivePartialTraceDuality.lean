import LiebLiniger.FixedPeriod.Quantum.Q2003PhysicalTracePairRankOne
import LiebLiniger.FixedPeriod.Quantum.Q2003ConstructedPartialTraceDuality
import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositivePartialTraceConstruction

/-! Uniqueness and all-bounded characterization of actual positive partial traces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum
/-- Positive operators on a complex Hilbert space are determined by their
real quadratic forms. Complex polarization supplies all off-diagonal entries. -/
private theorem q2003_positive_eq_of_real_quadratic {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (hA : A.IsPositive) (hB : B.IsPositive)
    (h : ∀ x, (inner ℂ x (A x)).re = (inner ℂ x (B x)).re) : A = B := by
  have hlin : A.toLinearMap = B.toLinearMap :=
    (ext_inner_map A.toLinearMap B.toLinearMap).mp (fun x => by
      change inner ℂ (A x) x = inner ℂ (B x) x
      have hAreal := hA.isSymmetric.coe_re_inner_self_apply x
      have hBreal := hB.isSymmetric.coe_re_inner_self_apply x
      change ((inner ℂ x (A x)).re : ℂ) = inner ℂ x (A x) at hAreal
      change ((inner ℂ x (B x)).re : ℂ) = inner ℂ x (B x) at hBreal
      calc
        inner ℂ (A x) x = inner ℂ x (A x) := hA.inner_left_eq_inner_right x x
        _ = ((inner ℂ x (A x)).re : ℂ) := hAreal.symm
        _ = ((inner ℂ x (B x)).re : ℂ) := congrArg (fun t : ℝ => (t : ℂ)) (h x)
        _ = inner ℂ x (B x) := hBreal
        _ = inner ℂ (B x) x := (hB.inner_left_eq_inner_right x x).symm)
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun T : H →ₗ[ℂ] H => T x) hlin

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Positive rank-one characterization uniquely determines the actual operator.
No statement outside the explicit positive domain is inferred from ENN clamps. -/
theorem intrinsicPositivePartialTrace_unique {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rhoE : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrhoE : rhoE.IsPositive) (hfiniteE : intrinsicOccupationTraceENN μ E hE rhoE < ⊤)
    (rhoD : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (hrhoD : rhoD.IsPositive)
    (hpartial : intrinsicPositivePartialTrace μ E hE rhoE rhoD) :
    rhoD = intrinsicPositivePartialTraceOperator μ E hE rhoE hrhoE hfiniteE := by
  let R := intrinsicPositivePartialTraceOperator μ E hE rhoE hrhoE hfiniteE
  have hR : R.IsPositive :=
    (intrinsicPositivePartialTraceOperator_positive_trace μ E hE rhoE hrhoE hfiniteE).1
  have hspec := intrinsicPositivePartialTraceOperator_spec μ E hE rhoE hrhoE hfiniteE
  have hreal (x : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) :
      (inner ℂ x (rhoD x)).re = (inner ℂ x (R x)).re := by
    have h : ENNReal.ofReal (inner ℂ x (rhoD x)).re =
        ENNReal.ofReal (inner ℂ x (R x)).re := (hpartial x).trans (hspec x).symm
    have hDnonneg : 0 ≤ (inner ℂ x (rhoD x)).re := hrhoD.re_inner_nonneg_right x
    have hRnonneg : 0 ≤ (inner ℂ x (R x)).re := hR.re_inner_nonneg_right x
    exact (ENNReal.ofReal_eq_ofReal_iff hDnonneg hRnonneg).mp h
  exact q2003_positive_eq_of_real_quadratic rhoD R hrhoD hR hreal

/-- Exact source-equivalent ALL bounded-observable characterization within
positive finite-trace operators. Every-rank-one tests imply the unique actual
constructed operator, whose full duality was earned above. Conversely the
rank-one observables recover the genuine positive quadratic tests. -/
theorem intrinsicPositivePartialTrace_iff_all_bounded {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rhoE : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrhoE : rhoE.IsPositive) (hfiniteE : intrinsicOccupationTraceENN μ E hE rhoE < ⊤)
    (rhoD : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E)) (hrhoD : rhoD.IsPositive)
    (hfiniteD : intrinsicOccupationTraceENN μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) rhoD < ⊤) :
    intrinsicPositivePartialTrace μ E hE rhoE rhoD ↔
      ∀ A : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
          IntrinsicFiniteModeFock μ (nestedKeptFrame μ E),
        positiveOperatorTracePair
          (intrinsicAllOccupationBasis μ (nestedKeptFrame μ E)
            (nestedKeptFrame_orthonormal μ E hE)) rhoD A =
          positiveOperatorTracePair (intrinsicAllOccupationBasis μ E hE) rhoE
            (intrinsicKeptObservableLift μ E hE A) := by
  let bD := intrinsicAllOccupationBasis μ (nestedKeptFrame μ E)
    (nestedKeptFrame_orthonormal μ E hE)
  let R := intrinsicPositivePartialTraceOperator μ E hE rhoE hrhoE hfiniteE
  have hR := intrinsicPositivePartialTraceOperator_positive_trace μ E hE rhoE hrhoE hfiniteE
  have hRspec := intrinsicPositivePartialTraceOperator_spec μ E hE rhoE hrhoE hfiniteE
  have hRDfinite : intrinsicOccupationTraceENN μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) R < ⊤ := by
    rw [hR.2]
    exact hfiniteE
  constructor
  · intro hpartial A
    rw [intrinsicPositivePartialTrace_unique μ E hE rhoE hrhoE hfiniteE rhoD hrhoD hpartial]
    exact intrinsicPositivePartialTraceOperator_trace_duality μ E hE rhoE hrhoE hfiniteE A
  · intro hdual x
    have h := (hdual (InnerProductSpace.rankOne ℂ x x)).trans
      (intrinsicPositivePartialTraceOperator_trace_duality μ E hE rhoE hrhoE hfiniteE
        (InnerProductSpace.rankOne ℂ x x)).symm
    have hD := intrinsicPositiveTracePair_rankOne μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) rhoD hrhoD hfiniteD x x
    have hRone := intrinsicPositiveTracePair_rankOne μ (nestedKeptFrame μ E)
      (nestedKeptFrame_orthonormal μ E hE) R hR.1 hRDfinite x x
    have hquadratic := hD.symm.trans (h.trans hRone)
    exact (congrArg (fun z : ℂ => ENNReal.ofReal z.re) hquadratic).trans (hRspec x)

end LiebLiniger.FixedPeriod.Quantum

end
