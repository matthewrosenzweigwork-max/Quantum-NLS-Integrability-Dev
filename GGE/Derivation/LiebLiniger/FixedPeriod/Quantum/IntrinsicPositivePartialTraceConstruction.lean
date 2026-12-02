import LiebLiniger.FixedPeriod.Quantum.Q2003IntrinsicPositivePartialTraceCore
import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimiMarginal

/-! Rank-one specification and exact marginal of the actual constructed
positive reduced operator. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum
/-- The nuclear synthesis of actual right-partial-bra columns satisfies the
rank-one quadratic test for the same unitary and positive operator. -/
private theorem q2003_nuclear_partial_trace_quadratic {H D C ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (U : H ≃ₗᵢ[ℂ] UniformSpace.Completion (D ⊗[ℂ] C))
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ C)
    (rho : H →L[ℂ] H) (hrho : rho.IsPositive) (x : D)
    (hs : Summable (fun p : ι × κ => ‖completedTensorRightPartialInner (E := D)
      (c p.2) (U (q2003PositiveSquareRoot rho (b p.1)))‖ ^ 2)) :
    ENNReal.ofReal (inner ℂ x (positiveNuclearSynthesis
      (fun p : ι × κ => completedTensorRightPartialInner (E := D)
        (c p.2) (U (q2003PositiveSquareRoot rho (b p.1)))) x)).re =
      ∑' j : κ, ENNReal.ofReal
        (inner ℂ (U.symm (((x ⊗ₜ[ℂ] c j : D ⊗[ℂ] C)) :
          UniformSpace.Completion (D ⊗[ℂ] C)))
          (rho (U.symm (((x ⊗ₜ[ℂ] c j : D ⊗[ℂ] C)) :
            UniformSpace.Completion (D ⊗[ℂ] C))))).re := by
  rw [positiveNuclearSynthesis_quadraticENN _ hs, ENNReal.tsum_prod', ENNReal.tsum_comm]
  apply tsum_congr
  intro j
  rw [← positiveOperator_sqrt_column_quadratic b rho hrho]
  apply tsum_congr
  intro a
  rw [norm_inner_symm, completedTensorRightPartialInner_inner]
  congr 2
  simpa only [U.apply_symm_apply] using
    congrArg (fun z : ℂ => ‖z‖)
      (U.inner_map_map
        (U.symm (((x ⊗ₜ[ℂ] c j : D ⊗[ℂ] C)) : UniformSpace.Completion (D ⊗[ℂ] C)))
        (q2003PositiveSquareRoot rho (b a)))

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The constructed operator satisfies EVERY actual positive rank-one
partial-trace test. No marginal/duality/representation assumption is required. -/
theorem intrinsicPositivePartialTraceOperator_spec {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (hfinite : intrinsicOccupationTraceENN μ E hE rho < ⊤) :
    intrinsicPositivePartialTrace μ E hE rho (intrinsicPositivePartialTraceOperator μ E hE rho hrho hfinite) := by
  intro x
  have hs := intrinsicPartialTraceColumn_summable μ E hE rho hrho hfinite
  exact q2003_nuclear_partial_trace_quadratic
    (intrinsicNestedFockTensorEquiv μ E hE) (intrinsicAllOccupationBasis μ E hE)
    (intrinsicAllOccupationBasis μ (nestedAddedFrame μ E)
      (nestedAddedFrame_orthonormal μ E hE)) rho hrho x hs

/-- General arbitrary positive trace-one state's ACTUALLY CONSTRUCTED reduced
state has the source probability Husimi law and the literal exact nested
marginal. No reducedstate/partialtrace/traceD/positivityD premise is supplied.
All-bounded observable characterization remains a separate explicit gate. -/
theorem intrinsicPositiveHusimi_constructed_nested_marginal {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rho : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hrho : rho.IsPositive) (htrace : intrinsicOccupationTraceENN μ E hE rho = 1) :
    let hfinite : intrinsicOccupationTraceENN μ E hE rho < ⊤ := by
      rw [htrace]
      exact ENNReal.one_lt_top
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ E epsilon rho) ∧
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E)
      epsilon (intrinsicPositivePartialTraceOperator μ E hE rho hrho hfinite)) ∧
    Measure.map (finHeadCoordinates d k) (intrinsicPositiveHusimiMeasure μ E epsilon rho) =
      intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E) epsilon
        (intrinsicPositivePartialTraceOperator μ E hE rho hrho hfinite) := by
  have hfinite : intrinsicOccupationTraceENN μ E hE rho < ⊤ := by
    rw [htrace]
    exact ENNReal.one_lt_top
  exact intrinsicPositiveHusimi_nested_marginal μ E hE epsilon hepsilon rho hrho
    (intrinsicPositivePartialTraceOperator μ E hE rho hrho hfinite)
    (intrinsicPositivePartialTraceOperator_positive_trace μ E hE rho hrho hfinite).1 htrace
    (intrinsicPositivePartialTraceOperator_spec μ E hE rho hrho hfinite)

end LiebLiniger.FixedPeriod.Quantum

end
