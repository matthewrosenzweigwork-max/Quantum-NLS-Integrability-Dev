import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositivePartialTraceDuality

/-! LLFP-Q2-003: generic same-state uniqueness argument in the intrinsic
carrier ONLY. The kept operator R is any positive operator satisfying the
supplied quadratic partial-trace predicate with the SAME full state; it is
identified with the constructed intrinsic reduced operator by uniqueness (not
assumed equal to it), and the constructed-marginal theorem is then transported
along that identification. No physical spatial carrier occurs here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

theorem llfpQ2003_generic_marginal_of_partialTrace
    {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
    {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (rhoE : IntrinsicFiniteModeFock μ E →L[ℂ] IntrinsicFiniteModeFock μ E)
    (hpE : rhoE.IsPositive) (ht : intrinsicOccupationTraceENN μ E hE rhoE = 1)
    (R : IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) →L[ℂ]
      IntrinsicFiniteModeFock μ (nestedKeptFrame μ E))
    (hR : R.IsPositive) (hpartial : intrinsicPositivePartialTrace μ E hE rhoE R) :
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ E epsilon rhoE) ∧
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E) epsilon R) ∧
    Measure.map (finHeadCoordinates d k) (intrinsicPositiveHusimiMeasure μ E epsilon rhoE) =
      intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E) epsilon R := by
  have hf : intrinsicOccupationTraceENN μ E hE rhoE < ⊤ := by
    rw [ht]
    exact ENNReal.one_lt_top
  have huniq : R = intrinsicPositivePartialTraceOperator μ E hE rhoE hpE hf :=
    intrinsicPositivePartialTrace_unique μ E hE rhoE hpE hf R hR hpartial
  have hLaw := intrinsicPositiveHusimi_constructed_nested_marginal μ E hE epsilon hepsilon rhoE hpE ht
  change IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ E epsilon rhoE) ∧
    IsProbabilityMeasure (intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E) epsilon
      (intrinsicPositivePartialTraceOperator μ E hE rhoE hpE hf)) ∧
    Measure.map (finHeadCoordinates d k) (intrinsicPositiveHusimiMeasure μ E epsilon rhoE) =
      intrinsicPositiveHusimiMeasure μ (nestedKeptFrame μ E) epsilon
        (intrinsicPositivePartialTraceOperator μ E hE rhoE hpE hf) at hLaw
  rw [← huniq] at hLaw
  exact hLaw

end LiebLiniger.FixedPeriod.Quantum
end
