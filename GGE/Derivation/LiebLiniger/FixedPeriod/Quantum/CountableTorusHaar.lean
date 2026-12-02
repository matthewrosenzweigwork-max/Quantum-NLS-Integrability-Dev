import LiebLiniger.FixedPeriod.Quantum.UnitTorusHaar

/-! LLFP-Q5-013: actual finite uniform marginals characterize the countable
product of the same uniform circle probability used by LLFP-Q5-012. -/

open MeasureTheory

namespace LLFPUnitTorusCandidate

noncomputable def countableCircleHaar (J : Type*) : ProbabilityMeasure (J → Circle) :=
  (Measure.infinitePi (fun _ : J => (circleUniform : Measure Circle))).toProbabilityMeasure

noncomputable def finiteCircleMarginal {J : Type*}
    (rho : ProbabilityMeasure (J → Circle)) (s : Finset J) :
    ProbabilityMeasure (s → Circle) := rho.map s.restrict

/-- The source uses the countable product Borel carrier. The marginal
equalities and conclusion refer to the actual finite/countable uniform laws. -/
theorem countableTorus_probability_eq_haar
    (J : Type*) [Countable J] (rho : ProbabilityMeasure (J → Circle))
    (hmarg : ∀ s : Finset J, finiteCircleMarginal rho s = circleTorusHaar s) :
    rho = countableCircleHaar J := by
  apply ProbabilityMeasure.toMeasure_injective
  have hproj : IsProjectiveLimit (rho : Measure (J → Circle))
      (fun s : Finset J => Measure.pi (fun _ : s => (circleUniform : Measure Circle))) := by
    intro s
    have h := congrArg ProbabilityMeasure.toMeasure (hmarg s)
    rw [circleTorusHaar_eq_product] at h
    exact h
  exact hproj.unique
    (Measure.isProjectiveLimit_infinitePi (fun _ : J => (circleUniform : Measure Circle)))

end LLFPUnitTorusCandidate
