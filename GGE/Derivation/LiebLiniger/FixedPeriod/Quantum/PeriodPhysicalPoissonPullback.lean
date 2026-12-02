import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingUnitary
import LiebLiniger.FixedPeriod.Quantum.Q4001ScaledUnitaryPoisson

/-! The actual canonical q4001 Poisson bracket under the SAME geometric
period-L physical rescaling. Differentiability is the mathematical requirement
for a bracket of general functionals, not a premise on the final discriminant. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot

/-- The source pullback formula for arbitrary differentiable unit-period
functionals, with exact factor L and actual physical volume in the domain. -/
theorem periodPhysicalRescaling_poisson_pullback
    (L : ℝ) [Fact (0 < L)] (f g : PhysicalL2 → ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hf : DifferentiableAt ℝ f (periodPhysicalRescalingCLM L u))
    (hg : DifferentiableAt ℝ g (periodPhysicalRescalingCLM L u)) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (fun v => f (periodPhysicalRescalingCLM L v))
      (fun v => g (periodPhysicalRescalingCLM L v)) u =
      (L : ℂ) * q4001CanonicalRealPoisson spatialMeasure f g
        (periodPhysicalRescalingCLM L u) := by
  letI : IsProbabilityMeasure spatialMeasure := by
    unfold spatialMeasure
    infer_instance
  let U := periodPhysicalNormalizedUnitary L
  let T := q4001ScaledUnitary (volume : Measure (AddCircle L)) spatialMeasure
    (Real.sqrt L) U
  have hT (v : Lp ℂ 2 (volume : Measure (AddCircle L))) :
      T v = periodPhysicalRescalingCLM L v := by
    change (Real.sqrt L : ℂ) • U v = periodPhysicalRescalingCLM L v
    exact (periodPhysicalRescalingCLM_eq_sqrt_unitary L v).symm
  have hf' : DifferentiableAt ℝ f (T u) := by rw [hT]; exact hf
  have hg' : DifferentiableAt ℝ g (T u) := by rw [hT]; exact hg
  have hfunf : (fun v => f (periodPhysicalRescalingCLM L v)) = fun v => f (T v) := by
    funext v
    rw [hT]
  have hfung : (fun v => g (periodPhysicalRescalingCLM L v)) = fun v => g (T v) := by
    funext v
    rw [hT]
  rw [hfunf, hfung]
  have h := q4001CanonicalRealPoisson_sqrtPeriod (volume : Measure (AddCircle L))
    spatialMeasure L (Fact.out : 0 < L) U f g u hf' hg'
  change q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (fun v => f (T v)) (fun v => g (T v)) u =
    (L : ℂ) * q4001CanonicalRealPoisson spatialMeasure f g (T u) at h
  rw [hT] at h
  exact h
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
