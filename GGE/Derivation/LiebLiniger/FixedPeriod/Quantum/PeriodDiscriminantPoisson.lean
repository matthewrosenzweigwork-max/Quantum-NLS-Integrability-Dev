import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingUnitary
import LiebLiniger.FixedPeriod.Quantum.Q4001ScaledUnitaryPoisson
import LiebLiniger.FixedPeriod.Quantum.UnitDiscriminantAnalyticPoisson

/-! Actual physical period-L discriminants Poisson-commute by the literal
q4001 bracket transport through the SAME earned period rescaling. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot NlsGge.SpectralFoundations

/-- All physical periods, L² fields and complex parameters, including equal
parameters. The scaled unit field and spectral parameters are the original
S_L u and Lz,Lw; no bracket or differentiability premise is supplied. -/
theorem periodRawDiscriminant_physicalPoisson_eq_zero
    (L : ℝ) [Fact (0 < L)]
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z w : ℂ) :
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (fun v => periodRawDiscriminant L v z)
      (fun v => periodRawDiscriminant L v w) u = 0 := by
  letI : IsProbabilityMeasure spatialMeasure := by
    unfold spatialMeasure
    infer_instance
  let U := periodPhysicalNormalizedUnitary L
  let T := q4001ScaledUnitary (volume : Measure (AddCircle L)) spatialMeasure
    (Real.sqrt L) U
  let F : ℂ → PhysicalL2 → ℂ := fun a q =>
    2 * actualPhysicalUnitHalfTrace32 q ((L : ℂ)*a)
  have hT (v : Lp ℂ 2 (volume : Measure (AddCircle L))) :
      T v = periodPhysicalRescalingCLM L v := by
    change (Real.sqrt L : ℂ) • U v = periodPhysicalRescalingCLM L v
    exact (periodPhysicalRescalingCLM_eq_sqrt_unitary L v).symm
  have hraw (a : ℂ) : (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
      periodRawDiscriminant L v a) = fun v => F a (T v) := by
    funext v
    rw [hT, periodPhysicalRescalingCLM_apply]
    exact periodRawDiscriminant_eq_unit L v a
  have hf : DifferentiableAt ℝ (F z) (T u) := by
    exact (actualUnitFullDiscriminant_analytic_real ((L : ℂ)*z)
      (T u) (Set.mem_univ _)).differentiableAt
  have hg : DifferentiableAt ℝ (F w) (T u) := by
    exact (actualUnitFullDiscriminant_analytic_real ((L : ℂ)*w)
      (T u) (Set.mem_univ _)).differentiableAt
  rw [hraw z, hraw w]
  rw [q4001CanonicalRealPoisson_sqrtPeriod (volume : Measure (AddCircle L))
    spatialMeasure L (Fact.out : 0 < L) U (F z) (F w) u hf hg]
  change (L : ℂ) * q4001CanonicalRealPoisson spatialMeasure
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v ((L : ℂ)*z))
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v ((L : ℂ)*w)) (T u) = 0
  rw [unitFullDiscriminant_physicalPoisson_eq_zero, mul_zero]
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
