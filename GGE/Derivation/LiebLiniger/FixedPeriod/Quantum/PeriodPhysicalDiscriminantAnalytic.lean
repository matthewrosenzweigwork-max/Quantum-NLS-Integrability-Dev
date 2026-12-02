import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingCLM
import LiebLiniger.FixedPeriod.Quantum.PhysicalUnitDiscriminantAnalytic

/-! The actual period-L physical raw discriminant is real analytic in the
same period-L physical L² field, by actual bounded S_L and the unit theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot NlsGge.SpectralFoundations

/-- All positive physical periods and all complex spectral parameters;
no extra field regularity or analyticity premise is imposed. -/
theorem periodRawDiscriminant_analytic_real
    (L : ℝ) [Fact (0 < L)] (z : ℂ) :
    AnalyticOnNhd ℝ (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
      periodRawDiscriminant L u z) Set.univ := by
  have hfun : (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
      periodRawDiscriminant L u z) = fun u =>
        2 * actualPhysicalUnitHalfTrace32 (periodPhysicalRescalingCLM L u) ((L : ℂ)*z) := by
    funext u
    rw [periodPhysicalRescalingCLM_apply]
    exact periodRawDiscriminant_eq_unit L u z
  rw [hfun]
  intro u hu
  exact (actualUnitFullDiscriminant_analytic_real ((L : ℂ)*z)
      (periodPhysicalRescalingCLM L u) (Set.mem_univ _)).comp
    (((periodPhysicalRescalingCLM L).restrictScalars ℝ).analyticAt u)
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
