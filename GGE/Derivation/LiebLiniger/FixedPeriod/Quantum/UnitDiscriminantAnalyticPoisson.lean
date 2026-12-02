import LiebLiniger.FixedPeriod.Quantum.PhysicalUnitDiscriminantAnalytic
import LiebLiniger.FixedPeriod.Quantum.UnitDiscriminantPoisson

/-! Exact unit-period actual discriminant contract. The full trace is the
same established twice-halftrace, and the bracket is the actual physical
real-Fréchet q4001 canonical bracket. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum

/-- Entire spectral dependence, real-analytic dependence on the SAME unit
physical L² field, and canonical Poisson commutation for all complex pairs. -/
theorem actualUnitDiscriminant_analytic_and_poisson :
    (∀ q : PhysicalL2, AnalyticOnNhd ℂ
      (fun z : ℂ => 2 * actualPhysicalUnitHalfTrace32 q z) Set.univ) ∧
    (∀ z : ℂ, AnalyticOnNhd ℝ
      (fun q : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 q z) Set.univ) ∧
    (∀ (q : PhysicalL2) (z w : ℂ), q4001CanonicalRealPoisson spatialMeasure
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v z)
      (fun v : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 v w) q = 0) := by
  refine ⟨?_, actualUnitFullDiscriminant_analytic_real, ?_⟩
  · intro q
    exact analyticOnNhd_const.mul (analyticOnNhd_actualPhysicalUnitHalfTrace32 q)
  · intro q z w
    exact unitFullDiscriminant_physicalPoisson_eq_zero q z w
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
