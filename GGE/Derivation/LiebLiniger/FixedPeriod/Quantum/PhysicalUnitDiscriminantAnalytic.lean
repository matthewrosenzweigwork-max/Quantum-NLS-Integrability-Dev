import LiebLiniger.FixedPeriod.Quantum.TransferSymbolRawDiscriminant
import NlsGge.GK38.PairRealBridge

/-! Real analyticity of the SAME actual unit physical full discriminant, and
its exact existing period-L raw-discriminant scaling. Poisson commutation and
the symplectic scaling of the field remain separate obligations. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum
open NlsGge.Pilot NlsGge.GK38 NlsGge.SpectralFoundations

/-- The actual full unit physical discriminant is real-analytic in the same
unit L² field, at every complex spectral parameter. -/
theorem actualUnitFullDiscriminant_analytic_real (z : ℂ) :
    AnalyticOnNhd ℝ (fun q : PhysicalL2 =>
      2 * actualPhysicalUnitHalfTrace32 q z) Set.univ := by
  have h : (fun q : PhysicalL2 => 2 * actualPhysicalUnitHalfTrace32 q z) =
      fun q : PhysicalL2 => discrim (realSlice q) z := by
    funext q
    exact (discrim_realSlice q z).symm
  rw [h]
  exact analyticOnNhd_discrim_real z

/-- Existing actual period scaling identifies the physical raw discriminant
with the SAME scaled unit field's GK full discriminant, retaining factor L. -/
theorem periodRawDiscriminant_eq_unitGK
    (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z : ℂ) :
    periodRawDiscriminant L u z =
      discrim (realSlice (periodRescaledPhysicalPotential L u)) ((L : ℂ)*z) := by
  let q : PhysicalL2 := periodRescaledPhysicalPotential L u
  change periodRawDiscriminant L u z = discrim (realSlice q) ((L : ℂ)*z)
  calc
    _ = 2 * actualPhysicalUnitHalfTrace32 q ((L : ℂ)*z) :=
      periodRawDiscriminant_eq_unit L u z
    _ = discrim (realSlice q) ((L : ℂ)*z) :=
      (discrim_realSlice q ((L : ℂ)*z)).symm

/-- Consequently the literal physical transfer-symbol series is the actual
GK full discriminant for that SAME unit-scaled field and spectral parameter. -/
theorem transferSymbolSeries_eq_unitGK
    (L : ℝ) [Fact (0 < L)] (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferSymbolSeries L ζ u =
      discrim (realSlice (periodRescaledPhysicalPotential L u)) ((L : ℂ)*(-ζ/2)) := by
  rw [transferSymbolSeries_eq_rawDiscriminant, periodRawDiscriminant_eq_unitGK]
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
