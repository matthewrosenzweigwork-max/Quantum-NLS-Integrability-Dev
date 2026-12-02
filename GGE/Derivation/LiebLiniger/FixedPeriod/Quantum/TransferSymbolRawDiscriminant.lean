import LiebLiniger.FixedPeriod.Quantum.TransferVolterraSeries
import LiebLiniger.FixedPeriod.Quantum.GeneralPeriodTransferRawTrace

/-! The literal source transfer-symbol coefficient series converges to the
actual raw spectral discriminant of the SAME physical period-L field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

/-- The source-defined full transfer symbol equals the raw discriminant at the
literal source spectral parameter; no series convergence is assumed. -/
theorem transferSymbolSeries_eq_rawDiscriminant
    (L : ℝ) [Fact (0 < L)] (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferSymbolSeries L ζ u = periodRawDiscriminant L u (-ζ/2) :=
  (transferDysonTrace_eq_transferSymbolSeries L ζ u).symm.trans
    (periodTransferDysonTrace_eq_rawDiscriminant L u ζ)

/-- The original full coefficient series has the same discriminant as its
sum; its summability is proved by the existing physical factorial bound. -/
theorem hasSum_transferSymbolCoefficient_rawDiscriminant
    (L : ℝ) [Fact (0 < L)] (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    HasSum (fun r : ℕ => transferSymbolCoefficient L ζ r u)
      (periodRawDiscriminant L u (-ζ/2)) := by
  have h := (summable_transferSymbolCoefficient L ζ u).hasSum
  change HasSum (fun r : ℕ => transferSymbolCoefficient L ζ r u)
    (transferSymbolSeries L ζ u) at h
  rw [transferSymbolSeries_eq_rawDiscriminant L ζ u] at h
  exact h
end LiebLiniger.FixedPeriod.Quantum
end
