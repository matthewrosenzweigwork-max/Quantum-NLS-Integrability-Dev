import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.S3032Conditional

/-! Dry-run specialization for LLFP-S3-032. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped Topology ENNReal NNReal ContDiff
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPS3032_conditional`; all other source binders are retained. -/
theorem LLFPS3032_discharged
    (D : Actions)
    (θ : ℤ → ℝ)
    (hM : 0 < D.mass) :
    ∃ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U D.L),
      LLFPS2001InverseBirkhoff D.L LiebLiniger.FixedPeriod.Conditional.Phi_actual D.E θ = smoothPeriodL2 D.L U hU hper ∧
        ∀ j : ℕ, Tendsto (evenRootMoment D j) (𝓝[>] (0 : ℝ)) (𝓝 (periodLocalCharge D.L U j)) := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPS3032_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (D := D)
    (θ := θ)
    (hM := hM)

end LiebLiniger.FixedPeriod.Discharged
