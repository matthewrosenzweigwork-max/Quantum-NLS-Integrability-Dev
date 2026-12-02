import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.Q6015

/-! Dry-run specialization for LLFP-Q6-015. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Filter NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPQ6015_conditional`; all other source binders are retained. -/
theorem LLFPQ6015_discharged
    (D : Actions) :
    LLFPQ6_EigenstateWeylLimit D.bounds D.L LiebLiniger.FixedPeriod.Conditional.Phi_actual D.E ∧
    LLFPQ6_EigenstateRDMTraceNormLimit D.bounds D.L LiebLiniger.FixedPeriod.Conditional.Phi_actual D.E ∧
    (∀ (ε : ℝ) (k : ℕ), 0 < ε → 1 ≤ k →
      ‖LLFPQ6_scaledRDM D.bounds D.L k ε D.E - LLFPQ6006_classicalRDM D.L LiebLiniger.FixedPeriod.Conditional.Phi_actual D.E k‖ ≤
        2 * D.mass ^ k) := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPQ6015_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (D := D)

end LiebLiniger.FixedPeriod.Discharged
