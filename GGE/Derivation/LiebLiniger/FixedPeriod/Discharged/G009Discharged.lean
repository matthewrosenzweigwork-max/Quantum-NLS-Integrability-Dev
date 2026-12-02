import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.G009Conditional

/-! Dry-run specialization for LLFP-G-009. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge.Pilot LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.FiniteRotations
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPG009L_conditional`; all other source binders are retained. -/
theorem LLFPG009_discharged
    (L : ℝ)
    [Fact (0 < L)]
    [MeasurableSpace (LLFPPeriodPhysicalL2 L)]
    [BorelSpace (LLFPPeriodPhysicalL2 L)]
    (k : ℕ) :
    Measurable (fun p : LLFPG009L_FiniteMassSet × (ℤ → Circle) => LLFPG009L_param L LiebLiniger.FixedPeriod.Conditional.Phi_actual p.1 p.2) ∧
    StronglyMeasurable (LLFPG009L_actionRDM L LiebLiniger.FixedPeriod.Conditional.Phi_actual k) ∧
    ∀ E : LLFPG009L_FiniteMassSet, ‖LLFPG009L_actionRDM L LiebLiniger.FixedPeriod.Conditional.Phi_actual k E‖ = (∑' m, E.1 m) ^ k := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPG009L_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (L := L)
    (k := k)

end LiebLiniger.FixedPeriod.Discharged
