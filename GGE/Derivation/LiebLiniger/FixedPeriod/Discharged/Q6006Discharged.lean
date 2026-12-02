import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.Q6006

/-! Dry-run specialization for LLFP-Q6-006. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Filter Topology NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPQ6006_conditional`; all other source binders are retained. -/
theorem LLFPQ6006_discharged
    {c : ℕ → ℝ}
    (L : ℝ)
    [Fact (0 < L)]
    (cb : CoefficientBounds c)
    (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L)
    (k : ℕ)
    (hk : 1 ≤ k) :
    Integrable (fun u => LLFPB6_physicalTC (volume : Measure (AddCircle L)) k u)
        (LLFPQ6_angleLaw L LiebLiniger.FixedPeriod.Conditional.Phi_actual E) ∧
      (LLFPB6_toOperator (LLFPQ6006_classicalRDM L LiebLiniger.FixedPeriod.Conditional.Phi_actual E k)).IsPositive ∧
      LLFPB6_trace (LLFPQ6006_classicalRDM L LiebLiniger.FixedPeriod.Conditional.Phi_actual E k) = (((∑' m, E m) ^ k : ℝ) : ℂ) ∧
      ‖LLFPQ6006_classicalRDM L LiebLiniger.FixedPeriod.Conditional.Phi_actual E k‖ = (∑' m, E m) ^ k ∧
      ∫ u, ‖u‖ ^ (2 * k) ∂(LLFPQ6_angleLaw L LiebLiniger.FixedPeriod.Conditional.Phi_actual E) = (∑' m, E m) ^ k := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPQ6006_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (c := c)
    (L := L)
    (cb := cb)
    (E := E)
    (hE := hE)
    (k := k)
    (hk := hk)

end LiebLiniger.FixedPeriod.Discharged
