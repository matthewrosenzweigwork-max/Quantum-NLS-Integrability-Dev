import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.G002Conditional

/-! Dry-run specialization for LLFP-G-002. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Set Filter NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPG002_conditional`; all other source binders are retained. -/
theorem LLFPG002_discharged
    {c : ℕ → ℝ}
    (cb : CoefficientBounds c)
    (L : ℝ)
    [Fact (0 < L)]
    (ε : ℝ)
    (hε : 0 < ε)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Measurable (fun E : ℤ → ℝ => LLFPQ6_weylExpectation cb L ε E f) ∧
    (∀ E : ℤ → ℝ, ‖LLFPQ6_weylExpectation cb L ε E f‖ ≤ 1) ∧
    Measurable (LLFPG002_classicalWeyl cb L LiebLiniger.FixedPeriod.Conditional.Phi_actual f) ∧
    (∀ E : ℤ → ℝ, ‖LLFPG002_classicalWeyl cb L LiebLiniger.FixedPeriod.Conditional.Phi_actual f E‖ ≤ 1) ∧
    (∀ (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L),
      LLFPG002_classicalWeyl cb L LiebLiniger.FixedPeriod.Conditional.Phi_actual f E =
        ∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
          ∂(LLFPAngleLaw L LiebLiniger.FixedPeriod.Conditional.Phi_actual E hE.1
            (admissibleActionSet_mass_energy_summable cb L Fact.out E hE).1)) := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPG002_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (c := c)
    (cb := cb)
    (L := L)
    (ε := ε)
    (hε := hε)
    (f := f)

end LiebLiniger.FixedPeriod.Discharged
