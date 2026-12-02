import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.Q6003Conditional

/-! Dry-run specialization for LLFP-Q6-003. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Set Filter
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology InnerProductSpace
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPQ6003_conditional`; all other source binders are retained. -/
theorem LLFPQ6003_discharged
    (D : Actions)
    (f : Lp ℂ 2 (volume : Measure (AddCircle D.L))) :
    Tendsto (fun ε : ℝ => LLFPQ6_weylExpectation D.bounds D.L ε D.E f) (𝓝[>] 0)
      (nhds (∫ u, Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))
        ∂(LLFPAngleLaw D.L LiebLiniger.FixedPeriod.Conditional.Phi_actual D.E D.nonnegative D.mass_summable))) := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPQ6003_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (D := D)
    (f := f)

end LiebLiniger.FixedPeriod.Discharged
