import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.S5012Conditional

/-! Dry-run specialization for LLFP-S5-012. No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open MeasureTheory Set Filter
open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped Topology ENNReal NNReal ContDiff
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.LLFPS5012_conditional`; all other source binders are retained. -/
theorem LLFPS5012_discharged
    (L : ℝ)
    [Fact (0 < L)]
    {c : ℕ → ℝ}
    (b : CoefficientBounds c)
    (F : Finset ℕ)
    (P : MvPolynomial F ℂ) :
    ∃ G : (ℤ → ℝ) → ℝ,
      (∀ E, 0 ≤ G E) ∧
      (∀ p : ℝ, 0 ≤ p → Integrable (fun E => G E ^ p) (fullWeightActionLaw b L)) ∧
      ∀ (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
        (hS : Summable (fun m : ℤ => weight c (2 * Real.pi * (m : ℝ) / L) * E m /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))),
        (∀ (ε : ℝ) (hε : 0 < ε),
          ‖MvPolynomial.eval (fun j : F =>
            ((ε * ∑ a : Fin ((admissibleActions L Fact.out b E hE hS).count ε),
              ((admissibleActions L Fact.out b E hE hS).roots ε hε a) ^ (2 * (j : ℕ)) : ℝ) : ℂ)) P‖ ≤ G E) ∧
        ∀ θ : ℤ → ℝ,
          (∃ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L),
            LLFPS2001InverseBirkhoff L LiebLiniger.FixedPeriod.Conditional.Phi_actual E θ = smoothPeriodL2 L U hU hper) ∧
          ∀ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L),
            LLFPS2001InverseBirkhoff L LiebLiniger.FixedPeriod.Conditional.Phi_actual E θ = smoothPeriodL2 L U hU hper →
              ‖MvPolynomial.eval (fun j : F => ((periodLocalCharge L U j : ℝ) : ℂ)) P‖ ≤ G E := by
  exact LiebLiniger.FixedPeriod.Conditional.LLFPS5012_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (L := L)
    (c := c)
    (b := b)
    (F := F)
    (P := P)

end LiebLiniger.FixedPeriod.Discharged
