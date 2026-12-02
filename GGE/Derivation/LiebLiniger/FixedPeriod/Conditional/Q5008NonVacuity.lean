/-
LLFP-Q5-008 conditional: non-vacuity of the hypothesis `z_n ≠ 0` and the form used on the torus `K_E` (support-only, no
ledger credit).

* `LLFPQ5008_hn_satisfiable`: the only hypothesis beyond the provider contract, `z_n ≠ 0` (`I_n = |z_n|² > 0`), is satisfiable.
* `LLFPQ5008_of_KE`: for `u0 ∈ K_E` and `E_{-n} > 0`, at `z = Φ_L(u0)` the identities hold with the Q5-002 action derivative
  `LLFPTransferActionDerivative L Φ ζ E n = ∂_{I_n} τ_ζ (I^E)`; this is the form consumed by the Q5-009 Poisson-bracket step.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5008Headline

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open scoped ENNReal

theorem LLFPQ5008_hn_satisfiable (n : ℤ) :
    ∃ z : LLFPBirkhoffCoordinates, ‖(z : ℤ → ℂ) n‖ ^ 2 > 0 ∧ (z : ℤ → ℂ) n ≠ 0 := by
  refine ⟨lp.single 2 n (1 : ℂ), ?_, ?_⟩ <;> simp

theorem LLFPActionsE_of_KE (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E : ℤ → ℝ)
    (u0 : LLFPPeriodPhysicalL2 L) (hK : LLFPInKE L Φ E u0) :
    LLFPActionsE (LLFPBirkhoffPeriodMap L Φ u0) = E := by
  funext m
  have := hK (-m)
  unfold LLFPBirkhoffAction at this
  simpa [LLFPActionsE] using this

theorem LLFPQ5008_of_KE (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (ζ : ℂ) (E : ℤ → ℝ) (u0 : LLFPPeriodPhysicalL2 L) (hK : LLFPInKE L Φ E u0)
    (n : ℤ) (hn : 0 < E (-n)) :
    LLFPPartialZ (LLFPTransferInBirkhoff L Φ ζ) n (LLFPBirkhoffPeriodMap L Φ u0) =
        star ((LLFPBirkhoffPeriodMap L Φ u0 : ℤ → ℂ) n) * LLFPTransferActionDerivative L Φ ζ E n ∧
    LLFPPartialConjZ (LLFPTransferInBirkhoff L Φ ζ) n (LLFPBirkhoffPeriodMap L Φ u0) =
        (LLFPBirkhoffPeriodMap L Φ u0 : ℤ → ℂ) n * LLFPTransferActionDerivative L Φ ζ E n := by
  have hz : (LLFPBirkhoffPeriodMap L Φ u0 : ℤ → ℂ) n ≠ 0 := by
    intro h0
    have := hK n
    unfold LLFPBirkhoffAction at this
    rw [h0] at this
    simp at this
    exact hn.ne this
  have h := LLFPQ5008_conditional L Φ hB ζ _ n hz
  rw [LLFPPartialAction_eq, LLFPActionsE_of_KE L Φ E u0 hK] at h
  exact h

end LiebLiniger.FixedPeriod.Conditional
