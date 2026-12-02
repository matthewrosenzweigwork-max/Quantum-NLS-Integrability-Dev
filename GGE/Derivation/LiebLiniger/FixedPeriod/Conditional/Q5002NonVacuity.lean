/-
LLFP-Q5-002 conditional: non-vacuity of the torus hypothesis `u0 ∈ K_E` (support-only, no ledger credit).
For a nonnegative summable action sequence `E` (`I^E_m = E_{-m}`), the torus `K_E = {u : I_n(u) = E_{-n}}` is nonempty
(`Phi_L` is onto `ell^2` by the conditional F0-006), so the hypothesis `LLFPInKE L Φ E u0` of `LLFPQ5002_conditional` is
satisfiable.  The statement is also non-trivial in the sense that `E_{-n} > 0` can hold at the same time.
-/
import LiebLiniger.FixedPeriod.Conditional.Q5002Headline

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open NlsGge.Pilot
open scoped ENNReal

theorem LLFPQ5002_KE_nonempty (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hnn : ∀ m, 0 ≤ E (-m))
    (hsum : Summable fun m : ℤ => E (-m)) :
    ∃ u0 : LLFPPeriodPhysicalL2 L, LLFPInKE L Φ E u0 := by
  have hmem : Memℓp (fun m : ℤ => ((Real.sqrt (E (-m)) : ℝ) : ℂ)) 2 := by
    refine memℓp_gen ?_
    refine hsum.congr fun m => ?_
    simp [Real.sq_sqrt (hnn m)]
  refine ⟨LLFPBirkhoffPeriodMapInv L Φ ⟨_, hmem⟩, fun m => ?_⟩
  unfold LLFPBirkhoffAction
  rw [LLFPBirkhoffPeriodMapInv_right L Φ hB]
  simp [Real.sq_sqrt (hnn m)]

end LiebLiniger.FixedPeriod.Conditional
