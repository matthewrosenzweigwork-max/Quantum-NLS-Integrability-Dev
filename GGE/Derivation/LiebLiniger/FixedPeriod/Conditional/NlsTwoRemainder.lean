import LiebLiniger.FixedPeriod.Conditional.NlsTwoInverse
import LiebLiniger.FixedPeriod.Conditional.S5006Conditional
import LiebLiniger.FixedPeriod.Conditional.S4024Conditional

/-! The literal LLFP source action remainder, for the actual NLS map.
This does not identify it with the NLS raw-sequence remainder. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter NlsGge NlsGge.Pilot NlsGge.Weights
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.Conditional.NlsTwo
open CellAveragingCandidate PhysicalQuantiles

/-- All phases give the same literal source remainder: each is the limit
of the same quantum remainder, by the already checked source proof strategy. -/
theorem source_remainder_phase_independent (D : Actions) (θ θ' : ℤ → ℝ) :
    classicalRemainder Phi_actual D θ = classicalRemainder Phi_actual D θ' :=
  tendsto_nhds_unique
    (LLFPS5006_remainder_tendsto Phi_actual D llfp_extBirkhoffContract_of_actual θ)
    (LLFPS5006_remainder_tendsto Phi_actual D llfp_extBirkhoffContract_of_actual θ')

/-- The two existing zero-extension implementations agree, including the
entire complement of the source admissible action set. -/
theorem source_remainder_extensions_eq {c : ℕ → ℝ} (b : CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) :
    classicalRemainderExt Phi_actual b L hL θ =
      S4024.classicalRemainderExt Phi_actual b L hL θ := by
  classical
  funext E
  by_cases hE : E ∈ Spectral.admissibleActionSet c L
  · simp only [classicalRemainderExt, classicalRemainder,
      S4024.classicalRemainderExt, S4024.classicalLabelRemainderExt, dite_eq_left hE]
    rfl
  · simp only [classicalRemainderExt,
      S4024.classicalRemainderExt, S4024.classicalLabelRemainderExt, dite_eq_right hE, tsum_zero]

/-- The literal source remainder, at period one and fixed zero phases,
with its existing zero extension off the admissible set. -/
def unitActionRemainder {lo up : ℝ} (c : BoundedCoefficients lo up) : (ℤ → ℝ) → ℝ :=
  classicalRemainderExt Phi_actual (coefficientBounds c) 1 (by norm_num) (fun _ => 0)

theorem measurable_unitActionRemainder {lo up : ℝ} (c : BoundedCoefficients lo up) :
    Measurable (unitActionRemainder c) := by
  unfold unitActionRemainder
  rw [source_remainder_extensions_eq]
  exact S4024.classicalRemainderExt_measurable Phi_actual llfp_extBirkhoffContract_of_actual
    (coefficientBounds c) 1 (by norm_num) (fun _ => 0)

theorem unitActionRemainder_nonneg {lo up : ℝ} (c : BoundedCoefficients lo up) (E : ℤ → ℝ) :
    0 ≤ unitActionRemainder c E :=
  (LLFPS5006_conditional_ae Phi_actual llfp_extBirkhoffContract_of_actual
    (coefficientBounds c) 1 (by norm_num) (fun _ => 0)).1 E

/-- The action-only source remainder represents every phase choice on each
admissible action fiber, without a stronger weighted-Sobolev restriction. -/
theorem unitActionRemainder_all_phases {lo up : ℝ} (c : BoundedCoefficients lo up)
    (E : ℤ → ℝ) (hE : E ∈ Spectral.admissibleActionSet c.val 1) (θ : ℤ → ℝ) :
    unitActionRemainder c E =
      classicalRemainder Phi_actual
        (actionsOfAdmissible (coefficientBounds c) 1 (by norm_num) E hE) θ := by
  classical
  unfold unitActionRemainder classicalRemainderExt
  rw [dite_eq_left hE]
  exact source_remainder_phase_independent _ _ _

end LiebLiniger.FixedPeriod.Conditional.NlsTwo
