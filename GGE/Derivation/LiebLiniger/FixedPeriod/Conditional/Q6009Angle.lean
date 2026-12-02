import LiebLiniger.FixedPeriod.Conditional.Q6006
import LiebLiniger.FixedPeriod.Conditional.F0019Conditional

/-! The all-integer and active-coordinate realizations of the SAME angle law. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.FiniteRotations

/-- Restriction to active phases pushes product Haar to product Haar, and the
zero amplitudes make the physical maps agree pointwise. No positive-mass premise. -/
theorem LLFPQ6009_angleLaw_eq (L : ℝ) [Fact (0 < L)]
    {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates} (hB : LLFPExtBirkhoffContract Φ)
    (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hs : Summable E) :
    LLFPQ6_angleLaw L Φ E = LLFPAngleLaw L Φ E hE0 hs := by
  let S : Set ℤ := {n | 0 < LLFPF19_action E n}
  let restrict : (ℤ → Circle) → ActionPhases (LLFPF19_action E) := S.domRestrict
  have hrestrict : Measurable restrict := measurable_pi_iff.mpr (fun n => measurable_pi_apply n.1)
  have hmap : LLFPQ6_torusHaar.map restrict =
      ((LLFPUnitTorusCandidate.countableCircleHaar (ActiveAction (LLFPF19_action E)) :
        ProbabilityMeasure (ActionPhases (LLFPF19_action E))) : Measure _) := by
    exact Measure.infinitePi_map_restrict' _
  have hfield : LLFPQ6006_field L Φ E ⟨hE0, hs⟩ = LLFPAngleMap L Φ E hE0 hs ∘ restrict := by
    funext θ
    apply congrArg (LLFPCond_aux_F6_inv L Φ)
    apply lp.ext
    funext n
    change (Real.sqrt (E (-n)) : ℂ) * (θ n : ℂ) =
      actionPhaseCoordinate (LLFPF19_action E) (restrict θ) n
    by_cases hn : 0 < LLFPF19_action E n
    · rw [actionPhaseCoordinate, dite_eq_left hn]
      rfl
    · have hz : E (-n) = 0 := le_antisymm (le_of_not_gt hn) (hE0 _)
      rw [hz, Real.sqrt_zero, Complex.ofReal_zero, zero_mul,
        actionPhaseCoordinate, dite_eq_right hn]
  rw [LLFPQ6006_angleLaw_eq_map L E ⟨hE0, hs⟩, hfield,
    ← Measure.map_map (LLFPCond_aux_F19_angleMap_measurable L Φ E hE0 hs hB.toCanonicalMap) hrestrict,
    hmap]
  rfl

end LiebLiniger.FixedPeriod.Conditional
