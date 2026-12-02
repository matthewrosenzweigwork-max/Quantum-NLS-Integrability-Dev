import LiebLiniger.FixedPeriod.Conditional.Nls004G30Final
import LiebLiniger.FixedPeriod.Conditional.F0019Conditional

/-! Source-node bridge: the full Haar slice equals the existing active-phase
lambda_E, including zero actions. No new angle law is defined. Support only. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004Node
open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.FiniteRotations
open LLFPUnitTorusCandidate Nls004

local instance nodeAnglePhysicalMeasurable (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance nodeAnglePhysicalBorel (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩
local instance nodeAngleHaarProbability : IsProbabilityMeasure nls004AngleLaw :=
  (inferInstance : IsProbabilityMeasure NlsTwo.circlePhaseLaw)

/-- Restricting full product Haar to precisely the nonzero coordinates. -/
theorem active_haar (E : ℤ → ℝ) :
    nls004AngleLaw.map
      (fun θ : LLFPNls004Angles => fun n : ActiveAction (LLFPF19_action E) => θ n.val) =
      (countableCircleHaar (ActiveAction (LLFPF19_action E)) :
        Measure (ActionPhases (LLFPF19_action E))) :=
  Measure.infinitePi_map_restrict' (fun _ : ℤ => (circleUniform : Measure Circle))

/-- Unused zero-coordinate phases do not alter the literal polar sequence. -/
theorem polar_eq_active (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)
    (θ : LLFPNls004Angles) :
    nls004PolarCoordinates (E, θ) =
      (actionPhaseMap (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
        (LLFPCond_aux_F19_action_summable hE) (fun n => θ n.val) : ℤ → ℂ) := by
  classical
  funext n
  change (Real.sqrt (E (-n)) : ℂ) * (θ n : ℂ) =
    if 0 < E (-n) then (Real.sqrt (E (-n)) : ℂ) * (θ n : ℂ) else 0
  split_ifs with hn
  · rfl
  · have hz : E (-n) = 0 := le_antisymm (le_of_not_gt hn) (hE0 (-n))
    simp only [hz, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

/-- The full-phase inverse is the same existing active-phase angle map. -/
theorem inverse_eq_angleMap (L : ℝ) [Fact (0 < L)] (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E) (θ : LLFPNls004Angles) :
    g30InverseActionAngle L (E, θ) =
      LLFPAngleMap L actualPhiEquiv E hE0 hE (fun n => θ n.val) := by
  have hp : Memℓp (nls004PolarCoordinates (E, θ)) 2 := by
    rw [polar_eq_active E hE0 hE θ]
    exact (actionPhaseMap (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
      (LLFPCond_aux_F19_action_summable hE) (fun n => θ n.val)).property
  rw [g30_same_inverse L (E, θ) hp]
  apply congrArg (LLFPCond_aux_F6_inv L actualPhiEquiv)
  exact Subtype.ext (polar_eq_active E hE0 hE θ)

/-- Exact identification with the manuscript lambda_E already defined by F0-019. -/
theorem slice_eq_angleLaw (L : ℝ) [Fact (0 < L)] (E : ℤ → ℝ)
    (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E) :
    nls004AngleLaw.map (fun θ => g30InverseActionAngle L (E, θ)) =
      LLFPAngleLaw L actualPhiEquiv E hE0 hE := by
  have hm : Measurable (LLFPAngleMap L actualPhiEquiv E hE0 hE) :=
    LLFPCond_aux_F19_angleMap_measurable L actualPhiEquiv E hE0 hE
      llfp_extBirkhoffContract_of_actual.toCanonicalMap
  rw [LLFPAngleLaw, ← active_haar E, Measure.map_map hm (by fun_prop)]
  apply congrArg (fun f => nls004AngleLaw.map f)
  funext θ
  exact inverse_eq_angleMap L E hE0 hE θ

end LiebLiniger.FixedPeriod.Conditional.Nls004Node
