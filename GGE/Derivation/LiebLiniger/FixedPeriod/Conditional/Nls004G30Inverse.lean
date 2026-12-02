import LiebLiniger.FixedPeriod.Conditional.Nls004G30Wrapper
import LiebLiniger.FixedPeriod.Conditional.Nls004G23Transport

/-! Packet C: the frozen total inverse and exact coordinate-phase reflection.
Support only; independent review and original-claim acceptance remain separate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

local instance (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance (L : ℝ) [Fact (0 < L)] :
    BorelSpace (LLFPPeriodPhysicalL2 L) := ⟨rfl⟩

/-- Literal contract inverse, with zero on the nonsquare-summable complement. -/
def g30InverseActionAngle (L : ℝ) [Fact (0 < L)]
    (p : LLFPNls004Actions × LLFPNls004Angles) : LLFPPeriodPhysicalL2 L := by
  classical
  exact if hp : Memℓp (nls004PolarCoordinates p) 2 then
    LLFPCond_aux_F6_inv L actualPhiEquiv ⟨nls004PolarCoordinates p, hp⟩ else 0

/-- Every square-summable polar sequence uses the identical F6 inverse. -/
theorem g30_same_inverse (L : ℝ) [Fact (0 < L)]
    (p : LLFPNls004Actions × LLFPNls004Angles)
    (hp : Memℓp (nls004PolarCoordinates p) 2) :
    g30InverseActionAngle L p =
      LLFPCond_aux_F6_inv L actualPhiEquiv ⟨nls004PolarCoordinates p, hp⟩ := by
  classical
  exact dite_eq_left hp

/-- Contract phases are coordinate indexed; G23 phases are reflected labels. -/
theorem g30_polar_reindex (p : LLFPNls004Actions × LLFPNls004Angles) :
    nls004PolarCoordinates p = polar (p.1, fun n => p.2 (-n)) := by
  funext n
  simp only [nls004PolarCoordinates, polar, neg_neg]

/-- Reflection preserves the literal normalized circle product law. -/
theorem g30_angleLaw_reflect :
    nls004AngleLaw.map (fun θ n => θ (-n)) = nls004AngleLaw :=
  NlsTwo.circlePhaseLaw_reflect

/-- Positive action dilation scales the same polar coordinates by sqrt L. -/
theorem g30_polar_scale (L : ℝ) [Fact (0 < L)]
    (p : LLFPNls004Actions × LLFPNls004Angles) :
    polar (fun m => L * p.1 m, fun n => p.2 (-n)) =
      fun n => (Real.sqrt L : ℂ) * nls004PolarCoordinates p n := by
  funext n
  simp only [polar, nls004PolarCoordinates, neg_neg,
    Real.sqrt_mul (le_of_lt (Fact.out : 0 < L)), Complex.ofReal_mul, mul_assoc]

/-- Whole-carrier bridge, including the zero branches, to the unit-period inverse. -/
theorem g30_inverse_unit_bridge (L : ℝ) [Fact (0 < L)]
    (p : LLFPNls004Actions × LLFPNls004Angles) :
    g30InverseActionAngle L p =
      (periodPhysicalNormalizedUnitary L).symm
        ((LLFPCond_aux_F6_c L : ℂ) •
          inverseActionAngle (fun m => L * p.1 m, fun n => p.2 (-n))) := by
  classical
  have hs : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'
  have hm : Memℓp (polar (fun m => L * p.1 m, fun n => p.2 (-n))) 2 ↔
      Memℓp (nls004PolarCoordinates p) 2 := by
    rw [g30_polar_scale]
    constructor
    · intro h
      have hi := h.const_mul (Real.sqrt L : ℂ)⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ hs, one_mul] using hi
    · exact fun h => h.const_mul (Real.sqrt L : ℂ)
  by_cases hp : Memℓp (nls004PolarCoordinates p) 2
  · rw [g30_same_inverse L p hp, G23_ii.2 _ (hm.mpr hp)]
    unfold LLFPCond_aux_F6_inv
    apply congrArg (periodPhysicalNormalizedUnitary L).symm
    apply congrArg (fun z : PhysicalL2 => (LLFPCond_aux_F6_c L : ℂ) • z)
    change Phi_actual.symm _ = Phi_actual.symm _
    apply congrArg Phi_actual.symm
    exact Subtype.ext (g30_polar_scale L p).symm
  · have hn := not_congr hm |>.mpr hp
    have hz : NlsGge.GKDefinitionDesign.physicalInverseBirkhoff 0 = 0 := by
      change Phi_actual.symm 0 = 0
      apply norm_eq_zero.mp
      rw [← Phi_actual_mass, Equiv.apply_symm_apply, norm_zero]
    simp only [g30InverseActionAngle, dite_eq_right hp, inverseActionAngle,
      NlsGge.ThirdConsultation.I.physicalOfSequence, dite_eq_right hn, hz,
      smul_zero, map_zero]

/-- Global Borel measurability follows from the same measurable unit inverse. -/
theorem g30_inverse_measurable (L : ℝ) [Fact (0 < L)] :
    Measurable (g30InverseActionAngle L) := by
  have heq : g30InverseActionAngle L = fun p =>
      (periodPhysicalNormalizedUnitary L).symm
        ((LLFPCond_aux_F6_c L : ℂ) •
          inverseActionAngle (fun m => L * p.1 m, fun n => p.2 (-n))) :=
    funext (g30_inverse_unit_bridge L)
  rw [heq]
  have hmap : Measurable (fun p : LLFPNls004Actions × LLFPNls004Angles =>
      (fun m => L * p.1 m, fun n => p.2 (-n))) := by fun_prop
  exact (periodPhysicalNormalizedUnitary L).symm.continuous.measurable.comp
    ((G23_ii.1.comp hmap).const_smul (LLFPCond_aux_F6_c L : ℂ))

/-- The real-phase source inverse uses the same reflected Circle representatives. -/
theorem g30_inverse_source (L : ℝ) [Fact (0 < L)]
    (E : ℤ → ℝ) (θ : ℤ → Circle) :
    g30InverseActionAngle L (E, θ) =
      LLFPS2001InverseBirkhoff L Phi_actual E (circlePhases (fun n => θ (-n))) := by
  have heq : LLFPS2001Coords E (circlePhases (fun n => θ (-n))) =
      nls004PolarCoordinates (E, θ) :=
    (coords_circle E (fun n => θ (-n))).trans (g30_polar_reindex (E, θ)).symm
  unfold g30InverseActionAngle LLFPS2001InverseBirkhoff
  rw [heq]
  rfl

end LiebLiniger.FixedPeriod.Conditional.Nls004
