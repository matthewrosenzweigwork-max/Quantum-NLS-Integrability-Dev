import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import LiebLiniger.FixedPeriod.Conditional.Nls004G25Dilation
import LiebLiniger.FixedPeriod.Conditional.S2001Conditional

/-! # NLS-004 G27c: the same inverse under physical period scaling

Support only. The inverse is the literal F0006 inverse for the same arbitrary
unit-period equivalence `Φ`. No Birkhoff contract, action admissibility, or
nonnegativity of `E` is assumed. The off-ℓ² values are the existing zeros.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Scaling the actions by positive `L` scales the identical reflected polar
coordinates by `√L`, even at negative or zero action entries. -/
theorem coords_scale (L : ℝ) (hL : 0 < L) (E θ : ℤ → ℝ) :
    LLFPS2001Coords (fun m => L * E m) θ =
      fun n => (Real.sqrt L : ℂ) * LLFPS2001Coords E θ n := by
  funext n
  simp only [LLFPS2001Coords, Real.sqrt_mul hL.le, Complex.ofReal_mul, mul_assoc]

/-- At period one the actual normalized dilation equals the physical-volume
/Haar equivalence as a function, not merely in norm. -/
theorem normalizedUnitary_one :
    (periodPhysicalNormalizedUnitary 1 : PeriodL2 1 → PhysicalL2) =
      (physicalHaarL2Equiv 1 : PeriodL2 1 → PhysicalL2) := by
  funext u
  have h := periodPhysicalRescalingCLM_eq_sqrt_unitary 1 u
  rw [periodPhysicalRescalingCLM_apply, G25_periodRescaled_one] at h
  simpa only [Real.sqrt_one, Complex.ofReal_one, one_smul] using h.symm

/-- The literal inverse fields intertwine with `L*u(L·)` for all real action
and phase sequences. Both ℓ² branches refer to the same scaled coordinates. -/
theorem SL_inverse_scale (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) (E θ : ℤ → ℝ) :
    G25_SL L (LLFPS2001InverseBirkhoff L Φ E θ) =
      LLFPS2001InverseBirkhoff 1 Φ (fun m => L * E m) θ := by
  classical
  have hL : 0 < L := Fact.out
  have hs : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  have hmem : Memℓp (LLFPS2001Coords (fun m => L * E m) θ) 2 ↔
      Memℓp (LLFPS2001Coords E θ) 2 := by
    rw [coords_scale L hL E θ]
    constructor
    · intro h
      have hi := h.const_mul (Real.sqrt L : ℂ)⁻¹
      simpa only [← mul_assoc, inv_mul_cancel₀ hs, one_mul] using hi
    · intro h
      exact h.const_mul (Real.sqrt L : ℂ)
  by_cases h : Memℓp (LLFPS2001Coords E θ) 2
  · have hscaled := hmem.mpr h
    rw [LLFPS2001_inverseBirkhoff_eq L Φ E θ h,
      LLFPS2001_inverseBirkhoff_eq 1 Φ (fun m => L * E m) θ hscaled]
    apply (physicalHaarL2Equiv 1).injective
    rw [G25_SL, (physicalHaarL2Equiv 1).apply_symm_apply]
    rw [← periodPhysicalRescalingCLM_apply]
    change LLFPCond_aux_F6_S L (LLFPCond_aux_F6_inv L Φ _) = _
    rw [LLFPCond_aux_S2001_S_inv]
    have hz : (⟨LLFPS2001Coords (fun m => L * E m) θ, hscaled⟩ :
        LLFPBirkhoffCoordinates) =
        (Real.sqrt L : ℂ) • (⟨LLFPS2001Coords E θ, h⟩ : LLFPBirkhoffCoordinates) := by
      apply Subtype.ext
      exact coords_scale L hL E θ
    rw [hz]
    have hone : ∀ z : LLFPBirkhoffCoordinates,
        physicalHaarL2Equiv 1 (LLFPCond_aux_F6_inv 1 Φ z) = Φ.symm z := by
      intro z
      rw [← G25_periodRescaled_one, ← periodPhysicalRescalingCLM_apply]
      change LLFPCond_aux_F6_S 1 (LLFPCond_aux_F6_inv 1 Φ z) = _
      rw [LLFPCond_aux_S2001_S_inv]
      simp only [Real.sqrt_one, Complex.ofReal_one, one_smul]
    exact (hone _).symm
  · have hscaled : ¬ Memℓp (LLFPS2001Coords (fun m => L * E m) θ) 2 :=
      fun hh => h (hmem.mp hh)
    simp only [LLFPS2001InverseBirkhoff, dite_eq_right h, dite_eq_right hscaled]
    unfold G25_SL
    rw [← periodPhysicalRescalingCLM_apply, (periodPhysicalRescalingCLM L).map_zero]
    exact (physicalHaarL2Equiv 1).symm.map_zero

end LiebLiniger.FixedPeriod.Conditional.Nls004
