import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The exact two-particle relative-coordinate Bethe cosine profile in the
original physical-domain appendix. The contact equation gives a nonzero
derivative jump, a necessary analytic input for the singular free
fourth-derivative energy. This does not yet prove the Sobolev-domain
exclusion or construct the physical two-body Gibbs state.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

/-- The exact two-body Bethe contact equation converts into the source
derivative-jump identity, without a change in coupling normalization. -/
theorem bethe_contact_sine_identity
    (k L eps : ℝ) (hcos : Real.cos (k * L / 2) ≠ 0)
    (hroot : 2 * k * Real.tan (k * L / 2) = eps) :
    2 * k * Real.sin (k * L / 2) =
      eps * Real.cos (k * L / 2) := by
  rw [Real.tan_eq_sin_div_cos] at hroot
  field_simp at hroot
  nlinarith

/-- Exact derivative of the relative-coordinate Bethe cosine profile. -/
theorem bethe_profile_hasDerivAt (C k L r : ℝ) :
    HasDerivAt (fun x : ℝ => C * Real.cos (k * (x - L / 2)))
      (C * (-Real.sin (k * (r - L / 2)) * k)) r := by
  have hlin : HasDerivAt (fun x : ℝ => k * (x - L / 2)) k r := by
    convert (((hasDerivAt_id r).sub_const (L / 2)).const_mul k) using 1
    · funext x
      simp only [id_eq]
    · ring
  have hcos := (Real.hasDerivAt_cos (k * (r - L / 2))).comp r hlin
  convert hcos.const_mul C using 1
  · funext x
    simp only [Function.comp_apply]

/-- The derivative at the right-hand contact boundary r=0. -/
theorem bethe_profile_contact_right_derivative (C k L : ℝ) :
    HasDerivAt (fun x : ℝ => C * Real.cos (k * (x - L / 2)))
      (C * k * Real.sin (k * L / 2)) 0 := by
  convert bethe_profile_hasDerivAt C k L 0 using 1
  simp only [zero_sub]
  have harg : k * (-(L / 2)) = -(k * L / 2) := by ring
  rw [harg, Real.sin_neg]
  ring

/-- The derivative at the left-hand contact boundary r=L. -/
theorem bethe_profile_contact_left_derivative (C k L : ℝ) :
    HasDerivAt (fun x : ℝ => C * Real.cos (k * (x - L / 2)))
      (-C * k * Real.sin (k * L / 2)) L := by
  convert bethe_profile_hasDerivAt C k L L using 1
  have harg : k * (L - L / 2) = k * L / 2 := by ring
  rw [harg]
  ring

/-- The two endpoint derivatives of the Bethe contact profile are unequal:
their nonzero difference is exactly epsilon times the contact value
C cos(kL/2), as required by the physical delta-contact normalization. -/
theorem bethe_profile_contact_derivative_jump
    (C k L eps : ℝ) (hC : 0 < C) (heps : 0 < eps)
    (hphase : k * L / 2 ∈ Set.Ioo 0 (Real.pi / 2))
    (hroot : 2 * k * Real.tan (k * L / 2) = eps) :
    C * k * Real.sin (k * L / 2) -
        (-C * k * Real.sin (k * L / 2)) =
        eps * C * Real.cos (k * L / 2) ∧
      C * k * Real.sin (k * L / 2) ≠
        -C * k * Real.sin (k * L / 2) := by
  have hcospos : 0 < Real.cos (k * L / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have : 0 < Real.pi := Real.pi_pos
      exact lt_trans (by linarith : -(Real.pi / 2) < 0) hphase.1
    · exact hphase.2
  have hcos : Real.cos (k * L / 2) ≠ 0 := ne_of_gt hcospos
  have hjump := bethe_contact_sine_identity k L eps hcos hroot
  constructor
  · nlinarith [mul_pos hC hcospos]
  · intro heq
    have hstrict : 0 < eps * C * Real.cos (k * L / 2) :=
      mul_pos (mul_pos heps hC) hcospos
    nlinarith

end LLFP.A009Reuse
