import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseBetheContact

/-!
Strict uniqueness of the physical positive two-body Bethe root under the
original normalized contact equation 2*k*tan(kL/2)=epsilon. This is a
statement about the actual physical interval, not a numerical root.
Existence remains to be proved independently.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

/-- The original two-particle contact equation has at most one strictly
positive solution in the physical phase interval (zero, pi/2), at any
strictly positive fixed period. -/
theorem bethe_positive_root_unique
    (L eps : ℝ) (hL : 0 < L)
    (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hphase₁ : k₁ * L / 2 ∈ Set.Ioo 0 (Real.pi / 2))
    (hphase₂ : k₂ * L / 2 ∈ Set.Ioo 0 (Real.pi / 2))
    (hroot₁ : 2 * k₁ * Real.tan (k₁ * L / 2) = eps)
    (hroot₂ : 2 * k₂ * Real.tan (k₂ * L / 2) = eps) :
    k₁ = k₂ := by
  have hp : -(Real.pi / 2) < (0 : ℝ) := by
    have hpi := Real.pi_pos
    linarith
  have hmem₁ : k₁ * L / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_trans hp hphase₁.1, hphase₁.2⟩
  have hmem₂ : k₂ * L / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_trans hp hphase₂.1, hphase₂.2⟩
  have htan₁ : 0 < Real.tan (k₁ * L / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hphase₁.1 hphase₁.2
  have htan₂ : 0 < Real.tan (k₂ * L / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hphase₂.1 hphase₂.2
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · have hangle : k₁ * L / 2 < k₂ * L / 2 := by
      apply div_lt_div_of_pos_right _ (by norm_num : (0:ℝ)<2)
      exact mul_lt_mul_of_pos_right hlt hL
    have htan := Real.strictMonoOn_tan hmem₁ hmem₂ hangle
    have hfirst :
        (2 * k₁) * Real.tan (k₁ * L / 2) <
          (2 * k₁) * Real.tan (k₂ * L / 2) :=
      mul_lt_mul_of_pos_left htan (by positivity)
    have hsecond :
        (2 * k₁) * Real.tan (k₂ * L / 2) <
          (2 * k₂) * Real.tan (k₂ * L / 2) :=
      mul_lt_mul_of_pos_right (by linarith) htan₂
    linarith
  · exact heq
  · have hangle : k₂ * L / 2 < k₁ * L / 2 := by
      apply div_lt_div_of_pos_right _ (by norm_num : (0:ℝ)<2)
      exact mul_lt_mul_of_pos_right hgt hL
    have htan := Real.strictMonoOn_tan hmem₂ hmem₁ hangle
    have hfirst :
        (2 * k₂) * Real.tan (k₂ * L / 2) <
          (2 * k₂) * Real.tan (k₁ * L / 2) :=
      mul_lt_mul_of_pos_left htan (by positivity)
    have hsecond :
        (2 * k₂) * Real.tan (k₁ * L / 2) <
          (2 * k₁) * Real.tan (k₁ * L / 2) :=
      mul_lt_mul_of_pos_right (by linarith) htan₁
    linarith

end LLFP.A009Reuse
