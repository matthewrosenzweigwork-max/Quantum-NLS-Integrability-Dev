import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_006
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Physical two-particle contact profile: scalar periodicity, symmetry and
exact derivative jump. The L2 normalization and physical torus realization
remain separate tasks. -/
set_option autoImplicit false
noncomputable section
open Set
namespace LiebLiniger.FixedPeriod

def contactCosineProfile (k L C : ℝ) (r : ℝ) : ℝ :=
  C * Real.cos (k * (r - L / 2))

theorem contactCosineProfile_reflection (k L C r : ℝ) :
    contactCosineProfile k L C (L - r) = contactCosineProfile k L C r := by
  unfold contactCosineProfile
  have h : k * (L - r - L / 2) = -(k * (r - L / 2)) := by ring
  rw [h, Real.cos_neg]

theorem contactCosineProfile_endpoints (k L C : ℝ) :
    contactCosineProfile k L C 0 = contactCosineProfile k L C L := by
  simpa only [sub_zero, sub_self] using
    (contactCosineProfile_reflection k L C 0).symm

theorem contactCosineProfile_hasDerivAt (k L C r : ℝ) :
    HasDerivAt (contactCosineProfile k L C)
      (-C * k * Real.sin (k * (r - L / 2))) r := by
  have hlin : HasDerivAt (fun t : ℝ => k * (t - L / 2)) k r := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id r).sub_const (L / 2)).const_mul k)
  have hcos := (Real.hasDerivAt_cos (k * (r - L / 2))).comp r hlin
  convert hcos.const_mul C using 1
  · rfl
  · ring

theorem contactCosineProfile_jump
    (k L C : ℝ) :
    deriv (contactCosineProfile k L C) 0 -
      deriv (contactCosineProfile k L C) L =
      2 * C * k * Real.sin (k * L / 2) := by
  rw [(contactCosineProfile_hasDerivAt k L C 0).deriv,
      (contactCosineProfile_hasDerivAt k L C L).deriv]
  have h0 : k * ((0 : ℝ) - L / 2) = -(k * L / 2) := by ring
  have hL : k * (L - L / 2) = k * L / 2 := by ring
  rw [h0, hL, Real.sin_neg]
  ring

/-- The literal contact equation forces the exact nonzero jump, with
the source coupling, for every positive scalar amplitude. -/
theorem contactCosineProfile_jump_contact
    (ε L k C : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L))
    (hroot : 2 * k * Real.tan (k * L / 2) = ε)
    (hC : 0 < C) :
    deriv (contactCosineProfile k L C) 0 -
      deriv (contactCosineProfile k L C) L =
        ε * (C * Real.cos (k * L / 2)) ∧
      0 < deriv (contactCosineProfile k L C) 0 -
        deriv (contactCosineProfile k L C) L := by
  have htpos : 0 < k * L / 2 := div_pos (mul_pos hk.1 hL) (by norm_num)
  have htpi : k * L / 2 < Real.pi / 2 := by
    have h := (lt_div_iff₀ hL).mp hk.2
    nlinarith
  have hcos : 0 < Real.cos (k * L / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htpi⟩
  have hnonzero : Real.cos (k * L / 2) ≠ 0 := ne_of_gt hcos
  have htrig : 2 * C * k * Real.sin (k * L / 2) =
      (2 * k * Real.tan (k * L / 2)) *
        (C * Real.cos (k * L / 2)) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hnonzero]
  have hjump : deriv (contactCosineProfile k L C) 0 -
      deriv (contactCosineProfile k L C) L =
        ε * (C * Real.cos (k * L / 2)) := by
    rw [contactCosineProfile_jump, htrig, hroot]
  refine ⟨hjump, ?_⟩
  rw [hjump]
  exact mul_pos hε (mul_pos hC hcos)

/-- The accepted exact contact root supplies a scalar cosine profile with
source contact derivative jump for every strictly positive amplitude. -/
theorem contactCosineProfile_exists_root_with_jump
    (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) :
    ∃ k : ℝ, k ∈ Set.Ioo 0 (Real.pi / L) ∧
      2 * k * Real.tan (k * L / 2) = ε ∧
      ∀ C : ℝ, 0 < C →
        (deriv (contactCosineProfile k L C) 0 -
          deriv (contactCosineProfile k L C) L =
            ε * (C * Real.cos (k * L / 2)) ∧
         0 < deriv (contactCosineProfile k L C) 0 -
           deriv (contactCosineProfile k L C) L) := by
  obtain ⟨k, ⟨hk, hroot⟩, _⟩ :=
    contact_root_exists_unique ε L hε hL
  exact ⟨k, hk, hroot,
    fun C hC => contactCosineProfile_jump_contact ε L k C hε hL hk hroot hC⟩

end LiebLiniger.FixedPeriod
end
