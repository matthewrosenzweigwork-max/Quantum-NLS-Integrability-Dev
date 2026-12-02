import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Weak

/-! LLFP-Q2-004, step 5: the Gaussian integral of the character against a pair of d-mode
exponential vectors equals `exp(-eps ‖f‖²/2)` times the d-mode Weyl matrix element. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004IntNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004IntInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

omit [IsFiniteMeasure μ] in
theorem q2004_exponent_algebra {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (f u w : oneParticleModeSpace μ e) :
    (∑ j : Fin d, (ε : ℂ) * q2004A μ e ε (f : Lp ℂ 2 μ) (u : Lp ℂ 2 μ) j *
        q2004B μ e ε (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) j) =
      -(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 +
        Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) +
        (inner ℂ (u : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) +
          Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (u : Lp ℂ 2 μ) (f : Lp ℂ 2 μ)) := by
  have hnorm : ((‖(f : Lp ℂ 2 μ)‖ : ℝ) : ℂ) ^ 2 = inner ℂ (f : Lp ℂ 2 μ) (f : Lp ℂ 2 μ) := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  rw [hnorm, q2004_inner_expand μ e he f w, q2004_inner_expand μ e he u w,
    q2004_inner_expand μ e he u f, q2004_inner_expand μ e he f f]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hs : (Real.sqrt ε : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hε).ne'
  have hss : (ε : ℂ) = (Real.sqrt ε : ℂ) * (Real.sqrt ε : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hε.le]
  unfold q2004A q2004B
  rw [hss]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem q2004_weyl_matrix_exponentials {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (hε : 0 ≤ ε)
    (f u w : oneParticleModeSpace μ e) :
    inner ℂ (intrinsicModeExponentialVector μ e u)
        (q2004ModeWeyl μ e ε f (intrinsicModeExponentialVector μ e w)) =
      Complex.exp ((-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2 +
          Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ)) +
        (inner ℂ (u : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) +
          Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (u : Lp ℂ 2 μ) (f : Lp ℂ 2 μ))) := by
  rw [q2004ModeWeyl_exponential μ e ε hε, inner_smul_right, q2004_inclusion_inner_exponential,
    ← Complex.exp_add]
  congr 2
  simp only [Submodule.coe_add, Submodule.coe_smul, inner_add_right, inner_smul_right]

theorem q2004_weak_integral {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (f u w : oneParticleModeSpace μ e) :
    ∫ z : Fin d → ℂ, q2004Character μ e (f : Lp ℂ 2 μ) z *
        (inner ℂ (intrinsicModeExponentialVector μ e u) (intrinsicScaledCoherentVector μ e ε z) *
          inner ℂ (intrinsicScaledCoherentVector μ e ε z) (intrinsicModeExponentialVector μ e w)) =
      Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 +
        Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) +
        (inner ℂ (u : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) +
          Complex.I * (Real.sqrt ε : ℂ) * inner ℂ (u : Lp ℂ 2 μ) (f : Lp ℂ 2 μ))) := by
  have hfun : (fun z : Fin d → ℂ => q2004Character μ e (f : Lp ℂ 2 μ) z *
        (inner ℂ (intrinsicModeExponentialVector μ e u) (intrinsicScaledCoherentVector μ e ε z) *
          inner ℂ (intrinsicScaledCoherentVector μ e ε z) (intrinsicModeExponentialVector μ e w))) =
      fun z => (((Real.pi * ε) ^ d)⁻¹ : ℂ) * Complex.exp (∑ j : Fin d,
        (-(((‖z j‖ ^ 2 / ε : ℝ)) : ℂ) + q2004A μ e ε (f : Lp ℂ 2 μ) (u : Lp ℂ 2 μ) j * z j +
          q2004B μ e ε (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) j * (starRingEnd ℂ) (z j))) :=
    funext (q2004_integrand_exponentials μ e he ε hε f u w)
  rw [hfun, integral_const_mul]
  rw [q2004_gaussian_complex_pi ε hε
    (q2004A μ e ε (f : Lp ℂ 2 μ) (u : Lp ℂ 2 μ)) (q2004B μ e ε (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ))]
  have hpe : ((Real.pi * ε : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos hε).ne'
  have hc : (((Real.pi * ε) ^ d)⁻¹ : ℂ) * ((Real.pi * ε : ℝ) : ℂ) ^ d = 1 := by
    push_cast at hpe ⊢
    rw [inv_mul_cancel₀]
    exact pow_ne_zero _ hpe
  rw [← mul_assoc, hc, one_mul, q2004_exponent_algebra μ e he ε hε f u w]

theorem q2004_weak_exponentials {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (f u w : oneParticleModeSpace μ e) :
    ∫ z : Fin d → ℂ, q2004Character μ e (f : Lp ℂ 2 μ) z *
        (inner ℂ (intrinsicModeExponentialVector μ e u) (intrinsicScaledCoherentVector μ e ε z) *
          inner ℂ (intrinsicScaledCoherentVector μ e ε z) (intrinsicModeExponentialVector μ e w)) =
      Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2) *
        inner ℂ (intrinsicModeExponentialVector μ e u)
          (q2004ModeWeyl μ e ε f (intrinsicModeExponentialVector μ e w)) := by
  rw [q2004_weak_integral μ e he ε hε f u w, q2004_weyl_matrix_exponentials μ e ε hε.le f u w,
    ← Complex.exp_add]
  congr 1
  ring

end LiebLiniger.FixedPeriod.Quantum
end
