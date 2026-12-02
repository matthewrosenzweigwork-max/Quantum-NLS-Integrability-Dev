import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Pair

/-! LLFP-Q2-004, step 4: the weak Gaussian integral on a pair of d-mode exponential vectors,

  ∫ e^{2 i Re <f,z>} <E(u), v_z> <v_z, E(w)> dz = e^{-eps ‖f‖²/2} <E(u), B_eps(f) E(w)>,

where `v_z` is the scaled coherent vector `intrinsicScaledCoherentVector` (it carries the
Husimi prefactor (pi eps)^(-d/2) e^{-|z|²/(2 eps)}). The square is completed in each real
coordinate by `q2004_gaussian_complex_pi`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004WeakNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004WeakInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

theorem q2004_scaledPoint_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (z : Fin d → ℂ) :
    (scaledFiniteModePoint μ e ε z : Lp ℂ 2 μ) =
      (q2004ModeVector μ e (fun j => z j / (Real.sqrt ε : ℂ)) : Lp ℂ 2 μ) := rfl

theorem q2004_gaussian_sq {d : ℕ} (ε : ℝ) (hε : 0 < ε) (z : Fin d → ℂ) :
    scaledCoherentGaussian ε z * scaledCoherentGaussian ε z =
      (((Real.pi * ε) ^ d)⁻¹ : ℂ) * Complex.exp (∑ j : Fin d, -(((‖z j‖ ^ 2 / ε : ℝ)) : ℂ)) := by
  rw [q2003_scaledCoherentGaussian_factor ε z, ← Complex.ofReal_mul]
  have h1 : (Real.sqrt ((Real.pi * ε)⁻¹) ^ d * Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * ε))) *
      (Real.sqrt ((Real.pi * ε)⁻¹) ^ d * Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * ε))) =
      ((Real.pi * ε)⁻¹) ^ d * Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / ε) := by
    have hs := llfpQ2003_sqrt_pow_sq ε d hε
    have he : Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * ε)) *
        Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * ε)) =
        Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / ε) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    calc _ = (Real.sqrt ((Real.pi * ε)⁻¹) ^ d) ^ 2 *
          (Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * ε)) *
            Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * ε))) := by ring
      _ = _ := by rw [hs, he]
  rw [h1]
  push_cast
  congr 1
  · rw [inv_pow]
  · congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]

theorem q2004_pt_inner_left {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (u : Lp ℂ 2 μ) (z : Fin d → ℂ) :
    inner ℂ u (scaledFiniteModePoint μ e ε z : Lp ℂ 2 μ) =
      ∑ j, (z j / (Real.sqrt ε : ℂ)) * (starRingEnd ℂ) (inner ℂ (e j) u) := by
  rw [q2004_scaledPoint_eq]
  exact q2004_inner_modeVector μ e he u _

theorem q2004_pt_inner_right {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (w : Lp ℂ 2 μ) (z : Fin d → ℂ) :
    inner ℂ (scaledFiniteModePoint μ e ε z : Lp ℂ 2 μ) w =
      ∑ j, (starRingEnd ℂ) (z j / (Real.sqrt ε : ℂ)) * inner ℂ (e j) w := by
  rw [q2004_scaledPoint_eq]
  exact q2004_inner_modeVector_left μ e he w _

theorem q2004_inner_exp_coherent {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ)
    (u : oneParticleModeSpace μ e) (z : Fin d → ℂ) :
    inner ℂ (intrinsicModeExponentialVector μ e u) (intrinsicScaledCoherentVector μ e ε z) =
      scaledCoherentGaussian ε z *
        Complex.exp (inner ℂ (u : Lp ℂ 2 μ) (scaledFiniteModePoint μ e ε z : Lp ℂ 2 μ)) := by
  unfold intrinsicScaledCoherentVector
  rw [inner_smul_right, q2004_inclusion_inner_exponential]

theorem q2004_inner_coherent_exp {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ)
    (w : oneParticleModeSpace μ e) (z : Fin d → ℂ) :
    inner ℂ (intrinsicScaledCoherentVector μ e ε z) (intrinsicModeExponentialVector μ e w) =
      (starRingEnd ℂ) (scaledCoherentGaussian ε z) *
        Complex.exp (inner ℂ (scaledFiniteModePoint μ e ε z : Lp ℂ 2 μ) (w : Lp ℂ 2 μ)) := by
  unfold intrinsicScaledCoherentVector
  rw [inner_smul_left, q2004_inclusion_inner_exponential]

theorem q2004_conj_gaussian {d : ℕ} (ε : ℝ) (z : Fin d → ℂ) :
    (starRingEnd ℂ) (scaledCoherentGaussian ε z) = scaledCoherentGaussian ε z := by
  rw [q2003_scaledCoherentGaussian_factor ε z, Complex.conj_ofReal]

/-- Coordinates of the exponents A_j, B_j of the complex Gaussian. -/
def q2004A {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (f u : Lp ℂ 2 μ) (j : Fin d) : ℂ :=
  Complex.I * (starRingEnd ℂ) (inner ℂ (e j) f) +
    (starRingEnd ℂ) (inner ℂ (e j) u) / (Real.sqrt ε : ℂ)

def q2004B {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (ε : ℝ) (f w : Lp ℂ 2 μ) (j : Fin d) : ℂ :=
  Complex.I * inner ℂ (e j) f + inner ℂ (e j) w / (Real.sqrt ε : ℂ)

theorem q2004_integrand_exponentials {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ε : ℝ) (hε : 0 < ε) (f u w : oneParticleModeSpace μ e) (z : Fin d → ℂ) :
    q2004Character μ e (f : Lp ℂ 2 μ) z *
        (inner ℂ (intrinsicModeExponentialVector μ e u) (intrinsicScaledCoherentVector μ e ε z) *
          inner ℂ (intrinsicScaledCoherentVector μ e ε z) (intrinsicModeExponentialVector μ e w)) =
      (((Real.pi * ε) ^ d)⁻¹ : ℂ) * Complex.exp (∑ j : Fin d,
        (-(((‖z j‖ ^ 2 / ε : ℝ)) : ℂ) + q2004A μ e ε (f : Lp ℂ 2 μ) (u : Lp ℂ 2 μ) j * z j +
          q2004B μ e ε (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) j * (starRingEnd ℂ) (z j))) := by
  rw [q2004_inner_exp_coherent, q2004_inner_coherent_exp, q2004_conj_gaussian,
    q2004_pt_inner_left μ e he, q2004_pt_inner_right μ e he, q2004Character_eq μ e he]
  have hgg := q2004_gaussian_sq ε hε z
  have hsum : (∑ j : Fin d,
        (-(((‖z j‖ ^ 2 / ε : ℝ)) : ℂ) + q2004A μ e ε (f : Lp ℂ 2 μ) (u : Lp ℂ 2 μ) j * z j +
          q2004B μ e ε (f : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) j * (starRingEnd ℂ) (z j))) =
      (∑ j : Fin d, -(((‖z j‖ ^ 2 / ε : ℝ)) : ℂ)) +
        ((∑ j, Complex.I * ((starRingEnd ℂ) (inner ℂ (e j) (f : Lp ℂ 2 μ)) * z j +
            inner ℂ (e j) (f : Lp ℂ 2 μ) * (starRingEnd ℂ) (z j))) +
          (∑ j, (z j / (Real.sqrt ε : ℂ)) * (starRingEnd ℂ) (inner ℂ (e j) (u : Lp ℂ 2 μ)) +
            ∑ j, (starRingEnd ℂ) (z j / (Real.sqrt ε : ℂ)) * inner ℂ (e j) (w : Lp ℂ 2 μ))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hs : (Real.sqrt ε : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hε).ne'
    unfold q2004A q2004B
    simp only [map_div₀, Complex.conj_ofReal]
    field_simp
    ring
  rw [hsum, Complex.exp_add, Complex.exp_add, Complex.exp_add]
  calc _ = (scaledCoherentGaussian ε z * scaledCoherentGaussian ε z) *
        (Complex.exp (∑ j, Complex.I * ((starRingEnd ℂ) (inner ℂ (e j) (f : Lp ℂ 2 μ)) * z j +
            inner ℂ (e j) (f : Lp ℂ 2 μ) * (starRingEnd ℂ) (z j))) *
          Complex.exp (∑ j, (z j / (Real.sqrt ε : ℂ)) * (starRingEnd ℂ) (inner ℂ (e j) (u : Lp ℂ 2 μ))) *
          Complex.exp (∑ j, (starRingEnd ℂ) (z j / (Real.sqrt ε : ℂ)) * inner ℂ (e j) (w : Lp ℂ 2 μ))) := by
        ring
    _ = _ := by rw [hgg]; ring

end LiebLiniger.FixedPeriod.Quantum
end
