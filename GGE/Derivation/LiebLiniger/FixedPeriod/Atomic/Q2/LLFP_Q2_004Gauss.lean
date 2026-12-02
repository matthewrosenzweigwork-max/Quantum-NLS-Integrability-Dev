import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Pi

/-! LLFP-Q2-004, step 1: the complex Gaussian integral with a linear exponent in
`z` and `conj z`, on `ℂ` and on `Fin d → ℂ` (product complex Lebesgue measure).

  ∫_ℂ exp(-|z|²/ε + A z + B z̄) dz = π ε exp(ε A B).

This is the "completion of the square in each real coordinate" of the source
proof: with `z = x + i y` it factorizes into two real Gaussian integrals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The product of the two one-dimensional Gaussian evaluations. -/
private theorem q2004_real_gaussian (ε : ℝ) (hε : 0 < ε) (c : ℂ) :
    ∫ x : ℝ, cexp (-(((1 / ε : ℝ) : ℂ)) * (x : ℂ) ^ 2 + c * (x : ℂ) + 0) =
      ((Real.pi * ε : ℝ) : ℂ) ^ (1 / 2 : ℂ) * cexp (ε * c ^ 2 / 4) := by
  have hb : (-(((1 / ε : ℝ) : ℂ))).re < 0 := by
    simpa using one_div_pos.mpr hε
  have h := integral_cexp_quadratic hb c 0
  have e1 : ((Real.pi : ℂ) / -(-(((1 / ε : ℝ) : ℂ)))) = ((Real.pi * ε : ℝ) : ℂ) := by
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast
    field_simp
  have e2 : (0 : ℂ) - c ^ 2 / (4 * -(((1 / ε : ℝ) : ℂ))) = ε * c ^ 2 / 4 := by
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast
    field_simp
    ring
  rw [h, e1, e2]

/-- Single complex coordinate. -/
theorem q2004_gaussian_complex_plane (ε : ℝ) (hε : 0 < ε) (A B : ℂ) :
    ∫ z : ℂ, cexp (-(((‖z‖ ^ 2 / ε : ℝ)) : ℂ) + A * z + B * (starRingEnd ℂ) z) =
      ((Real.pi * ε : ℝ) : ℂ) * cexp ((ε : ℂ) * A * B) := by
  have hpres := Complex.volume_preserving_equiv_real_prod.symm
  have hcomp := hpres.integral_comp' (g := fun z : ℂ =>
    cexp (-(((‖z‖ ^ 2 / ε : ℝ)) : ℂ) + A * z + B * (starRingEnd ℂ) z))
  rw [← hcomp]
  have hfun : ∀ p : ℝ × ℝ,
      cexp (-(((‖(Complex.measurableEquivRealProd.symm p)‖ ^ 2 / ε : ℝ)) : ℂ) +
        A * (Complex.measurableEquivRealProd.symm p) +
        B * (starRingEnd ℂ) (Complex.measurableEquivRealProd.symm p)) =
      cexp (-(((1 / ε : ℝ) : ℂ)) * (p.1 : ℂ) ^ 2 + (A + B) * (p.1 : ℂ) + 0) *
        cexp (-(((1 / ε : ℝ) : ℂ)) * (p.2 : ℂ) ^ 2 + (Complex.I * (A - B)) * (p.2 : ℂ) + 0) := by
    intro p
    rw [← Complex.exp_add]
    congr 1
    have hn : ‖(Complex.measurableEquivRealProd.symm p)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.measurableEquivRealProd_symm_apply]
      ring
    rw [hn]
    simp only [Complex.measurableEquivRealProd_symm_apply]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  simp_rw [hfun]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : ℝ => cexp (-(((1 / ε : ℝ) : ℂ)) * (x : ℂ) ^ 2 + (A + B) * (x : ℂ) + 0))
    (fun y : ℝ => cexp (-(((1 / ε : ℝ) : ℂ)) * (y : ℂ) ^ 2 + (Complex.I * (A - B)) * (y : ℂ) + 0))]
  rw [q2004_real_gaussian ε hε, q2004_real_gaussian ε hε]
  have hne : ((Real.pi * ε : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos hε).ne'
  have hsq : ((Real.pi * ε : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((Real.pi * ε : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.pi * ε : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hne]
    norm_num
  calc _ = (((Real.pi * ε : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((Real.pi * ε : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        (cexp (ε * (A + B) ^ 2 / 4) * cexp (ε * (Complex.I * (A - B)) ^ 2 / 4)) := by ring
    _ = _ := by
      rw [hsq, ← Complex.exp_add]
      congr 2
      ring_nf
      simp only [Complex.I_sq]
      ring

/-- Product complex Lebesgue measure on `Fin d → ℂ`. -/
theorem q2004_gaussian_complex_pi {d : ℕ} (ε : ℝ) (hε : 0 < ε) (A B : Fin d → ℂ) :
    ∫ z : Fin d → ℂ, cexp (∑ j, (-(((‖z j‖ ^ 2 / ε : ℝ)) : ℂ) + A j * z j +
        B j * (starRingEnd ℂ) (z j))) =
      ((Real.pi * ε : ℝ) : ℂ) ^ d * cexp (∑ j, (ε : ℂ) * A j * B j) := by
  have hprod : ∀ z : Fin d → ℂ, cexp (∑ j, (-(((‖z j‖ ^ 2 / ε : ℝ)) : ℂ) + A j * z j +
        B j * (starRingEnd ℂ) (z j))) =
      ∏ j, cexp (-(((‖z j‖ ^ 2 / ε : ℝ)) : ℂ) + A j * z j + B j * (starRingEnd ℂ) (z j)) := by
    intro z
    rw [Complex.exp_sum]
  simp_rw [hprod]
  rw [integral_fintype_prod_volume_eq_prod (fun j (z : ℂ) =>
    cexp (-(((‖z‖ ^ 2 / ε : ℝ)) : ℂ) + A j * z + B j * (starRingEnd ℂ) z))]
  simp_rw [q2004_gaussian_complex_plane ε hε]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum]

end LiebLiniger.FixedPeriod.Quantum
end
