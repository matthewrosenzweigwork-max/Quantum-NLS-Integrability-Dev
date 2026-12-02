import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseTorusFourier
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseComplexFourier

/-!
Connect Mathlib's exact physical-period additive-circle Fourier basis with
previously proved unnormalized-Lebesgue complex Bethe Fourier moments.
The purpose is to identify the genuine two-coordinate Fourier observable,
not to substitute a proxy energy for the physical unbounded free operator.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle

variable (L : ℝ) [Fact (0 < L)]

/-- At the positive physical Fourier frequency, the actual circle character
is the complex exponential used in the direct Bethe Fourier calculation. -/
theorem physicalTorus_bethe_fourier_character (n : ℕ) (r : ℝ) :
    fourier (-((n + 1 : ℕ) : ℤ)) (r : AddCircle L) =
      Complex.exp ((-(betheFourierFrequency L n * r) : ℝ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  have hL : (L : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fact.out : 0 < L))
  unfold betheFourierFrequency
  push_cast
  field_simp


/-- The actual complex Fourier moment proved by Wronskian integration
is exactly Mathlib's L-normalized Fourier coefficient of the physical
periodic Bethe relative-coordinate profile (with the real interval
Ioc representation). -/
theorem physicalTorus_bethe_fourierCoeff (C k : ℝ) (n : ℕ) :
    fourierCoeff
      (AddCircle.liftIoc L 0 (fun r : ℝ =>
        ((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ)))
      ((n + 1 : ℕ) : ℤ) = betheFourierComplexMoment C k L n := by
  rw [fourierCoeff_liftIoc_eq]
  simp only [zero_add]
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero]
  unfold betheFourierComplexMoment
  rw [Complex.real_smul]
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  have hchar :
      fourier (-((n + 1 : ℕ) : ℤ)) (r : AddCircle (L - 0)) =
        Complex.exp ((-(betheFourierFrequency L n * r) : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    unfold betheFourierFrequency
    simp only [sub_zero]
    push_cast
    field_simp
  rw [hchar]
  simp [smul_eq_mul, mul_comm]

end LLFP.A009Reuse
