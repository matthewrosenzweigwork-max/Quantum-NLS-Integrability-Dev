import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseTorusHaar
import Mathlib.Analysis.Fourier.AddCircle

/-!
The antidiagonal two-particle Fourier coefficient of a relative-coordinate
state on the actual period-L torus, using Mathlib's exact Fourier characters
and the physical unnormalized product Haar measure.  All integrability
requirements are explicit; the coefficient identity is proved, not assumed.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle
open scoped Real

variable (L : ℝ)

/-- Character identity at the physical antidiagonal frequency pair (-n,n). -/
theorem physicalTorus_fourier_antidiagonal_pointwise (n : ℤ)
    (x y : AddCircle L) :
    fourier n x * fourier (-n) y = fourier (-n) (y - x) := by
  have heq : n • x + (-n) • y = (-n) • (y - x) := by
    simp only [zsmul_sub, neg_zsmul]
    abel
  simp only [fourier_apply]
  rw [← Circle.coe_mul, ← toCircle_add, heq]

variable [Fact (0 < L)]

/-- Exact two-particle Fourier moment at antidiagonal modes. The physical
product Haar measure is unnormalized (total mass L squared). -/
theorem physicalTorus_fourier_antidiagonal_integral (F : AddCircle L → ℂ)
    (n : ℤ)
    (hf : Integrable
      (fun z : AddCircle L × AddCircle L =>
        F (z.2 - z.1) * fourier (-n) (z.2 - z.1))
      (volume.prod volume)) :
    (∫ z : AddCircle L × AddCircle L,
      F (z.2 - z.1) *
        (fourier n z.1 * fourier (-n) z.2) ∂volume.prod volume) =
      (L : ℂ) *
        (∫ r : AddCircle L, F r * fourier (-n) r) := by
  have hpoint (z : AddCircle L × AddCircle L) :
      F (z.2 - z.1) *
        (fourier n z.1 * fourier (-n) z.2) =
      F (z.2 - z.1) * fourier (-n) (z.2 - z.1) := by
    rw [physicalTorus_fourier_antidiagonal_pointwise L n z.1 z.2]
  simp_rw [hpoint]
  exact physicalTorus_integral_relative_prod L (fun r => F r * fourier (-n) r) hf


/-- Converts the true relative-coordinate integral to Mathlib's Fourier
coefficient, correcting for the fact that `fourierCoeff` uses probability
Haar while the physical circle has total Lebesgue mass L. -/
theorem physicalTorus_relative_integral_fourierCoeff (F : AddCircle L → ℂ)
    (n : ℤ) :
    (∫ r : AddCircle L, F r * fourier (-n) r) =
      (L : ℂ) * fourierCoeff F n := by
  have hL : (L : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fact.out : 0 < L))
  rw [fourierCoeff, AddCircle.integral_haarAddCircle]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  have hh : (∫ r : AddCircle L, (fourier (-n) r) • F r) =
      (∫ r : AddCircle L, F r * fourier (-n) r) := by
    apply integral_congr_ae
    filter_upwards [] with r
    simp [smul_eq_mul, mul_comm]
  rw [hh]
  field_simp

/-- Fourier coefficient of the physical two-particle relative-coordinate
wavefunction against the *normalized* Fourier mode pair (-n,n).
The Fourier-mode normalization is exactly L⁻¹ with product Haar mass L².
The answer is L times the one-dimensional probability-Haar coefficient. -/
theorem physicalTorus_fourier_antidiagonal_normalized (F : AddCircle L → ℂ)
    (n : ℤ)
    (hf : Integrable
      (fun z : AddCircle L × AddCircle L =>
        F (z.2 - z.1) * fourier (-n) (z.2 - z.1))
      (volume.prod volume)) :
    (1 / (L : ℂ)) *
      (∫ z : AddCircle L × AddCircle L,
        F (z.2 - z.1) *
          (fourier n z.1 * fourier (-n) z.2) ∂volume.prod volume) =
      (L : ℂ) * fourierCoeff F n := by
  rw [physicalTorus_fourier_antidiagonal_integral L F n hf,
    physicalTorus_relative_integral_fourierCoeff L F n]
  have hL : (L : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fact.out : 0 < L))
  field_simp

end LLFP.A009Reuse
