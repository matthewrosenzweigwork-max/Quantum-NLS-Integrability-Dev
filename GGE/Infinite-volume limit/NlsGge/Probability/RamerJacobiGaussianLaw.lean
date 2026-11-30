import NlsGge.Ramer.FiniteGaussian
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Equality of the finite Gaussian density and coordinate constructions

The C¹ divergence estimate uses the standard inner-product Gaussian density.
Finite AWS coordinates use independent variance-one real Gaussians. Their
characteristic functions agree exactly, so the two measures coincide without
an additional normalization or carrier assumption.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiGaussianLaw

open NlsGge.Ramer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The real Gaussian density has the standard variance-one characteristic
function, computed from the pinned Gaussian Fourier integral. -/
theorem charFun_finiteStdGaussian (t : V) :
    charFun (finiteStdGaussian V) t = Complex.exp (- ‖t‖ ^ 2 / 2) := by
  let a : ℝ := (2 * Real.pi) ^ (-(Module.finrank ℝ V : ℝ) / 2)
  have hdens (v : V) : (finiteGaussianDensity V v : ℂ) =
      (a : ℂ) * Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) := by
    rw [finiteGaussianDensity, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
  have hnorm : (a : ℂ) * ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^
      (Module.finrank ℝ V / 2 : ℂ) = 1 := by
    rw [← GaussianFourier.integral_cexp_neg_mul_sq_norm (V := V)
      (b := (1 / 2 : ℂ)) (by norm_num), ← integral_const_mul]
    calc
      _ = ∫ v : V, (finiteGaussianDensity V v : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun v => (hdens v).symm)
      _ = (((∫ v : V, finiteGaussianDensity V v) : ℝ) : ℂ) := integral_complex_ofReal
      _ = 1 := by rw [integral_finiteGaussianDensity]; rfl
  rw [charFun_apply, finiteStdGaussian,
    integral_withDensity_eq_integral_toReal_smul
      continuous_finiteGaussianDensity.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (finiteGaussianDensity_pos _).le,
    Complex.real_smul, hdens]
  have hphase (v : V) : (a : ℂ) * Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2) *
      Complex.exp ((inner ℝ v t : ℂ) * Complex.I) =
      (a : ℂ) * Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2 + Complex.I * inner ℝ t v) := by
    rw [Complex.exp_add, real_inner_comm t v]
    ring_nf
  rw [integral_congr_ae (Filter.Eventually.of_forall hphase), integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V)
      (b := (1 / 2 : ℂ)) (by norm_num) Complex.I t]
  have he : Complex.I ^ 2 * (‖t‖ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) =
      -(‖t‖ : ℂ) ^ 2 / 2 := by
    rw [Complex.I_sq]
    ring_nf
  rw [he, ← mul_assoc, hnorm, one_mul]

/-- The density-based finite Gaussian used in the divergence estimate equals
Mathlib's independent-coordinate standard Gaussian on the same inner-product
space, including dimension zero. -/
theorem finiteStdGaussian_eq_stdGaussian : finiteStdGaussian V = stdGaussian V := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_finiteStdGaussian, charFun_stdGaussian]

end NlsGge.Probability.RamerJacobiGaussianLaw
