import LiebLiniger.FixedPeriod.Quantum.HusimiMoments
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Angular cancellation of off-diagonal coherent occupation kernels. -/

noncomputable section
open MeasureTheory Set
open scoped Real ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

lemma integrable_planar_gaussian_natPower (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ k * Real.exp (-a * ‖z‖ ^ 2)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => r ^ k * Real.exp (-a * r ^ 2))).mpr
  have h := integrableOn_rpow_mul_exp_neg_mul_sq ha
    (s := ((k + 1 : ℕ) : ℝ))
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
  simp only [Real.rpow_natCast] at h
  convert h using 1
  funext r
  simp only [Complex.finrank_real_complex, Nat.reduceSub, smul_eq_mul, pow_succ]
  ring

/-- The unnormalized mixed monomial, retaining the radial test of order `2s`. -/
def gaussianMixedMonomial (a : ℝ) (m n s : ℕ) (z : ℂ) : ℂ :=
  (‖z‖ ^ (2 * s) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) * z ^ m * conj z ^ n

lemma norm_gaussianMixedMonomial (a : ℝ) (m n s : ℕ) (z : ℂ) :
    ‖gaussianMixedMonomial a m n s z‖ =
      ‖z‖ ^ (2 * s + m + n) * Real.exp (-a * ‖z‖ ^ 2) := by
  unfold gaussianMixedMonomial
  simp only [norm_mul, norm_pow, Complex.norm_real, Complex.norm_conj,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
    abs_of_pos (Real.exp_pos _), pow_add]
  ring

lemma integrable_gaussianMixedMonomial (a : ℝ) (ha : 0 < a) (m n s : ℕ) :
    Integrable (gaussianMixedMonomial a m n s) := by
  apply (integrable_planar_gaussian_natPower a ha (2 * s + m + n)).mono'
  · unfold gaussianMixedMonomial
    fun_prop
  · exact Filter.Eventually.of_forall fun z => (norm_gaussianMixedMonomial a m n s z).le

lemma gaussianMixedMonomial_rotate (a θ : ℝ) (m n s : ℕ) (z : ℂ) :
    gaussianMixedMonomial a m n s (Complex.exp (θ * Complex.I) * z) =
      Complex.exp (((m : ℂ) - n) * (θ * Complex.I)) * gaussianMixedMonomial a m n s z := by
  unfold gaussianMixedMonomial
  have hn : ‖Complex.exp (θ * Complex.I) * z‖ = ‖z‖ := by simp
  rw [hn, mul_pow, map_mul, mul_pow]
  have hc : conj (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  rw [hc, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have he : Complex.exp ((m : ℂ) * (θ * Complex.I)) *
      Complex.exp ((n : ℂ) * -(θ * Complex.I)) =
      Complex.exp (((m : ℂ) - n) * (θ * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  calc
    _ = (Complex.exp ((m : ℂ) * (θ * Complex.I)) *
        Complex.exp ((n : ℂ) * -(θ * Complex.I))) *
          ((‖z‖ ^ (2 * s) * Real.exp (-a * ‖z‖ ^ 2) : ℝ) * z ^ m * conj z ^ n) := by ring
    _ = _ := by rw [he]

/-- Rotating the plane preserves Lebesgue volume and exposes the angular character. -/
lemma integral_gaussianMixedMonomial_rotate (a θ : ℝ) (ha : 0 < a) (m n s : ℕ) :
    (∫ z : ℂ, gaussianMixedMonomial a m n s z) =
      Complex.exp (((m : ℂ) - n) * (θ * Complex.I)) *
        (∫ z : ℂ, gaussianMixedMonomial a m n s z) := by
  have _hi := integrable_gaussianMixedMonomial a ha m n s
  let c : Circle := Circle.exp θ
  have hc : (c : ℂ) = Complex.exp (θ * Complex.I) := Circle.coe_exp θ
  have hrot := (rotation c).measurePreserving.integral_comp
    (rotation c).toHomeomorph.measurableEmbedding (gaussianMixedMonomial a m n s)
  have heq : (fun z : ℂ => gaussianMixedMonomial a m n s (rotation c z)) =
      (fun z : ℂ => Complex.exp (((m : ℂ) - n) * (θ * Complex.I)) *
        gaussianMixedMonomial a m n s z) := by
    funext z
    rw [rotation_apply, hc, gaussianMixedMonomial_rotate]
  rw [heq, integral_const_mul] at hrot
  exact hrot.symm

/-- Every radial test annihilates unequal one-mode occupations. -/
theorem integral_gaussianMixedMonomial_eq_zero (a : ℝ) (ha : 0 < a)
    (m n s : ℕ) (hmn : m ≠ n) :
    (∫ z : ℂ, gaussianMixedMonomial a m n s z) = 0 := by
  have hmnR : (m : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmn)
  have hmnC : (m : ℂ) - n ≠ 0 := by exact_mod_cast hmnR
  have hθ := integral_gaussianMixedMonomial_rotate a
    (Real.pi / ((m : ℝ) - n)) ha m n s
  have he : (((m : ℂ) - n) *
      (((Real.pi / ((m : ℝ) - n) : ℝ) : ℂ) * Complex.I)) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hmnC]
    <;> ring
  rw [he, Complex.exp_pi_mul_I] at hθ
  have hz : (2 : ℂ) * (∫ z : ℂ, gaussianMixedMonomial a m n s z) = 0 := by
    linear_combination hθ
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end LiebLiniger.FixedPeriod.Quantum
