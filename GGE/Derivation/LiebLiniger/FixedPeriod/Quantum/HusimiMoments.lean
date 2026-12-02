import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Single-mode Husimi occupation moments, for ordinary planar Lebesgue measure. -/

noncomputable section
open MeasureTheory Set
open scoped Real

namespace LiebLiniger.FixedPeriod.Quantum

/-- The occupation diagonal kernel with the source's `π ε` normalization. -/
def coherentOccupationKernel (ε : ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  (Real.pi * ε)⁻¹ * Real.exp (-‖z‖ ^ 2 / ε) *
    (‖z‖ ^ 2 / ε) ^ n / (n.factorial : ℝ)

/-- The moment is an actual complex-plane Lebesgue integral. -/
def coherentOccupationMoment (ε : ℝ) (n s : ℕ) : ℝ :=
  ∫ z : ℂ, ‖z‖ ^ (2 * s) * coherentOccupationKernel ε n z

lemma integrableOn_radial_gaussian_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ (2 * k + 1) * Real.exp (-a * r ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq ha
    (s := ((2 * k + 1 : ℕ) : ℝ))
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
  simpa only [Real.rpow_natCast] using h

lemma integrable_planar_gaussian_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ (2 * k) * Real.exp (-a * ‖z‖ ^ 2)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun r : ℝ => r ^ (2 * k) * Real.exp (-a * r ^ 2))).mpr
  have h := integrableOn_radial_gaussian_moment a ha k
  convert h using 1
  funext r
  simp only [Complex.finrank_real_complex, Nat.reduceSub, smul_eq_mul,
    pow_succ]
  ring

lemma integral_radial_gaussian_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    2 * (∫ r : ℝ in Ioi 0, r ^ (2 * k + 1) * Real.exp (-a * r ^ 2)) =
      a⁻¹ ^ (k + 1) * (k.factorial : ℝ) := by
  have _hi := integrableOn_radial_gaussian_moment a ha k
  have _ht : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(a * t))) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1)
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
        (by norm_num) ha)
  have hs := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ => t ^ k * Real.exp (-(a * t))) (by norm_num : (0 : ℝ) < 2)
  have hsub : (∫ r : ℝ in Ioi 0,
      (2 : ℝ) * (r ^ (2 * k + 1) * Real.exp (-a * r ^ 2))) =
      ∫ t : ℝ in Ioi 0, t ^ k * Real.exp (-(a * t)) := by
    convert hs using 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp only [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_one, smul_eq_mul, pow_succ]
    ring
  rw [integral_const_mul] at hsub
  rw [hsub]
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (r := a) (by positivity) ha
  simp only [add_sub_cancel_right, Real.rpow_natCast, one_div,
    Real.Gamma_nat_eq_factorial] at hg
  rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by
    simp only [Nat.cast_add, Nat.cast_one], Real.rpow_natCast] at hg
  exact hg

/-- All even Gaussian moments on the complex plane, with no probability-measure rescaling. -/
theorem integral_planar_gaussian_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    (∫ z : ℂ, ‖z‖ ^ (2 * k) * Real.exp (-a * ‖z‖ ^ 2)) =
      Real.pi * a⁻¹ ^ (k + 1) * (k.factorial : ℝ) := by
  have _hi := integrable_planar_gaussian_moment a ha k
  have h := integral_fun_norm_addHaar (volume : Measure ℂ)
    (fun r : ℝ => r ^ (2 * k) * Real.exp (-a * r ^ 2))
  have hb : (volume : Measure ℂ).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [Complex.finrank_real_complex, hb] at h
  simp only [Nat.reduceSub, pow_one, smul_eq_mul, nsmul_eq_mul] at h
  have heq : (fun r : ℝ => r * (r ^ (2 * k) * Real.exp (-a * r ^ 2))) =
      (fun r : ℝ => r ^ (2 * k + 1) * Real.exp (-a * r ^ 2)) := by
    funext r
    rw [pow_succ]
    ring
  rw [heq] at h
  rw [h]
  have hr := integral_radial_gaussian_moment a ha k
  calc
    _ = Real.pi * (2 * (∫ r : ℝ in Ioi 0,
          r ^ (2 * k + 1) * Real.exp (-a * r ^ 2))) := by ring
    _ = _ := by rw [hr]; ring

lemma coherentOccupationMoment_integrand (ε : ℝ) (hε : 0 < ε) (n s : ℕ) (z : ℂ) :
    ‖z‖ ^ (2 * s) * coherentOccupationKernel ε n z =
      ((Real.pi * ε)⁻¹ / (ε ^ n * (n.factorial : ℝ))) *
        (‖z‖ ^ (2 * (n + s)) * Real.exp (-ε⁻¹ * ‖z‖ ^ 2)) := by
  unfold coherentOccupationKernel
  rw [div_pow]
  have he : -‖z‖ ^ 2 / ε = -ε⁻¹ * ‖z‖ ^ 2 := by ring
  rw [he]
  simp only [mul_add, pow_add, pow_mul]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [ne_of_gt hε, hn]

/-- Integrability is established before evaluating the occupation moment. -/
theorem integrable_coherentOccupationMoment (ε : ℝ) (hε : 0 < ε) (n s : ℕ) :
    Integrable (fun z : ℂ => ‖z‖ ^ (2 * s) * coherentOccupationKernel ε n z) := by
  have h := (integrable_planar_gaussian_moment ε⁻¹ (inv_pos.mpr hε) (n + s)).const_mul
    ((Real.pi * ε)⁻¹ / (ε ^ n * (n.factorial : ℝ)))
  exact h.congr (Filter.Eventually.of_forall fun z =>
    (coherentOccupationMoment_integrand ε hε n s z).symm)

/-- Exact single-mode diagonal Husimi moment (LLFP-Q2-005). -/
theorem coherent_diagonal_moment (ε : ℝ) (n s : ℕ) (hε : 0 < ε) :
    coherentOccupationMoment ε n s =
      ε ^ s * ((n + s).factorial : ℝ) / (n.factorial : ℝ) := by
  have _hi := integrable_coherentOccupationMoment ε hε n s
  unfold coherentOccupationMoment
  simp_rw [coherentOccupationMoment_integrand ε hε n s]
  rw [integral_const_mul, integral_planar_gaussian_moment ε⁻¹ (inv_pos.mpr hε), inv_inv]
  have he : ε ≠ 0 := ne_of_gt hε
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [pow_succ, pow_add]
  field_simp [he, hp, hn]

/-- Occupation diagonal kernels are nonnegative pointwise. -/
theorem coherentOccupationKernel_nonneg (ε : ℝ) (hε : 0 < ε) (n : ℕ) (z : ℂ) :
    0 ≤ coherentOccupationKernel ε n z := by
  unfold coherentOccupationKernel
  positivity

/-- The zero moment proves the diagonal kernel is a probability density. -/
theorem integrable_coherentOccupationKernel (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    Integrable (coherentOccupationKernel ε n) := by
  simpa only [Nat.mul_zero, pow_zero, one_mul] using
    integrable_coherentOccupationMoment ε hε n 0

theorem integral_coherentOccupationKernel (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    (∫ z : ℂ, coherentOccupationKernel ε n z) = 1 := by
  have _hi := integrable_coherentOccupationKernel ε hε n
  have h := coherent_diagonal_moment ε n 0 hε
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simpa only [coherentOccupationMoment, Nat.mul_zero, pow_zero, one_mul,
    Nat.add_zero, div_self hn] using h

/-- The source factorial ratio is precisely the rising factorial starting at `n+1`. -/
theorem coherent_diagonal_moment_ascFactorial (ε : ℝ) (n s : ℕ) (hε : 0 < ε) :
    coherentOccupationMoment ε n s = ε ^ s * ((n + 1).ascFactorial s : ℝ) := by
  rw [coherent_diagonal_moment ε n s hε]
  have hf := Nat.factorial_mul_ascFactorial n s
  have hfc : (n.factorial : ℝ) * ((n + 1).ascFactorial s : ℝ) =
      ((n + s).factorial : ℝ) := by exact_mod_cast hf
  rw [← hfc]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hn]

/-- The scalar rising-factorial bound used after the radial moment identity. -/
theorem scaled_ascFactorial_bound (ε : ℝ) (hε : 0 ≤ ε) (N d r : ℕ) (hd : 1 ≤ d) :
    ε ^ r * ((N + d).ascFactorial r : ℝ) ≤
      (ε * ((N + d + r - 1 : ℕ) : ℝ)) ^ r := by
  have hNd : 1 ≤ N + d := by omega
  have hn : N + d - 1 + 1 = N + d := by omega
  have hnr : N + d - 1 + r = N + d + r - 1 := by omega
  have h := Nat.ascFactorial_le_pow_add (N + d - 1) r
  rw [hn, hnr] at h
  have hc : ((N + d).ascFactorial r : ℝ) ≤
      (((N + d + r - 1 : ℕ) : ℝ)) ^ r := by exact_mod_cast h
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hc (pow_nonneg hε r)

/-- Independent occupation kernels have integrable coordinatewise monomial moments. -/
theorem integrable_product_coherentOccupationMoment {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (n s : Fin d → ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      ∏ j, ‖z j‖ ^ (2 * s j) * coherentOccupationKernel ε (n j) (z j)) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℂ))
    (fun j => integrable_coherentOccupationMoment ε hε (n j) (s j))
  exact h

/-- Coordinatewise product version of the single-mode moment, before multinomial summation. -/
theorem integral_product_coherentOccupationMoment {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (n s : Fin d → ℕ) :
    (∫ z : Fin d → ℂ,
      ∏ j, ‖z j‖ ^ (2 * s j) * coherentOccupationKernel ε (n j) (z j)) =
      ∏ j, ε ^ (s j) * (((n j + s j).factorial : ℝ) / ((n j).factorial : ℝ)) := by
  have _hi := integrable_product_coherentOccupationMoment ε hε n s
  rw [integral_fintype_prod_volume_eq_prod
    (fun j (z : ℂ) => ‖z‖ ^ (2 * s j) * coherentOccupationKernel ε (n j) z)]
  apply Finset.prod_congr rfl
  intro j hj
  have h := coherent_diagonal_moment ε (n j) (s j) hε
  change coherentOccupationMoment ε (n j) (s j) = _
  rw [h]
  ring

/-- The common power of `ε` is indexed by the total multi-index degree. -/
theorem integral_product_coherentOccupationMoment_totalDegree {d : ℕ} (ε : ℝ)
    (hε : 0 < ε) (n s : Fin d → ℕ) :
    (∫ z : Fin d → ℂ,
      ∏ j, ‖z j‖ ^ (2 * s j) * coherentOccupationKernel ε (n j) (z j)) =
      ε ^ (∑ j, s j) *
        ∏ j, (((n j + s j).factorial : ℝ) / ((n j).factorial : ℝ)) := by
  rw [integral_product_coherentOccupationMoment ε hε n s,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end LiebLiniger.FixedPeriod.Quantum
