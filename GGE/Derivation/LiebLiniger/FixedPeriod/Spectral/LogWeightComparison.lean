import LiebLiniger.FixedPeriod.Spectral.FullWeight
import LiebLiniger.FixedPeriod.Interfaces.Classical

/-!
LLFP-S4-004: global logarithmic comparison for the unchanged entire weight.
The source integrates K r^(-1/2). Here r=t² turns that same integral into
a bounded-derivative mean-value estimate. The origin uses the ordinary chain
rule and W(0)>0; the singular logarithmic derivative bound is used only for t≠0.
-/
set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights

variable {c : ℕ → ℝ}

lemma logWeight_square_hasDerivAt (b : CoefficientBounds c) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.log (weight c (u ^ 2)))
      (2 * t * (deriv (weight c) (t ^ 2) / weight c (t ^ 2))) t := by
  have hs : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 t
  have hw := weight_hasDerivAt b.lower b.upper c b.lower_pos b.lower_le b.le_upper (t ^ 2)
  have hwd := hw.congr_deriv hw.deriv.symm
  have hg := (hwd.comp (h := fun u : ℝ => u ^ 2) t hs).log
    (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper (t ^ 2)).ne'
  have halg (u v z : ℝ) : u * (2 * z) / v = 2 * z * (u / v) := by ring
  exact hg.congr_deriv (halg _ _ _)

lemma logWeight_square_derivative_bound (b : CoefficientBounds c) (t : ℝ) :
    ‖2 * t * (deriv (weight c) (t ^ 2) / weight c (t ^ 2))‖ ≤
      2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ)) := by
  let K : ℝ := 2 * (b.upper / b.lower) ^ (1 / 4 : ℝ)
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (Real.rpow_nonneg (div_nonneg
      (b.lower_pos.trans_le b.lower_le_upper).le b.lower_pos.le) _)
  change ‖2 * t * (deriv (weight c) (t ^ 2) / weight c (t ^ 2))‖ ≤ 2 * K
  by_cases ht : t = 0
  · subst t
    simpa only [mul_zero, zero_mul, norm_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hK
  · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
    obtain ⟨hlo, hhi⟩ := LiebLiniger.FixedPeriod.weight_log_derivative b (t ^ 2) ht2
    have hpow : (t ^ 2) ^ (-1 / 2 : ℝ) = |t|⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (sq_nonneg t), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hlo]
    calc
      2 * |t| * (deriv (weight c) (t ^ 2) / weight c (t ^ 2)) ≤
          2 * |t| * (K * (t ^ 2) ^ (-1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (2 * K) * (|t| * |t|⁻¹) := by rw [hpow]; ring
      _ = 2 * K := by rw [mul_inv_cancel₀ (abs_ne_zero.mpr ht), mul_one]

/-- The square-root change of variables gives a bounded derivative on the
whole real line, with the endpoint at zero included. -/
theorem logWeight_square_comparison (b : CoefficientBounds c) (s t : ℝ) :
    |Real.log (weight c (s ^ 2)) - Real.log (weight c (t ^ 2))| ≤
      (2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) * |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => Real.log (weight c (u ^ 2)))
    (f' := fun u : ℝ => 2 * u * (deriv (weight c) (u ^ 2) / weight c (u ^ 2)))
    (s := Set.univ)
    (fun u hu => (logWeight_square_hasDerivAt b u).hasDerivWithinAt)
    (fun u hu => logWeight_square_derivative_bound b u)
    convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using h

lemma sqrt_sub_sqrt_abs_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rcases le_total a b with hab | hba
  · have hsq := Real.sqrt_le_sqrt hab
    have hprod := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg a)
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  · have hsq := Real.sqrt_le_sqrt hba
    have hprod := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg b)
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Both comparisons of the exact source formula, with K=2(c₊/c₋)^(1/4). -/
theorem log_weight_global_comparison (b : CoefficientBounds c) (x y : ℝ) :
    |Real.log (weight c x) - Real.log (weight c y)| ≤
      (2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) *
        |Real.sqrt (|x|) - Real.sqrt (|y|)| ∧
    (2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) *
        |Real.sqrt (|x|) - Real.sqrt (|y|)| ≤
      (2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) * Real.sqrt |x - y| := by
  constructor
  · have h := logWeight_square_comparison b (Real.sqrt |x|) (Real.sqrt |y|)
    rw [Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y)] at h
    have habs (r : ℝ) : weight c |r| = weight c r := by
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr]
      · rw [abs_of_nonpos hr, weight_even]
    simpa only [habs] using h
  · apply mul_le_mul_of_nonneg_left
      ((sqrt_sub_sqrt_abs_le |x| |y| (abs_nonneg x) (abs_nonneg y)).trans
        (Real.sqrt_le_sqrt (abs_abs_sub_abs_le_abs_sub x y)))
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (div_nonneg
        (b.lower_pos.trans_le b.lower_le_upper).le b.lower_pos.le) _))

theorem log_weight_holder (b : CoefficientBounds c) (x y : ℝ) :
    |Real.log (weight c x) - Real.log (weight c y)| ≤
      (2 * (2 * (b.upper / b.lower) ^ (1 / 4 : ℝ))) * Real.sqrt |x - y| :=
  (log_weight_global_comparison b x y).1.trans (log_weight_global_comparison b x y).2

end LiebLiniger.FixedPeriod.Spectral
