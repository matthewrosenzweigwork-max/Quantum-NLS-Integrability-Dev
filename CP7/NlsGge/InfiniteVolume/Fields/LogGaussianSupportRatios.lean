import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights

/-! Elementary translation bounds for the critical logarithmic multiplier.
These are scalar ingredients of the source Gevrey localization argument. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Thermodynamic.LogWeightComparison
open NlsGge.InfiniteVolume

/-- The regularized logarithm is subadditive under physical translation. -/
theorem logWeightL_subadditive (x y : ℝ) :
    logWeightL x ≤ logWeightL y + logWeightL (x - y) := by
  have he : 1 ≤ Real.exp 1 := (Real.one_le_exp_iff).mpr zero_le_one
  have ht : |x| ≤ |y| + |x - y| := by
    simpa only [add_sub_cancel] using (abs_add_le y (x - y))
  have hp : Real.exp 1 + |x| ≤
      (Real.exp 1 + |y|) * (Real.exp 1 + |x - y|) := by
    nlinarith [mul_nonneg (abs_nonneg y) (abs_nonneg (x - y)),
      mul_nonneg (sub_nonneg.mpr he) (abs_nonneg y),
      mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (x - y)),
      mul_nonneg (sub_nonneg.mpr he) (Real.exp_pos 1).le]
  have h := Real.log_le_log (by positivity : 0 < Real.exp 1 + |x|) hp
  rw [Real.log_mul (by positivity) (by positivity)] at h
  exact h

/-- The source logarithmic ratio estimate, retaining all real frequencies. -/
theorem logWeightL_ratio_le (x y : ℝ) :
    logWeightL x / logWeightL y ≤ 2 * logWeightL (x - y) := by
  apply (div_le_iff₀ (logWeightL_pos y)).mpr
  have ha := one_le_logWeightL y
  have hb := one_le_logWeightL (x - y)
  have h₁ := mul_le_mul_of_nonneg_left hb (logWeightL_pos y).le
  have h₂ := mul_le_mul_of_nonneg_right ha (logWeightL_pos (x - y)).le
  nlinarith [logWeightL_subadditive x y]

/-- Both directions of a positive ratio bound control every real power. -/
theorem rpow_ratio_le {x y K : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x / y ≤ K) (hyx : y / x ≤ K) (r : ℝ) :
    x ^ r / y ^ r ≤ K ^ |r| := by
  by_cases hr : 0 ≤ r
  · rw [← Real.div_rpow hx.le hy.le, abs_of_nonneg hr]
    exact Real.rpow_le_rpow (div_nonneg hx.le hy.le) hxy hr
  · have hr' : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr)
    calc
      x ^ r / y ^ r = (y / x) ^ (-r) := by
        rw [Real.div_rpow hy.le hx.le, Real.rpow_neg hy.le,
          Real.rpow_neg hx.le, inv_div_inv]
      _ ≤ K ^ (-r) := Real.rpow_le_rpow (div_nonneg hy.le hx.le) hyx hr'
      _ = K ^ |r| := by rw [abs_of_neg (lt_of_not_ge hr)]

/-- The logarithmic Fourier factor is translation-moderate for arbitrary q,
including negative exponents. No restriction to the probabilistic range is used. -/
theorem logWeightL_rpow_ratio_le (x y r : ℝ) :
    logWeightL x ^ r / logWeightL y ^ r ≤ (2 * logWeightL (x - y)) ^ |r| := by
  apply rpow_ratio_le (logWeightL_pos x) (logWeightL_pos y)
    (logWeightL_ratio_le x y)
  have h := logWeightL_ratio_le y x
  have he : logWeightL (y - x) = logWeightL (x - y) := by
    unfold logWeightL
    rw [abs_sub_comm]
  rwa [he] at h

/-- The polynomial squared bracket obeys the elementary physical-frequency ratio. -/
theorem bracketSq_ratio_le (x y : ℝ) :
    (1 + x ^ 2) / (1 + y ^ 2) ≤ 2 * (1 + (x - y) ^ 2) := by
  apply (div_le_iff₀ (by positivity : 0 < 1 + y ^ 2)).mpr
  nlinarith [sq_nonneg (x - 2 * y), mul_nonneg (sq_nonneg y) (sq_nonneg (x - y))]

/-- The full extra squared-weight factor is bounded by a translation envelope.
Multiplying by the SAME precision ratio gives the logarithmic Schur weight ratio. -/
theorem logWeight_ratio_le_precision (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    (q x y : ℝ) :
    (logSobolevWeight S hS q).toFun x / (logSobolevWeight S hS q).toFun y ≤
      (S x / S y) * (2 * (1 + (x - y) ^ 2)) ^ (1 / 2 : ℝ) *
        (2 * logWeightL (x - y)) ^ |q| := by
  have hb : (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) / (1 + y ^ 2) ^ (-(1 / 2 : ℝ)) ≤
      (2 * (1 + (x - y) ^ 2)) ^ (1 / 2 : ℝ) := by
    have h := rpow_ratio_le (by positivity : 0 < 1 + x ^ 2)
      (by positivity : 0 < 1 + y ^ 2)
      (bracketSq_ratio_le x y) (by simpa only [sub_sq_comm] using bracketSq_ratio_le y x)
      (-(1 / 2 : ℝ))
    norm_num only [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
    exact h
  have hl := logWeightL_rpow_ratio_le x y (-q)
  rw [abs_neg] at hl
  change S x * (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) * logWeightL x ^ (-q) /
    (S y * (1 + y ^ 2) ^ (-(1 / 2 : ℝ)) * logWeightL y ^ (-q)) ≤ _
  rw [mul_div_mul_comm, mul_div_mul_comm]
  have hx := logWeightL_pos x
  have hy := logWeightL_pos y
  have hSx := hS x
  have hSy := hS y
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb (div_nonneg (hS x).le (hS y).le)) hl
    (by positivity) (by positivity)

end NlsGge.Thermodynamic.LogWeightComparison
