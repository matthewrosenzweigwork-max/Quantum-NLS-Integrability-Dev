import NlsGge.InfiniteVolume.Fields.LogGaussianSupportRatios
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportReconstruction

/-! Logarithmic conjugation estimates for the Gevrey localization argument.
These estimates extend a displacement envelope for the SAME precision and
Sobolev exponent one half. They do not construct a localization operator or
assert a Gaussian trace bound. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Thermodynamic.LogWeightComparison
open NlsGge.InfiniteVolume NlsGge.Signed

/-- A linear majorant for the regularized logarithm on the entire real line. -/
theorem logWeightL_le_linear (r : ℝ) :
    logWeightL r ≤ (Real.exp 1 + 1) * (1 + |r|) := by
  have hl := Real.log_le_self (by positivity : 0 ≤ Real.exp 1 + |r|)
  have he := Real.exp_pos (1 : ℝ)
  unfold logWeightL
  nlinarith [mul_nonneg he.le (abs_nonneg r)]

/-- A polynomial envelope for both directions of every logarithmic power ratio. -/
theorem logWeightL_rpow_ratio_le_linear (x y r : ℝ) :
    logWeightL x ^ r / logWeightL y ^ r ≤
      (2 * (Real.exp 1 + 1)) ^ |r| * (1 + |x - y|) ^ |r| := by
  have hl := logWeightL_pos (x - y)
  calc
    _ ≤ (2 * logWeightL (x - y)) ^ |r| := logWeightL_rpow_ratio_le x y r
    _ ≤ (2 * ((Real.exp 1 + 1) * (1 + |x - y|))) ^ |r| :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (logWeightL_le_linear _) (by norm_num)) (abs_nonneg r)
    _ = _ := by
      rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]

/-- Exact square-root factorization of the source logarithmic weight.
The precision and radius have not been changed. -/
theorem sqrt_logSobolevWeight (S : ℝ → ℝ) (hS : ∀ x, 0 < S x) (q x : ℝ) :
    Real.sqrt ((logSobolevWeight S hS q).toFun x) =
      Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun x) * logWeightL x ^ (-q / 2) := by
  change Real.sqrt ((S x * (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) * logWeightL x ^ (-q)) = _
  have hs := hS x
  have hlog : Real.sqrt (logWeightL x ^ (-q)) = logWeightL x ^ (-q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (logWeightL_pos x).le]
    congr 1
    ring
  rw [Real.sqrt_mul (by positivity), hlog]
  rfl

/-- Logarithmic conjugation costs only a displacement logarithm, for every real q. -/
theorem sqrt_logWeight_ratio_le (S : ℝ → ℝ) (hS : ∀ x, 0 < S x) (q x y : ℝ) :
    Real.sqrt ((logSobolevWeight S hS q).toFun x) /
        Real.sqrt ((logSobolevWeight S hS q).toFun y) ≤
      (Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun x) /
        Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun y)) *
          (2 * logWeightL (x - y)) ^ |(-q / 2)| := by
  rw [sqrt_logSobolevWeight, sqrt_logSobolevWeight, mul_div_mul_comm]
  exact mul_le_mul_of_nonneg_left (logWeightL_rpow_ratio_le x y (-q / 2))
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A purely polynomial version of the logarithmic conjugation cost. -/
theorem sqrt_logWeight_ratio_le_polynomial
    (S : ℝ → ℝ) (hS : ∀ x, 0 < S x) (q x y : ℝ) :
    Real.sqrt ((logSobolevWeight S hS q).toFun x) /
        Real.sqrt ((logSobolevWeight S hS q).toFun y) ≤
      (Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun x) /
        Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun y)) *
        ((2 * (Real.exp 1 + 1)) ^ |(-q / 2)| * (1 + |x - y|) ^ |(-q / 2)|) := by
  rw [sqrt_logSobolevWeight, sqrt_logSobolevWeight, mul_div_mul_comm]
  exact mul_le_mul_of_nonneg_left (logWeightL_rpow_ratio_le_linear x y (-q / 2))
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Every logarithmic displacement cost is absorbed by any positive stretched
exponential. The bound includes zero and uses no change of precision radius. -/
theorem logWeightL_rpow_mul_stretchedExp_bound (a : ℝ) (ha : 0 ≤ a)
    {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ,
      (2 * logWeightL r) ^ a * Real.exp (-c * |r| ^ β) ≤ D := by
  obtain ⟨K, hK, hbound⟩ := poly_mul_exp_neg_bound (a := a / β) (κ := c)
    (div_nonneg ha hβ.le) hc
  let A : ℝ := (2 * (Real.exp 1 + 1)) ^ a
  refine ⟨A * 2 ^ a * (1 + K), by dsimp only [A]; positivity, fun r => ?_⟩
  have hl := logWeightL_pos r
  have hlin : (2 * logWeightL r) ^ a ≤ A * (1 + |r|) ^ a := by
    calc
      _ ≤ (2 * ((Real.exp 1 + 1) * (1 + |r|))) ^ a :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (logWeightL_le_linear r) (by norm_num)) ha
      _ = _ := by rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity)]
  have hpoly : (1 + |r|) ^ a * Real.exp (-c * |r| ^ β) ≤ 2 ^ a * (1 + K) := by
    by_cases hr : |r| ≤ 1
    · have h1 : (1 + |r|) ^ a ≤ 2 ^ a :=
        Real.rpow_le_rpow (by positivity) (by linarith) ha
      have h2 : Real.exp (-c * |r| ^ β) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.rpow_nonneg (abs_nonneg r) _))
      calc
        _ ≤ 2 ^ a * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ ≤ 2 ^ a * (1 + K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have hr0 : 0 < |r| := lt_trans zero_lt_one (lt_of_not_ge hr)
      have he : |r| ^ a = (|r| ^ β) ^ (a / β) := by
        rw [← Real.rpow_mul hr0.le]
        congr 1
        field_simp
      have h1 : (1 + |r|) ^ a ≤ 2 ^ a * (1 + |r| ^ β) ^ (a / β) := by
        calc
          _ ≤ (2 * |r|) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha
          _ = 2 ^ a * |r| ^ a := Real.mul_rpow (by norm_num) hr0.le
          _ ≤ 2 ^ a * (1 + |r| ^ β) ^ (a / β) := by
            rw [he]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by linarith) (div_nonneg ha hβ.le))
              (by positivity)
      calc
        _ ≤ (2 ^ a * (1 + |r| ^ β) ^ (a / β)) * Real.exp (-c * |r| ^ β) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 ^ a * ((1 + |r| ^ β) ^ (a / β) * Real.exp (-(c * |r| ^ β))) := by
          rw [neg_mul]
          ring
        _ ≤ 2 ^ a * K := mul_le_mul_of_nonneg_left (hbound _ (by positivity)) (by positivity)
        _ ≤ 2 ^ a * (1 + K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc
    _ ≤ (A * (1 + |r|) ^ a) * Real.exp (-c * |r| ^ β) :=
      mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = A * ((1 + |r|) ^ a * Real.exp (-c * |r| ^ β)) := by ring
    _ ≤ A * (2 ^ a * (1 + K)) := mul_le_mul_of_nonneg_left hpoly (by dsimp only [A]; positivity)
    _ = _ := by ring

/-- Transfer a genuine Sobolev-conjugated displacement envelope to the
logarithmic weight. This is a scalar implication, to be instantiated with the
concrete ST-07 Fourier envelope; it is not an assumed localization theorem. -/
theorem log_conjugated_envelope (S : ℝ → ℝ) (hS : ∀ x, 0 < S x)
    (q : ℝ) (F : ℝ → ℂ) {K c β : ℝ} (hK : 0 < K) (hc : 0 < c) (hβ : 0 < β)
    (hF : ∀ x y : ℝ,
      (Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun x) /
        Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun y)) * ‖F (x - y)‖ ≤
          K * Real.exp (-c * |x - y| ^ β)) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ x y : ℝ,
      (Real.sqrt ((logSobolevWeight S hS q).toFun x) /
        Real.sqrt ((logSobolevWeight S hS q).toFun y)) * ‖F (x - y)‖ ≤
          K' * Real.exp (-(c / 2) * |x - y| ^ β) := by
  obtain ⟨D, hD, hbound⟩ := logWeightL_rpow_mul_stretchedExp_bound
    |(-q / 2)| (abs_nonneg _) (show 0 < c / 2 by positivity) hβ
  refine ⟨K * D, mul_pos hK hD, fun x y => ?_⟩
  have hl := logWeightL_pos (x - y)
  have he : Real.exp (-c * |x - y| ^ β) =
      Real.exp (-(c / 2) * |x - y| ^ β) * Real.exp (-(c / 2) * |x - y| ^ β) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ((Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun x) /
        Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun y)) *
        (2 * logWeightL (x - y)) ^ |(-q / 2)|) * ‖F (x - y)‖ :=
      mul_le_mul_of_nonneg_right (sqrt_logWeight_ratio_le S hS q x y) (norm_nonneg _)
    _ = ((Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun x) /
        Real.sqrt ((sobolevWeight S hS (1 / 2)).toFun y)) * ‖F (x - y)‖) *
        (2 * logWeightL (x - y)) ^ |(-q / 2)| := by ring
    _ ≤ (K * Real.exp (-c * |x - y| ^ β)) * (2 * logWeightL (x - y)) ^ |(-q / 2)| :=
      mul_le_mul_of_nonneg_right (hF x y) (by positivity)
    _ = (K * ((2 * logWeightL (x - y)) ^ |(-q / 2)| *
        Real.exp (-(c / 2) * |x - y| ^ β))) * Real.exp (-(c / 2) * |x - y| ^ β) := by
      rw [he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound (x - y)) hK.le) (Real.exp_pos _).le

end NlsGge.Thermodynamic.LogWeightComparison
