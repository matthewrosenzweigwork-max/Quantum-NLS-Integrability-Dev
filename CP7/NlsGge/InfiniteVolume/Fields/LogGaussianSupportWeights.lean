import NlsGge.InfiniteVolume.Fields.LogWeighted
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary logarithmic weight comparisons, separate from ST-08. -/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace NlsGge.Thermodynamic.LogWeightComparison
open NlsGge.InfiniteVolume

/-- The logarithmic factor is ordered by absolute physical frequency. -/
theorem logWeightL_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) :
    logWeightL x ≤ logWeightL y := by
  exact Real.log_le_log (by positivity : 0 < Real.exp 1 + |x|)
    (by linarith only [h])

/-- Exact target/source squared-weight ratio, without changing the precision. -/
theorem weight_eq_factor (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (q₀ q r : ℝ) :
    (logSobolevWeight S hS q).toFun r =
      logWeightL r ^ (-(q - q₀)) * (logSobolevWeight S hS q₀).toFun r := by
  dsimp only [logSobolevWeight]
  have he : logWeightL r ^ (-q) =
      logWeightL r ^ (-(q - q₀)) * logWeightL r ^ (-q₀) := by
    rw [← Real.rpow_add (logWeightL_pos r)]
    congr 1
    ring
  rw [he]
  ring

/-- Increasing the logarithmic exponent weakens the squared weight. -/
theorem weight_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) {q₀ q : ℝ}
    (hq : q₀ ≤ q) (r : ℝ) :
    (logSobolevWeight S hS q).toFun r ≤ (logSobolevWeight S hS q₀).toFun r := by
  change S r * (1 + r ^ 2) ^ (-(1 / 2 : ℝ)) * logWeightL r ^ (-q) ≤ _
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (hS r).le (Real.rpow_nonneg (by positivity) _))
  exact Real.rpow_le_rpow_of_exponent_le (one_le_logWeightL r) (neg_le_neg hq)

/-- The precise scalar tail factor from the source, for arbitrary positive
precision and every real logarithmic exponent. -/
theorem weight_tail_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) {q₀ q : ℝ}
    (hq : q₀ ≤ q) {R r : ℝ} (hR : 0 ≤ R) (hr : R ≤ |r|) :
    (logSobolevWeight S hS q).toFun r ≤
      logWeightL R ^ (-(q - q₀)) * (logSobolevWeight S hS q₀).toFun r := by
  rw [weight_eq_factor S hS q₀ q r]
  apply mul_le_mul_of_nonneg_right _ ((logSobolevWeight S hS q₀).pos r).le
  apply Real.rpow_le_rpow_of_nonpos (logWeightL_pos R) _ (by linarith)
  exact logWeightL_le_of_abs_le (by simpa only [abs_of_nonneg hR] using hr)

/-- The scalar logarithmic tail factor vanishes as the physical radius grows. -/
theorem tailFactor_tendsto_zero {q₀ q : ℝ} (hq : q₀ < q) :
    Tendsto (fun R : ℝ => logWeightL R ^ (-(q - q₀))) atTop (𝓝 0) := by
  have hlog : Tendsto logWeightL atTop atTop := by
    exact Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (Real.exp 1) tendsto_abs_atTop_atTop)
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).comp hlog

end NlsGge.Thermodynamic.LogWeightComparison
