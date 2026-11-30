import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights

/-! Deterministic extended-energy comparisons used by the logarithmic localization estimates. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace NlsGge.Thermodynamic
open NlsGge.InfiniteVolume LogWeightComparison

/-- Weakening the logarithmic weight decreases every extended coefficient energy.
This also applies to sequences whose norm is infinite. -/
theorem logCoeffNormSq_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    {q₀ q : ℝ} (hq : q₀ ≤ q) (T : ℝ) (c : ℤ → ℂ) :
    coeffNormSq (logSobolevWeight S hS q) T c ≤
      coeffNormSq (logSobolevWeight S hS q₀) T c := by
  apply ENNReal.tsum_le_tsum
  intro n
  gcongr
  exact weight_le S hS hq _

/-- The exact logarithmic tail factor bounds the extended energy outside a
physical radius, with no summability or representative assumption on c. -/
theorem logCoeffTail_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    {q₀ q : ℝ} (hq : q₀ ≤ q) (T : ℝ) {R : ℝ} (hR : 0 ≤ R) (c : ℤ → ℂ) :
    (∑' n : ℤ, if R < |freq T n| then
      ENNReal.ofReal ((logSobolevWeight S hS q).toFun (freq T n)) *
        (‖c n‖₊ : ℝ≥0∞) ^ 2 else 0) ≤
      ENNReal.ofReal (logWeightL R ^ (-(q - q₀))) *
        coeffNormSq (logSobolevWeight S hS q₀) T c := by
  rw [coeffNormSq, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs with hn
  · have hw := ENNReal.ofReal_le_ofReal (weight_tail_le S hS hq hR hn.le)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (logWeightL_pos R).le _)] at hw
    rw [← mul_assoc]
    gcongr
  · exact bot_le

end NlsGge.Thermodynamic
