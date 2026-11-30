import NlsGge.InfiniteVolume.Fields.Weighted

/-!
Generic weighted Fourier tail comparison used in ST-07. This is deterministic:
a bound at s₀ immediately gives finite-dimensional trace tails at any s>s₀.
No Gaussian localization, conditional Gaussian statement, or ST-07 probe is assumed.
-/
set_option autoImplicit false
open scoped ENNReal
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume

/-- The pointwise polynomial-weight gain above a frequency threshold. -/
theorem sobolevWeight_tail_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    {s₀ s R r : ℝ} (hs : s₀ ≤ s) (hR : 0 ≤ R) (hr : R ≤ |r|) :
    (sobolevWeight S hS s).toFun r ≤
      (1 + R ^ 2) ^ (-(s - s₀)) * (sobolevWeight S hS s₀).toFun r := by
  have hbase : 1 + R ^ 2 ≤ 1 + r ^ 2 := by
    have hh : R ^ 2 ≤ |r| ^ 2 := (sq_le_sq₀ hR (abs_nonneg r)).2 hr
    simpa only [sq_abs, add_comm] using add_le_add_left hh 1
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + R ^ 2)
    hbase (by linarith : -(s - s₀) ≤ 0)
  have hsplit : (1 + r ^ 2) ^ (-s) =
      (1 + r ^ 2) ^ (-(s - s₀)) * (1 + r ^ 2) ^ (-s₀) := by
    rw [← Real.rpow_add (by positivity : 0 < 1 + r ^ 2)]
    congr 1
    ring
  dsimp only [sobolevWeight]
  rw [hsplit]
  calc
    _ = (1 + r ^ 2) ^ (-(s - s₀)) * (S r * (1 + r ^ 2) ^ (-s₀)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (hS r).le (Real.rpow_nonneg (by positivity) _))

/-- Nonnegative Fourier tail estimate before any finiteness or real conversion.
It applies coefficientwise and hence to the auxiliary-cell Fourier integrals. -/
theorem coeff_tail_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    (T : ℝ) (c : ℤ → ℂ) {s₀ s R : ℝ} (hs : s₀ ≤ s) (hR : 0 ≤ R) :
    (∑' n : ℤ, if R < |freq T n| then
      ENNReal.ofReal ((sobolevWeight S hS s).toFun (freq T n)) *
        (‖c n‖₊ : ℝ≥0∞) ^ 2 else 0) ≤
      ENNReal.ofReal ((1 + R ^ 2) ^ (-(s - s₀))) *
        coeffNormSq (sobolevWeight S hS s₀) T c := by
  rw [coeffNormSq, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs with hn
  · have hw := ENNReal.ofReal_le_ofReal
      (sobolevWeight_tail_le S hS hs hR hn.le)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)] at hw
    calc
      _ ≤ (ENNReal.ofReal ((1 + R ^ 2) ^ (-(s - s₀))) *
          ENNReal.ofReal ((sobolevWeight S hS s₀).toFun (freq T n))) *
            (‖c n‖₊ : ℝ≥0∞) ^ 2 := by gcongr
      _ = _ := mul_assoc _ _ _
  · exact bot_le

end NlsGge.Thermodynamic.GaussianLocalization
