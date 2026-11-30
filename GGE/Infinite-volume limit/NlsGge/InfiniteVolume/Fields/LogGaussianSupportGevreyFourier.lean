import NlsGge.InfiniteVolume.Fields.LogGaussianSupportGevrey
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization
import NlsGge.InfiniteVolume.PositiveEnergy.MultiplierDecay

/-! Concrete Gevrey Fourier decay after logarithmic conjugation.
The physical Fourier transform is unchanged. The precision-conjugated operator
and its Gaussian double trace are separate obligations. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.InfiniteVolume.PositiveEnergy LogWeightComparison

/-- The logarithmic localization matrix uses the certified multiplier's exact
physical Fourier transform, without a frequency or normalization change. -/
theorem cutoffFourier_eq_multiplierFT (χ : ℝ → ℝ) (r : ℝ) :
    cutoffFourier χ r = multiplierFT χ r := rfl

/-- The actual compact Gevrey Fourier transform absorbs the logarithmic
displacement cost, including at zero and for every real logarithmic exponent. -/
theorem cutoffFourier_log_envelope {σ : ℝ} (hσ : 0 < σ) (q : ℝ)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hχc : HasCompactSupport χ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ r : ℝ,
      ‖cutoffFourier χ r‖ * (2 * logWeightL r) ^ |(-q / 2)| ≤
        K * Real.exp (-c * |r| ^ (1 / σ)) := by
  obtain ⟨R, hR, hs⟩ := hχc.isBounded.exists_pos_norm_le
  obtain ⟨C, hC, hG⟩ := hχ.2
  have hs' : tsupport χ ⊆ Set.Icc (-R) R := by
    intro x hx
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hs x hx)
  obtain ⟨K, c, hK, hc, hdec⟩ := multiplierFT_decay hσ hC hR.le hχ.1 hs' hG
  obtain ⟨D, hD, hbound⟩ := logWeightL_rpow_mul_stretchedExp_bound
    |(-q / 2)| (abs_nonneg _) (show 0 < c / 2 by positivity)
    (show 0 < 1 / σ by positivity)
  refine ⟨K * D, c / 2, mul_pos hK hD, by positivity, fun r => ?_⟩
  have hl := logWeightL_pos r
  have he : Real.exp (-c * |r| ^ (1 / σ)) =
      Real.exp (-(c / 2) * |r| ^ (1 / σ)) *
        Real.exp (-(c / 2) * |r| ^ (1 / σ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ (K * Real.exp (-c * |r| ^ (1 / σ))) * (2 * logWeightL r) ^ |(-q / 2)| :=
      mul_le_mul_of_nonneg_right (hdec r) (by positivity)
    _ = (K * ((2 * logWeightL r) ^ |(-q / 2)| *
        Real.exp (-(c / 2) * |r| ^ (1 / σ)))) *
        Real.exp (-(c / 2) * |r| ^ (1 / σ)) := by
      rw [he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound r) hK.le) (Real.exp_pos _).le

/-- Both physical frequencies can vary freely in the logarithmic Fourier
envelope. This controls the logarithmic factor of the weighted Schur matrix. -/
theorem cutoffFourier_log_ratio_envelope {σ : ℝ} (hσ : 0 < σ) (q : ℝ)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hχc : HasCompactSupport χ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x y : ℝ,
      (logWeightL x ^ (-q / 2) / logWeightL y ^ (-q / 2)) *
        ‖cutoffFourier χ (x - y)‖ ≤
          K * Real.exp (-c * |x - y| ^ (1 / σ)) := by
  obtain ⟨K, c, hK, hc, henv⟩ := cutoffFourier_log_envelope hσ q hχ hχc
  refine ⟨K, c, hK, hc, fun x y => ?_⟩
  calc
    _ ≤ (2 * logWeightL (x - y)) ^ |(-q / 2)| * ‖cutoffFourier χ (x - y)‖ :=
      mul_le_mul_of_nonneg_right (logWeightL_rpow_ratio_le x y (-q / 2)) (norm_nonneg _)
    _ = ‖cutoffFourier χ (x - y)‖ * (2 * logWeightL (x - y)) ^ |(-q / 2)| := mul_comm _ _
    _ ≤ _ := henv (x - y)

end NlsGge.Thermodynamic.LogGaussianLocalization
