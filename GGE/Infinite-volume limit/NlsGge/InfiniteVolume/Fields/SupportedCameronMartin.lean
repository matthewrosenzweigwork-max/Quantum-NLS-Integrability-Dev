import NlsGge.Signed.PeriodicGaussian

/-! Exact normalization bridge for cell-supported Fourier data. Finiteness is
not assumed: both sides are the same nonnegative extended energy, including the
zero mode. This is a generic identity, not the supported-space theorem of ST-07. -/
set_option autoImplicit false
open scoped ENNReal
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed.Periodic

/-- The intrinsic cell expression has exactly the real CM factor two of the
admitted Gaussian law, before making any finiteness-dependent real conversion. -/
theorem physicalCMEnergy_cell_eq (S : ℝ → ℝ) (hS : ∀ r, 0 < S r)
    (T : ℝ) (f : ℝ → ℂ) :
    physicalCMEnergy S T (cellFourierCoeff T f) =
      2 * cellWeightedNormSq (sobolevWeight S hS 0) T f := by
  unfold physicalCMEnergy NlsGge.Measure.sequenceEnergy cellWeightedNormSq coeffNormSq
  congr 1
  apply tsum_congr
  intro n
  simp only [sobolevWeight, neg_zero, Real.rpow_zero, mul_one]
  change ENNReal.ofReal (S (freq T n) * ‖cellFourierCoeff T f n‖ ^ 2) =
    ENNReal.ofReal (S (freq T n)) * (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2
  rw [ENNReal.ofReal_mul (hS _).le, ENNReal.ofReal_pow (norm_nonneg _)]
  congr 2
  exact ENNReal.ofReal_coe_nnreal (p := ‖cellFourierCoeff T f n‖₊)

end NlsGge.Thermodynamic.GaussianLocalization
