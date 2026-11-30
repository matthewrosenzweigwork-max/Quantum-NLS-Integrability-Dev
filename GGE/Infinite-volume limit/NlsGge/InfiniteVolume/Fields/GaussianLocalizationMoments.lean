import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftCovariance

/-!
Exact second moments of convergent Fourier pairings for the actual diagonal
Gaussian law. The real and imaginary variances are each `1/(2S)`; adding them
recovers the complex second moment `1/S` without dropping a component.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Probability NlsGge.Probability.Lift

section Moments
variable (S : ℝ → ℝ) [Fact (∀ r, 0 < S r)] (L s : ℝ)
  (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
    NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))

include hΓ

/-- The real pairing variance, as a genuinely convergent series. -/
theorem rePairing_sq_hasSum (hL : 0 < L) (hs : (1 : ℝ) / 2 < s) (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, ℓ x ∂Γ) = 0)
    (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n)) :
    HasSum (fun n : ℤ => ‖a n‖ ^ 2 / (2 * S (cmPhysicalFrequency L n)))
      (∫ z, (rePairing S L s a ha z) ^ 2 ∂Γ) := by
  let v := @gaussianCovarianceVector (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ
    (by exact hG) (rePairing S L s a ha)
  have hv (n : ℤ) : cmPhysicalCoefficients S L s v n =
      starRingEnd ℂ (a n) / ((2 * S (cmPhysicalFrequency L n) : ℝ) : ℂ) :=
    covVec_rePairing_coeff S L s Γ hΓ hL hs hG hcenter a ha n
  have hsum := Complex.reCLM.hasSum
    (weightedPairing_hasSum (cmPhysicalAmbientWeight S L s) a ha v)
  have hterm (n : ℤ) :
      (a n * cmPhysicalCoefficients S L s v n).re =
        ‖a n‖ ^ 2 / (2 * S (cmPhysicalFrequency L n)) := by
    rw [hv, ← mul_div_assoc, Complex.mul_conj']
    simp only [Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hd := @gaussianCovarianceVector_dual (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ
    (by exact hG) (by exact hcenter) (rePairing S L s a ha) (rePairing S L s a ha)
  have hi : (∫ z, (rePairing S L s a ha z) ^ 2 ∂Γ) = rePairing S L s a ha v := by
    simp_rw [pow_two]
    exact hd.symm
  rw [hi]
  exact hsum.congr_fun fun n => (hterm n).symm

/-- The complex Fourier pairing's exact second moment, with both real components. -/
theorem weightedPairing_norm_sq_hasSum (hL : 0 < L) (hs : (1 : ℝ) / 2 < s) (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, ℓ x ∂Γ) = 0)
    (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n)) :
    HasSum (fun n : ℤ => ‖a n‖ ^ 2 / S (cmPhysicalFrequency L n))
      (∫ z, ‖weightedPairing (cmPhysicalAmbientWeight S L s) a ha z‖ ^ 2 ∂Γ) := by
  let ai : ℤ → ℂ := fun n => -Complex.I * a n
  have hai : Summable (fun n => ‖ai n‖ ^ 2 / cmPhysicalAmbientWeight S L s n) := by
    simpa only [ai, norm_mul, norm_neg, Complex.norm_I, one_mul] using ha
  have heq (z : CMPhysicalAmbient S L s) :
      rePairing S L s ai hai z = (weightedPairing (cmPhysicalAmbientWeight S L s) a ha z).im := by
    have h₁ := (weightedPairing_hasSum (cmPhysicalAmbientWeight S L s) a ha z).mul_left (-Complex.I)
    have h₂ := weightedPairing_hasSum (cmPhysicalAmbientWeight S L s) ai hai z
    change HasSum (fun n => -Complex.I * (a n * cmPhysicalCoefficients S L s z n))
      (-Complex.I * weightedPairing (cmPhysicalAmbientWeight S L s) a ha z) at h₁
    have hf : (fun n => -Complex.I * (a n * cmPhysicalCoefficients S L s z n)) =
        fun n => ai n * cmPhysicalCoefficients S L s z n := by
      funext n
      exact (mul_assoc _ _ _).symm
    rw [hf] at h₁
    have hv := h₂.unique h₁
    change (weightedPairing (cmPhysicalAmbientWeight S L s) ai hai z).re = _
    rw [hv]
    simp
  have hsq := physicalFourierGaussian_integrable_norm_sq S L s Γ hΓ hL hs
  have hR : Integrable (fun z => (rePairing S L s a ha z) ^ 2) Γ := by
    simpa only [pow_two] using integrable_clm_mul S L s Γ hsq
      (rePairing S L s a ha) (rePairing S L s a ha)
  have hI : Integrable (fun z => (rePairing S L s ai hai z) ^ 2) Γ := by
    simpa only [pow_two] using integrable_clm_mul S L s Γ hsq
      (rePairing S L s ai hai) (rePairing S L s ai hai)
  have hsum := (rePairing_sq_hasSum S L s Γ hΓ hL hs hG hcenter a ha).add
    (rePairing_sq_hasSum S L s Γ hΓ hL hs hG hcenter ai hai)
  have hi : (∫ z, (rePairing S L s a ha z) ^ 2 ∂Γ) +
      (∫ z, (rePairing S L s ai hai z) ^ 2 ∂Γ) =
        ∫ z, ‖weightedPairing (cmPhysicalAmbientWeight S L s) a ha z‖ ^ 2 ∂Γ := by
    rw [← integral_add hR hI]
    apply integral_congr_ae
    filter_upwards [] with z
    rw [heq]
    change (weightedPairing (cmPhysicalAmbientWeight S L s) a ha z).re ^ 2 +
      (weightedPairing (cmPhysicalAmbientWeight S L s) a ha z).im ^ 2 = _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hi] at hsum
  apply hsum.congr_fun
  intro n
  simp only [ai, norm_mul, norm_neg, Complex.norm_I, one_mul]
  ring

end Moments
end NlsGge.Thermodynamic.GaussianLocalization
