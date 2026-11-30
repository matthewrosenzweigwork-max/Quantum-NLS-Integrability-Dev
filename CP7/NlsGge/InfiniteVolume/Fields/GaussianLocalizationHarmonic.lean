import NlsGge.InfiniteVolume.Fields.GaussianLocalizationDefinitions
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationHarmonicRepresenter
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationHarmonicConditioning
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationHarmonicCommonEvent
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationHarmonicMeanPairing
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualGeneric
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftObserved

/-! Harmonicity for the SAME named smooth Hilbert conditional mean. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed.Periodic
  NlsGge.Probability NlsGge.Signed

/-- The named conditional mean is simultaneously precision-test harmonic on
any interval disjoint from the periodic observation set. The Hilbert law and
same-sample K hypotheses are supplied by the concrete Gaussian support theorem. -/
theorem smoothConditionalMean_harmonic
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    [Fact (∀ r, 0 < evenSeries sc r)]
    (σ : ℝ) (hσ : 1 < σ) (hσp : σ < p / 2)
    (L s : ℝ) (hL : 0 < L) (hs : (1 : ℝ) / 2 < s)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / evenSeries sc (physicalFrequency L n)))
    (Γ : Measure (GaussianHilbert (evenSeries sc) L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L s) = fourierCoordinateLaw (evenSeries sc) L)
    (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : GaussianHilbert (evenSeries sc) L s →L[ℝ] ℝ, (∫ z, ℓ z ∂Γ) = 0)
    (K : SmoothPeriodic L → GaussianHilbert (evenSeries sc) L s)
    (hK : Measurable K)
    (hmap : (physicalGaussianLaw p b hp hb sc hsc L hL).map K = Γ)
    (hsample : ∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
      cmPhysicalCoefficients (evenSeries sc) L s (K u) = smoothFourierCoefficients L u)
    (O : TopologicalSpace.Opens ℝ) (I : Set ℝ)
    (hO : ∀ x : ℝ, x + L ∈ (O : Set ℝ) ↔ x ∈ (O : Set ℝ))
    (hIO : Disjoint I (O : Set ℝ)) :
    ∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
      GevreyHarmonic sc σ I
        (smoothConditionalMean (lt_trans (by norm_num) hp) hb hsc s hL
          (physicalGaussianLaw p b hp hb sc hsc L hL) K O u).val.toFun := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := evenSeries sc
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  have hγmap : IsProbabilityMeasure (γ.map K) := by rw [hmap]; infer_instance
  have : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_of_map hK.aemeasurable
  let H : SmoothPeriodic L → GaussianHilbert S L s := γ[K | smoothRestrictionSigma L O]
  have hKI : Integrable K γ := by
    have hI : Integrable id (γ.map K) := by
      rw [hmap]
      exact ((memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
        (physicalFourierGaussian_integrable_norm_sq S L s Γ hΓ hL hs)).integrable (by norm_num)
    exact hI.comp_measurable hK
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (O : Set ℝ)
  have : Countable D := hDc.to_subtype
  let fD : D → SmoothPeriodic L → ℂ := fun d u => u.val.toFun d.1.1
  let X : D × Bool → SmoothPeriodic L → ℝ :=
    fun d u => if d.2 then (fD d.1 u).re else (fD d.1 u).im
  let ev : D × Bool → GaussianHilbert S L s →L[ℝ] ℝ := fun d =>
    if d.2 then Lift.pointEvalRe S L s hL hsum d.1.1.1
      else Lift.pointEvalIm S L s hL hsum d.1.1.1
  have hX : ∀ d, Measurable (X d) := by
    rintro ⟨d, β⟩
    have he : Measurable (fD d) :=
      ((smoothPeriodic_continuous_eval L).comp (continuous_id.prodMk continuous_const)).measurable
    cases β
    · exact Complex.measurable_im.comp he
    · exact Complex.measurable_re.comp he
  have hXK : ∀ d, X d =ᵐ[γ] fun u => ev d (K u) := by
    rintro ⟨d, β⟩
    have h := Lift.pointEvalC_physical_ae p b hp hb sc hsc L hL s hsum K hsample d.1.1
    filter_upwards [h] with u hu
    cases β
    · change (u.val.toFun d.1.1).im = (Lift.pointEvalC S L s hL hsum d.1.1 (K u)).im
      exact congrArg Complex.im hu.symm
    · change (u.val.toFun d.1.1).re = (Lift.pointEvalC S L s hL hsum d.1.1 (K u)).re
      exact congrArg Complex.re hu.symm
  have hobs : smoothRestrictionSigma L O = Residual.obsSigma X := by
    unfold smoothRestrictionSigma
    rw [Lift.observedSigma_eq_iSup_eval_dense L O D hDc hDd]
    exact (Residual.obsSigma_re_im fD).symm
  have hzero (χ : ℝ → ℝ) (hχ : CompactGevrey σ χ) (hχI : tsupport χ ⊆ I) (c : ℂ) :
      ∀ᵐ u ∂γ, Lift.testPairingRe S L s hL hsum
        (fun x => c * (precisionTest sc χ x : ℂ)) (H u) = 0 := by
    let ℓ := Lift.testPairingRe S L s hL hsum (fun x => c * (precisionTest sc χ x : ℂ))
    have ho : ∀ d, ev d (@gaussianCovarianceVector (GaussianHilbert S L s) _ _ _ _ _ _ Γ (by exact hG) ℓ) = 0 := by
      rintro ⟨d, β⟩
      have he := precision_covariance_eval_zero hp₀ hb hsc (le_trans (by norm_num) hσ.le)
        (by linarith : 2 * σ < p) L s hL hs hsum Γ hΓ hG hcenter hχ.1 hχ.2 c hχI hIO hO d.1.2
      have he' : Lift.pointEvalC S L s hL hsum d.1.1
          (@gaussianCovarianceVector (GaussianHilbert S L s) _ _ _ _ _ _ Γ (by exact hG) ℓ) = 0 := by
        exact he
      cases β
      · change (Lift.pointEvalC S L s hL hsum d.1.1
          (@gaussianCovarianceVector (GaussianHilbert S L s) _ _ _ _ _ _ Γ (by exact hG) ℓ)).im = 0
        exact congrArg Complex.im he'
      · change (Lift.pointEvalC S L s hL hsum d.1.1
          (@gaussianCovarianceVector (GaussianHilbert S L s) _ _ _ _ _ _ Γ (by exact hG) ℓ)).re = 0
        exact congrArg Complex.re he' 
    have hz := condExp_dual_comp_eq_zero Γ hG γ hcenter hK hmap ev X hX hXK ℓ ho
    rw [← hobs] at hz
    exact (ℓ.comp_condExp_comm hKI).trans hz
  let J := {χ : ℝ → ℝ // CompactGevrey σ χ ∧ tsupport χ ⊆ I}
  let F : J → GaussianHilbert S L s → ℂ := fun χ =>
    Lift.testPairing S L s hL hsum (fun x => (precisionTest sc χ.1 x : ℂ))
  have hFzero : ∀ χ : J, ∀ᵐ u ∂γ, F χ (H u) = 0 := by
    intro χ
    filter_upwards [hzero χ.1 χ.2.1 χ.2.2 1, hzero χ.1 χ.2.1 χ.2.2 Complex.I] with u h1 hI
    have h1' : 2 * (F χ (H u)).re = 0 := by
      simpa only [Lift.testPairingRe_apply, one_mul] using h1
    have hI' : 2 * (F χ (H u)).im = 0 := by
      rw [Lift.testPairingRe_apply, testPairing_const_mul] at hI
      simpa only [Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.I_re,
        neg_zero, zero_mul, Complex.neg_im, Complex.I_im, neg_mul, neg_neg, one_mul, zero_sub] using hI
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
    · linarith only [h1']
    · linarith only [hI']
  have hall := ae_forall_continuous_zero γ H F (fun χ => (Lift.testPairing S L s hL hsum (fun x => (precisionTest sc χ.1 x : ℂ))).continuous) hFzero
  filter_upwards [hall] with u hu χ hχ hχI
  have hQ := (convex_precision_series_local (le_trans (by norm_num) hσ.le)
    (by linarith : 2 * σ < p) hb hsc hχ.1 hχ.2).1
  have hi : Integrable (fun x =>
      (smoothConditionalMean hp₀ hb hsc s hL γ K O u).val.toFun x * (precisionTest sc χ x : ℂ)) :=
    ((smoothPeriodic_contDiff L _).continuous.mul
      (Complex.continuous_ofReal.comp hQ.1.1.continuous)).integrable_of_hasCompactSupport
      (hQ.2.comp_left Complex.ofReal_zero).mul_left
  refine ⟨hi, ?_⟩
  have hpair := testPairing_hilbertSmooth_real hp₀ hb hsc s hL hsum hQ.1.1.continuous hQ.2 (H u)
  exact hpair.symm.trans (hu ⟨χ, hχ, hχI⟩)

end NlsGge.Thermodynamic.GaussianLocalization
