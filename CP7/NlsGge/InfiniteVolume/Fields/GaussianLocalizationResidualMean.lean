import NlsGge.InfiniteVolume.Fields.GaussianLocalizationResidualPhysical
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationTuple
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationConditionalBounds
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCovariancePhysical

/-!
# ST-07 R3 (static worker), mean clause: `∫⁻ energy(M u) ≤ ∫⁻ energy(u)`

For any `M` whose point values are a.s. the conditional means (`hcond`), the averaged localized energy of
`M u` is bounded by that of `u` (no extra constant): both are the extended squared norms of the bounded
localization operators `A_i` of `exists_convex_multiplication` applied to `γ[K | obs]` and `K`
respectively (Hilbert Jensen, `hilbert_conditional_mean_clm_bound`), and `M` agrees a.s. with the
canonical smooth conditional mean (both continuous, equal at rational points a.s.).
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed.Periodic NlsGge.Probability

/-- Two continuous-field-valued maps whose point values agree a.s. at every real point agree a.s. as
functions. -/
theorem ae_toFun_eq_of_pointwise {L : ℝ} (γ : Measure (SmoothPeriodic L))
    (M M' : SmoothPeriodic L → SmoothPeriodic L)
    (h : ∀ x : ℝ, (fun u => (M u).val.toFun x) =ᵐ[γ] fun u => (M' u).val.toFun x) :
    ∀ᵐ u ∂γ, (M u).val.toFun = (M' u).val.toFun := by
  have hq : ∀ q : ℚ, ∀ᵐ u ∂γ, (M u).val.toFun (q : ℝ) = (M' u).val.toFun (q : ℝ) := fun q => h q
  filter_upwards [ae_all_iff.mpr hq] with u hu
  have hd : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
  refine Continuous.ext_on hd (smoothPeriodic_contDiff L (M u)).continuous
    (smoothPeriodic_contDiff L (M' u)).continuous ?_
  rintro x ⟨q, rfl⟩
  exact hu q

open NlsGge.Thermodynamic.LogGaussianLocalization in
theorem mean_localizedEnergy_le
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ : 0 < σ) (hσp : σ < p / 2)
    (k : ℕ) (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ)
    (hχ : ∀ i, IsGevrey σ (χ i) ∧ HasCompactSupport (χ i)) (hT : ∀ i, 0 < T i)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (L : ℝ) (hL : 0 < L) (h : Fin k → ℝ)
    (O : TopologicalSpace.Opens ℝ) (M : SmoothPeriodic L → SmoothPeriodic L)
    (hcond : ∀ x : ℝ, (fun u => (M u).val.toFun x) =ᵐ[physicalGaussianLaw p b hp hb sc hsc L hL]
      (physicalGaussianLaw p b hp hb sc hsc L hL)[fun u : SmoothPeriodic L => u.val.toFun x |
        smoothRestrictionSigma L O]) :
    (∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
      localizedEnergy (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) (T i) (χ i) (h i)
        (M u).val.toFun ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤
    ∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
      localizedEnergy (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) (T i) (χ i) (h i)
        u.val.toFun ∂physicalGaussianLaw p b hp hb sc hsc L hL := by
  classical
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := NlsGge.Signed.evenSeries sc
  let : Fact (∀ r, 0 < S r) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc⟩
  set γ := physicalGaussianLaw p b hp hb sc hsc L hL with hγ
  obtain ⟨_, hsum, _, _, _, _, Γ, hΓ, _⟩ :=
    gaussian_support p b hp hb sc hsc L hL s hs
  rcases hΓ with ⟨hprob, _, hrep, hsq, _, _, _, _, hG, hcenter, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  have : IsProbabilityMeasure Γ := hprob
  have hγprob : IsProbabilityMeasure γ :=
    (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  have hK₂ : MemLp K 2 γ := by
    have hm : MemLp id 2 (γ.map K) := by
      rw [hmap]
      exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hsq
    exact (memLp_map_measure_iff (by fun_prop) hK.aemeasurable).1 hm
  have hKI : Integrable K γ := hK₂.integrable (by norm_num)
  -- the localization operators
  have hex : ∀ i : Fin k,
      ∃ A : GaussianHilbert S L s →L[ℝ] GaussianHilbert S (T i) s,
        ∀ (z : GaussianHilbert S L s) (n : ℤ),
          cmPhysicalCoefficients S (T i) s (A z) n =
            cellFourierCoeff (T i) (fun x => (χ i x : ℂ) *
              (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h i)) n := by
    intro i
    obtain ⟨A, hA⟩ := exists_convex_multiplication hp hb hsc hσ hσp
      (hχ i).1 (hχ i).2 (hT i) hL s (h i)
    exact ⟨A.restrictScalars ℝ, hA⟩
  choose A hA using hex
  let w := convexSobolevWeight hp₀ hsc s
  have hen : ∀ (i : Fin k) (z : GaussianHilbert S L s),
      localizedEnergy w (T i) (χ i) (h i) (hilbertSmooth hp₀ hb hsc s hL z).val.toFun =
        ENNReal.ofReal (‖A i z‖ ^ 2) := by
    intro i z
    unfold localizedEnergy cellWeightedNormSq
    have hfun : cellFourierCoeff (T i) (localizedField (χ i) (h i)
        (hilbertSmooth hp₀ hb hsc s hL z).val.toFun) =
        ((show WeightedCircle w (T i) from A i z : WeightedCircle w (T i)) : ℤ → ℂ) :=
      funext fun n => (hA i z n).symm
    rw [hfun]
    exact coeffNormSq_eq w (T i) (show WeightedCircle w (T i) from A i z)
  -- the canonical conditional mean and its conditional-expectation property
  let ev : ℝ → GaussianHilbert S L s →L[ℝ] ℂ := fun x => Lift.pointEvalC S L s hL hsum x
  have heval : ∀ x, (fun u => ev x (K u)) =ᵐ[γ] (fun u : SmoothPeriodic L => u.val.toFun x) :=
    fun x => Lift.pointEvalC_physical_ae p b hp hb sc hsc L hL s hsum K hsample x
  have hint : ∀ x, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ := fun x =>
    ((ev x).integrable_comp hKI).congr (heval x)
  let H : SmoothPeriodic L → GaussianHilbert S L s := γ[K | smoothRestrictionSigma L O]
  have hMc : ∀ x : ℝ, (fun u => (hilbertSmooth hp₀ hb hsc s hL (H u)).val.toFun x) =ᵐ[γ]
      γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O] := by
    intro x
    have heq : (fun u => (hilbertSmooth hp₀ hb hsc s hL (H u)).val.toFun x) =
        fun u => ev x (H u) := by
      funext u
      exact hilbertSmooth_eval hp₀ hb hsc s hL hsum x (H u)
    rw [heq]
    exact ((ev x).comp_condExp_comm hKI).trans (condExp_congr_ae (heval x))
  have hae := ae_toFun_eq_of_pointwise γ M (fun u => hilbertSmooth hp₀ hb hsc s hL (H u))
    (fun x => (hcond x).trans (hMc x).symm)
  have hHm : Measurable H :=
    ((stronglyMeasurable_condExp (m := smoothRestrictionSigma L O) (μ := γ) (f := K)).mono
      (smoothRestrictionSigma_le L O)).measurable
  have hmeasH : ∀ i, Measurable fun u => ENNReal.ofReal (‖A i (H u)‖ ^ 2) := fun i =>
    (((A i).continuous.measurable.comp hHm).norm.pow_const 2).ennreal_ofReal
  have hmeasK : ∀ i, Measurable fun u => ENNReal.ofReal (‖A i (K u)‖ ^ 2) := fun i =>
    (((A i).continuous.measurable.comp hK).norm.pow_const 2).ennreal_ofReal
  have hL1 : (∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
      localizedEnergy w (T i) (χ i) (h i) (M u).val.toFun ∂γ) =
      ∫⁻ u, ∑ i : Fin k, ENNReal.ofReal (‖A i (H u)‖ ^ 2) ∂γ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with u hu
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu]
    exact hen i (H u)
  have hR : (∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
      localizedEnergy w (T i) (χ i) (h i) u.val.toFun ∂γ) =
      ∫⁻ u, ∑ i : Fin k, ENNReal.ofReal (‖A i (K u)‖ ^ 2) ∂γ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsample] with u hu
    have heq := hilbertSmooth_eq_of_fourier hp₀ hb hsc s hL (K u) u hu
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hen i (K u)
    rw [heq] at this
    exact this
  rw [hL1, hR, lintegral_finset_sum _ (fun i _ => hmeasH i), lintegral_finset_sum _ (fun i _ => hmeasK i)]
  refine Finset.sum_le_sum fun i _ => ?_
  exact (hilbert_conditional_mean_clm_bound S L s O γ K hK₂ (A i)).2.2.2


open NlsGge.Thermodynamic.LogGaussianLocalization in
theorem mean_localizedTail_le
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ : 0 < σ) (hσp : σ < p / 2)
    (k : ℕ) (χ : Fin k → ℝ → ℝ) (T : Fin k → ℝ)
    (hχ : ∀ i, IsGevrey σ (χ i) ∧ HasCompactSupport (χ i)) (hT : ∀ i, 0 < T i)
    (s : ℝ) (hs : (1 : ℝ) / 2 < s) (L : ℝ) (hL : 0 < L) (h : Fin k → ℝ)
    (R : ℝ) (O : TopologicalSpace.Opens ℝ) (M : SmoothPeriodic L → SmoothPeriodic L)
    (hcond : ∀ x : ℝ, (fun u => (M u).val.toFun x) =ᵐ[physicalGaussianLaw p b hp hb sc hsc L hL]
      (physicalGaussianLaw p b hp hb sc hsc L hL)[fun u : SmoothPeriodic L => u.val.toFun x |
        smoothRestrictionSigma L O]) :
    (∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
      localizedTail (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) (T i) R (χ i) (h i)
        (M u).val.toFun ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤
    ∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
      localizedTail (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) (T i) R (χ i) (h i)
        u.val.toFun ∂physicalGaussianLaw p b hp hb sc hsc L hL := by
  classical
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := NlsGge.Signed.evenSeries sc
  let : Fact (∀ r, 0 < S r) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos hp₀ hsc⟩
  set γ := physicalGaussianLaw p b hp hb sc hsc L hL with hγ
  obtain ⟨_, hsum, _, _, _, _, Γ, hΓ, _⟩ :=
    gaussian_support p b hp hb sc hsc L hL s hs
  rcases hΓ with ⟨hprob, _, hrep, hsq, _, _, _, _, hG, hcenter, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  have : IsProbabilityMeasure Γ := hprob
  have hγprob : IsProbabilityMeasure γ :=
    (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  have hK₂ : MemLp K 2 γ := by
    have hm : MemLp id 2 (γ.map K) := by
      rw [hmap]
      exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hsq
    exact (memLp_map_measure_iff (by fun_prop) hK.aemeasurable).1 hm
  have hKI : Integrable K γ := hK₂.integrable (by norm_num)
  -- the localization operators
  have hex : ∀ i : Fin k,
      ∃ A : GaussianHilbert S L s →L[ℝ] GaussianHilbert S (T i) s,
        ∀ (z : GaussianHilbert S L s) (n : ℤ),
          cmPhysicalCoefficients S (T i) s (A z) n =
            cellFourierCoeff (T i) (fun x => (χ i x : ℂ) *
              (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h i)) n := by
    intro i
    obtain ⟨A, hA⟩ := exists_convex_multiplication hp hb hsc hσ hσp
      (hχ i).1 (hχ i).2 (hT i) hL s (h i)
    exact ⟨A.restrictScalars ℝ, hA⟩
  choose A hA using hex
  let w := convexSobolevWeight hp₀ hsc s
  -- coordinate functionals
  have hsumc : ∀ (i : Fin k) (n : ℤ), Summable (fun m : ℤ =>
      ‖(Pi.single n (1 : ℂ) : ℤ → ℂ) m‖ ^ 2 / cmPhysicalAmbientWeight S (T i) s m) := by
    intro i n
    refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
    have : m ≠ n := by simpa using hm
    simp [Pi.single_apply, this]
  let coord : ∀ (i : Fin k) (n : ℤ), GaussianHilbert S (T i) s →L[ℝ] ℂ := fun i n =>
    Lift.weightedPairing (cmPhysicalAmbientWeight S (T i) s) (Pi.single n (1 : ℂ)) (hsumc i n)
  have hcoord : ∀ (i : Fin k) (n : ℤ) (z : GaussianHilbert S (T i) s),
      coord i n z = cmPhysicalCoefficients S (T i) s z n := by
    intro i n z
    have := Lift.weightedPairing_hasSum (cmPhysicalAmbientWeight S (T i) s)
      (Pi.single n (1 : ℂ)) (hsumc i n) z
    have h2 := hasSum_single (f := fun m : ℤ => (Pi.single n (1 : ℂ) : ℤ → ℂ) m *
        (show NlsGge.Pilot.WeightedHilbert (cmPhysicalAmbientWeight S (T i) s) from z : ℤ → ℂ) m) n
      (fun m hm => by simp [Pi.single_apply, hm])
    simp only [Pi.single_eq_same, one_mul] at h2
    exact (this.unique h2)
  let B : ∀ (i : Fin k) (n : ℤ), GaussianHilbert S L s →L[ℝ] ℂ := fun i n => (coord i n).comp (A i)
  let wt : Fin k → ℤ → ℝ≥0∞ := fun i n =>
    if R < |freq (T i) n| then ENNReal.ofReal (w.toFun (freq (T i) n)) else 0
  have htl : ∀ (i : Fin k) (z : GaussianHilbert S L s),
      localizedTail w (T i) R (χ i) (h i) (hilbertSmooth hp₀ hb hsc s hL z).val.toFun =
        ∑' n : ℤ, wt i n * (‖B i n z‖₊ : ℝ≥0∞) ^ 2 := by
    intro i z
    rw [LogCovariance.localizedTail_eq]
    refine tsum_congr fun n => ?_
    have : cellFourierCoeff (T i) (localizedField (χ i) (h i)
        (hilbertSmooth hp₀ hb hsc s hL z).val.toFun) n = B i n z := by
      change _ = coord i n (A i z)
      rw [hcoord]
      exact (hA i z n).symm
    rw [this]
  -- the canonical conditional mean and its conditional-expectation property
  let ev : ℝ → GaussianHilbert S L s →L[ℝ] ℂ := fun x => Lift.pointEvalC S L s hL hsum x
  have heval : ∀ x, (fun u => ev x (K u)) =ᵐ[γ] (fun u : SmoothPeriodic L => u.val.toFun x) :=
    fun x => Lift.pointEvalC_physical_ae p b hp hb sc hsc L hL s hsum K hsample x
  have hint : ∀ x, Integrable (fun u : SmoothPeriodic L => u.val.toFun x) γ := fun x =>
    ((ev x).integrable_comp hKI).congr (heval x)
  let H : SmoothPeriodic L → GaussianHilbert S L s := γ[K | smoothRestrictionSigma L O]
  have hMc : ∀ x : ℝ, (fun u => (hilbertSmooth hp₀ hb hsc s hL (H u)).val.toFun x) =ᵐ[γ]
      γ[fun u : SmoothPeriodic L => u.val.toFun x | smoothRestrictionSigma L O] := by
    intro x
    have heq : (fun u => (hilbertSmooth hp₀ hb hsc s hL (H u)).val.toFun x) =
        fun u => ev x (H u) := by
      funext u
      exact hilbertSmooth_eval hp₀ hb hsc s hL hsum x (H u)
    rw [heq]
    exact ((ev x).comp_condExp_comm hKI).trans (condExp_congr_ae (heval x))
  have hae := ae_toFun_eq_of_pointwise γ M (fun u => hilbertSmooth hp₀ hb hsc s hL (H u))
    (fun x => (hcond x).trans (hMc x).symm)
  have hHm : Measurable H :=
    ((stronglyMeasurable_condExp (m := smoothRestrictionSigma L O) (μ := γ) (f := K)).mono
      (smoothRestrictionSigma_le L O)).measurable
  have hsq2 : ∀ x : ℂ, (‖x‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := ‖x‖₊)).symm
  have hmeasHn : ∀ i n, Measurable fun u => wt i n * (‖B i n (H u)‖₊ : ℝ≥0∞) ^ 2 := fun i n =>
    measurable_const.mul
      ((((B i n).continuous.measurable.comp hHm).nnnorm.coe_nnreal_ennreal).pow_const 2)
  have hmeasKn : ∀ i n, Measurable fun u => wt i n * (‖B i n (K u)‖₊ : ℝ≥0∞) ^ 2 := fun i n =>
    measurable_const.mul
      ((((B i n).continuous.measurable.comp hK).nnnorm.coe_nnreal_ennreal).pow_const 2)
  have hL1 : (∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
      localizedTail w (T i) R (χ i) (h i) (M u).val.toFun ∂γ) =
      ∫⁻ u, ∑ i : Fin k, ∑' n : ℤ, wt i n * (‖B i n (H u)‖₊ : ℝ≥0∞) ^ 2 ∂γ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with u hu
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu]
    exact htl i (H u)
  have hR : (∫⁻ u : SmoothPeriodic L, ∑ i : Fin k,
      localizedTail w (T i) R (χ i) (h i) u.val.toFun ∂γ) =
      ∫⁻ u, ∑ i : Fin k, ∑' n : ℤ, wt i n * (‖B i n (K u)‖₊ : ℝ≥0∞) ^ 2 ∂γ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsample] with u hu
    have heq := hilbertSmooth_eq_of_fourier hp₀ hb hsc s hL (K u) u hu
    refine Finset.sum_congr rfl fun i _ => ?_
    have := htl i (K u)
    rw [heq] at this
    exact this
  rw [hL1, hR]
  rw [lintegral_finset_sum _ (fun i _ => Measurable.ennreal_tsum (hmeasHn i)),
    lintegral_finset_sum _ (fun i _ => Measurable.ennreal_tsum (hmeasKn i))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [lintegral_tsum (fun n => (hmeasHn i n).aemeasurable),
    lintegral_tsum (fun n => (hmeasKn i n).aemeasurable)]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hmH : Measurable fun u => (‖B i n (H u)‖₊ : ℝ≥0∞) ^ 2 :=
    (((B i n).continuous.measurable.comp hHm).nnnorm.coe_nnreal_ennreal).pow_const 2
  have hmK : Measurable fun u => (‖B i n (K u)‖₊ : ℝ≥0∞) ^ 2 :=
    (((B i n).continuous.measurable.comp hK).nnnorm.coe_nnreal_ennreal).pow_const 2
  rw [lintegral_const_mul (wt i n) hmH, lintegral_const_mul (wt i n) hmK]
  refine mul_le_mul' le_rfl ?_
  have hb := (hilbert_conditional_mean_clm_bound S L s O γ K hK₂ (B i n)).2.2.2
  simp only [hsq2]
  exact hb

end NlsGge.Thermodynamic.GaussianLocalization
