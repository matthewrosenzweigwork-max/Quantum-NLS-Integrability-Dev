import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMoments
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationTraceBounds
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationTuple

/-! Exact covariance trace of actual localized fields. All sums of energies
are extended nonnegative sums. The real Gaussian normalization is consumed
through the proved complex pairing second moment. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
  NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed
  NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Probability.Lift

/-- The exact physical localization matrix row, including its translation phase. -/
def localizationRow (χ : ℝ → ℝ) (T L h : ℝ) (m n : ℤ) : ℂ :=
  (Real.sqrt T : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹ *
    Complex.exp (Complex.I * (freq L n : ℂ) * (h : ℂ)) *
      multiplierFT χ (freq T m - freq L n)

theorem norm_localizationRow_sq (χ : ℝ → ℝ) {T L : ℝ}
    (hT : 0 < T) (hL : 0 < L) (h : ℝ) (m n : ℤ) :
    ‖localizationRow χ T L h m n‖ ^ 2 =
      (L * T)⁻¹ * ‖multiplierFT χ (freq T m - freq L n)‖ ^ 2 := by
  have he : ‖Complex.exp (Complex.I * (freq L n : ℂ) * (h : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  simp only [localizationRow, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), he, mul_one, mul_pow, inv_pow,
    Real.sq_sqrt hT.le, Real.sq_sqrt hL.le, mul_inv]
  ring

/-- Every localization row defines a continuous pairing on the actual input space. -/
theorem localizationRow_summable (S : ℝ → ℝ) [Fact (∀ r, 0 < S r)]
    (s : ℝ) {T L σ : ℝ} (hT : 0 < T) (hL : 0 < L) (hσ : 0 < σ)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    (hsum : ∀ j : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L j n / S (physicalFrequency L n)))
    (h : ℝ) (m : ℤ) :
    Summable (fun n : ℤ => ‖localizationRow χ T L h m n‖ ^ 2 /
      cmPhysicalAmbientWeight S L s n) := by
  obtain ⟨K, c, hK, hc₀, hbound⟩ := compact_gevrey_fourier_decay hσ hχ hc
  have hB (q : ℝ) : ‖multiplierFT χ q‖ ≤ K := by
    calc
      _ ≤ K * Real.exp (-c * |q| ^ (1 / σ)) := hbound q
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le)
            (Real.rpow_nonneg (abs_nonneg _) _))) hK.le
      _ = K := mul_one K
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (sq_nonneg _)
    ((cmPhysicalAmbientWeight_pos S L s).out n).le)
    (fun n => ?_) ((summable_inv_ambientWeight S L s hsum).mul_left ((L * T)⁻¹ * K ^ 2))
  rw [norm_localizationRow_sq χ hT hL, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hK.le).2 (hB _)) (by positivity))
    (inv_nonneg.mpr ((cmPhysicalAmbientWeight_pos S L s).out n).le)

/-- Exact nonnegative second moment of one actual physical localization row. -/
theorem localizationRow_lintegral_sq
    {p b σ : ℝ} (hp : 0 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    [Fact (∀ r, 0 < evenSeries sc r)]
    {L T s : ℝ} (hL : 0 < L) (hT : 0 < T) (hs : (1 : ℝ) / 2 < s)
    (Γ : Measure (GaussianHilbert (evenSeries sc) L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L s) =
      fourierCoordinateLaw (evenSeries sc) L)
    (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : GaussianHilbert (evenSeries sc) L s →L[ℝ] ℝ,
      (∫ z, ℓ z ∂Γ) = 0)
    (hsum : ∀ j : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L j n / evenSeries sc (physicalFrequency L n)))
    (hσ : 0 < σ) {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    (h : ℝ) (m : ℤ) :
    (∫⁻ z, ENNReal.ofReal (‖cellFourierCoeff T (fun x => (χ x : ℂ) *
      (hilbertSmooth hp hb hsc s hL z).val.toFun (x + h)) m‖ ^ 2) ∂Γ) =
      ∑' n : ℤ, ENNReal.ofReal ((L * T)⁻¹ /
        evenSeries sc (freq L n) * ‖multiplierFT χ (freq T m - freq L n)‖ ^ 2) := by
  let a := localizationRow χ T L h m
  have ha := localizationRow_summable (evenSeries sc) s hT hL hσ hχ hc hsum h m
  let P := weightedPairing (cmPhysicalAmbientWeight (evenSeries sc) L s) a ha
  have heq (z : GaussianHilbert (evenSeries sc) L s) : P z =
      cellFourierCoeff T (fun x => (χ x : ℂ) *
        (hilbertSmooth hp hb hsc s hL z).val.toFun (x + h)) m :=
    (weightedPairing_hasSum _ a ha z).unique
      (localized_fourier_hasSum hp hb hsc s hL z hχ.1.continuous hc T h m)
  have hm := weightedPairing_norm_sq_hasSum (evenSeries sc) L s Γ hΓ hL hs hG hcenter a ha
  have hsq := physicalFourierGaussian_integrable_norm_sq (evenSeries sc) L s Γ hΓ hL hs
  have hI : Integrable (fun z => ‖P z‖ ^ 2) Γ :=
    (P.comp_memLp' ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hsq)).norm.integrable_sq
  simp_rw [← heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z => sq_nonneg _)),
    ← hm.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => div_nonneg (sq_nonneg _) ((Fact.out : ∀ r, 0 < evenSeries sc r) _).le) hm.summable]
  apply tsum_congr
  intro n
  change ENNReal.ofReal (‖localizationRow χ T L h m n‖ ^ 2 /
    evenSeries sc (cmPhysicalFrequency L n)) = _
  rw [norm_localizationRow_sq χ hT hL]
  congr 1
  change (L * T)⁻¹ * ‖multiplierFT χ (freq T m - freq L n)‖ ^ 2 /
    evenSeries sc (freq L n) = _
  ring

/-- Tonelli identifies the expected Hilbert localization energy with the full
nonnegative covariance matrix sum, retaining every mode and the original weight. -/
theorem hilbert_localization_trace
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    [Fact (∀ r, 0 < evenSeries sc r)]
    {L T s : ℝ} (hL : 0 < L) (hT : 0 < T) (hs : (1 : ℝ) / 2 < s)
    (Γ : Measure (GaussianHilbert (evenSeries sc) L s)) [IsProbabilityMeasure Γ]
    (hΓ : Γ.map (cmPhysicalCoefficients (evenSeries sc) L s) =
      fourierCoordinateLaw (evenSeries sc) L)
    (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : GaussianHilbert (evenSeries sc) L s →L[ℝ] ℝ,
      (∫ z, ℓ z ∂Γ) = 0)
    (hsum : ∀ j : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L j n / evenSeries sc (physicalFrequency L n)))
    (hσ : 0 < σ) (hσp : σ < p / 2)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (h : ℝ) :
    (∫⁻ z, cellWeightedNormSq (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T
      (fun x => (χ x : ℂ) *
        (hilbertSmooth (lt_trans (by norm_num) hp) hb hsc s hL z).val.toFun (x + h)) ∂Γ) =
      ∑' n : ℤ, ∑' m : ℤ, ENNReal.ofReal ((L * T)⁻¹ *
        ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc s).toFun (freq T m) /
          evenSeries sc (freq L n)) * ‖multiplierFT χ (freq T m - freq L n)‖ ^ 2) := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let w := convexSobolevWeight hp₀ hsc s
  let f := fun z : GaussianHilbert (evenSeries sc) L s => fun x =>
    (χ x : ℂ) * (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h)
  obtain ⟨A, hA⟩ := exists_convex_multiplication hp hb hsc hσ hσp hχ hc hT hL s h
  have hmeas (m : ℤ) : Measurable (fun z => cellFourierCoeff T (f z) m) := by
    have heq : (fun z => cellFourierCoeff T (f z) m) =
        fun z : GaussianHilbert (evenSeries sc) L s =>
          cmPhysicalCoefficients (evenSeries sc) T s (A z) m :=
      funext fun z => (hA z m).symm
    rw [heq]
    have hcont : Continuous (fun z : GaussianHilbert (evenSeries sc) L s =>
        cmPhysicalCoefficients (evenSeries sc) T s (A z) m) :=
      (continuous_apply m).comp
        ((continuous_cmPhysicalCoefficients (evenSeries sc) T s).comp A.continuous)
    exact hcont.measurable
  have hn (z : ℂ) : (‖z‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _)]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := ‖z‖₊)).symm
  change (∫⁻ z, ∑' m : ℤ, ENNReal.ofReal (w.toFun (freq T m)) *
    (‖cellFourierCoeff T (f z) m‖₊ : ℝ≥0∞) ^ 2 ∂Γ) = _
  simp_rw [hn]
  rw [lintegral_tsum (f := fun m z => ENNReal.ofReal (w.toFun (freq T m)) *
    ENNReal.ofReal (‖cellFourierCoeff T (f z) m‖ ^ 2)) (fun m =>
    (measurable_const.mul (((hmeas m).norm.pow_const 2).ennreal_ofReal)).aemeasurable)]
  simp_rw [lintegral_const_mul _ (((hmeas _).norm.pow_const 2).ennreal_ofReal)]
  dsimp only [f]
  simp_rw [localizationRow_lintegral_sq hp₀ hb hsc hL hT hs Γ hΓ hG hcenter hsum hσ hχ hc h,
    ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  apply tsum_congr
  intro m
  rw [← ENNReal.ofReal_mul (w.pos _).le]
  congr 1
  ring

/-- Measurability of the actual Hilbert localization energy, by its bounded
multiplication operator and the proved extended-norm identity. -/
theorem measurable_hilbert_localization_energy
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    [Fact (∀ r, 0 < evenSeries sc r)]
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (s : ℝ)
    (hσ : 0 < σ) (hσp : σ < p / 2)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (h : ℝ) :
    Measurable (fun z : GaussianHilbert (evenSeries sc) L s =>
      cellWeightedNormSq (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T
        (fun x => (χ x : ℂ) *
          (hilbertSmooth (lt_trans (by norm_num) hp) hb hsc s hL z).val.toFun (x + h))) := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let w := convexSobolevWeight hp₀ hsc s
  obtain ⟨A, hA⟩ := exists_convex_multiplication hp hb hsc hσ hσp hχ hc hT hL s h
  have heq (z : GaussianHilbert (evenSeries sc) L s) :
      cellWeightedNormSq w T (fun x => (χ x : ℂ) *
        (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h)) =
        ENNReal.ofReal (‖A z‖ ^ 2) := by
    change coeffNormSq w T (cellFourierCoeff T _) = _
    rw [show cellFourierCoeff T (fun x => (χ x : ℂ) *
      (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h)) =
        (A z : ℤ → ℂ) from funext fun m => (hA z m).symm]
    exact coeffNormSq_eq w T (A z)
  change Measurable (fun z : GaussianHilbert (evenSeries sc) L s =>
    cellWeightedNormSq w T (fun x => (χ x : ℂ) *
      (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h)))
  simp_rw [heq]
  have hcont : Continuous (fun z : GaussianHilbert (evenSeries sc) L s => ‖A z‖ ^ 2) :=
    A.continuous.norm.pow 2
  exact hcont.measurable.ennreal_ofReal

/-- The source covariance trace identity on the original physical smooth-field
law. Its Fourier realization, centering and moment assumptions are all discharged. -/
theorem physical_localization_trace
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {L T s : ℝ} (hL : 0 < L) (hT : 0 < T) (hs : (1 : ℝ) / 2 < s)
    (hσ : 0 < σ) (hσp : σ < p / 2)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ) (h : ℝ) :
    (∫⁻ u : SmoothPeriodic L,
      cellWeightedNormSq (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T
        (fun x => (χ x : ℂ) * u.val.toFun (x + h))
          ∂physicalGaussianLaw p b hp hb sc hsc L hL) =
      ∑' n : ℤ, ∑' m : ℤ, ENNReal.ofReal ((L * T)⁻¹ *
        ((convexSobolevWeight (lt_trans (by norm_num) hp) hsc s).toFun (freq T m) /
          evenSeries sc (freq L n)) * ‖multiplierFT χ (freq T m - freq L n)‖ ^ 2) := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let S := evenSeries sc
  let : Fact (∀ r, 0 < S r) := ⟨hsc.evenSeries_pos hp₀⟩
  let γ := physicalGaussianLaw p b hp hb sc hsc L hL
  obtain ⟨_, hsum, _, _, _, _, Γ, hΓ, _⟩ :=
    gaussian_support p b hp hb sc hsc L hL s hs
  rcases hΓ with ⟨hprob, hcoord, hrep, _, _, _, _, _, hG, hcenter, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  have : IsProbabilityMeasure Γ := hprob
  let E := fun z : GaussianHilbert S L s =>
    cellWeightedNormSq (convexSobolevWeight hp₀ hsc s) T
      (fun x => (χ x : ℂ) * (hilbertSmooth hp₀ hb hsc s hL z).val.toFun (x + h))
  have hE : Measurable E :=
    measurable_hilbert_localization_energy hp hb hsc hL hT s hσ hσp hχ hc h
  calc
    _ = ∫⁻ u, E (K u) ∂γ := by
      apply lintegral_congr_ae
      filter_upwards [hsample] with u hu
      dsimp only [E]
      rw [hilbertSmooth_eq_of_fourier hp₀ hb hsc s hL (K u) u hu]
    _ = ∫⁻ z, E z ∂Γ := by rw [← hmap, lintegral_map hE hK]
    _ = _ := hilbert_localization_trace hp hb hsc hL hT hs Γ hcoord hG hcenter hsum
      hσ hσp hχ hc h

/-- Uniform localized second moment, with the constant chosen before every
physical period and translation. -/
theorem physical_localization_trace_uniform
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2)
    {χ : ℝ → ℝ} (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    {s T : ℝ} (hs : (1 : ℝ) / 2 < s) (hT : 0 < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : ℝ,
      (∫⁻ u : SmoothPeriodic L,
        cellWeightedNormSq (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) T
          (fun x => (χ x : ℂ) * u.val.toFun (x + h))
            ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hbound⟩ := convex_covariance_matrix_trace_uniform hp hb hsc
    hσ hσp hχ hc hs hT
  refine ⟨C, hC, fun L hL hL₁ h => ?_⟩
  rw [physical_localization_trace hp hb hsc hL hT hs hσ hσp hχ hc h]
  exact hbound L hL₁

end NlsGge.Thermodynamic.GaussianLocalization
