import NlsGge.InfiniteVolume.Fields.LogGaussianSupportTraceBounds
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportTails

/-! Exact same-sample localized Gaussian trace and logarithmic tails for ST-08. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section

namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed
  NlsGge.Signed.Periodic

/-- Localized extended energy is measurable up to completion under the SAME
physical Gaussian law, proved from genuine integrable scalar rows. -/
theorem aemeasurable_localizedEnergy
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (T h : ℝ) (w : PositiveWeight) :
    AEMeasurable (fun u : SmoothPeriodic L => localizedEnergy w T χ h u.val.toFun)
      (physicalGaussianLaw p b hp hb sc hsc L hL) := by
  simp_rw [localizedEnergy, cellWeightedNormSq, coeffNormSq_eq_sequenceEnergy]
  apply AEMeasurable.tsum
  intro m
  exact ((physicalGaussian_localized_row_second_moment p b hp hb sc hsc L hL χ hχ hc T h m).2.1.const_mul
    (w.toFun (freq T m))).aestronglyMeasurable.aemeasurable.ennreal_ofReal

/-- Tonelli and the exact same-sample row moments give the full nonnegative
double trace. This identity includes infinite output energy and every zero mode. -/
theorem physicalGaussian_lintegral_localizedEnergy
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (T h : ℝ) (w : PositiveWeight) :
    (∫⁻ u : SmoothPeriodic L, localizedEnergy w T χ h u.val.toFun
      ∂physicalGaussianLaw p b hp hb sc hsc L hL) =
      ∑' m : ℤ, ∑' n : ℤ, ENNReal.ofReal
        (w.toFun (freq T m) / evenSeries sc (freq L n) *
          ‖physicalLocalizationKernel χ T L h m n‖ ^ 2) := by
  simp_rw [localizedEnergy, cellWeightedNormSq, coeffNormSq_eq_sequenceEnergy]
  have hmi (m : ℤ) := (physicalGaussian_localized_row_second_moment
    p b hp hb sc hsc L hL χ hχ hc T h m).2.1.const_mul (w.toFun (freq T m))
  unfold NlsGge.Measure.sequenceEnergy
  rw [lintegral_tsum (fun m => (hmi m).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
  apply tsum_congr
  intro m
  rw [← ofReal_integral_eq_lintegral_ofReal (hmi m)
    (ae_of_all _ fun _ => mul_nonneg (w.nonneg _) (sq_nonneg _)), integral_const_mul,
    (physicalGaussian_localized_row_second_moment p b hp hb sc hsc L hL χ hχ hc T h m).2.2,
    ENNReal.ofReal_mul (w.nonneg _),
    ENNReal.ofReal_tsum_of_nonneg
      (fun n => div_nonneg (sq_nonneg _) (hsc.evenSeries_pos (lt_trans (by norm_num) hp) _).le)
      (physicalLocalizationKernel_trace_summable (lt_trans (by norm_num) hp) hb hsc hL χ T h m),
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← ENNReal.ofReal_mul (w.nonneg _)]
  congr 1
  ring

/-- The displayed source trace formula, with the exact 1/(LT) factor and
the physical cutoff transform. Translations disappear only after squaring. -/
theorem physicalGaussian_lintegral_localized_logEnergy_physical
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (T : ℝ) (hT : 0 < T) (q h : ℝ) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    (∫⁻ u : SmoothPeriodic L,
      localizedEnergy (logSobolevWeight (evenSeries sc) hS q) T χ h u.val.toFun
      ∂physicalGaussianLaw p b hp hb sc hsc L hL) =
      ENNReal.ofReal (L * T)⁻¹ * ∑' m : ℤ, ∑' n : ℤ, ENNReal.ofReal
        ((logSobolevWeight (evenSeries sc) hS q).toFun (freq T m) / evenSeries sc (freq L n) *
          ‖cutoffFourier χ (freq T m - freq L n)‖ ^ 2) := by
  dsimp only
  rw [physicalGaussian_lintegral_localizedEnergy p b hp hb sc hsc L hL χ hχ hc T h]
  simp_rw [physicalLocalizationKernel,
    physical_matrix_trace_entry _ _ q χ hL hT,
    ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hL hT).le), ENNReal.tsum_mul_left]

/-- The actual localized logarithmic Gaussian energy has one finite bound
before all physical L>=1 and arbitrary translations. -/
theorem physicalGaussian_uniform_localized_logEnergy {p b σ : ℝ}
    (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    {T : ℝ} (hT : 0 < T) {q : ℝ} (hq : 1 < q) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : ℝ,
      (∫⁻ u : SmoothPeriodic L,
        localizedEnergy (logSobolevWeight (evenSeries sc) hS q) T χ h u.val.toFun
        ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤ ENNReal.ofReal C := by
  dsimp only
  obtain ⟨C, hC, hbound⟩ := log_uniform_double_trace hp hb hsc hσ hσp hχ hc hT hq
  refine ⟨C, hC, fun L hL hL1 h => ?_⟩
  rw [physicalGaussian_lintegral_localizedEnergy p b hp hb sc hsc L hL χ hχ.1.continuous hc T h]
  exact hbound L hL1 h

/-- The logarithmic margin yields the exact tail modulus, on the same samples
and with the same constant preceding L, h, and the nonnegative cutoff radius. -/
theorem physicalGaussian_uniform_localized_logEnergy_tail {p b σ : ℝ}
    (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (hσ : 0 < σ) (hσp : σ < p / 2) {χ : ℝ → ℝ}
    (hχ : IsGevrey σ χ) (hc : HasCompactSupport χ)
    {T : ℝ} (hT : 0 < T) {q₀ q : ℝ} (hq₀ : 1 < q₀) (hq : q₀ ≤ q) :
    let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ h : ℝ,
      (∫⁻ u : SmoothPeriodic L,
        localizedEnergy (logSobolevWeight (evenSeries sc) hS q) T χ h u.val.toFun
        ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤ ENNReal.ofReal C ∧
      ∀ R : ℝ, 0 ≤ R →
        (∫⁻ u : SmoothPeriodic L,
          localizedTail (logSobolevWeight (evenSeries sc) hS q) T R χ h u.val.toFun
          ∂physicalGaussianLaw p b hp hb sc hsc L hL) ≤
            ENNReal.ofReal (C * logWeightL R ^ (-(q - q₀))) := by
  dsimp only
  let S := evenSeries sc
  let hS := hsc.evenSeries_pos (lt_trans (by norm_num) hp)
  obtain ⟨C, hC, hbound⟩ := physicalGaussian_uniform_localized_logEnergy hp hb hsc hσ hσp hχ hc hT hq₀
  refine ⟨C, hC, fun L hL hL1 h => ⟨?_, fun R hR => ?_⟩⟩
  · apply le_trans (lintegral_mono fun u => ?_) (hbound L hL hL1 h)
    exact logCoeffNormSq_le S hS hq T (cellFourierCoeff T (localizedField χ h u.val.toFun))
  · calc
      _ ≤ ∫⁻ u : SmoothPeriodic L, ENNReal.ofReal (logWeightL R ^ (-(q - q₀))) *
          localizedEnergy (logSobolevWeight S hS q₀) T χ h u.val.toFun
          ∂physicalGaussianLaw p b hp hb sc hsc L hL :=
        lintegral_mono fun u => logCoeffTail_le S hS hq T hR
          (cellFourierCoeff T (localizedField χ h u.val.toFun))
      _ = ENNReal.ofReal (logWeightL R ^ (-(q - q₀))) *
          (∫⁻ u : SmoothPeriodic L, localizedEnergy (logSobolevWeight S hS q₀) T χ h u.val.toFun
            ∂physicalGaussianLaw p b hp hb sc hsc L hL) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (logWeightL R ^ (-(q - q₀))) * ENNReal.ofReal C :=
        mul_le_mul_right (hbound L hL hL1 h) _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (logWeightL_pos R).le _), mul_comm C]

end NlsGge.Thermodynamic.LogGaussianLocalization
