import LiebLiniger.FixedPeriod.Spectral.TruncatedHilbert
import Mathlib.Basic.Real.Sign

/-!
The all-frequency source cutoff limit, using exactly the improper multiplier
already constructed from finite cutoffs in TruncatedHilbert. No new multiplier
or half-line Bochner integral is introduced.
-/

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology Interval

namespace LLFPTruncatedHilbertCandidate

lemma hilbertMultiplier_zero_frequency (δ : ℝ) : hilbertMultiplier δ 0 = 0 := by
  apply tendsto_nhds_unique (finiteSineMultiplier_tendsto δ 0)
  simpa only [finiteSineMultiplier, zero_mul, Real.sin_zero, zero_div,
    intervalIntegral.integral_zero, Complex.ofReal_zero, mul_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

lemma hilbertMultiplier_neg_frequency (δ ξ : ℝ) :
    hilbertMultiplier δ (-ξ) = -hilbertMultiplier δ ξ := by
  apply tendsto_nhds_unique (finiteSineMultiplier_tendsto δ (-ξ))
  simpa only [finiteSineMultiplier, sine_integral_neg_frequency, Complex.ofReal_neg,
    mul_neg, Pi.neg_apply] using (finiteSineMultiplier_tendsto δ ξ).neg

lemma hilbertMultiplier_zero_cutoff_pos {ξ : ℝ} (hξ : 0 < ξ) :
    hilbertMultiplier 0 ξ = -Complex.I * (Real.pi : ℂ) := by
  have hp := LLFPVariationCandidate.sine_integral_half_pi.comp
    (tendsto_id.const_mul_atTop hξ)
  have ht : Tendsto (fun R : ℝ => ∫ t in 0..R, Real.sin (ξ * t) / t) atTop
      (𝓝 (Real.pi / 2)) := by
    simpa only [Function.comp_def, id_eq, sine_integral_scaling hξ.ne', mul_zero] using hp
  have hc := ((Complex.ofRealCLM.continuous.tendsto (Real.pi / 2)).comp ht).const_mul
    (-2 * Complex.I)
  have he : (-2 * Complex.I) * ((Real.pi / 2 : ℝ) : ℂ) = -Complex.I * (Real.pi : ℂ) := by
    push_cast
    ring
  apply tendsto_nhds_unique (finiteSineMultiplier_tendsto 0 ξ)
  simpa only [Function.comp_def, finiteSineMultiplier, Complex.ofRealCLM_apply, he] using hc

/-- The ξ=0, ξ<0 and ξ>0 cases all use the same improper multiplier. -/
theorem hilbertMultiplier_zero_cutoff (ξ : ℝ) :
    hilbertMultiplier 0 ξ = -Complex.I * (Real.pi : ℂ) * (Real.sign ξ : ℂ) := by
  rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
  · have hp := hilbertMultiplier_zero_cutoff_pos (neg_pos.mpr hξ)
    have hn := hilbertMultiplier_neg_frequency 0 (-ξ)
    simp only [neg_neg] at hn
    rw [hn, hp, Real.sign_of_neg hξ]
    push_cast
    ring
  · subst ξ
    simp only [hilbertMultiplier_zero_frequency, Real.sign_zero, Complex.ofReal_zero, mul_zero]
  · rw [hilbertMultiplier_zero_cutoff_pos hξ, Real.sign_of_pos hξ, Complex.ofReal_one, mul_one]

lemma scaled_sine_integral_split (δ R ξ : ℝ) :
    (∫ t in δ..R, Real.sin (ξ * t) / t) =
      (∫ t in 0..R, Real.sin (ξ * t) / t) - ∫ t in 0..δ, Real.sin (ξ * t) / t := by
  by_cases hξ : ξ = 0
  · simp only [hξ, zero_mul, Real.sin_zero, zero_div, intervalIntegral.integral_zero, sub_zero]
  · simp only [sine_integral_scaling hξ, mul_zero]
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (LLFPVariationCandidate.sine_kernel_intervalIntegrable 0 (ξ * δ))
      (LLFPVariationCandidate.sine_kernel_intervalIntegrable (ξ * δ) (ξ * R))
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hi)

lemma finiteSineMultiplier_split (δ R ξ : ℝ) :
    finiteSineMultiplier δ R ξ = finiteSineMultiplier 0 R ξ - finiteSineMultiplier 0 δ ξ := by
  unfold finiteSineMultiplier
  rw [scaled_sine_integral_split δ R ξ]
  push_cast
  ring

/-- Subtracting a finite initial interval commutes with the proved improper limit. -/
theorem hilbertMultiplier_split (δ ξ : ℝ) :
    hilbertMultiplier δ ξ = hilbertMultiplier 0 ξ - finiteSineMultiplier 0 δ ξ := by
  apply tendsto_nhds_unique (finiteSineMultiplier_tendsto δ ξ)
  exact ((finiteSineMultiplier_tendsto 0 ξ).sub_const (finiteSineMultiplier 0 δ ξ)).congr'
    (Eventually.of_forall fun R => (finiteSineMultiplier_split δ R ξ).symm)

lemma finiteSineMultiplier_initial_tendsto_zero (ξ : ℝ) :
    Tendsto (fun δ : ℝ => finiteSineMultiplier 0 δ ξ) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun δ : ℝ => ∫ t in 0..δ, Real.sin (ξ * t) / t) := by
    by_cases hξ : ξ = 0
    · simpa only [hξ, zero_mul, Real.sin_zero, zero_div, intervalIntegral.integral_zero] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · have hp := (intervalIntegral.continuous_primitive
        LLFPVariationCandidate.sine_kernel_intervalIntegrable 0).comp
        (continuous_const.mul continuous_id : Continuous (fun δ : ℝ => ξ * δ))
      simpa only [Function.comp_def, Pi.mul_apply, sine_integral_scaling hξ, mul_zero] using hp
  have ht : Tendsto (fun δ : ℝ => ∫ t in 0..δ, Real.sin (ξ * t) / t) (𝓝 0) (𝓝 0) := by
    simpa only [intervalIntegral.integral_same] using hc.tendsto 0
  have hh := ((Complex.ofRealCLM.continuous.tendsto 0).comp ht).const_mul (-2 * Complex.I)
  simpa only [Function.comp_def, finiteSineMultiplier, Complex.ofRealCLM_apply,
    Complex.ofReal_zero, mul_zero] using hh

/-- All-frequency cutoff limit under the source Fourier phase exp(-iξx). -/
theorem hilbertMultiplier_tendsto_zero (ξ : ℝ) :
    Tendsto (fun δ : ℝ => hilbertMultiplier δ ξ) (𝓝 0)
      (𝓝 (-Complex.I * (Real.pi : ℂ) * (Real.sign ξ : ℂ))) := by
  rw [← hilbertMultiplier_zero_cutoff ξ]
  have ht : Tendsto (fun δ : ℝ => hilbertMultiplier 0 ξ - finiteSineMultiplier 0 δ ξ)
      (𝓝 0) (𝓝 (hilbertMultiplier 0 ξ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (finiteSineMultiplier_initial_tendsto_zero ξ)
  exact ht.congr' (Eventually.of_forall fun δ => (hilbertMultiplier_split δ ξ).symm)

/-- The positive cutoff limit required in the source, including frequency zero. -/
theorem hilbertMultiplier_tendsto_zero_pos (ξ : ℝ) :
    Tendsto (fun δ : ℝ => hilbertMultiplier δ ξ) (𝓝[>] 0)
      (𝓝 (-Complex.I * (Real.pi : ℂ) * (Real.sign ξ : ℂ))) :=
  (hilbertMultiplier_tendsto_zero ξ).mono_left nhdsWithin_le_nhds

end LLFPTruncatedHilbertCandidate
