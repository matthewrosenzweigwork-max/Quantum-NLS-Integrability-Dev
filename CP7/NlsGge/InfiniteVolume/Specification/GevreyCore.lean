import NlsGge.InfiniteVolume.Fields.GaussianLocalization
import NlsGge.InfiniteVolume.Fields.LocalSpacesFourierHelpers
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.PeakFunction
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationHarmonicMeanPairing
import NlsGge.InfiniteVolume.Fields.PrecisionFourier
import NlsGge.Probability.CameronMartin
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishCircle
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishUnique
import NlsGge.InfiniteVolume.Fields.LocalSpacesInclusion

/-!
# SP-07 (GevreyCore): Gevrey core density and uniqueness of harmonic means (production candidate, unreviewed)
Sections: (1) translation [sonnetB_sp07_translation.lean], (2) mollify energy [sonnetB_sp07_mollify_energy.lean, minus
duplicates], (3) mollify Gevrey [sonnetB_sp07_mollify_gevrey.lean], (4) S3(a) [sonnetB2_s3a.lean].
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff Convolution

namespace NlsGge.Specification

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Thermodynamic.GaussianLocalization NlsGge.Thermodynamic

section Translation
theorem energy_multiplier_tendsto (w : PositiveWeight) (T : ℝ) (c : ℤ → ℂ)
    (hc : coeffNormSq w T c ≠ ⊤) (m : ℕ → ℤ → ℂ) (hm1 : ∀ k n, ‖m k n‖ ≤ 1)
    (hlim : ∀ n, Tendsto (fun k => m k n) atTop (𝓝 1)) :
    Tendsto (fun k => coeffNormSq w T (fun n => (m k n - 1) * c n)) atTop (𝓝 0) := by
  unfold coeffNormSq at hc ⊢
  rw [← lintegral_count] at hc
  simp_rw [← lintegral_count]
  have hdom := tendsto_lintegral_of_dominated_convergence
    (μ := (Measure.count : Measure ℤ))
    (F := fun k n => ENNReal.ofReal (w.toFun (freq T n)) * (‖(m k n - 1) * c n‖₊ : ℝ≥0∞) ^ 2)
    (f := fun _ => 0)
    (bound := fun n => 4 * (ENNReal.ofReal (w.toFun (freq T n)) * (‖c n‖₊ : ℝ≥0∞) ^ 2))
    (fun k => measurable_of_countable _)
    (fun k => Eventually.of_forall fun n => ?_)
    (by
      rw [lintegral_const_mul _ (measurable_of_countable _)]
      exact ENNReal.mul_ne_top (by norm_num) hc)
    (Eventually.of_forall fun n => ?_)
  · simpa using hdom
  · have h1 : ‖(m k n - 1) * c n‖₊ ≤ 2 * ‖c n‖₊ := by
      rw [← NNReal.coe_le_coe]
      simp only [coe_nnnorm, norm_mul, NNReal.coe_mul, NNReal.coe_ofNat]
      have : ‖m k n - 1‖ ≤ 2 := by
        calc ‖m k n - 1‖ ≤ ‖m k n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by simpa using hm1 k n
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have h2 : (‖(m k n - 1) * c n‖₊ : ℝ≥0∞) ^ 2 ≤ 4 * (‖c n‖₊ : ℝ≥0∞) ^ 2 := by
      calc (‖(m k n - 1) * c n‖₊ : ℝ≥0∞) ^ 2 ≤ ((2 * ‖c n‖₊ : NNReal) : ℝ≥0∞) ^ 2 := by
            gcongr
        _ = 4 * (‖c n‖₊ : ℝ≥0∞) ^ 2 := by push_cast; ring
    calc ENNReal.ofReal (w.toFun (freq T n)) * (‖(m k n - 1) * c n‖₊ : ℝ≥0∞) ^ 2
        ≤ ENNReal.ofReal (w.toFun (freq T n)) * (4 * (‖c n‖₊ : ℝ≥0∞) ^ 2) := by gcongr
      _ = 4 * (ENNReal.ofReal (w.toFun (freq T n)) * (‖c n‖₊ : ℝ≥0∞) ^ 2) := by ring
  · have h0 : Tendsto (fun k => (m k n - 1) * c n) atTop (𝓝 ((1 - 1) * c n)) :=
      ((hlim n).sub_const 1).mul_const (c n)
    rw [sub_self, zero_mul] at h0
    have h1 : Tendsto (fun k => ‖(m k n - 1) * c n‖₊) atTop (𝓝 0) := by
      have := (continuous_nnnorm.tendsto (0 : ℂ)).comp h0
      simpa only [Function.comp_def, nnnorm_zero] using this
    have h2 : Tendsto (fun k => (‖(m k n - 1) * c n‖₊ : ℝ≥0∞)) atTop (𝓝 0) :=
      ENNReal.tendsto_coe.2 h1
    have h3 := (ENNReal.continuous_pow 2).tendsto 0 |>.comp h2
    have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (w.toFun (freq T n))) h3
      (Or.inr (ENNReal.ofReal_ne_top (r := w.toFun (freq T n))))
    simpa using h4

/-- Translation multiplies the cell Fourier coefficient by a phase of modulus one. -/
theorem cellFourierCoeff_translate (T : ℝ) (h : ℝ → ℂ) (δ : ℝ) (n : ℤ) :
    cellFourierCoeff T (fun x => h (x - δ)) n =
      Complex.exp (-(Complex.I * (freq T n : ℝ) * (δ : ℝ))) * cellFourierCoeff T h n := by
  unfold cellFourierCoeff
  have : (∫ x : ℝ, h (x - δ) * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))) =
      ∫ y : ℝ, h y * Complex.exp (-(Complex.I * (freq T n : ℝ) * ((y + δ : ℝ) : ℝ))) := by
    rw [← integral_add_right_eq_self
      (fun x : ℝ => h (x - δ) * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))) δ]
    simp
  have e : (fun y : ℝ => h y * Complex.exp (-(Complex.I * (freq T n : ℝ) * ((y + δ : ℝ) : ℝ)))) =
      fun y => Complex.exp (-(Complex.I * (freq T n : ℝ) * (δ : ℝ))) *
        (h y * Complex.exp (-(Complex.I * (freq T n : ℝ) * (y : ℝ)))) := by
    funext y
    push_cast
    rw [show -(Complex.I * (freq T n : ℂ) * (y + δ)) = -(Complex.I * (freq T n : ℂ) * y) +
      -(Complex.I * (freq T n : ℂ) * δ) by ring, Complex.exp_add]
    ring
  rw [this, e, integral_const_mul]
  ring

/-- The cell Fourier coefficient is linear on integrable functions. -/
theorem cellFourierCoeff_sub (T : ℝ) {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (n : ℤ) :
    cellFourierCoeff T (fun x => f x - g x) n = cellFourierCoeff T f n - cellFourierCoeff T g n := by
  unfold cellFourierCoeff
  have hb : ∀ k : ℝ → ℂ, Integrable k →
      Integrable (fun x : ℝ => k x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))) := by
    intro k hk
    refine hk.mul_bdd (c := 1) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards with x
      rw [Complex.norm_exp]
      simp
  simp only [sub_mul]
  rw [integral_sub (hb f hf) (hb g hg), mul_sub]

/-- Translation is continuous at 0 in the intrinsic energy (along sequences). -/
theorem translate_energy_tendsto (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) (h : ℝ → ℂ)
    (hint : Integrable h) (hfin : intrinsicEnergy S hS T h ≠ ⊤) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun k => intrinsicEnergy S hS T (fun x => h (x - δ k) - h x)) atTop (𝓝 0) := by
  have hc : coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T h) ≠ ⊤ := by
    intro htop
    apply hfin
    unfold intrinsicEnergy cellWeightedNormSq
    rw [htop]; simp
  have hlim := energy_multiplier_tendsto (sobolevWeight S hS 0) T (cellFourierCoeff T h) hc
    (fun k n => Complex.exp (-(Complex.I * (freq T n : ℝ) * (δ k : ℝ))))
    (fun k n => by
      rw [Complex.norm_exp]
      simp)
    (fun n => by
      have hc : Continuous (fun z : ℝ => -(Complex.I * ((freq T n : ℝ) : ℂ) * (z : ℂ))) := by
        fun_prop
      have h1 := (hc.tendsto 0).comp hδ
      have h2 := (Complex.continuous_exp.tendsto _).comp h1
      simpa [Function.comp_def] using h2)
  have hlim2 := ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  simpa using hlim2.congr fun k => by
    unfold intrinsicEnergy cellWeightedNormSq
    congr 1
    congr 1
    funext n
    rw [cellFourierCoeff_sub T (hint.comp_sub_right (δ k)) hint, cellFourierCoeff_translate]
    ring

end Translation

section MollifyEnergy
/-- The mollified function `x ↦ ∫ h(y) ρ(x-y) dy` (a real kernel acting on a complex function). -/
def mollify (ρ : ℝ → ℝ) (h : ℝ → ℂ) : ℝ → ℂ := fun x => ∫ y : ℝ, h y * (ρ (x - y) : ℂ)

/-- Physical Fourier transform of a real kernel at frequency `ξ`. -/
def kernelFourier (ρ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, (ρ t : ℂ) * Complex.exp (-(Complex.I * (ξ : ℝ) * (t : ℝ)))

theorem integrable_mollify_integrand (ρ : ℝ → ℝ) (hρ : Integrable ρ) (h : ℝ → ℂ) (hh : Integrable h)
    (ξ : ℝ) :
    Integrable (fun p : ℝ × ℝ => h p.2 * (ρ (p.1 - p.2) : ℂ) *
      Complex.exp (-(Complex.I * (ξ : ℝ) * (p.1 : ℝ)))) (volume.prod volume) := by
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip
  have h1 := Integrable.convolution_integrand L hh hρ
  have h2 : (fun p : ℝ × ℝ => h p.2 * (ρ (p.1 - p.2) : ℂ)) =
      fun p : ℝ × ℝ => L (h p.2) (ρ (p.1 - p.2)) := by
    funext p
    simp [L, mul_comm]
  have h3 : Integrable (fun p : ℝ × ℝ => h p.2 * (ρ (p.1 - p.2) : ℂ)) (volume.prod volume) := by
    rw [h2]; exact h1
  refine h3.mul_bdd (c := 1) ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with p
    rw [Complex.norm_exp]
    simp

/-- Fourier coefficients of a mollified function: multiplication by the kernel's Fourier transform. -/
theorem cellFourierCoeff_mollify (T : ℝ) (ρ : ℝ → ℝ) (hρ : Integrable ρ) (h : ℝ → ℂ)
    (hh : Integrable h) (n : ℤ) :
    cellFourierCoeff T (mollify ρ h) n = kernelFourier ρ (freq T n) * cellFourierCoeff T h n := by
  set ξ := freq T n with hξ
  have hint := integrable_mollify_integrand ρ hρ h hh ξ
  unfold cellFourierCoeff mollify kernelFourier
  have e1 : (fun x : ℝ => (∫ y : ℝ, h y * (ρ (x - y) : ℂ)) *
      Complex.exp (-(Complex.I * (ξ : ℝ) * (x : ℝ)))) =
      fun x => ∫ y : ℝ, h y * (ρ (x - y) : ℂ) * Complex.exp (-(Complex.I * (ξ : ℝ) * (x : ℝ))) := by
    funext x
    rw [← integral_mul_const]
  have e2 : (∫ x : ℝ, ∫ y : ℝ, h y * (ρ (x - y) : ℂ) *
      Complex.exp (-(Complex.I * (ξ : ℝ) * (x : ℝ)))) =
      ∫ y : ℝ, ∫ x : ℝ, h y * (ρ (x - y) : ℂ) * Complex.exp (-(Complex.I * (ξ : ℝ) * (x : ℝ))) :=
    integral_integral_swap hint
  have e3 : ∀ y : ℝ, (∫ x : ℝ, h y * (ρ (x - y) : ℂ) *
      Complex.exp (-(Complex.I * (ξ : ℝ) * (x : ℝ)))) =
      (∫ t : ℝ, (ρ t : ℂ) * Complex.exp (-(Complex.I * (ξ : ℝ) * (t : ℝ)))) *
        (h y * Complex.exp (-(Complex.I * (ξ : ℝ) * (y : ℝ)))) := by
    intro y
    set c : ℂ := h y * Complex.exp (-(Complex.I * (ξ : ℝ) * (y : ℝ))) with hc
    set G : ℝ → ℂ := fun t => c * ((ρ t : ℂ) * Complex.exp (-(Complex.I * (ξ : ℝ) * (t : ℝ)))) with hG
    have hF : (fun x : ℝ => h y * (ρ (x - y) : ℂ) * Complex.exp (-(Complex.I * (ξ : ℝ) * (x : ℝ)))) =
        fun x => G (x - y) := by
      funext x
      simp only [hG, hc]
      have : -(Complex.I * (ξ : ℝ) * (x : ℝ)) = -(Complex.I * (ξ : ℝ) * (y : ℝ)) +
          -(Complex.I * (ξ : ℝ) * ((x - y : ℝ) : ℝ)) := by push_cast; ring
      rw [this, Complex.exp_add]
      ring
    rw [hF, integral_sub_right_eq_self G y, hG, integral_const_mul]
    ring
  rw [e1, e2]
  simp_rw [e3]
  rw [integral_const_mul]
  have e4 : (∫ y : ℝ, h y * Complex.exp (-(Complex.I * (ξ : ℝ) * (y : ℝ)))) =
      ∫ y : ℝ, h y * Complex.exp (-(Complex.I * (ξ : ℝ) * (y : ℝ))) := rfl
  ring


theorem integrable_mollify (ρ : ℝ → ℝ) (hρ : Integrable ρ) (h : ℝ → ℂ) (hh : Integrable h) :
    Integrable (mollify ρ h) := by
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip
  have := hh.integrable_convolution L hρ
  convert this using 1
  funext x
  simp [mollify, MeasureTheory.convolution_def, L, mul_comm]

/-- The kernel `t ↦ ε⁻¹ ρ(t/ε)`. -/
def scaledKernel (ρ : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ := fun t => ε⁻¹ * ρ (t / ε)

theorem integrable_scaledKernel (ρ : ℝ → ℝ) (hρ : Integrable ρ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (scaledKernel ρ ε) :=
  (hρ.comp_div hε.ne').const_mul _

theorem kernelFourier_scaled (ρ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    kernelFourier (scaledKernel ρ ε) ξ = kernelFourier ρ (ε * ξ) := by
  unfold kernelFourier scaledKernel
  have h1 : (fun t : ℝ => ((ε⁻¹ * ρ (t / ε) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (ξ : ℝ) * (t : ℝ)))) =
      fun t => (ε⁻¹ : ℂ) * ((fun u : ℝ => (ρ u : ℂ) *
        Complex.exp (-(Complex.I * ((ε * ξ : ℝ) : ℝ) * (u : ℝ)))) (t / ε)) := by
    funext t
    push_cast
    rw [show -(Complex.I * ((ε : ℂ) * ξ) * ((t : ℂ) / ε)) = -(Complex.I * ξ * t) by
      field_simp [hε.ne']]
    ring
  rw [h1, integral_const_mul, MeasureTheory.Measure.integral_comp_div (fun u : ℝ => (ρ u : ℂ) *
    Complex.exp (-(Complex.I * ((ε * ξ : ℝ) : ℝ) * (u : ℝ)))) ε]
  rw [abs_of_pos hε]
  simp only [Complex.real_smul]
  have : (ε⁻¹ : ℂ) * (ε : ℂ) = 1 := by field_simp [hε.ne']
  rw [← mul_assoc, this, one_mul]

theorem norm_kernelFourier_le (ρ : ℝ → ℝ) (hnn : ∀ x, 0 ≤ ρ x)
    (hρ1 : ∫ x, ρ x = 1) (ξ : ℝ) : ‖kernelFourier ρ ξ‖ ≤ 1 := by
  unfold kernelFourier
  calc ‖∫ t : ℝ, (ρ t : ℂ) * Complex.exp (-(Complex.I * (ξ : ℝ) * (t : ℝ)))‖
      ≤ ∫ t : ℝ, ‖(ρ t : ℂ) * Complex.exp (-(Complex.I * (ξ : ℝ) * (t : ℝ)))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ρ t := by
        congr 1
        funext t
        rw [norm_mul, Complex.norm_exp]
        simp [abs_of_nonneg (hnn t)]
    _ = 1 := hρ1

theorem continuous_kernelFourier (ρ : ℝ → ℝ) (hρ : Integrable ρ) : Continuous (kernelFourier ρ) := by
  unfold kernelFourier
  refine continuous_of_dominated (bound := fun t => ‖ρ t‖)
    (fun ξ => ?_) (fun ξ => ?_) hρ.norm (Eventually.of_forall fun t => by fun_prop)
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hρ.1).mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with t
    rw [norm_mul, Complex.norm_exp]
    simp

theorem kernelFourier_zero (ρ : ℝ → ℝ) (hρ1 : ∫ x, ρ x = 1) : kernelFourier ρ 0 = 1 := by
  unfold kernelFourier
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  rw [integral_complex_ofReal, hρ1]
  simp

/-- The mollified function's energy distance to `h` tends to zero as the mollifier shrinks. -/
theorem mollify_energy_tendsto (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) (h : ℝ → ℂ)
    (hint : Integrable h) (hfin : intrinsicEnergy S hS T h ≠ ⊤) (ρ : ℝ → ℝ) (hρ : Integrable ρ)
    (hnn : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hεlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => intrinsicEnergy S hS T
      (fun x => mollify (scaledKernel ρ (ε k)) h x - h x)) atTop (𝓝 0) := by
  have hc : coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T h) ≠ ⊤ := by
    intro htop
    apply hfin
    unfold intrinsicEnergy cellWeightedNormSq
    rw [htop]; simp
  have hlim := energy_multiplier_tendsto (sobolevWeight S hS 0) T (cellFourierCoeff T h) hc
    (fun k n => kernelFourier ρ (ε k * freq T n))
    (fun k n => norm_kernelFourier_le ρ hnn hρ1 _)
    (fun n => by
      have h1 : Tendsto (fun k => ε k * freq T n) atTop (𝓝 (0 * freq T n)) :=
        hεlim.mul_const _
      rw [zero_mul] at h1
      have h2 := ((continuous_kernelFourier ρ hρ).tendsto 0).comp h1
      rw [kernelFourier_zero ρ hρ1] at h2
      exact h2)
  have hlim2 := ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  simpa using hlim2.congr fun k => by
    unfold intrinsicEnergy cellWeightedNormSq
    congr 1
    congr 1
    funext n
    rw [cellFourierCoeff_sub T (integrable_mollify _ (integrable_scaledKernel ρ hρ (hε k)) h hint) hint,
      cellFourierCoeff_mollify T _ (integrable_scaledKernel ρ hρ (hε k)) h hint,
      kernelFourier_scaled ρ (hε k)]
    ring

end MollifyEnergy

section MollifyGevrey
/-- Real convolution `x ↦ ∫ u(y) g(x-y) dy`. -/
def rconv (g : ℝ → ℝ) (u : ℝ → ℝ) : ℝ → ℝ := fun x => ∫ y : ℝ, u y * g (x - y)

theorem rconv_eq_convolution (g u : ℝ → ℝ) :
    rconv g u = u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g := by
  funext x
  simp [rconv, MeasureTheory.convolution_def]

theorem hasDerivAt_rconv (g u : ℝ → ℝ) (hu : LocallyIntegrable u) (hg : ContDiff ℝ ∞ g)
    (hcs : HasCompactSupport g) (x : ℝ) :
    HasDerivAt (rconv g u) (rconv (deriv g) u x) x := by
  have := hcs.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu
    (hg.of_le (by exact_mod_cast le_top)) x
  rw [rconv_eq_convolution, rconv_eq_convolution]
  exact this

theorem iteratedDeriv_rconv (u : ℝ → ℝ) (hu : LocallyIntegrable u) (k : ℕ) :
    ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      iteratedDeriv k (rconv g u) = rconv (iteratedDeriv k g) u := by
  induction k with
  | zero => intro g _ _; simp
  | succ k ih =>
    intro g hg hcs
    have hd : deriv (rconv g u) = rconv (deriv g) u := by
      funext x
      exact (hasDerivAt_rconv g u hu hg hcs x).deriv
    rw [iteratedDeriv_succ', hd, ih (deriv g) (contDiff_infty_iff_deriv.mp hg).2 hcs.deriv,
      iteratedDeriv_succ']

theorem contDiff_rconv (g u : ℝ → ℝ) (hu : LocallyIntegrable u) (hg : ContDiff ℝ ∞ g)
    (hcs : HasCompactSupport g) : ContDiff ℝ ∞ (rconv g u) := by
  rw [rconv_eq_convolution]
  exact hcs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu hg

/-- A real convolution of an integrable function with a compact Gevrey kernel is Gevrey of the same order. -/
theorem isGevrey_rconv {σ : ℝ} (g u : ℝ → ℝ) (hu : Integrable u) (hg : ContDiff ℝ ∞ g)
    (hcs : HasCompactSupport g) {C : ℝ} (hC : 1 ≤ C) (hb : GevreyBound σ C g) :
    IsGevrey σ (rconv g u) := by
  set A : ℝ := max 1 (∫ t, |u t|) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hI : 0 ≤ ∫ t, |u t| := integral_nonneg fun t => abs_nonneg _
  refine ⟨contDiff_rconv g u hu.locallyIntegrable hg hcs, A * C, by nlinarith, fun k x => ?_⟩
  rw [iteratedDeriv_rconv u hu.locallyIntegrable k g hg hcs]
  have hM : ∀ y, |iteratedDeriv k g y| ≤ C ^ (k + 1) * ((k.factorial : ℝ) ^ σ) := fun y => hb k y
  have h1 : ‖∫ y, u y * iteratedDeriv k g (x - y)‖ ≤
      ∫ y, |u y| * (C ^ (k + 1) * ((k.factorial : ℝ) ^ σ)) := by
    refine norm_integral_le_of_norm_le (hu.norm.mul_const _) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  rw [integral_mul_const] at h1
  have hnn : 0 ≤ C ^ (k + 1) * ((k.factorial : ℝ) ^ σ) := by positivity
  calc |rconv (iteratedDeriv k g) u x| ≤ (∫ t, |u t|) * (C ^ (k + 1) * ((k.factorial : ℝ) ^ σ)) := by
        simpa [rconv, Real.norm_eq_abs] using h1
    _ ≤ A * (C ^ (k + 1) * ((k.factorial : ℝ) ^ σ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
    _ ≤ A ^ (k + 1) * (C ^ (k + 1) * ((k.factorial : ℝ) ^ σ)) :=
        mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hA1 (Nat.succ_pos k)) hnn
    _ = (A * C) ^ (k + 1) * ((k.factorial : ℝ) ^ σ) := by rw [mul_pow]; ring

theorem re_mollify (ρ : ℝ → ℝ) (h : ℝ → ℂ) (hh : Integrable h)
    (hρb : ∃ B, ∀ x, |ρ x| ≤ B) (hρm : Measurable ρ) (x : ℝ) :
    (mollify ρ h x).re = rconv ρ (fun y => (h y).re) x := by
  obtain ⟨B, hB⟩ := hρb
  have hint : Integrable (fun y : ℝ => h y * (ρ (x - y) : ℂ)) := by
    refine hh.mul_bdd (c := B) ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.comp (hρm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · filter_upwards with y
      simpa using hB (x - y)
  unfold mollify rconv
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  congr 1
  funext y
  simp

theorem im_mollify (ρ : ℝ → ℝ) (h : ℝ → ℂ) (hh : Integrable h)
    (hρb : ∃ B, ∀ x, |ρ x| ≤ B) (hρm : Measurable ρ) (x : ℝ) :
    (mollify ρ h x).im = rconv ρ (fun y => (h y).im) x := by
  obtain ⟨B, hB⟩ := hρb
  have hint : Integrable (fun y : ℝ => h y * (ρ (x - y) : ℂ)) := by
    refine hh.mul_bdd (c := B) ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.comp (hρm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · filter_upwards with y
      simpa using hB (x - y)
  unfold mollify rconv
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  congr 1
  funext y
  simp


/-- Support: the mollified function vanishes at distance more than `r` from the support set of `h`. -/
theorem mollify_eq_zero (ρ : ℝ → ℝ) (r : ℝ) (hρ0 : ∀ t, r < |t| → ρ t = 0) (h : ℝ → ℂ)
    (K : Set ℝ) (hhK : ∀ x ∉ K, h x = 0) (x : ℝ) (hx : ∀ y ∈ K, r < |x - y|) :
    mollify ρ h x = 0 := by
  unfold mollify
  have : (fun y : ℝ => h y * (ρ (x - y) : ℂ)) = fun _ => 0 := by
    funext y
    by_cases hy : y ∈ K
    · rw [hρ0 _ (hx y hy)]; simp
    · rw [hhK y hy]; simp
  rw [this]; simp

/-- The mollification of an integrable function supported in a compact `K` by a compact Gevrey kernel of support
radius `r` is a compact Gevrey function (real and imaginary parts), supported in the `r`-thickening of `K`. -/
theorem mollify_compactGevrey {σ : ℝ} (hσ : 0 ≤ σ) (ρ : ℝ → ℝ) (hρd : ContDiff ℝ ∞ ρ)
    (hρcs : HasCompactSupport ρ) {C : ℝ} (hC : 1 ≤ C) (hb : GevreyBound σ C ρ) (r : ℝ)
    (hρ0 : ∀ t, r < |t| → ρ t = 0) (h : ℝ → ℂ) (hh : Integrable h) (K : Set ℝ) (hK : IsCompact K)
    (hhK : ∀ x ∉ K, h x = 0) (A : Set ℝ)
    (hA : (fun p : ℝ × ℝ => p.1 + p.2) '' (K ×ˢ Set.Icc (-r) r) ⊆ A) :
    CompactGevrey σ (fun x => (mollify ρ h x).re) ∧ CompactGevrey σ (fun x => (mollify ρ h x).im) ∧
      tsupport (mollify ρ h) ⊆ A := by
  set K' : Set ℝ := (fun p : ℝ × ℝ => p.1 + p.2) '' (K ×ˢ Set.Icc (-r) r) with hK'
  have hK'c : IsCompact K' := (hK.prod isCompact_Icc).image (by fun_prop)
  have hzero : ∀ x, x ∉ K' → mollify ρ h x = 0 := by
    intro x hx
    refine mollify_eq_zero ρ r hρ0 h K hhK x (fun y hy => ?_)
    by_contra hle
    rw [not_lt] at hle
    apply hx
    refine ⟨(y, x - y), ⟨hy, ?_⟩, by simp⟩
    rw [abs_le] at hle
    exact ⟨hle.1, hle.2⟩
  have hρm : Measurable ρ := hρd.continuous.measurable
  have hρb : ∃ B, ∀ x, |ρ x| ≤ B := ⟨C ^ 1 * ((Nat.factorial 0 : ℝ) ^ σ), fun x => by
    simpa using hb 0 x⟩
  have hre : (fun x => (mollify ρ h x).re) = rconv ρ (fun y => (h y).re) := by
    funext x; exact re_mollify ρ h hh hρb hρm x
  have him : (fun x => (mollify ρ h x).im) = rconv ρ (fun y => (h y).im) := by
    funext x; exact im_mollify ρ h hh hρb hρm x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hre]; exact isGevrey_rconv _ _ (hh.re) hρd hρcs hC hb
  · exact hasCompactSupport_of_zero_off hK'c (fun x hx => by simp [hzero x hx])
  · rw [him]; exact isGevrey_rconv _ _ (hh.im) hρd hρcs hC hb
  · exact hasCompactSupport_of_zero_off hK'c (fun x hx => by simp [hzero x hx])
  · have hsupp : Function.support (mollify ρ h) ⊆ K' := fun x hx => by
      by_contra hxK
      exact hx (hzero x hxK)
    exact (closure_minimal hsupp hK'c.isClosed).trans hA

end MollifyGevrey

section S3a
/-- Finite weighted coefficient energy gives a genuine element of the weighted Hilbert space. -/
theorem exists_weightedCircle_of_coeffNormSq_ne_top (w : PositiveWeight) (T : ℝ) (c : ℤ → ℂ)
    (hc : coeffNormSq w T c ≠ ⊤) : ∃ x : WeightedCircle w T, (x : ℤ → ℂ) = c := by
  have hsum : Summable (fun n : ℤ => w.toFun (freq T n) * ‖c n‖ ^ 2) := by
    have h := ENNReal.summable_toReal (f := fun n : ℤ => ENNReal.ofReal (w.toFun (freq T n)) *
      (‖c n‖₊ : ℝ≥0∞) ^ 2) hc
    refine h.congr fun n => ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (w.nonneg _)]
    rw [ENNReal.toReal_ofReal (mul_nonneg (w.nonneg _) (by positivity))]
    simp
  have hmem := (NlsGge.Pilot.weightedCoordinates_mem_l2_iff (fun n : ℤ => w.toFun (freq T n))
    (fun n => w.nonneg _) c).2 hsum
  exact ⟨(⟨c, hmem⟩ : NlsGge.Pilot.weightedSubmodule (fun n : ℤ => w.toFun (freq T n))), rfl⟩

theorem mult_bound_continuous (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (χ : ℝ → ℝ) (hχ : CompactGevrey σ χ) (T : ℝ) (hT : 0 < T) (e : ℝ)
    (hχe : tsupport χ ⊆ Set.Ioo e (e + T)) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℝ → ℂ, Continuous f → Function.support f ⊆ Set.Ioo e (e + T) →
      intrinsicEnergy S hS T f ≠ ⊤ →
      intrinsicEnergy S hS T (fun x => (χ x : ℂ) * f x) ≤
        ENNReal.ofReal C * intrinsicEnergy S hS T f := by
  intro S hS
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  have hmain := gaussian_localization_harmonic_lift p b hp hb sc hsc σ hσ₁ hσp
  obtain ⟨hmul, -⟩ := hmain
  obtain ⟨A, hA⟩ := hmul χ hχ T T hT hT ⟨e, hχe⟩ 0 0
  refine ⟨‖A‖ ^ 2, by positivity, fun f hfc hfs hfin => ?_⟩
  have hc : coeffNormSq (convexSobolevWeight hp₀ hsc 0) T (cellFourierCoeff T f) ≠ ⊤ := by
    intro htop
    apply hfin
    unfold intrinsicEnergy cellWeightedNormSq
    have : coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T f) = ⊤ := htop
    rw [this]; simp
  obtain ⟨c, hcf⟩ := exists_weightedCircle_of_coeffNormSq_ne_top _ T _ hc
  have hfield := convexFieldOfCoeffs_eq_cellPeriodicLift hp₀ hb hsc 0 T e hT f hfc hfs c hcf
  have hAc : ∀ n, (A c : ℤ → ℂ) n = cellFourierCoeff T (fun x => (χ x : ℂ) * f x) n := by
    intro n
    rw [hA c n]
    unfold localizedField
    rw [hfield]
    congr 1
    funext x
    by_cases hx : x ∈ tsupport χ
    · rw [add_zero, cellPeriodicLift_eq_of_mem_Ioo T e hT f (hχe hx)]
    · have : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [this]
  have hnorm : ‖A c‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖c‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm c) 2
  have e1 : coeffNormSq (convexSobolevWeight hp₀ hsc 0) T (cellFourierCoeff T (fun x => (χ x : ℂ) * f x)) =
      ENNReal.ofReal (‖A c‖ ^ 2) := by
    rw [← coeffNormSq_eq]
    congr 1
    funext n
    exact (hAc n).symm
  have e2 : coeffNormSq (convexSobolevWeight hp₀ hsc 0) T (cellFourierCoeff T f) =
      ENNReal.ofReal (‖c‖ ^ 2) := by
    rw [← coeffNormSq_eq]
    congr 1
    exact hcf.symm
  unfold intrinsicEnergy cellWeightedNormSq
  change 2 * coeffNormSq (convexSobolevWeight hp₀ hsc 0) T _ ≤
    ENNReal.ofReal (‖A‖ ^ 2) * (2 * coeffNormSq (convexSobolevWeight hp₀ hsc 0) T _)
  rw [e1, e2]
  calc 2 * ENNReal.ofReal (‖A c‖ ^ 2) ≤ 2 * ENNReal.ofReal (‖A‖ ^ 2 * ‖c‖ ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (‖A‖ ^ 2) * (2 * ENNReal.ofReal (‖c‖ ^ 2)) := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring

end S3a

section S3bc

/-- Generic helper: a continuous nonnegative integrable-one kernel (support radius handled separately). -/
structure IsKernel (ρ : ℝ → ℝ) : Prop where
  cont : Continuous ρ
  nonneg : ∀ x, 0 ≤ ρ x
  integral_one : ∫ x, ρ x = 1

theorem IsKernel.integrable {ρ : ℝ → ℝ} (hρ : IsKernel ρ) : Integrable ρ :=
  integrable_of_integral_eq_one hρ.integral_one

theorem coeffNormSq_mono (w : PositiveWeight) (T : ℝ) {c d : ℤ → ℂ} (h : ∀ n, ‖c n‖₊ ≤ ‖d n‖₊) :
    coeffNormSq w T c ≤ coeffNormSq w T d := by
  unfold coeffNormSq
  refine ENNReal.tsum_le_tsum fun n => ?_
  gcongr
  exact_mod_cast h n

/-- Fatou for coefficient sequences converging coefficientwise. -/
theorem coeffNormSq_le_of_tendsto (w : PositiveWeight) (T : ℝ) (c : ℕ → ℤ → ℂ) (d : ℤ → ℂ)
    (hlim : ∀ n, Tendsto (fun k => c k n) atTop (𝓝 (d n))) (B : ℝ≥0∞)
    (hB : ∀ k, coeffNormSq w T (c k) ≤ B) : coeffNormSq w T d ≤ B := by
  unfold coeffNormSq at hB ⊢
  rw [← lintegral_count]
  simp_rw [← lintegral_count] at hB
  have hF : ∀ n : ℤ, Tendsto (fun k => ENNReal.ofReal (w.toFun (freq T n)) * (‖c k n‖₊ : ℝ≥0∞) ^ 2)
      atTop (𝓝 (ENNReal.ofReal (w.toFun (freq T n)) * (‖d n‖₊ : ℝ≥0∞) ^ 2)) := by
    intro n
    have h1 : Tendsto (fun k => ‖c k n‖₊) atTop (𝓝 ‖d n‖₊) :=
      (continuous_nnnorm.tendsto (d n)).comp (hlim n)
    have h2 : Tendsto (fun k => (‖c k n‖₊ : ℝ≥0∞)) atTop (𝓝 (‖d n‖₊ : ℝ≥0∞)) :=
      ENNReal.tendsto_coe.2 h1
    have h3 := (ENNReal.continuous_pow 2).tendsto _ |>.comp h2
    exact ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.ofReal_ne_top))
  calc ∫⁻ n : ℤ, ENNReal.ofReal (w.toFun (freq T n)) * (‖d n‖₊ : ℝ≥0∞) ^ 2 ∂Measure.count
      = ∫⁻ n : ℤ, liminf (fun k => ENNReal.ofReal (w.toFun (freq T n)) * (‖c k n‖₊ : ℝ≥0∞) ^ 2)
          atTop ∂Measure.count := by
        congr 1; funext n; exact (hF n).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ n : ℤ, ENNReal.ofReal (w.toFun (freq T n)) * (‖c k n‖₊ : ℝ≥0∞) ^ 2
          ∂Measure.count) atTop :=
        lintegral_liminf_le (fun k => measurable_of_countable _)
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hB)

theorem cellFourierCoeff_congr_ae (T : ℝ) {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (n : ℤ) :
    cellFourierCoeff T f n = cellFourierCoeff T g n := by
  unfold cellFourierCoeff
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [hx]

theorem intrinsicEnergy_congr_ae (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) {f g : ℝ → ℂ}
    (h : f =ᵐ[volume] g) : intrinsicEnergy S hS T f = intrinsicEnergy S hS T g := by
  unfold intrinsicEnergy cellWeightedNormSq coeffNormSq
  congr 2
  funext n
  rw [cellFourierCoeff_congr_ae T h n]

theorem scaledKernel_eq_zero (ρ : ℝ → ℝ) (hρ0 : ∀ t, 1 < |t| → ρ t = 0) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) (ht : ε < |t|) : scaledKernel ρ ε t = 0 := by
  unfold scaledKernel
  rw [hρ0 (t / ε) (by rw [abs_div, abs_of_pos hε, lt_div_iff₀ hε]; linarith)]
  simp

theorem scaledKernel_isGevrey {σ : ℝ} (hσ : 1 ≤ σ) {ρ : ℝ → ℝ} (hρ : IsGevrey σ ρ) {ε : ℝ}
    (hε : 0 < ε) : IsGevrey σ (scaledKernel ρ ε) := by
  have h1 := (IsGevrey.const (by linarith : 0 ≤ σ) ε⁻¹).mul hσ
    (hρ.comp_affine (by linarith : 0 ≤ σ) ε⁻¹ 0)
  convert h1 using 1
  funext t
  simp [scaledKernel, div_eq_inv_mul]

theorem scaledKernel_cont (ρ : ℝ → ℝ) (hρ : Continuous ρ) (ε : ℝ) : Continuous (scaledKernel ρ ε) := by
  unfold scaledKernel
  exact continuous_const.mul (hρ.comp (continuous_id.div_const ε))

theorem integral_scaledKernel (ρ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ t, scaledKernel ρ ε t = ∫ x, ρ x := by
  unfold scaledKernel
  rw [integral_const_mul, MeasureTheory.Measure.integral_comp_div (fun x : ℝ => ρ x) ε,
    abs_of_pos hε, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]

theorem IsKernel.scaled {ρ : ℝ → ℝ} (hρ : IsKernel ρ) {ε : ℝ} (hε : 0 < ε) :
    IsKernel (scaledKernel ρ ε) where
  cont := scaledKernel_cont ρ hρ.cont ε
  nonneg := fun x => mul_nonneg (inv_nonneg.2 hε.le) (hρ.nonneg _)
  integral_one := by rw [integral_scaledKernel ρ hε, hρ.integral_one]

/-- Fubini for the weighted integral of a mollification. -/
theorem integral_mul_mollify (G : ℝ → ℂ) (hGc : Continuous G) (M : ℝ) (hGM : ∀ x, ‖G x‖ ≤ M)
    (ρ : ℝ → ℝ) (hρ : Integrable ρ) (h : ℝ → ℂ) (hh : Integrable h) :
    ∫ x, G x * mollify ρ h x = ∫ y, h y * ∫ x, G x * (ρ (x - y) : ℂ) := by
  have hint : Integrable (fun p : ℝ × ℝ => h p.2 * (ρ (p.1 - p.2) : ℂ) * G p.1)
      (volume.prod volume) := by
    let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip
    have h1 := Integrable.convolution_integrand L hh hρ
    have h2 : (fun p : ℝ × ℝ => h p.2 * (ρ (p.1 - p.2) : ℂ)) =
        fun p : ℝ × ℝ => L (h p.2) (ρ (p.1 - p.2)) := by
      funext p
      simp [L, mul_comm]
    have h3 : Integrable (fun p : ℝ × ℝ => h p.2 * (ρ (p.1 - p.2) : ℂ)) (volume.prod volume) := by
      rw [h2]; exact h1
    refine h3.mul_bdd (c := M) ?_ ?_
    · exact (hGc.comp continuous_fst).aestronglyMeasurable
    · filter_upwards with p
      exact hGM _
  calc ∫ x, G x * mollify ρ h x
      = ∫ x, ∫ y, h y * (ρ (x - y) : ℂ) * G x := by
        congr 1; funext x
        unfold mollify
        rw [integral_mul_const, mul_comm]
    _ = ∫ y, ∫ x, h y * (ρ (x - y) : ℂ) * G x := integral_integral_swap hint
    _ = ∫ y, h y * ∫ x, G x * (ρ (x - y) : ℂ) := by
        congr 1; funext y
        rw [← integral_const_mul]
        congr 1; funext x; ring

end S3bc

section S3bc2

theorem inner_tendsto (ρ : ℝ → ℝ) (hρ : IsKernel ρ) (hρ0 : ∀ t, 1 < |t| → ρ t = 0) (G : ℝ → ℂ)
    (hG : Continuous G) (hGc : HasCompactSupport G) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hεlim : Tendsto ε atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun k => ∫ x, G x * (scaledKernel ρ (ε k) (x - y) : ℂ)) atTop (𝓝 (G y)) := by
  have hφ : ∀ t : ℝ, 0 ≤ ρ (-t) := fun t => hρ.nonneg _
  have h'φ : ∫ t : ℝ, ρ (-t) = 1 := by
    rw [integral_neg_eq_self (fun t => ρ t) volume]; exact hρ.integral_one
  have hdecay : Tendsto (fun x : ℝ => ‖x‖ ^ Module.finrank ℝ ℝ * ρ (-x)) (Bornology.cobounded ℝ) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cobounded_le_norm 2] with x hx
    rw [hρ0 (-x) (by rw [abs_neg]; simpa [Real.norm_eq_abs] using lt_of_lt_of_le one_lt_two hx)]
    simp
  have hpeak := tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure ℝ))
    (φ := fun t => ρ (-t)) hφ h'φ hdecay (g := G) (x₀ := y)
    (hG.integrable_of_hasCompactSupport hGc) hG.continuousAt
  have hc : Tendsto (fun k => (ε k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hεlim, Eventually.of_forall hε⟩)
  refine (hpeak.comp hc).congr fun k => ?_
  simp only [Function.comp, Module.finrank_self, pow_one, smul_eq_mul]
  congr 1
  funext x
  rw [Complex.real_smul, mul_comm]
  unfold scaledKernel
  have : -((ε k)⁻¹ * (y - x)) = (x - y) / ε k := by field_simp; ring
  rw [this]

theorem coeff_mul_mollify_tendsto (T : ℝ) (χ : ℝ → ℝ) (hχc : Continuous χ) (hχcs : HasCompactSupport χ)
    (ρ : ℝ → ℝ) (hρ : IsKernel ρ) (hρ0 : ∀ t, 1 < |t| → ρ t = 0) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (hεlim : Tendsto ε atTop (𝓝 0)) (h : ℝ → ℂ) (hh : Integrable h) (n : ℤ) :
    Tendsto (fun k => cellFourierCoeff T (fun x => (χ x : ℂ) * mollify (scaledKernel ρ (ε k)) h x) n)
      atTop (𝓝 (cellFourierCoeff T (fun x => (χ x : ℂ) * h x) n)) := by
  set G : ℝ → ℂ := fun x => (χ x : ℂ) * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ))) with hGdef
  have hG : Continuous G := by
    have : Continuous (fun x : ℝ => (χ x : ℂ)) := Complex.continuous_ofReal.comp hχc
    exact this.mul (by fun_prop)
  have hGcs : HasCompactSupport G := by
    have h1 : HasCompactSupport (fun x : ℝ => (χ x : ℂ)) := hχcs.comp_left Complex.ofReal_zero
    exact h1.mul_right
  obtain ⟨M, hM⟩ := hGcs.exists_bound_of_continuous hG
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hI : ∀ k, ∫ x, G x * mollify (scaledKernel ρ (ε k)) h x =
      ∫ y, h y * ∫ x, G x * (scaledKernel ρ (ε k) (x - y) : ℂ) := fun k =>
    integral_mul_mollify G hG M hM _ (hρ.scaled (hε k)).integrable h hh
  have hlim : Tendsto (fun k => ∫ y, h y * ∫ x, G x * (scaledKernel ρ (ε k) (x - y) : ℂ))
      atTop (𝓝 (∫ y, h y * G y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖h y‖ * M) (fun k => ?_)
      (hh.norm.mul_const M) (fun k => ?_) ?_
    · refine hh.1.mul ?_
      have hcont : Continuous (fun p : ℝ × ℝ => G p.2 * (scaledKernel ρ (ε k) (p.2 - p.1) : ℂ)) := by
        have := scaledKernel_cont ρ hρ.cont (ε k)
        exact (hG.comp continuous_snd).mul
          (Complex.continuous_ofReal.comp (this.comp (continuous_snd.sub continuous_fst)))
      exact (hcont.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hk := hρ.scaled (hε k)
      have hint : Integrable (fun x : ℝ => M * scaledKernel ρ (ε k) (x - y)) :=
        (hk.integrable.comp_sub_right y).const_mul M
      calc ‖∫ x, G x * (scaledKernel ρ (ε k) (x - y) : ℂ)‖
          ≤ ∫ x, M * scaledKernel ρ (ε k) (x - y) := by
            refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun x => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk.nonneg _)]
            exact mul_le_mul_of_nonneg_right (hM x) (hk.nonneg _)
        _ = M := by
            rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => scaledKernel ρ (ε k) x) y,
              hk.integral_one, mul_one]
    · filter_upwards with y
      exact ((inner_tendsto ρ hρ hρ0 G hG hGcs ε hε hεlim y).const_mul (h y))
  have hconv : ∀ (f : ℝ → ℂ),
      cellFourierCoeff T (fun x => (χ x : ℂ) * f x) n =
        ((Real.sqrt T : ℝ) : ℂ)⁻¹ * ∫ x, G x * f x := by
    intro f
    unfold cellFourierCoeff
    congr 1
    congr 1
    funext x
    simp only [hGdef]
    ring
  simp_rw [hconv, hI]
  have hI2 : ∫ x, G x * h x = ∫ y, h y * G y := by
    congr 1; funext y; ring
  rw [hI2]
  exact hlim.const_mul _

end S3bc2

section S3main

/-- A real-and-imaginary-part continuous complex function is continuous. -/
theorem continuous_of_re_im {f : ℝ → ℂ} (hre : Continuous fun x => (f x).re)
    (him : Continuous fun x => (f x).im) : Continuous f := by
  have : f = fun x => ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I := by
    funext x; exact (Complex.re_add_im (f x)).symm
  rw [this]
  exact (Complex.continuous_ofReal.comp hre).add ((Complex.continuous_ofReal.comp him).mul continuous_const)

/-- Mollification by a normalized nonnegative kernel does not increase the intrinsic energy. -/
theorem mollify_energy_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) (ρ : ℝ → ℝ) (hρ : IsKernel ρ)
    (h : ℝ → ℂ) (hh : Integrable h) :
    intrinsicEnergy S hS T (mollify ρ h) ≤ intrinsicEnergy S hS T h := by
  unfold intrinsicEnergy cellWeightedNormSq
  gcongr
  apply coeffNormSq_mono
  intro n
  rw [cellFourierCoeff_mollify T ρ hρ.integrable h hh n, nnnorm_mul]
  have h1 : ‖kernelFourier ρ (freq T n)‖₊ ≤ 1 := by
    have := norm_kernelFourier_le ρ hρ.nonneg hρ.integral_one (freq T n)
    exact_mod_cast this
  exact mul_le_of_le_one_left zero_le h1

/-- S3: ST-07 multiplication bound extended from continuous cell-supported fields to all of `H_{S,K}`:
`E_T(χ h) ≤ C E_T(h)` for `h` integrable, a.e. supported in a compact `K ⊆ (e, e+T)`, of finite energy. -/
theorem mult_bound (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (χ : ℝ → ℝ) (hχ : CompactGevrey σ χ) (T : ℝ) (hT : 0 < T) (e : ℝ)
    (hχe : tsupport χ ⊆ Set.Ioo e (e + T)) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioo e (e + T) →
      ∀ h : ℝ → ℂ, Integrable h → (∀ᵐ x : ℝ, x ∉ K → h x = 0) →
      intrinsicEnergy S hS T h ≠ ⊤ →
      intrinsicEnergy S hS T (fun x => (χ x : ℂ) * h x) ≤
        ENNReal.ofReal C * intrinsicEnergy S hS T h := by
  intro S hS
  obtain ⟨C, hC0, hCb⟩ := mult_bound_continuous p b hp hb sc hsc σ hσ₁ hσp χ hχ T hT e hχe
  refine ⟨C, hC0, fun K hK hKU h hh hz hfin => ?_⟩
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  -- replace `h` by its pointwise-supported representative
  set h' : ℝ → ℂ := K.indicator h with hh'def
  have hae : h' =ᵐ[volume] h := by
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ K
    · simp [hh'def, hxK]
    · simp [hh'def, hxK, hx hxK]
  have hh' : Integrable h' := hh.indicator hK.measurableSet
  have hz' : ∀ x, x ∉ K → h' x = 0 := fun x hx => by simp [hh'def, hx]
  have hae2 : (fun x => (χ x : ℂ) * h' x) =ᵐ[volume] (fun x => (χ x : ℂ) * h x) := by
    filter_upwards [hae] with x hx
    simp [hx]
  rw [← intrinsicEnergy_congr_ae S hS T hae, ← intrinsicEnergy_congr_ae S hS T hae2]
  rw [← intrinsicEnergy_congr_ae S hS T hae] at hfin
  -- mollifier
  obtain ⟨ρ, hρd, hρcs, hρts, hρnn, hρ1, Cρ, hCρ1, hbρ⟩ :=
    (NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs.2 σ hσ₁).2 (-1) 1 (by norm_num)
  have hρ0 : ∀ t, 1 < |t| → ρ t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hρts hmem
    rw [Set.mem_Ioo] at this
    rw [lt_abs] at ht
    rcases ht with ht | ht <;> linarith [this.1, this.2]
  have hker : IsKernel ρ := ⟨hρd.continuous, hρnn, hρ1⟩
  have hρG : IsGevrey σ ρ := ⟨hρd, Cρ, hCρ1, hbρ⟩
  obtain ⟨r, hr, hth⟩ := hK.exists_cthickening_subset_open isOpen_Ioo hKU
  set ε : ℕ → ℝ := fun k => r / ((k : ℝ) + 1) with hεdef
  have hε : ∀ k, 0 < ε k := fun k => by positivity
  have hεr : ∀ k, ε k ≤ r := fun k => by
    rw [hεdef]
    exact div_le_self hr.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp [hεdef, Function.comp]
  -- the mollified fields are continuous, supported strictly inside the cell
  have hfk : ∀ k, Continuous (mollify (scaledKernel ρ (ε k)) h') ∧
      Function.support (mollify (scaledKernel ρ (ε k)) h') ⊆ Set.Ioo e (e + T) := by
    intro k
    have hGk := scaledKernel_isGevrey hσ₁.le hρG (hε k)
    obtain ⟨hd, Ck, hCk1, hbk⟩ := hGk
    have hcs : HasCompactSupport (scaledKernel ρ (ε k)) :=
      hasCompactSupport_of_zero_off (K := Set.Icc (-(ε k)) (ε k)) isCompact_Icc (fun t ht => by
        apply scaledKernel_eq_zero ρ hρ0 (hε k)
        by_contra hle
        rw [not_lt, abs_le] at hle
        exact ht ⟨hle.1, hle.2⟩)
    obtain ⟨hre, him, hts⟩ := mollify_compactGevrey hσ0 (scaledKernel ρ (ε k)) hd hcs hCk1 hbk (ε k)
      (fun t ht => scaledKernel_eq_zero ρ hρ0 (hε k) t ht) h' hh' K hK hz' (Set.Ioo e (e + T))
      (by
        rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        apply hth
        refine Metric.mem_cthickening_of_dist_le (x + t) x r K hx ?_
        rw [Real.dist_eq, add_sub_cancel_left]
        exact (abs_le.2 ⟨ht.1, ht.2⟩).trans (hεr k))
    exact ⟨continuous_of_re_im hre.1.1.continuous him.1.1.continuous,
      subset_tsupport _ |>.trans hts⟩
  have hEk : ∀ k, intrinsicEnergy S hS T (mollify (scaledKernel ρ (ε k)) h') ≤
      intrinsicEnergy S hS T h' := fun k =>
    mollify_energy_le S hS T _ (hker.scaled (hε k)) h' hh'
  -- coefficient energies of the multiplied mollifications are bounded uniformly
  have hB : ∀ k, coeffNormSq (sobolevWeight S hS 0) T
      (cellFourierCoeff T (fun x => (χ x : ℂ) * mollify (scaledKernel ρ (ε k)) h' x)) ≤
        ENNReal.ofReal C * coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T h') := by
    intro k
    have h1 := hCb _ (hfk k).1 (hfk k).2 (ne_top_of_le_ne_top hfin (hEk k))
    have h2 := h1.trans (mul_le_mul' le_rfl (hEk k))
    unfold intrinsicEnergy cellWeightedNormSq at h2
    have h3 : 2 * coeffNormSq (sobolevWeight S hS 0) T
        (cellFourierCoeff T (fun x => (χ x : ℂ) * mollify (scaledKernel ρ (ε k)) h' x)) ≤
        2 * (ENNReal.ofReal C * coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T h')) := by
      calc _ ≤ _ := h2
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h3
  have hFat := coeffNormSq_le_of_tendsto (sobolevWeight S hS 0) T
    (fun k => cellFourierCoeff T (fun x => (χ x : ℂ) * mollify (scaledKernel ρ (ε k)) h' x))
    (cellFourierCoeff T (fun x => (χ x : ℂ) * h' x))
    (fun n => coeff_mul_mollify_tendsto T χ hχ.1.1.continuous hχ.2 ρ hker hρ0 ε hε hεlim h' hh' n)
    _ hB
  unfold intrinsicEnergy cellWeightedNormSq
  calc 2 * coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T (fun x => (χ x : ℂ) * h' x))
      ≤ 2 * (ENNReal.ofReal C * coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T h')) :=
        mul_le_mul' le_rfl hFat
    _ = _ := by ring

end S3main

section S4a

/-- "One bounded interval or a finite union with disjoint closures" (verbatim from `definitions.lean`). -/
def IsFiniteIntervalUnion (A : Set ℝ) : Prop :=
  ∃ (n : ℕ) (a c : Fin n → ℝ), (∀ i, a i < c i) ∧
    (∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (c i)) (Set.Icc (a j) (c j))) ∧
    A = ⋃ i, Set.Ioo (a i) (c i)

/-- `H_{S,A}` (verbatim from `definitions.lean`). -/
def SupportedCM (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (A : Set ℝ) (T : ℝ) (h : ℝ → ℂ) : Prop :=
  Integrable h ∧ (∀ᵐ x : ℝ, x ∉ closure A → h x = 0) ∧ intrinsicEnergy S hS T h < ⊤

/-- The Gevrey core (verbatim from `definitions.lean`). -/
def GevreyCoreFn (σ : ℝ) (A : Set ℝ) (φ : ℝ → ℂ) : Prop :=
  CompactGevrey σ (fun x => (φ x).re) ∧ CompactGevrey σ (fun x => (φ x).im) ∧ tsupport φ ⊆ A

/-- Approximability of `g` by the Gevrey core in the intrinsic energy (helper predicate for the proof). -/
def ApproxProp (σ : ℝ) (A : Set ℝ) (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ φ : ℝ → ℂ, GevreyCoreFn σ A φ ∧
    intrinsicEnergy S hS T (fun x => g x - φ x) < ENNReal.ofReal ε

theorem cellFourierCoeff_add (T : ℝ) {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (n : ℤ) :
    cellFourierCoeff T (fun x => f x + g x) n = cellFourierCoeff T f n + cellFourierCoeff T g n := by
  unfold cellFourierCoeff
  have hb : ∀ k : ℝ → ℂ, Integrable k →
      Integrable (fun x : ℝ => k x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))) := by
    intro k hk
    refine hk.mul_bdd (c := 1) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · filter_upwards with x
      rw [Complex.norm_exp]
      simp
  simp only [add_mul]
  rw [integral_add (hb f hf) (hb g hg), mul_add]

theorem cellFourierCoeff_neg (T : ℝ) (f : ℝ → ℂ) (n : ℤ) :
    cellFourierCoeff T (fun x => -f x) n = -cellFourierCoeff T f n := by
  unfold cellFourierCoeff
  simp [neg_mul, integral_neg]

theorem nnnorm_add_sq_le (a b : ℂ) :
    (‖a + b‖₊ : ℝ≥0∞) ^ 2 ≤ 2 * (‖a‖₊ : ℝ≥0∞) ^ 2 + 2 * (‖b‖₊ : ℝ≥0∞) ^ 2 := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * ‖a‖₊ ^ 2 + 2 * ‖b‖₊ ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have := norm_add_le a b
    nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]
  calc (‖a + b‖₊ : ℝ≥0∞) ^ 2 = ((‖a + b‖₊ ^ 2 : NNReal) : ℝ≥0∞) := by norm_cast
    _ ≤ ((2 * ‖a‖₊ ^ 2 + 2 * ‖b‖₊ ^ 2 : NNReal) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h
    _ = 2 * (‖a‖₊ : ℝ≥0∞) ^ 2 + 2 * (‖b‖₊ : ℝ≥0∞) ^ 2 := by norm_cast

theorem E_add_le (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) {f g : ℝ → ℂ} (hf : Integrable f)
    (hg : Integrable g) :
    intrinsicEnergy S hS T (fun x => f x + g x) ≤
      2 * intrinsicEnergy S hS T f + 2 * intrinsicEnergy S hS T g := by
  unfold intrinsicEnergy cellWeightedNormSq coeffNormSq
  have hterm : ∀ n : ℤ, ENNReal.ofReal ((sobolevWeight S hS 0).toFun (freq T n)) *
      (‖cellFourierCoeff T (fun x => f x + g x) n‖₊ : ℝ≥0∞) ^ 2 ≤
      2 * (ENNReal.ofReal ((sobolevWeight S hS 0).toFun (freq T n)) *
        (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2) +
      2 * (ENNReal.ofReal ((sobolevWeight S hS 0).toFun (freq T n)) *
        (‖cellFourierCoeff T g n‖₊ : ℝ≥0∞) ^ 2) := by
    intro n
    rw [cellFourierCoeff_add T hf hg n]
    calc _ ≤ ENNReal.ofReal ((sobolevWeight S hS 0).toFun (freq T n)) *
          (2 * (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2 + 2 * (‖cellFourierCoeff T g n‖₊ : ℝ≥0∞) ^ 2) := by
          gcongr
          exact nnnorm_add_sq_le _ _
      _ = _ := by ring
  calc 2 * ∑' n : ℤ, ENNReal.ofReal ((sobolevWeight S hS 0).toFun (freq T n)) *
        (‖cellFourierCoeff T (fun x => f x + g x) n‖₊ : ℝ≥0∞) ^ 2
      ≤ 2 * ∑' n : ℤ, (2 * (ENNReal.ofReal ((sobolevWeight S hS 0).toFun (freq T n)) *
        (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2) +
      2 * (ENNReal.ofReal ((sobolevWeight S hS 0).toFun (freq T n)) *
        (‖cellFourierCoeff T g n‖₊ : ℝ≥0∞) ^ 2)) := by
        gcongr with n
        exact hterm n
    _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring

theorem E_neg (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) (f : ℝ → ℂ) :
    intrinsicEnergy S hS T (fun x => -f x) = intrinsicEnergy S hS T f := by
  unfold intrinsicEnergy cellWeightedNormSq coeffNormSq
  congr 2
  funext n
  rw [cellFourierCoeff_neg, nnnorm_neg]

theorem E_zero (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) :
    intrinsicEnergy S hS T (fun _ => 0) = 0 := by
  simp [intrinsicEnergy, cellWeightedNormSq, coeffNormSq, cellFourierCoeff]

theorem two_add_lt {a b : ℝ≥0∞} {ε : ℝ} (ha : a < ENNReal.ofReal (ε / 4))
    (hb : b < ENNReal.ofReal (ε / 4)) (hε : 0 < ε) : 2 * a + 2 * b < ENNReal.ofReal ε := by
  have hq : 0 ≤ ε / 4 := by positivity
  calc 2 * a + 2 * b = (a + a) + (b + b) := by rw [two_mul, two_mul]
    _ < (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) +
        (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) :=
      ENNReal.add_lt_add (ENNReal.add_lt_add ha ha) (ENNReal.add_lt_add hb hb)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

theorem core_integrable {σ : ℝ} {A : Set ℝ} {φ : ℝ → ℂ} (hφ : GevreyCoreFn σ A φ) : Integrable φ := by
  obtain ⟨⟨⟨hre, _⟩, hrecs⟩, ⟨⟨him, _⟩, himcs⟩, _⟩ := hφ
  have hc : Continuous φ := continuous_of_re_im hre.continuous him.continuous
  have hsub : tsupport φ ⊆ tsupport (fun x => (φ x).re) ∪ tsupport (fun x => (φ x).im) := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _ |>.union (isClosed_tsupport _))
    by_contra hxn
    rw [Set.mem_union, not_or] at hxn
    apply hx
    have h1 : (φ x).re = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => (φ x).re) hxn.1
    have h2 : (φ x).im = 0 := image_eq_zero_of_notMem_tsupport (f := fun x => (φ x).im) hxn.2
    exact Complex.ext (by simpa using h1) (by simpa using h2)
  have hcs : HasCompactSupport φ :=
    IsCompact.of_isClosed_subset (hrecs.union himcs) (isClosed_tsupport _) hsub
  exact hc.integrable_of_hasCompactSupport hcs

theorem core_zero {σ : ℝ} (hσ : 0 ≤ σ) (A : Set ℝ) : GevreyCoreFn σ A (fun _ => 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simpa using IsGevrey.const hσ 0
  · simp only [Complex.zero_re]
    exact HasCompactSupport.zero
  · simpa using IsGevrey.const hσ 0
  · simp only [Complex.zero_im]
    exact HasCompactSupport.zero
  · simp

theorem core_add {σ : ℝ} (hσ : 0 ≤ σ) {A : Set ℝ} {φ ψ : ℝ → ℂ} (hφ : GevreyCoreFn σ A φ)
    (hψ : GevreyCoreFn σ A ψ) : GevreyCoreFn σ A (fun x => φ x + ψ x) := by
  obtain ⟨⟨h1, c1⟩, ⟨h2, c2⟩, h3⟩ := hφ
  obtain ⟨⟨k1, d1⟩, ⟨k2, d2⟩, k3⟩ := hψ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simpa using IsGevrey.add hσ h1 k1
  · simp only [Complex.add_re]
    exact c1.add d1
  · simpa using IsGevrey.add hσ h2 k2
  · simp only [Complex.add_im]
    exact c2.add d2
  · exact (tsupport_add φ ψ).trans (Set.union_subset h3 k3)

theorem approx_congr_ae {σ : ℝ} {A : Set ℝ} {S : ℝ → ℝ} {hS : ∀ r, 0 < S r} {T : ℝ} {g g' : ℝ → ℂ}
    (hae : g =ᵐ[volume] g') (hg : ApproxProp σ A S hS T g) : ApproxProp σ A S hS T g' := by
  intro ε hε
  obtain ⟨φ, hφ, hE⟩ := hg ε hε
  refine ⟨φ, hφ, ?_⟩
  have : (fun x => g x - φ x) =ᵐ[volume] (fun x => g' x - φ x) := by
    filter_upwards [hae] with x hx
    simp [hx]
  rwa [← intrinsicEnergy_congr_ae S hS T this]

theorem approx_zero {σ : ℝ} (hσ : 0 ≤ σ) (A : Set ℝ) (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) :
    ApproxProp σ A S hS T (fun _ => 0) := by
  intro ε hε
  refine ⟨fun _ => 0, core_zero hσ A, ?_⟩
  simp only [sub_zero]
  rw [E_zero]
  exact ENNReal.ofReal_pos.2 hε

theorem approx_add {σ : ℝ} (hσ : 0 ≤ σ) {A : Set ℝ} {S : ℝ → ℝ} {hS : ∀ r, 0 < S r} {T : ℝ}
    {g g' : ℝ → ℂ} (hg : Integrable g) (hg' : Integrable g')
    (ha : ApproxProp σ A S hS T g) (ha' : ApproxProp σ A S hS T g') :
    ApproxProp σ A S hS T (fun x => g x + g' x) := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨φ, hφ, hE⟩ := ha (ε / 4) hε4
  obtain ⟨φ', hφ', hE'⟩ := ha' (ε / 4) hε4
  refine ⟨fun x => φ x + φ' x, core_add hσ hφ hφ', ?_⟩
  have heq : (fun x => (g x + g' x) - (φ x + φ' x)) = fun x => (g x - φ x) + (g' x - φ' x) := by
    funext x; ring
  rw [heq]
  exact (E_add_le S hS T (hg.sub (core_integrable hφ)) (hg'.sub (core_integrable hφ'))).trans_lt
    (two_add_lt hE hE' hε)

theorem approx_finset_sum {σ : ℝ} (hσ : 0 ≤ σ) {A : Set ℝ} {S : ℝ → ℝ} {hS : ∀ r, 0 < S r} {T : ℝ}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (G : ι → ℝ → ℂ)
    (hint : ∀ i ∈ s, Integrable (G i)) (happ : ∀ i ∈ s, ApproxProp σ A S hS T (G i)) :
    ApproxProp σ A S hS T (fun x => ∑ i ∈ s, G i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using approx_zero hσ A S hS T
  | insert a s ha ih =>
    have h1 : ApproxProp σ A S hS T (fun x => ∑ i ∈ s, G i x) :=
      ih (fun i hi => hint i (Finset.mem_insert_of_mem hi))
        (fun i hi => happ i (Finset.mem_insert_of_mem hi))
    have h2 : Integrable (fun x => ∑ i ∈ s, G i x) :=
      integrable_finsetSum _ (fun i hi => hint i (Finset.mem_insert_of_mem hi))
    have h3 := approx_add hσ (hint a (Finset.mem_insert_self a s)) h2
      (happ a (Finset.mem_insert_self a s)) h1
    convert h3 using 3
    rw [Finset.sum_insert ha]

end S4a

section S4b

/-- A normalized Gevrey mollifier of support radius `ε` applied to an integrable function supported in `K`
whose `ε`-thickening lies in `A` is a member of the Gevrey core. -/
theorem mollify_core {σ : ℝ} (hσ₁ : 1 < σ) {ρ : ℝ → ℝ} (hρG : IsGevrey σ ρ)
    (hρ0 : ∀ t, 1 < |t| → ρ t = 0) {ε : ℝ} (hε : 0 < ε) (h : ℝ → ℂ) (hh : Integrable h)
    (K : Set ℝ) (hK : IsCompact K) (hz : ∀ x, x ∉ K → h x = 0) (A : Set ℝ)
    (hA : ∀ x ∈ K, ∀ t : ℝ, |t| ≤ ε → x + t ∈ A) :
    GevreyCoreFn σ A (mollify (scaledKernel ρ ε) h) := by
  obtain ⟨hd, Ck, hCk1, hbk⟩ := scaledKernel_isGevrey hσ₁.le hρG hε
  have hcs : HasCompactSupport (scaledKernel ρ ε) :=
    hasCompactSupport_of_zero_off (K := Set.Icc (-ε) ε) isCompact_Icc (fun t ht => by
      apply scaledKernel_eq_zero ρ hρ0 hε
      by_contra hle
      rw [not_lt, abs_le] at hle
      exact ht ⟨hle.1, hle.2⟩)
  exact mollify_compactGevrey (by linarith) (scaledKernel ρ ε) hd hcs hCk1 hbk ε
    (fun t ht => scaledKernel_eq_zero ρ hρ0 hε t ht) h hh K hK hz A
    (by
      rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact hA x hx t (abs_le.2 ⟨ht.1, ht.2⟩))

/-- The Gevrey mollifier of the compact-Gevrey cutoff API, in the form used throughout. -/
theorem exists_gevrey_mollifier {σ : ℝ} (hσ₁ : 1 < σ) :
    ∃ ρ : ℝ → ℝ, IsGevrey σ ρ ∧ (∀ t, 1 < |t| → ρ t = 0) ∧ IsKernel ρ := by
  obtain ⟨ρ, hρd, hρcs, hρts, hρnn, hρ1, Cρ, hCρ1, hbρ⟩ :=
    (NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs.2 σ hσ₁).2 (-1) 1 (by norm_num)
  refine ⟨ρ, ⟨hρd, Cρ, hCρ1, hbρ⟩, ?_, ⟨hρd.continuous, hρnn, hρ1⟩⟩
  intro t ht
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := hρts hmem
  rw [Set.mem_Ioo] at this
  rw [lt_abs] at ht
  rcases ht with ht | ht <;> linarith [this.1, this.2]

/-- Translation then mollification: a finite-energy integrable function supported in a compact `K` which can be
translated by small positive multiples of `v` into the open set `A` is approximable by the Gevrey core. -/
theorem approx_translatable {σ : ℝ} (hσ₁ : 1 < σ) {A : Set ℝ} (hA : IsOpen A) (S : ℝ → ℝ)
    (hS : ∀ r, 0 < S r) (T : ℝ) (g : ℝ → ℂ) (hg : Integrable g)
    (hfin : intrinsicEnergy S hS T g ≠ ⊤) (K : Set ℝ) (hK : IsCompact K)
    (hgK : ∀ᵐ x : ℝ, x ∉ K → g x = 0) (v η : ℝ) (hη : 0 < η)
    (hKA : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t ≤ η → x + t * v ∈ A) :
    ApproxProp σ A S hS T g := by
  set g0 : ℝ → ℂ := K.indicator g with hg0def
  have hae : g0 =ᵐ[volume] g := by
    filter_upwards [hgK] with x hx
    by_cases hxK : x ∈ K
    · simp [hg0def, hxK]
    · simp [hg0def, hxK, hx hxK]
  have hg0 : Integrable g0 := hg.indicator hK.measurableSet
  have hz0 : ∀ x, x ∉ K → g0 x = 0 := fun x hx => by simp [hg0def, hx]
  have hfin0 : intrinsicEnergy S hS T g0 ≠ ⊤ := by
    rwa [intrinsicEnergy_congr_ae S hS T hae]
  refine approx_congr_ae hae ?_
  clear_value g0
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 hε4
  obtain ⟨ρ, hρG, hρ0, hker⟩ := exists_gevrey_mollifier hσ₁
  -- translation parameters
  set δ : ℕ → ℝ := fun k => η / ((k : ℝ) + 1) * v with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := ((tendsto_const_div_atTop_nhds_zero_nat η).comp (tendsto_add_atTop_nat 1)).mul_const v
    rw [zero_mul] at h1
    refine h1.congr fun k => ?_
    simp [hδdef, Function.comp]
  have htr := translate_energy_tendsto S hS T g0 hg0 hfin0 δ hδ
  obtain ⟨k, hk⟩ := ((tendsto_order.1 htr).2 _ hpos).exists
  -- the translate
  set gk : ℝ → ℂ := fun x => g0 (x - δ k) with hgkdef
  have hgk : Integrable gk := hg0.comp_sub_right (δ k)
  have hkfin : intrinsicEnergy S hS T gk ≠ ⊤ := by
    have heq : gk = fun x => (gk x - g0 x) + g0 x := by funext x; ring
    have h1 := E_add_le S hS T (f := fun x => gk x - g0 x) (g := g0) (hgk.sub hg0) hg0
    have h2 : intrinsicEnergy S hS T gk ≤ 2 * intrinsicEnergy S hS T (fun x => gk x - g0 x) +
        2 * intrinsicEnergy S hS T g0 := by
      conv_lhs => rw [heq]
      exact h1
    refine ne_top_of_le_ne_top ?_ h2
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) (hk.trans ENNReal.ofReal_lt_top).ne,
      ENNReal.mul_ne_top (by norm_num) hfin0⟩
  set Kk : Set ℝ := (fun x => x + δ k) '' K with hKkdef
  have hKk : IsCompact Kk := hK.image (continuous_id.add continuous_const)
  have hηk : 0 < η / ((k : ℝ) + 1) := by positivity
  have hηk2 : η / ((k : ℝ) + 1) ≤ η := div_le_self hη.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hKkA : Kk ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKA x hx _ hηk hηk2
  have hgkK : ∀ x, x ∉ Kk → gk x = 0 := fun x hx =>
    hz0 _ (fun hmem => hx ⟨x - δ k, hmem, by simp⟩)
  obtain ⟨r, hr, hth⟩ := hKk.exists_cthickening_subset_open hA hKkA
  set ε' : ℕ → ℝ := fun m => r / ((m : ℝ) + 1) with hε'def
  have hε' : ∀ m, 0 < ε' m := fun m => by positivity
  have hε'r : ∀ m, ε' m ≤ r := fun m => by
    rw [hε'def]
    exact div_le_self hr.le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hε'lim : Tendsto ε' atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun m => ?_
    simp [hε'def, Function.comp]
  have hmol := mollify_energy_tendsto S hS T gk hgk hkfin ρ hker.integrable hker.nonneg
    hker.integral_one ε' hε' hε'lim
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hmol).2 _ hpos).exists
  have hcore : GevreyCoreFn σ A (mollify (scaledKernel ρ (ε' m)) gk) :=
    mollify_core hσ₁ hρG hρ0 (hε' m) gk hgk Kk hKk hgkK A (by
      intro x hx t ht
      apply hth
      refine Metric.mem_cthickening_of_dist_le (x + t) x r Kk hx ?_
      rw [Real.dist_eq, add_sub_cancel_left]
      exact ht.trans (hε'r m))
  refine ⟨mollify (scaledKernel ρ (ε' m)) gk, hcore, ?_⟩
  have heq : (fun x => g0 x - mollify (scaledKernel ρ (ε' m)) gk x) =
      fun x => -((mollify (scaledKernel ρ (ε' m)) gk x - gk x) + (gk x - g0 x)) := by
    funext x; ring
  rw [heq, E_neg]
  have hmint : Integrable (mollify (scaledKernel ρ (ε' m)) gk) :=
    integrable_mollify _ (hker.scaled (hε' m)).integrable gk hgk
  exact (E_add_le S hS T (hmint.sub hgk) (hgk.sub hg0)).trans_lt (two_add_lt hm hk hε)

end S4b

section S4c

/-- Cutoff pair for one interval: `ζ = 1` on `[a,c]` with support in the open `U`; `χ = 1` on the left half
(thickened) with support away from the right end. -/
theorem exists_cutoffs {σ : ℝ} (hσ₁ : 1 < σ) (a c : ℝ) (hac : a < c) (U : Set ℝ) (hU : IsOpen U)
    (hIU : Set.Icc a c ⊆ U) :
    ∃ ζ χ : ℝ → ℝ, CompactGevrey σ ζ ∧ CompactGevrey σ χ ∧ (∀ x ∈ Set.Icc a c, ζ x = 1) ∧
      tsupport ζ ⊆ U ∧ tsupport χ ⊆ Set.Ioo (a - (c - a)) (c - (c - a) / 4) ∧
      (∀ x ∈ Set.Icc (a - (c - a) / 2) ((a + c) / 2), χ x = 1) := by
  have hcut := (NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs.2 σ hσ₁).1
  obtain ⟨ζ, hζd, hζcs, hζts, -, hζ1, Cζ, hCζ, hbζ⟩ := hcut (Set.Icc a c) U (Metric.isBounded_Icc a c)
    (by rw [isClosed_Icc.closure_eq, hU.interior_eq]; exact hIU)
  have hd : 0 < c - a := by linarith
  obtain ⟨χ, hχd, hχcs, hχts, -, hχ1, Cχ, hCχ, hbχ⟩ := hcut (Set.Icc (a - (c - a) / 2) ((a + c) / 2))
    (Set.Ioo (a - (c - a)) (c - (c - a) / 4)) (Metric.isBounded_Icc _ _)
    (by
      rw [isClosed_Icc.closure_eq, isOpen_Ioo.interior_eq]
      intro x hx
      constructor <;> linarith [hx.1, hx.2])
  refine ⟨ζ, χ, ⟨⟨hζd, Cζ, hCζ, hbζ⟩, hζcs⟩, ⟨⟨hχd, Cχ, hCχ, hbχ⟩, hχcs⟩, hζ1, ?_, ?_, hχ1⟩
  · rwa [hU.interior_eq] at hζts
  · rwa [isOpen_Ioo.interior_eq] at hχts

theorem dir_left (a c x t : ℝ) (hx : x ∈ Set.Icc a c) (hxc : x < c - (c - a) / 4) (ht : 0 < t)
    (hte : t ≤ (c - a) / 4) : x + t * 1 ∈ Set.Ioo a c := by
  constructor <;> nlinarith [hx.1, hx.2]

theorem dir_right (a c x t : ℝ) (hx : x ∈ Set.Icc a c) (hxm : (a + c) / 2 ≤ x) (ht : 0 < t)
    (hte : t ≤ (c - a) / 4) : x + t * (-1) ∈ Set.Ioo a c := by
  have hac : a ≤ c := hx.1.trans hx.2
  constructor <;> nlinarith [hx.1, hx.2]

theorem piece_approx (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (A : Set ℝ) (hA : IsOpen A) (T : ℝ) (hT : 0 < T) (e : ℝ)
    (hAT : closure A ⊆ Set.Ioo e (e + T))
    (ψ : ℝ → ℝ) (hψ : CompactGevrey σ ψ) (hψe : tsupport ψ ⊆ Set.Ioo e (e + T))
    (v η : ℝ) (hη : 0 < η)
    (hdir : ∀ x ∈ closure A, x ∈ tsupport ψ → ∀ t : ℝ, 0 < t → t ≤ η → x + t * v ∈ A) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∀ h : ℝ → ℂ, SupportedCM S hS A T h →
      Integrable (fun x => (ψ x : ℂ) * h x) ∧
      ApproxProp σ A S hS T (fun x => (ψ x : ℂ) * h x) := by
  intro S hS h hh
  obtain ⟨hint, hz, hlt⟩ := hh
  have hK0 : IsCompact (closure A) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((Metric.isBounded_Ioo e (e + T)).subset hAT)
  obtain ⟨C, hC0, hCb⟩ := mult_bound p b hp hb sc hsc σ hσ₁ hσp ψ hψ T hT e hψe
  have hmb := hCb (closure A) hK0 hAT h hint hz hlt.ne
  have hgfin : intrinsicEnergy S hS T (fun x => (ψ x : ℂ) * h x) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne) hmb
  obtain ⟨M, hM⟩ := hψ.2.exists_bound_of_continuous hψ.1.1.continuous
  have hgint : Integrable (fun x => (ψ x : ℂ) * h x) := by
    have := hint.mul_bdd (c := M) (g := fun x => (ψ x : ℂ))
      (Complex.continuous_ofReal.comp hψ.1.1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hM x)
    convert this using 1
    funext x; ring
  refine ⟨hgint, ?_⟩
  have hKc : IsCompact (closure A ∩ tsupport ψ) := hK0.inter_right (isClosed_tsupport _)
  refine approx_translatable hσ₁ hA S hS T _ hgint hgfin _ hKc ?_ v η hη
    (fun x hx t ht hte => hdir x hx.1 hx.2 t ht hte)
  filter_upwards [hz] with x hx hxK
  by_cases hxA : x ∈ closure A
  · have : x ∉ tsupport ψ := fun hts => hxK ⟨hxA, hts⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  · simp [hx hxA]

theorem dense_main (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (A : Set ℝ) (hAfin : IsFiniteIntervalUnion A) (T : ℝ) (hT : 0 < T) (e : ℝ)
    (hAT : closure A ⊆ Set.Ioo e (e + T)) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∀ h : ℝ → ℂ, SupportedCM S hS A T h → ApproxProp σ A S hS T h := by
  intro S hS h hh
  obtain ⟨n, a, c, hac, hdisj, hAeq⟩ := hAfin
  have hAo : IsOpen A := by rw [hAeq]; exact isOpen_iUnion fun i => isOpen_Ioo
  have hcl : closure A = ⋃ i, Set.Icc (a i) (c i) := by
    rw [hAeq, closure_iUnion_of_finite]
    congr 1; funext i; exact closure_Ioo (hac i).ne
  have hIcc : ∀ i, Set.Icc (a i) (c i) ⊆ Set.Ioo e (e + T) := fun i x hx =>
    hAT (by rw [hcl]; exact Set.mem_iUnion.2 ⟨i, hx⟩)
  -- open sets isolating each component
  let J : Fin n → Set ℝ := fun i =>
    Set.Ioo e (e + T) \ ⋃ j ∈ (Finset.univ.erase i), Set.Icc (a j) (c j)
  have hJo : ∀ i, IsOpen (J i) := fun i =>
    isOpen_Ioo.sdiff (isClosed_biUnion_finset fun j _ => isClosed_Icc)
  have hIJ : ∀ i, Set.Icc (a i) (c i) ⊆ J i := by
    intro i x hx
    refine ⟨hIcc i hx, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop, not_exists]
    rintro j ⟨hji, hxj⟩
    exact Set.disjoint_left.1 (hdisj i j (Ne.symm hji)) hx hxj
  have hcut : ∀ i : Fin n, ∃ ζ χ : ℝ → ℝ, CompactGevrey σ ζ ∧ CompactGevrey σ χ ∧
      (∀ x ∈ Set.Icc (a i) (c i), ζ x = 1) ∧ tsupport ζ ⊆ J i ∧
      tsupport χ ⊆ Set.Ioo (a i - (c i - a i)) (c i - (c i - a i) / 4) ∧
      (∀ x ∈ Set.Icc (a i - (c i - a i) / 2) ((a i + c i) / 2), χ x = 1) := fun i =>
    exists_cutoffs hσ₁ (a i) (c i) (hac i) (J i) (hJo i) (hIJ i)
  choose ζ χ hζg hχg hζ1 hζJ hχs hχ1 using hcut
  have hζe : ∀ i, tsupport (ζ i) ⊆ Set.Ioo e (e + T) := fun i x hx => (hζJ i hx).1
  have hz5 : ∀ i x, x ∈ tsupport (ζ i) → ∀ j, j ≠ i → x ∉ Set.Icc (a j) (c j) := by
    intro i x hx j hji hxj
    apply (hζJ i hx).2
    simp only [Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, exists_prop]
    exact ⟨j, hji, hxj⟩
  have hmemIcc : ∀ i x, x ∈ closure A → x ∈ tsupport (ζ i) → x ∈ Set.Icc (a i) (c i) := by
    intro i x hxA hxζ
    rw [hcl] at hxA
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxA
    by_cases hji : j = i
    · subst hji; exact hj
    · exact absurd hj (hz5 i x hxζ j hji)
  have hηpos : ∀ i, 0 < (c i - a i) / 4 := fun i => by linarith [hac i]
  -- left and right pieces
  have hLg : ∀ i, CompactGevrey σ (χ i * ζ i) := fun i =>
    ⟨IsGevrey.mul hσ₁.le (hχg i).1 (hζg i).1, (hζg i).2.mul_left⟩
  have hRg : ∀ i, CompactGevrey σ ((1 - χ i) * ζ i) := fun i =>
    ⟨IsGevrey.mul hσ₁.le ((IsGevrey.const (by linarith) 1).sub (by linarith) (hχg i).1) (hζg i).1,
      (hζg i).2.mul_left⟩
  have hLapp := fun i => piece_approx p b hp hb sc hsc σ hσ₁ hσp A hAo T hT e hAT (χ i * ζ i) (hLg i)
    (tsupport_mul_subset_right.trans (hζe i)) 1 ((c i - a i) / 4) (hηpos i) (by
      intro x hxA hxs t ht hte
      have hxζ : x ∈ tsupport (ζ i) := tsupport_mul_subset_right hxs
      have hxχ : x ∈ tsupport (χ i) := tsupport_mul_subset_left hxs
      have hlt := (hχs i hxχ).2
      rw [hAeq]
      exact Set.mem_iUnion.2 ⟨i, dir_left (a i) (c i) x t (hmemIcc i x hxA hxζ) hlt ht hte⟩) h hh
  have hRapp := fun i => piece_approx p b hp hb sc hsc σ hσ₁ hσp A hAo T hT e hAT ((1 - χ i) * ζ i)
    (hRg i) (tsupport_mul_subset_right.trans (hζe i)) (-1) ((c i - a i) / 4) (hηpos i) (by
      intro x hxA hxs t ht hte
      have hxζ : x ∈ tsupport (ζ i) := tsupport_mul_subset_right hxs
      have hx1 : x ∈ tsupport (1 - χ i) := tsupport_mul_subset_left hxs
      have hsub : tsupport (1 - χ i) ⊆ (Set.Ioo (a i - (c i - a i) / 2) ((a i + c i) / 2))ᶜ :=
        closure_minimal (fun y hy hyU => hy (by
          simp [Pi.sub_apply, hχ1 i y (Set.Ioo_subset_Icc_self hyU)])) isOpen_Ioo.isClosed_compl
      have hxI := hmemIcc i x hxA hxζ
      have hxm : (a i + c i) / 2 ≤ x := by
        by_contra hlt
        rw [not_le] at hlt
        exact hsub hx1 ⟨by linarith [hxI.1, hac i], hlt⟩
      rw [hAeq]
      exact Set.mem_iUnion.2 ⟨i, dir_right (a i) (c i) x t hxI hxm ht hte⟩) h hh
  -- the sum of the pieces
  have hsum := approx_finset_sum (σ := σ) (A := A) (S := S) (hS := hS) (T := T) (by linarith)
    (Finset.univ : Finset (Fin n))
    (fun i x => ((χ i * ζ i) x : ℂ) * h x + (((1 - χ i) * ζ i) x : ℂ) * h x)
    (fun i _ => (hLapp i).1.add (hRapp i).1)
    (fun i _ => approx_add (by linarith) (hLapp i).1 (hRapp i).1 (hLapp i).2 (hRapp i).2)
  refine approx_congr_ae ?_ hsum
  filter_upwards [hh.2.1] with x hx
  have hpt : ∀ i : Fin n, ((χ i * ζ i) x : ℂ) * h x + (((1 - χ i) * ζ i) x : ℂ) * h x =
      (ζ i x : ℂ) * h x := fun i => by
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    push_cast; ring
  simp_rw [hpt]
  by_cases hxA : x ∈ closure A
  · have hxI := hxA
    rw [hcl] at hxI
    obtain ⟨i0, hi0⟩ := Set.mem_iUnion.1 hxI
    rw [← Finset.sum_mul]
    have : ∑ i : Fin n, (ζ i x : ℂ) = 1 := by
      rw [Finset.sum_eq_single i0]
      · simp [hζ1 i0 x hi0]
      · intro j _ hj
        have : x ∉ tsupport (ζ j) := fun hxs => hz5 j x hxs i0 (Ne.symm hj) hi0
        simp [image_eq_zero_of_notMem_tsupport this]
      · simp
    rw [this, one_mul]
  · simp [hx hxA]

end S4c

section P1

/-- The Hilbert inner product of the weighted circle is the weighted pairing series. -/
theorem weighted_inner_hasSum (w : PositiveWeight) (T : ℝ) (x y : WeightedCircle w T) :
    HasSum (fun n : ℤ => w.toFun (freq T n) * (starRingEnd ℂ ((x : ℤ → ℂ) n)) * (y : ℤ → ℂ) n)
      (inner ℂ x y) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (NlsGge.Pilot.weightedLinearMap (fun n : ℤ => w.toFun (freq T n)) x)
    (NlsGge.Pilot.weightedLinearMap (fun n : ℤ => w.toFun (freq T n)) y)
  have e : inner ℂ x y = inner ℂ (NlsGge.Pilot.weightedLinearMap (fun n : ℤ => w.toFun (freq T n)) x)
    (NlsGge.Pilot.weightedLinearMap (fun n : ℤ => w.toFun (freq T n)) y) := rfl
  rw [e]
  convert h using 1
  funext n
  have hs : ((Real.sqrt (w.toFun (freq T n)) : ℝ) : ℂ) * (Real.sqrt (w.toFun (freq T n)) : ℂ) =
      (w.toFun (freq T n) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (w.nonneg _)]
  simp only [NlsGge.Pilot.weightedLinearMap_apply, NlsGge.Pilot.weightedCoordinates,
    RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  linear_combination (-(starRingEnd ℂ ((x : ℤ → ℂ) n) * (y : ℤ → ℂ) n)) * hs

/-- Generic weak convergence of mollifications against continuous compactly supported weights. -/
theorem integral_mollify_tendsto (ρ : ℝ → ℝ) (hρ : IsKernel ρ) (hρ0 : ∀ t, 1 < |t| → ρ t = 0)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hεlim : Tendsto ε atTop (𝓝 0)) (G : ℝ → ℂ)
    (hG : Continuous G) (hGcs : HasCompactSupport G) (h : ℝ → ℂ) (hh : Integrable h) :
    Tendsto (fun k => ∫ x, G x * mollify (scaledKernel ρ (ε k)) h x) atTop (𝓝 (∫ x, G x * h x)) := by
  obtain ⟨M, hM⟩ := hGcs.exists_bound_of_continuous hG
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hI : ∀ k, ∫ x, G x * mollify (scaledKernel ρ (ε k)) h x =
      ∫ y, h y * ∫ x, G x * (scaledKernel ρ (ε k) (x - y) : ℂ) := fun k =>
    integral_mul_mollify G hG M hM _ (hρ.scaled (hε k)).integrable h hh
  have hlim : Tendsto (fun k => ∫ y, h y * ∫ x, G x * (scaledKernel ρ (ε k) (x - y) : ℂ))
      atTop (𝓝 (∫ y, h y * G y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖h y‖ * M) (fun k => ?_)
      (hh.norm.mul_const M) (fun k => ?_) ?_
    · refine hh.1.mul ?_
      have hcont : Continuous (fun p : ℝ × ℝ => G p.2 * (scaledKernel ρ (ε k) (p.2 - p.1) : ℂ)) := by
        have := scaledKernel_cont ρ hρ.cont (ε k)
        exact (hG.comp continuous_snd).mul
          (Complex.continuous_ofReal.comp (this.comp (continuous_snd.sub continuous_fst)))
      exact (hcont.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hk := hρ.scaled (hε k)
      have hint : Integrable (fun x : ℝ => M * scaledKernel ρ (ε k) (x - y)) :=
        (hk.integrable.comp_sub_right y).const_mul M
      calc ‖∫ x, G x * (scaledKernel ρ (ε k) (x - y) : ℂ)‖
          ≤ ∫ x, M * scaledKernel ρ (ε k) (x - y) := by
            refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun x => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hk.nonneg _)]
            exact mul_le_mul_of_nonneg_right (hM x) (hk.nonneg _)
        _ = M := by
            rw [integral_const_mul, integral_sub_right_eq_self (fun x : ℝ => scaledKernel ρ (ε k) x) y,
              hk.integral_one, mul_one]
    · filter_upwards with y
      exact ((inner_tendsto ρ hρ hρ0 G hG hGcs ε hε hεlim y).const_mul (h y))
  simp_rw [hI]
  have hI2 : ∫ x, G x * h x = ∫ y, h y * G y := by
    congr 1; funext y; ring
  rw [hI2]
  exact hlim

/-- A sequence of mollifications of an integrable function supported in a compact subset of the cell: continuous
and supported in the cell. -/
theorem mollified_seq {σ : ℝ} (hσ₁ : 1 < σ) (K : Set ℝ) (hK : IsCompact K) (e T : ℝ)
    (hKU : K ⊆ Set.Ioo e (e + T)) (h : ℝ → ℂ) (hh : Integrable h) (hz : ∀ x, x ∉ K → h x = 0) :
    ∃ (ρ : ℝ → ℝ) (ε : ℕ → ℝ), IsKernel ρ ∧ (∀ t, 1 < |t| → ρ t = 0) ∧ (∀ k, 0 < ε k) ∧
      Tendsto ε atTop (𝓝 0) ∧ ∀ k, Continuous (mollify (scaledKernel ρ (ε k)) h) ∧
        Function.support (mollify (scaledKernel ρ (ε k)) h) ⊆ Set.Ioo e (e + T) := by
  obtain ⟨ρ, hρG, hρ0, hker⟩ := exists_gevrey_mollifier hσ₁
  obtain ⟨r, hr, hth⟩ := hK.exists_cthickening_subset_open isOpen_Ioo hKU
  have hε : ∀ k : ℕ, 0 < r / ((k : ℝ) + 1) := fun k => by positivity
  refine ⟨ρ, fun k => r / ((k : ℝ) + 1), hker, hρ0, hε, ?_, fun k => ?_⟩
  · have := (tendsto_const_div_atTop_nhds_zero_nat r).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp [Function.comp]
  · have hεr : r / ((k : ℝ) + 1) ≤ r :=
      div_le_self hr.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have hcore := mollify_core hσ₁ hρG hρ0 (hε k) h hh K hK hz (Set.Ioo e (e + T)) (by
      intro x hx t ht
      apply hth
      refine Metric.mem_cthickening_of_dist_le (x + t) x r K hx ?_
      rw [Real.dist_eq, add_sub_cancel_left]
      exact ht.trans hεr)
    exact ⟨continuous_of_re_im hcore.1.1.1.continuous hcore.2.1.1.1.continuous,
      subset_tsupport _ |>.trans hcore.2.2⟩

end P1

section P2

theorem sobolevWeight_zero_apply (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (ξ : ℝ) :
    (sobolevWeight S hS 0).toFun ξ = S ξ := by
  simp [sobolevWeight]

theorem cellFourierCoeff_re_im (T : ℝ) (φ : ℝ → ℂ) (hφ : Integrable φ) (n : ℤ) :
    cellFourierCoeff T φ n = cellFourierCoeff T (fun x => (((φ x).re : ℝ) : ℂ)) n +
      Complex.I * cellFourierCoeff T (fun x => (((φ x).im : ℝ) : ℂ)) n := by
  have h1 : Integrable (fun x => (((φ x).re : ℝ) : ℂ)) := hφ.re.ofReal
  have h2 : Integrable (fun x => Complex.I * (((φ x).im : ℝ) : ℂ)) := hφ.im.ofReal.const_mul _
  have hφeq : φ = fun x => (((φ x).re : ℝ) : ℂ) + Complex.I * (((φ x).im : ℝ) : ℂ) := by
    funext x
    conv_lhs => rw [← Complex.re_add_im (φ x)]
    ring
  have hmul : cellFourierCoeff T (fun x => Complex.I * (((φ x).im : ℝ) : ℂ)) n =
      Complex.I * cellFourierCoeff T (fun x => (((φ x).im : ℝ) : ℂ)) n := by
    unfold cellFourierCoeff
    simp_rw [mul_assoc Complex.I]
    rw [integral_const_mul]
    ring
  conv_lhs => rw [hφeq]
  rw [cellFourierCoeff_add T h1 h2 n, hmul]

/-- The ST-07 polarized precision pairing for a continuous cell-supported field of finite energy:
`∑ S(ξ_n) conj(χ̂(n)) f̂(n) = ∫ f Qχ`, absolutely as a `HasSum`. -/
theorem pairing_series_mollified (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2) (T : ℝ) (hT : 0 < T) (e : ℝ)
    (χ : ℝ → ℝ) (hχ : CompactGevrey σ χ) (hχe : tsupport χ ⊆ Set.Ioo e (e + T))
    (f : ℝ → ℂ) (hfc : Continuous f) (hfs : Function.support f ⊆ Set.Ioo e (e + T))
    (x : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc 0) T)
    (hx : (x : ℤ → ℂ) = cellFourierCoeff T f) :
    HasSum (fun n : ℤ => (NlsGge.Signed.evenSeries sc (freq T n) : ℂ) *
      starRingEnd ℂ (cellFourierCoeff T (fun y => (χ y : ℂ)) n) * cellFourierCoeff T f n)
      (∫ y : ℝ, f y * (precisionTest sc χ y : ℂ)) := by
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  have hQ := precision_pairing_hasSum hp₀ (by linarith : 0 ≤ σ) (by linarith : 2 * σ < p) hb hsc hχ.1 hχ.2
    0 hT x
  have hfield := convexFieldOfCoeffs_eq_cellPeriodicLift hp₀ hb hsc 0 T e hT f hfc hfs x hx
  have hQs : tsupport (precisionTest sc χ) ⊆ tsupport χ :=
    (convex_precision_series_local (by linarith : 0 ≤ σ) (by linarith : 2 * σ < p) hb hsc hχ.1 hχ.2).2.1
  convert hQ using 1
  · funext n
    rw [conj_cellFourierCoeff_real χ T n, hx]
    ring
  · rw [hfield]
    congr 1
    funext y
    by_cases hy : y ∈ tsupport (precisionTest sc χ)
    · rw [cellPeriodicLift_eq_of_mem_Ioo T e hT f (hχe (hQs hy))]
      rfl
    · have : precisionTest sc χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      have h2 : (∑' j : ℕ, sc j * (-1 : ℝ) ^ j * iteratedDeriv (2 * j) χ y) = 0 := this
      simp [this, h2]

end P2

section P3

theorem weighted_sub_apply (w : PositiveWeight) (T : ℝ) (x y : WeightedCircle w T) (n : ℤ) :
    ((x - y : WeightedCircle w T) : ℤ → ℂ) n = (x : ℤ → ℂ) n - (y : ℤ → ℂ) n := rfl

/-- ST07-polarized-pairing consequence: a harmonic element `F` of `H_{S,A}` is orthogonal, in the weighted
Hilbert space of the intrinsic energy, to every finite-energy Gevrey core function `φ`. -/
theorem pairing_zero (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (A : Set ℝ) (T : ℝ) (hT : 0 < T) (e : ℝ) (hAT : closure A ⊆ Set.Ioo e (e + T)) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∀ F φ : ℝ → ℂ, SupportedCM S hS A T F → GevreyHarmonic sc σ A F → GevreyCoreFn σ A φ →
      intrinsicEnergy S hS T φ ≠ ⊤ →
      ∀ xφ xF : WeightedCircle (sobolevWeight S hS 0) T, (xφ : ℤ → ℂ) = cellFourierCoeff T φ →
        (xF : ℤ → ℂ) = cellFourierCoeff T F → inner ℂ xφ xF = 0 := by
  intro S hS F φ hF hharm hφ hφfin xφ xF hxφ hxF
  obtain ⟨hint, hz, hlt⟩ := hF
  have hK0 : IsCompact (closure A) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((Metric.isBounded_Ioo e (e + T)).subset hAT)
  set F' : ℝ → ℂ := (closure A).indicator F with hF'def
  have hae : F' =ᵐ[volume] F := by
    filter_upwards [hz] with x hx
    by_cases hxK : x ∈ closure A
    · simp [hF'def, hxK]
    · simp [hF'def, hxK, hx hxK]
  have hF'int : Integrable F' := hint.indicator isClosed_closure.measurableSet
  have hz' : ∀ x, x ∉ closure A → F' x = 0 := fun x hx => by simp [hF'def, hx]
  have hcoef : ∀ n, cellFourierCoeff T F' n = cellFourierCoeff T F n :=
    cellFourierCoeff_congr_ae T hae
  have hE' : intrinsicEnergy S hS T F' ≠ ⊤ := by
    rw [intrinsicEnergy_congr_ae S hS T hae]; exact hlt.ne
  obtain ⟨ρ, ε, hker, hρ0, hε, hεlim, hcont⟩ := mollified_seq hσ₁ (closure A) hK0 e T hAT F' hF'int hz'
  set f : ℕ → ℝ → ℂ := fun k => mollify (scaledKernel ρ (ε k)) F' with hfdef
  have hfint : ∀ k, Integrable (f k) := fun k =>
    integrable_mollify _ (hker.scaled (hε k)).integrable F' hF'int
  have hEk : ∀ k, intrinsicEnergy S hS T (f k) ≤ intrinsicEnergy S hS T F' := fun k =>
    mollify_energy_le S hS T _ (hker.scaled (hε k)) F' hF'int
  have hck : ∀ k, coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T (f k)) ≠ ⊤ := by
    intro k htop
    apply ne_top_of_le_ne_top hE' (hEk k)
    unfold intrinsicEnergy cellWeightedNormSq
    rw [htop]; simp
  choose xk hxk using fun k =>
    exists_weightedCircle_of_coeffNormSq_ne_top (sobolevWeight S hS 0) T _ (hck k)
  -- real and imaginary parts of the test
  have hφint : Integrable φ := core_integrable hφ
  have hφ₁ : CompactGevrey σ (fun x => (φ x).re) := hφ.1
  have hφ₂ : CompactGevrey σ (fun x => (φ x).im) := hφ.2.1
  have hsub1 : tsupport (fun x => (φ x).re) ⊆ tsupport φ :=
    closure_mono (fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx; simp [h0])
  have hsub2 : tsupport (fun x => (φ x).im) ⊆ tsupport φ :=
    closure_mono (fun x hx => by
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx; simp [h0])
  have hφ₁A : tsupport (fun x => (φ x).re) ⊆ A := hsub1.trans hφ.2.2
  have hφ₂A : tsupport (fun x => (φ x).im) ⊆ A := hsub2.trans hφ.2.2
  have hφ₁e : tsupport (fun x => (φ x).re) ⊆ Set.Ioo e (e + T) := hφ₁A.trans (subset_closure.trans hAT)
  have hφ₂e : tsupport (fun x => (φ x).im) ⊆ Set.Ioo e (e + T) := hφ₂A.trans (subset_closure.trans hAT)
  -- the pairing with the mollified fields
  have hV : ∀ k, inner ℂ xφ (xk k) =
      (∫ y, f k y * (precisionTest sc (fun x => (φ x).re) y : ℂ)) -
        Complex.I * ∫ y, f k y * (precisionTest sc (fun x => (φ x).im) y : ℂ) := by
    intro k
    have h1 := pairing_series_mollified p b hp hb sc hsc σ hσ₁ hσp T hT e _ hφ₁ hφ₁e (f k)
      (hcont k).1 (hcont k).2 (xk k) (hxk k)
    have h2 := pairing_series_mollified p b hp hb sc hsc σ hσ₁ hσp T hT e _ hφ₂ hφ₂e (f k)
      (hcont k).1 (hcont k).2 (xk k) (hxk k)
    have h3 := weighted_inner_hasSum (sobolevWeight S hS 0) T xφ (xk k)
    refine h3.unique ?_
    have h4 := h1.sub (h2.mul_left Complex.I)
    convert h4 using 1
    funext n
    rw [hxφ, hxk k, sobolevWeight_zero_apply, cellFourierCoeff_re_im T φ hφint n]
    simp only [map_add, map_mul, Complex.conj_I]
    ring
  -- convergence of the left side
  have hlimV : Tendsto (fun k => inner ℂ xφ (xk k)) atTop (𝓝 (inner ℂ xφ xF)) := by
    have hmol := mollify_energy_tendsto S hS T F' hF'int hE' ρ hker.integrable hker.nonneg
      hker.integral_one ε hε hεlim
    have hdc : ∀ k, ((xk k - xF : WeightedCircle (sobolevWeight S hS 0) T) : ℤ → ℂ) =
        cellFourierCoeff T (fun x => f k x - F' x) := by
      intro k
      funext n
      rw [weighted_sub_apply, cellFourierCoeff_sub T (hfint k) hF'int n, hxk k, hxF, hcoef n]
    have hEeq : ∀ k, intrinsicEnergy S hS T (fun x => f k x - F' x) =
        2 * ENNReal.ofReal (‖xk k - xF‖ ^ 2) := by
      intro k
      unfold intrinsicEnergy cellWeightedNormSq
      rw [← hdc k, coeffNormSq_eq]
    have h0 : Tendsto (fun k => ENNReal.ofReal (‖xk k - xF‖ ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmol
        (fun k => zero_le) (fun k => ?_)
      have := hEeq k
      simp only [hfdef] at this
      rw [this]
      exact le_mul_of_one_le_left zero_le one_le_two
    have h1 : Tendsto (fun k => ‖xk k - xF‖ ^ 2) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
      refine this.congr fun k => ?_
      simp [Function.comp, ENNReal.toReal_ofReal (sq_nonneg _)]
    have h2 : Tendsto (fun k => ‖xk k - xF‖) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simp only [Real.sqrt_zero] at this
      refine this.congr fun k => ?_
      simp [Function.comp, Real.sqrt_sq (norm_nonneg _)]
    have h3 : Tendsto xk atTop (𝓝 xF) := tendsto_iff_norm_sub_tendsto_zero.2 h2
    exact ((continuous_const.inner continuous_id).tendsto xF).comp h3
  -- convergence of the right side, by harmonicity
  have hlimG : ∀ χ : ℝ → ℝ, CompactGevrey σ χ → tsupport χ ⊆ A →
      Tendsto (fun k => ∫ y, f k y * (precisionTest sc χ y : ℂ)) atTop (𝓝 0) := by
    intro χ hχ hχA
    have hQ := convex_precision_series_local (by linarith : 0 ≤ σ) (by linarith : 2 * σ < p) hb hsc
      hχ.1 hχ.2
    have hGc : Continuous (fun y => (precisionTest sc χ y : ℂ)) :=
      Complex.continuous_ofReal.comp hQ.1.1.1.continuous
    have hGcs : HasCompactSupport (fun y => (precisionTest sc χ y : ℂ)) :=
      hQ.1.2.comp_left Complex.ofReal_zero
    have hlim := integral_mollify_tendsto ρ hker hρ0 ε hε hεlim _ hGc hGcs F' hF'int
    have h0 : ∫ x, (precisionTest sc χ x : ℂ) * F' x = 0 := by
      rw [← (hharm χ hχ hχA).2]
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hx]; ring
    rw [h0] at hlim
    refine hlim.congr fun k => ?_
    congr 1; funext y; ring
  have hlim2 : Tendsto (fun k => inner ℂ xφ (xk k)) atTop (𝓝 0) := by
    have := (hlimG _ hφ₁ hφ₁A).sub ((hlimG _ hφ₂ hφ₂A).const_mul Complex.I)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun k => (hV k).symm
  exact tendsto_nhds_unique hlimV hlim2

end P3

section P4

theorem coeffNormSq_ne_top_of_E (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) (g : ℝ → ℂ)
    (h : intrinsicEnergy S hS T g ≠ ⊤) :
    coeffNormSq (sobolevWeight S hS 0) T (cellFourierCoeff T g) ≠ ⊤ := by
  intro htop
  apply h
  unfold intrinsicEnergy cellWeightedNormSq
  rw [htop]; simp

theorem E_eq_two_mul_norm_sq (S : ℝ → ℝ) (hS : ∀ r, 0 < S r) (T : ℝ) (g : ℝ → ℂ)
    (x : WeightedCircle (sobolevWeight S hS 0) T) (hx : (x : ℤ → ℂ) = cellFourierCoeff T g) :
    intrinsicEnergy S hS T g = 2 * ENNReal.ofReal (‖x‖ ^ 2) := by
  unfold intrinsicEnergy cellWeightedNormSq
  rw [← hx, coeffNormSq_eq]

/-- A harmonic element of `H_{S,A}` has zero intrinsic energy (density of the Gevrey core plus the
polarized pairing). -/
theorem harmonic_energy_zero (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (A : Set ℝ) (hA : IsFiniteIntervalUnion A) (T : ℝ) (hT : 0 < T) (e : ℝ)
    (hAT : closure A ⊆ Set.Ioo e (e + T)) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∀ F : ℝ → ℂ, SupportedCM S hS A T F → GevreyHarmonic sc σ A F → intrinsicEnergy S hS T F = 0 := by
  intro S hS F hF hharm
  have hap := dense_main p b hp hb sc hsc σ hσ₁ hσp A hA T hT e hAT F hF
  have hint : Integrable F := hF.1
  have hlt : intrinsicEnergy S hS T F < ⊤ := hF.2.2
  obtain ⟨xF, hxF⟩ := exists_weightedCircle_of_coeffNormSq_ne_top (sobolevWeight S hS 0) T _
    (coeffNormSq_ne_top_of_E S hS T F hlt.ne)
  have hEF := E_eq_two_mul_norm_sq S hS T F xF hxF
  have hsmall : ∀ ε : ℝ, 0 < ε → ‖xF‖ ^ 2 < ε := by
    intro ε hε
    obtain ⟨φ, hφ, hE⟩ := hap ε hε
    have hφint : Integrable φ := core_integrable hφ
    obtain ⟨y, hy⟩ := exists_weightedCircle_of_coeffNormSq_ne_top (sobolevWeight S hS 0) T _
      (coeffNormSq_ne_top_of_E S hS T (fun x => F x - φ x) (hE.trans ENNReal.ofReal_lt_top).ne)
    have hEy := E_eq_two_mul_norm_sq S hS T _ y hy
    have hxφ : ((xF - y : WeightedCircle (sobolevWeight S hS 0) T) : ℤ → ℂ) = cellFourierCoeff T φ := by
      funext n
      rw [weighted_sub_apply, hxF, hy, cellFourierCoeff_sub T hint hφint n]
      ring
    have hφfin : intrinsicEnergy S hS T φ ≠ ⊤ := by
      rw [E_eq_two_mul_norm_sq S hS T φ _ hxφ]
      exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
    have hortho := pairing_zero p b hp hb sc hsc σ hσ₁ hσp A T hT e hAT F φ hF hharm hφ
      hφfin (xF - y) xF hxφ hxF
    have hnorm : ‖xF‖ ^ 2 ≤ ‖y‖ * ‖xF‖ := by
      have h1 : inner ℂ xF xF = inner ℂ (xF - y) xF + inner ℂ y xF := by
        rw [← inner_add_left, sub_add_cancel]
      rw [hortho, zero_add] at h1
      calc ‖xF‖ ^ 2 = ‖inner ℂ xF xF‖ := by
            rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ‖inner ℂ y xF‖ := by rw [h1]
        _ ≤ ‖y‖ * ‖xF‖ := norm_inner_le_norm y xF
    have hy2 : ‖y‖ ^ 2 < ε := by
      have h2 : ENNReal.ofReal (‖y‖ ^ 2) < ENNReal.ofReal ε := by
        refine lt_of_le_of_lt ?_ hE
        rw [hEy]
        exact le_mul_of_one_le_left zero_le one_le_two
      exact (ENNReal.ofReal_lt_ofReal_iff hε).1 h2
    have hxy : ‖xF‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      by_cases ha : ‖xF‖ = 0
      · rw [ha]; nlinarith [sq_nonneg ‖y‖]
      · have hapos : 0 < ‖xF‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
        have : ‖xF‖ ≤ ‖y‖ := by
          by_contra hcon
          rw [not_le] at hcon
          nlinarith [norm_nonneg y]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    exact lt_of_le_of_lt hxy hy2
  have h0 : ‖xF‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ‖xF‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    exact lt_irrefl _ (hsmall _ hpos)
  rw [hEF, h0]
  simp

end P4

section FH

open ProbabilityTheory NlsGge.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (Γ : Measure E) [IsGaussian Γ]

theorem gauss_exp (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0) (L : E →L[ℝ] ℝ) (t : ℝ) :
    Integrable (fun x => Real.exp (t * L x)) Γ ∧
    ∫ x, Real.exp (t * L x) ∂Γ = Real.exp (‖gaussianDualToL2 Γ L‖ ^ 2 * t ^ 2 / 2) := by
  have hlaw : HasLaw L (gaussianReal 0 (‖gaussianDualToL2 Γ L‖ ^ 2).toNNReal) Γ :=
    ⟨L.measurable.aemeasurable, gaussianDual_map_eq_normSq Γ hcenter L⟩
  refine ⟨hlaw.integrable_comp (integrable_exp_mul_gaussianReal t), ?_⟩
  have heq := mgf_gaussianReal hlaw t
  simpa only [mgf, zero_mul, zero_add, Real.coe_toNNReal _ (sq_nonneg _)] using heq

/-- Positive Hellinger affinity of an absolutely continuous shift, and its one-dimensional Gaussian upper bound. -/
theorem hellinger_bound (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0) (d : E)
    (hac : Γ.map (fun x => d + x) ≪ Γ) :
    ∃ H : ℝ, 0 < H ∧ ∀ (L : E →L[ℝ] ℝ) (s : ℝ),
      H ≤ Real.exp (-(s * L d) / 2 + s ^ 2 * ‖gaussianDualToL2 Γ L‖ ^ 2 / 2) := by
  have hmeas : Measurable (fun x : E => d + x) := measurable_const_add d
  set ν := Γ.map (fun x => d + x) with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  set r : E → ℝ := fun x => (ν.rnDeriv Γ x).toReal with hrdef
  have hrm : Measurable r := (Measure.measurable_rnDeriv ν Γ).ennreal_toReal
  have hrint : Integrable r Γ := Measure.integrable_toReal_rnDeriv
  have hr1 : ∫ x, r x ∂Γ = 1 := by
    rw [hrdef, Measure.integral_toReal_rnDeriv hac]; simp
  have hr0 : ∀ x, 0 ≤ r x := fun x => ENNReal.toReal_nonneg
  have hsq_int : Integrable (fun x => Real.sqrt (r x)) Γ := by
    refine Integrable.mono' (hrint.add (integrable_const 1)) hrm.sqrt.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [Real.sq_sqrt (hr0 x), sq_nonneg (Real.sqrt (r x) - 1), Real.sqrt_nonneg (r x)]
  refine ⟨∫ x, Real.sqrt (r x) ∂Γ, ?_, ?_⟩
  · rcases (integral_nonneg (f := fun x => Real.sqrt (r x)) fun x => Real.sqrt_nonneg (r x)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : (fun x => Real.sqrt (r x)) =ᵐ[Γ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => Real.sqrt_nonneg (r x)) hsq_int).1 h.symm
      have h1 : r =ᵐ[Γ] 0 := by
        filter_upwards [h0] with x hx
        exact (Real.sqrt_eq_zero (hr0 x)).1 hx
      have := integral_eq_zero_of_ae h1
      linarith
  · intro L s
    set a : ℝ := L d with hadef
    set q : ℝ := ‖gaussianDualToL2 Γ L‖ ^ 2 with hqdef
    set c : E → ℝ := fun x => Real.exp (s * L x - s * a / 2) with hcdef
    have hc : ∀ x, 0 < c x := fun x => Real.exp_pos _
    have hcm : Continuous c := by
      have := L.continuous
      simp only [hcdef]
      fun_prop
    obtain ⟨hI1, hI2⟩ := gauss_exp Γ hcenter L s
    obtain ⟨hJ1, hJ2⟩ := gauss_exp Γ hcenter L (-s)
    have hcfun : c = fun x => Real.exp (-(s * a / 2)) * Real.exp (s * L x) := by
      funext x
      simp only [hcdef, ← Real.exp_add]
      congr 1; ring
    have hcint : Integrable c Γ := by rw [hcfun]; exact hI1.const_mul _
    have hcI : ∫ x, c x ∂Γ = Real.exp (-(s * a / 2) + q * s ^ 2 / 2) := by
      rw [hcfun, integral_const_mul, hI2, ← Real.exp_add]
    have hcinvfun : (fun x => (c (d + x))⁻¹) = fun x => Real.exp (-(s * a / 2)) * Real.exp ((-s) * L x) := by
      funext x
      simp only [hcdef, ← Real.exp_neg, ← Real.exp_add, map_add]
      congr 1; ring
    have hcinvm : Continuous (fun x => (c x)⁻¹) := hcm.inv₀ (fun x => (hc x).ne')
    have hinvint : Integrable (fun x => (c (d + x))⁻¹) Γ := by
      rw [hcinvfun]; exact hJ1.const_mul _
    have hinvint_ν : Integrable (fun x => (c x)⁻¹) ν := by
      rw [hν, integrable_map_measure hcinvm.aestronglyMeasurable hmeas.aemeasurable]
      exact hinvint
    have hinvI : ∫ x, (c (d + x))⁻¹ ∂Γ = Real.exp (-(s * a / 2) + q * s ^ 2 / 2) := by
      rw [hcinvfun, integral_const_mul, hJ2, ← Real.exp_add, neg_sq]
    have hprod_int : Integrable (fun x => r x * (c x)⁻¹) Γ :=
      (integrable_toReal_rnDeriv_mul_iff hac).2 hinvint_ν
    have hprod_val : ∫ x, r x * (c x)⁻¹ ∂Γ = Real.exp (-(s * a / 2) + q * s ^ 2 / 2) := by
      rw [hrdef, integral_toReal_rnDeriv_mul hac, hν,
        integral_map hmeas.aemeasurable hcinvm.aestronglyMeasurable]
      exact hinvI
    have hpt : ∀ x, Real.sqrt (r x) ≤ (r x * (c x)⁻¹ + c x) / 2 := by
      intro x
      have hu : r x = Real.sqrt (r x) ^ 2 := (Real.sq_sqrt (hr0 x)).symm
      have hcx := hc x
      obtain ⟨u, hu0, hur⟩ : ∃ u : ℝ, 0 ≤ u ∧ r x = u ^ 2 := ⟨Real.sqrt (r x), Real.sqrt_nonneg _, hu⟩
      have hs : Real.sqrt (r x) = u := by rw [hur, Real.sqrt_sq hu0]
      rw [hs, hur, ← sub_nonneg]
      have : (u ^ 2 * (c x)⁻¹ + c x) / 2 - u = (u - c x) ^ 2 / (2 * c x) := by
        field_simp
        ring
      rw [this]
      positivity
    have hmono : ∫ x, Real.sqrt (r x) ∂Γ ≤ ∫ x, (r x * (c x)⁻¹ + c x) / 2 ∂Γ :=
      integral_mono hsq_int ((hprod_int.add hcint).div_const 2) hpt
    rw [integral_div, integral_add hprod_int hcint, hprod_val, hcI] at hmono
    have hfin : (Real.exp (-(s * a / 2) + q * s ^ 2 / 2) +
        Real.exp (-(s * a / 2) + q * s ^ 2 / 2)) / 2 =
        Real.exp (-(s * L d) / 2 + s ^ 2 * q / 2) := by
      rw [← hadef]
      have : -(s * a / 2) + q * s ^ 2 / 2 = -(s * a) / 2 + s ^ 2 * q / 2 := by ring
      rw [this]; ring
    linarith

/-- Pure real consequence: a uniform Gaussian affinity lower bound gives a quadratic bound. -/
theorem real_quadratic_bound (H : ℝ) (hH : 0 < H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a q : ℝ, 0 ≤ q →
      (∀ s : ℝ, H ≤ Real.exp (-(s * a) / 2 + s ^ 2 * q / 2)) → a ^ 2 ≤ K * q := by
  refine ⟨4 * max 0 (-2 * Real.log H), by positivity, fun a q hq hs => ?_⟩
  set K₀ := max 0 (-2 * Real.log H) with hK₀
  have hK₀0 : 0 ≤ K₀ := le_max_left _ _
  have hs' : ∀ s : ℝ, s * a ≤ s ^ 2 * q + K₀ := by
    intro s
    have h1 := (Real.log_le_iff_le_exp hH).2 (hs s)
    have h2 : -2 * Real.log H ≤ K₀ := le_max_right _ _
    nlinarith
  rcases hq.lt_or_eq with hqpos | hq0
  · have h1 := hs' (a / (2 * q))
    have h2 : a ^ 2 = 4 * q * ((a / (2 * q)) * a - (a / (2 * q)) ^ 2 * q) := by
      field_simp
      ring
    rw [h2]
    have h3 : (a / (2 * q)) * a - (a / (2 * q)) ^ 2 * q ≤ K₀ := by linarith
    nlinarith
  · subst hq0
    by_cases ha : a = 0
    · subst ha; simp
    · exfalso
      have := hs' ((K₀ + 1) / a)
      have e : (K₀ + 1) / a * a = K₀ + 1 := by field_simp
      rw [e] at this
      simp at this
      linarith

theorem shift_dual_bound (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0) (d : E)
    (hac : Γ.map (fun x => d + x) ≪ Γ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : E →L[ℝ] ℝ, (L d) ^ 2 ≤ K * ‖gaussianDualToL2 Γ L‖ ^ 2 := by
  obtain ⟨H, hH, hbd⟩ := hellinger_bound Γ hcenter d hac
  obtain ⟨K, hK, hq⟩ := real_quadratic_bound H hH
  refine ⟨K, hK, fun L => hq (L d) _ (sq_nonneg _) (fun s => ?_)⟩
  have := hbd L s
  convert this using 2

theorem exists_cm_of_dual_bound (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0) (d : E) (K : ℝ)
    (hK : 0 ≤ K) (hb : ∀ L : E →L[ℝ] ℝ, (L d) ^ 2 ≤ K * ‖gaussianDualToL2 Γ L‖ ^ 2) :
    ∃ v : CameronMartinSpace Γ, cameronMartinInclusion Γ v = d := by
  haveI : CompleteSpace (CameronMartinSpace Γ) :=
    (Submodule.isClosed_topologicalClosure
      (Submodule.span ℝ (Set.range (gaussianDualToL2 Γ)))).completeSpace_coe
  let T : (E →L[ℝ] ℝ) →ₗ[ℝ] CameronMartinSpace Γ :=
    (gaussianDualToL2Linear Γ).codRestrict (gaussianFirstChaos Γ) (fun L =>
      (Submodule.le_topologicalClosure _) (Submodule.subset_span (Set.mem_range_self L)))
  let φ0 : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ d).toLinearMap
  have hTnorm : ∀ L, ‖T L‖ = ‖gaussianDualToL2 Γ L‖ := fun L => rfl
  have hdense : DenseRange T := by
    intro x
    obtain ⟨L, hL⟩ := gaussianFirstChaos_approximation Γ x
    refine mem_closure_of_tendsto (b := atTop) (f := fun n => T (L n)) ?_
      (Eventually.of_forall fun n => Set.mem_range_self _)
    exact tendsto_subtype_rng.2 hL
  have hbound : ∀ L, ‖φ0 L‖ ≤ Real.sqrt K * ‖T L‖ := by
    intro L
    rw [hTnorm]
    have h1 : ‖φ0 L‖ = |L d| := by simp [φ0]
    rw [h1]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hK]
    exact hb L
  let Φ : CameronMartinSpace Γ →L[ℝ] ℝ := φ0.extendOfNorm T
  have hΦ : ∀ L, Φ (T L) = L d := fun L =>
    LinearMap.extendOfNorm_eq hdense ⟨_, hbound⟩ L
  let v := (InnerProductSpace.toDual ℝ (CameronMartinSpace Γ)).symm Φ
  refine ⟨v, (cameronMartinInclusion_eq_iff Γ hcenter v d).2 fun L => ?_⟩
  have h1 : inner ℝ v (T L) = Φ (T L) := InnerProductSpace.toDual_symm_apply
  calc inner ℝ (gaussianDualToL2 Γ L) (v : Lp ℝ 2 Γ) = inner ℝ (T L) v := rfl
    _ = inner ℝ v (T L) := real_inner_comm _ _
    _ = L d := by rw [h1, hΦ]

/-- FH-shift: an absolutely continuous Cameron-Martin-type shift of a centered Gaussian lies in the Cameron-Martin space. -/
theorem shift_ac_implies_cm (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂Γ) = 0) (d : E)
    (hac : Γ.map (fun x => d + x) ≪ Γ) :
    ∃ v : CameronMartinSpace Γ, cameronMartinInclusion Γ v = d := by
  obtain ⟨K, hK, hb⟩ := shift_dual_bound Γ hcenter d hac
  exact exists_cm_of_dual_bound Γ hcenter d K hK hb

end FH

section Final2

open ProbabilityTheory NlsGge.Probability

theorem gevrey_harmonic_means_unique_hilbert_core (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (A : Set ℝ) (hA : IsFiniteIntervalUnion A)
    (T : ℝ) (hT : 0 < T) (hAT : ∃ e : ℝ, closure A ⊆ Set.Ioo e (e + T))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (coeff : E →ₗ[ℝ] (ℤ → ℂ)) (hcoeff : Function.Injective coeff)
    (G₀ : Measure E) [IsGaussian G₀] (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂G₀) = 0)
    (f₁ f₂ : ℝ → ℂ) (m₁ m₂ : E) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    (∀ v : CameronMartinSpace G₀, ∃ f : ℝ → ℂ, SupportedCM S hS A T f ∧
      coeff (cameronMartinInclusion G₀ v) = cellFourierCoeff T f ∧
      ‖v‖ ^ 2 = (intrinsicEnergy S hS T f).toReal) →
    Integrable f₁ → Integrable f₂ →
    coeff m₁ = cellFourierCoeff T f₁ → coeff m₂ = cellFourierCoeff T f₂ →
    (∀ᵐ x : ℝ, x ∉ closure A → f₁ x = f₂ x) →
    GevreyHarmonic sc σ A f₁ → GevreyHarmonic sc σ A f₂ →
    (G₀.map (fun x => m₁ + x)) ≪ (G₀.map (fun x => m₂ + x)) →
    (G₀.map (fun x => m₂ + x)) ≪ (G₀.map (fun x => m₁ + x)) →
    m₁ = m₂ ∧ G₀.map (fun x => m₁ + x) = G₀.map (fun x => m₂ + x) := by
  intro S hS hCM hi1 hi2 hc1 hc2 hsame hh1 hh2 hab hba
  obtain ⟨e, he⟩ := hAT
  set d : E := m₁ - m₂ with hd
  have hmeas1 : Measurable (fun x : E => m₁ + x) := measurable_const_add m₁
  have hmeas2 : Measurable (fun x : E => m₂ + x) := measurable_const_add m₂
  have hacd : G₀.map (fun x => d + x) ≪ G₀ := by
    have h1 := hab.map (measurable_sub_const m₂)
    rw [Measure.map_map (measurable_sub_const m₂) hmeas1,
      Measure.map_map (measurable_sub_const m₂) hmeas2] at h1
    have e1 : ((fun x : E => x - m₂) ∘ fun x : E => m₁ + x) = fun x => d + x := by
      funext x; simp only [Function.comp, hd]; abel
    have e2 : ((fun x : E => x - m₂) ∘ fun x : E => m₂ + x) = id := by
      funext x; simp
    rw [e1, e2, Measure.map_id] at h1
    exact h1
  obtain ⟨v, hv⟩ := shift_ac_implies_cm G₀ hcenter d hacd
  obtain ⟨f, hf, hcf, hnorm⟩ := hCM v
  have hcoeffd : coeff d = cellFourierCoeff T (fun x => f₁ x - f₂ x) := by
    funext n
    rw [hd, map_sub, hc1, hc2, cellFourierCoeff_sub T hi1 hi2 n]
    rfl
  rw [hv, hcoeffd] at hcf
  have hEF : intrinsicEnergy S hS T (fun x => f₁ x - f₂ x) = intrinsicEnergy S hS T f := by
    unfold intrinsicEnergy cellWeightedNormSq coeffNormSq
    rw [hcf]
  have hFsupp : SupportedCM S hS A T (fun x => f₁ x - f₂ x) := by
    refine ⟨hi1.sub hi2, ?_, ?_⟩
    · filter_upwards [hsame] with x hx hxn
      simp [hx hxn]
    · rw [hEF]; exact hf.2.2
  have hharm : GevreyHarmonic sc σ A (fun x => f₁ x - f₂ x) := by
    intro χ hχ hχA
    obtain ⟨i1, z1⟩ := hh1 χ hχ hχA
    obtain ⟨i2, z2⟩ := hh2 χ hχ hχA
    have hfun : (fun x => (f₁ x - f₂ x) * (precisionTest sc χ x : ℂ)) =
        fun x => f₁ x * (precisionTest sc χ x : ℂ) - f₂ x * (precisionTest sc χ x : ℂ) := by
      funext x; ring
    rw [hfun]
    exact ⟨i1.sub i2, by rw [integral_sub i1 i2, z1, z2, sub_zero]⟩
  have h0 := harmonic_energy_zero p b hp hb sc hsc σ hσ₁ hσp A hA T hT e he _ hFsupp hharm
  have hv0 : v = 0 := by
    rw [hEF] at h0
    rw [h0] at hnorm
    simpa using hnorm
  have hd0 : d = 0 := by rw [← hv, hv0, map_zero]
  have hm : m₁ = m₂ := sub_eq_zero.1 hd0
  exact ⟨hm, by rw [hm]⟩

end Final2

section Round6
open ProbabilityTheory
open NlsGge.Probability NlsGge.Specification
/-! ### Concrete layer (round 4) -/

/-- Borel structure on the concrete space `E = X_{w,T}` (same local convention as `MassAnchorFP13Conditional`). -/
instance weightedCircleMeasurableSpace (w : PositiveWeight) (T : ℝ) : MeasurableSpace (WeightedCircle w T) := borel _
instance weightedCircleBorelSpace (w : PositiveWeight) (T : ℝ) : BorelSpace (WeightedCircle w T) := ⟨rfl⟩

/-- The weight `S(ξ)(1+ξ²)^{-s}` of `X_{S,s,T}` for `S = evenSeries sc` (`2 < p`, convex reference). -/
abbrev circleWeight {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hsc : NlsGge.Signed.IsConvexReference p b sc) (s : ℝ) :
    PositiveWeight :=
  convexSobolevWeight (lt_trans (by norm_num) hp) hsc s

/-- The region `A` in auxiliary-cell coordinates: `x ∈ A ↔ x + origin ∈` interior of the collared region
(`compatibleCutoffField` evaluates the physical field at `x + origin`). -/
def cellInterior (r : CollaredRegion) (origin : ℝ) : Set ℝ := (fun x => x + origin) ⁻¹' r.interior

/-- The localized (concatenated with collar `c`, cutoff, cell-shifted) field of a compatible collar/interior pair. -/
def localizedField (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ)
    (c : SmoothField r.collarPatch) (u : SmoothField r.interiorPatch) (h : (c, u) ∈ r.collarCompatibility) :
    ℝ → ℂ :=
  (r.compatibleCutoffField χ cell.origin ⟨(c, u), h⟩).toFun

-- (exists_weightedCircle_of_coeffNormSq_ne_top: same declaration already proved above in section S3a, identical type)

open Classical in
/-- The map `Ψ_c` into `E = X_{w,T}`: on an admissible interior `v` (compatible with the collar `c` and of finite
weighted norm after cutoff) it is the element of `E` whose coefficients are the `T`-periodic Fourier coefficients
of the localized concatenated field; it is `0` on the (Borel) complement. -/
def localizedCoeffMap (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ)
    (w : PositiveWeight) (c : SmoothField r.collarPatch) (v : SmoothField r.interiorPatch) :
    WeightedCircle w cell.period :=
  if h : (c, v) ∈ r.admissibleCollarPairs χ cell w then
    Classical.choose (exists_weightedCircle_of_coeffNormSq_ne_top w cell.period
      (periodicFourierCoeff cell.period
        (r.compatibleCutoffField χ cell.origin (Classical.choose h)).toFun)
      (ne_of_lt (Classical.choose_spec h).1))
  else 0

/-! ### Generic proof obligations (round 6, sonnet-b): (c) closure of cell interior, (d) periodic = cell Fourier
coefficients, (b) injectivity of `localizedCoeffMap` on the admissible set, (a) Borel measurability. -/

section Generic
open Set Filter Topology

/-- (d) bridge: a field vanishing off `(0,T)` has equal periodic and cell Fourier coefficients. -/
theorem periodicFourierCoeff_eq_cellFourierCoeff {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ)
    (hf : ∀ x, x ∉ Set.Ioo 0 T → f x = 0) :
    periodicFourierCoeff T f = cellFourierCoeff T f := by
  funext n
  unfold periodicFourierCoeff cellFourierCoeff
  congr 1
  rw [intervalIntegral.integral_of_le hT.le]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have : x ∉ Set.Ioo 0 T := fun h => hx (Set.Ioo_subset_Ioc_self h)
  rw [hf x this, zero_mul]

/-- (d) for the localized field: its periodic and cell coefficients agree. -/
theorem localizedField_periodic_eq_cell (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (cv : r.collarCompatibility) :
    periodicFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv).toFun =
      cellFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv).toFun := by
  have hT : 0 < cell.period := lt_of_lt_of_le one_pos cell.period_ge_one
  apply periodicFourierCoeff_eq_cellFourierCoeff hT
  intro x hx
  exact image_eq_zero_of_notMem_tsupport
    (fun h => hx (r.tsupport_compatibleCutoffField_subset χ cell cv h))

/-- `closure (interior) ⊆ tsupport χ`. -/
theorem closure_interior_subset_tsupport (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ) :
    closure r.interior ⊆ tsupport χ.toFun := by
  intro y hy
  by_contra hn
  have h0 : χ.toFun =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  have h1 := χ.one_near y hy
  have : (1 : ℝ) = 0 := by
    obtain ⟨z, hz1, hz0⟩ := (h1.and h0).exists
    have := hz1.symm.trans hz0
    simpa using this
  exact one_ne_zero this

/-- (c) the closure of the cell-coordinate interior lies in the open cell `(0,T)`. -/
theorem closure_cellInterior_subset_Ioo (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) :
    closure (cellInterior r cell.origin) ⊆ Set.Ioo 0 cell.period := by
  unfold cellInterior
  rw [show ((fun x : ℝ => x + cell.origin) ⁻¹' r.interior) =
    ⇑(Homeomorph.addRight cell.origin) ⁻¹' r.interior from rfl,
    ← (Homeomorph.addRight cell.origin).preimage_closure]
  intro x hx
  have h1 : x + cell.origin ∈ closure r.interior := hx
  have h2 := cell.support_in_cell (closure_interior_subset_tsupport r χ h1)
  constructor <;> linarith [h2.1, h2.2]

end Generic

section GenericB
open Set Filter Topology

theorem localizedCoeffMap_of_not_mem (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (c : SmoothField r.collarPatch)
    (v : SmoothField r.interiorPatch) (h : (c, v) ∉ r.admissibleCollarPairs χ cell w) :
    localizedCoeffMap r χ cell w c v = 0 := by
  unfold localizedCoeffMap
  rw [dif_neg h]

/-- On an admissible pair, the coefficients of `Ψ_c v` are the periodic Fourier coefficients of the localized
field of any compatible representative `cv` of `(c, v)`. -/
theorem localizedCoeffMap_coe (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (c : SmoothField r.collarPatch)
    (v : SmoothField r.interiorPatch) (h : (c, v) ∈ r.admissibleCollarPairs χ cell w)
    (cv : r.collarCompatibility) (hcv : cv.val = (c, v)) :
    ((localizedCoeffMap r χ cell w c v : WeightedCircle w cell.period) : ℤ → ℂ) =
      periodicFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv).toFun := by
  unfold localizedCoeffMap
  rw [dif_pos h]
  refine (Classical.choose_spec (exists_weightedCircle_of_coeffNormSq_ne_top w cell.period
      (periodicFourierCoeff cell.period
        (r.compatibleCutoffField χ cell.origin (Classical.choose h)).toFun)
      (ne_of_lt (Classical.choose_spec h).1))).trans ?_
  have : Classical.choose h = cv := Subtype.ext ((Classical.choose_spec h).2.trans hcv.symm)
  rw [this]

theorem compatibleCutoffField_continuous (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (origin : ℝ) (cv : r.collarCompatibility) :
    Continuous (r.compatibleCutoffField χ origin cv).toFun :=
  contDiffOn_univ.mp (r.compatibleCutoffField χ origin cv).contDiffOn |>.continuous

theorem compatibleCutoffField_apply (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (origin : ℝ) (cv : r.collarCompatibility) (x : ℝ) :
    (r.compatibleCutoffField χ origin cv).toFun x =
      (χ.toFun (x + origin) : ℂ) * (r.collarConcatenationEquiv.symm cv).toFun (x + origin) := by
  simp [CollaredRegion.compatibleCutoffField, cutoffCellField, cutoffPatchField,
    SmoothField.translate, SmoothField.ofContDiff]

/-- the interior component of the concatenation of `cv = (c, v)` is `v`. -/
theorem concatenation_interior (r : CollaredRegion) (cv : r.collarCompatibility) {y : ℝ}
    (hy : y ∈ r.interior) :
    (r.collarConcatenationEquiv.symm cv).toFun y = cv.val.2.toFun y := by
  have h := congrArg Prod.snd (patchRestrictionPair_concatenation r.collars_subset_padded
    r.interior_subset_padded r.padded_subset_closure_collars_union_interior cv)
  have h2 := congrArg (fun u : SmoothField r.interiorPatch => u.toFun y) h
  simp only [patchRestrictionPair, SmoothField.restrict] at h2
  rw [← h2]
  exact (Set.indicator_of_mem (show y ∈ (r.interiorPatch : Set ℝ) from hy) _).symm

theorem cutoff_eq_one_on_interior (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ) {y : ℝ}
    (hy : y ∈ r.interior) : χ.toFun y = 1 :=
  (χ.one_near y (subset_closure hy)).self_of_nhds

/-- (b) `Ψ_c` is injective on the admissible set. -/
theorem localizedCoeffMap_injOn (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (c : SmoothField r.collarPatch) :
    Set.InjOn (localizedCoeffMap r χ cell w c)
      {v | (c, v) ∈ r.admissibleCollarPairs χ cell w} := by
  intro v₁ h₁ v₂ h₂ heq
  have hT : 0 < cell.period := lt_of_lt_of_le one_pos cell.period_ge_one
  obtain ⟨cv₁, hd₁, hcv₁⟩ := h₁
  obtain ⟨cv₂, hd₂, hcv₂⟩ := h₂
  have e1 := localizedCoeffMap_coe r χ cell w c v₁ ⟨cv₁, hd₁, hcv₁⟩ cv₁ hcv₁
  have e2 := localizedCoeffMap_coe r χ cell w c v₂ ⟨cv₂, hd₂, hcv₂⟩ cv₂ hcv₂
  set f₁ := (r.compatibleCutoffField χ cell.origin cv₁).toFun with hf₁
  set f₂ := (r.compatibleCutoffField χ cell.origin cv₂).toFun with hf₂
  have hper : periodicFourierCoeff cell.period f₁ = periodicFourierCoeff cell.period f₂ := by
    rw [← e1, ← e2, heq]
  have hz₁ : ∀ x, x ∉ Set.Ioo 0 cell.period → f₁ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (r.tsupport_compatibleCutoffField_subset χ cell cv₁ h))
  have hz₂ : ∀ x, x ∉ Set.Ioo 0 cell.period → f₂ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (r.tsupport_compatibleCutoffField_subset χ cell cv₂ h))
  have hcell : cellFourierCoeff cell.period f₁ = cellFourierCoeff cell.period f₂ := by
    rw [← periodicFourierCoeff_eq_cellFourierCoeff hT f₁ hz₁,
      ← periodicFourierCoeff_eq_cellFourierCoeff hT f₂ hz₂, hper]
  have hcpt : ∀ f : ℝ → ℂ, Continuous f → tsupport f ⊆ Set.Ioo 0 cell.period → HasCompactSupport f :=
    fun f _ hs => (isCompact_Icc (a := 0) (b := cell.period)).of_isClosed_subset (isClosed_tsupport f)
      (hs.trans Set.Ioo_subset_Icc_self)
  have hc₁ := compatibleCutoffField_continuous r χ cell.origin cv₁
  have hc₂ := compatibleCutoffField_continuous r χ cell.origin cv₂
  have hk₁ := hcpt f₁ hc₁ (r.tsupport_compatibleCutoffField_subset χ cell cv₁)
  have hk₂ := hcpt f₂ hc₂ (r.tsupport_compatibleCutoffField_subset χ cell cv₂)
  have hdiff : f₁ - f₂ = 0 := by
    refine cell_fourier_unique hT (a := 0) (f₁ - f₂) (hc₁.sub hc₂) ?_ ?_
    · refine (tsupport_sub f₁ f₂).trans (Set.union_subset ?_ ?_)
      · simpa using r.tsupport_compatibleCutoffField_subset χ cell cv₁
      · simpa using r.tsupport_compatibleCutoffField_subset χ cell cv₂
    · intro n
      have i₁ : Integrable (fun x : ℝ => f₁ x * Complex.exp (-(Complex.I * (freq cell.period n : ℝ) * (x : ℝ)))) :=
        (hc₁.mul (by fun_prop)).integrable_of_hasCompactSupport hk₁.mul_right
      have i₂ : Integrable (fun x : ℝ => f₂ x * Complex.exp (-(Complex.I * (freq cell.period n : ℝ) * (x : ℝ)))) :=
        (hc₂.mul (by fun_prop)).integrable_of_hasCompactSupport hk₂.mul_right
      have := congrFun hcell n
      unfold cellFourierCoeff at this ⊢
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub i₁ i₂, mul_sub, this, sub_self]
  have hfe : ∀ x, f₁ x = f₂ x := fun x => sub_eq_zero.mp (congrFun hdiff x)
  apply SmoothField.ext
  funext y
  by_cases hy : y ∈ r.interior
  · have h1 := hfe (y - cell.origin)
    simp only [hf₁, hf₂, compatibleCutoffField_apply, sub_add_cancel, cutoff_eq_one_on_interior r χ hy,
      Complex.ofReal_one, one_mul, concatenation_interior r cv₁ hy, concatenation_interior r cv₂ hy,
      hcv₁, hcv₂] at h1
    exact h1
  · have hy' : y ∉ (r.interiorPatch : Set ℝ) := hy
    rw [v₁.zero_off y hy', v₂.zero_off y hy']

end GenericB

section GenericC
open Set Filter Topology

/-- the coefficient coercion of the weighted circle is injective. -/
theorem weightedCircle_coe_injective (w : PositiveWeight) (T : ℝ) :
    Function.Injective (fun x : WeightedCircle w T => (x : ℤ → ℂ)) :=
  fun _ _ h => Subtype.ext h

theorem continuous_weightedCircle_coe (w : PositiveWeight) (T : ℝ) :
    Continuous (fun x : WeightedCircle w T => (x : ℤ → ℂ)) :=
  continuous_pi fun n => continuous_weightedCircle_coeff w n

/-- Measurability into the (Borel) weighted circle from measurability of each coordinate. -/
theorem measurable_weightedCircle_of_coords (w : PositiveWeight) (T : ℝ)
    {X : Type*} [MeasurableSpace X] (g : X → WeightedCircle w T)
    (h : ∀ n, Measurable fun x => (g x : ℤ → ℂ) n) : Measurable g := by
  have hemb : MeasurableEmbedding (fun x : WeightedCircle w T => (x : ℤ → ℂ)) :=
    (continuous_weightedCircle_coe w T).measurableEmbedding (weightedCircle_coe_injective w T)
  rw [← hemb.measurable_comp_iff]
  exact measurable_pi_iff.mpr h

end GenericC

section GenericD
open Set Filter Topology

/-- PB-10 / Lusin-Souslin transfer: a measurable map injective on a conull Borel set (standard Borel
source) separates two measures carried by that set. -/
theorem measure_eq_of_map_eq_of_injOn {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y] (Ψ : X → Y) (hΨ : Measurable Ψ)
    {S : Set X} (hS : MeasurableSet S) (hinj : Set.InjOn Ψ S) (ν₁ ν₂ : Measure X)
    (h₁ : ∀ᵐ x ∂ν₁, x ∈ S) (h₂ : ∀ᵐ x ∂ν₂, x ∈ S) (heq : ν₁.map Ψ = ν₂.map Ψ) : ν₁ = ν₂ := by
  have key : ∀ ν : Measure X, (∀ᵐ x ∂ν, x ∈ S) → ∀ B : Set X, MeasurableSet B →
      ν B = (ν.map Ψ) (Ψ '' (B ∩ S)) := by
    intro ν hν B hB
    have hC : MeasurableSet (Ψ '' (B ∩ S)) :=
      MeasurableSet.image_of_measurable_injOn (hB.inter hS) hΨ (hinj.mono Set.inter_subset_right)
    have hSc : ν Sᶜ = 0 := ae_iff.mp hν
    rw [Measure.map_apply hΨ hC]
    have hset : Ψ ⁻¹' (Ψ '' (B ∩ S)) ∩ S = B ∩ S := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, hyx⟩, hxS⟩
        exact ⟨(hinj hy.2 hxS hyx ▸ hy.1), hxS⟩
      · rintro ⟨hxB, hxS⟩
        exact ⟨⟨x, ⟨hxB, hxS⟩, rfl⟩, hxS⟩
    rw [← measure_inter_conull hSc, ← measure_inter_conull (s := Ψ ⁻¹' (Ψ '' (B ∩ S))) hSc, hset]
  ext B hB
  rw [key ν₁ h₁ B hB, key ν₂ h₂ B hB, heq]

theorem admissible_mem_compat (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) {c : SmoothField r.collarPatch}
    {v : SmoothField r.interiorPatch} (h : (c, v) ∈ r.admissibleCollarPairs χ cell w) :
    (c, v) ∈ r.collarCompatibility := by
  obtain ⟨cv, -, hcv⟩ := h
  rw [← hcv]; exact cv.2

/-- (a) Borel measurability of `Ψ_c`. -/
theorem measurable_localizedCoeffMap (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (w : PositiveWeight) (c : SmoothField r.collarPatch) :
    Measurable (localizedCoeffMap r χ cell w c) := by
  classical
  apply measurable_weightedCircle_of_coords
  intro n
  let P : Set (SmoothField r.interiorPatch) := {v | (c, v) ∈ r.admissibleCollarPairs χ cell w}
  have hPm : MeasurableSet P :=
    (r.measurableSet_admissibleCollarPairs χ cell w).preimage (measurable_const.prodMk measurable_id)
  have hcvm : Measurable (fun v : P => (⟨(c, v.1), admissible_mem_compat r χ cell w v.2⟩ :
      r.collarCompatibility)) :=
    Measurable.subtype_mk (measurable_const.prodMk measurable_subtype_coe)
  have hf : Measurable (fun v : P => periodicFourierCoeff cell.period
      (r.compatibleCutoffField χ cell.origin ⟨(c, v.1), admissible_mem_compat r χ cell w v.2⟩).toFun n) :=
    (measurable_periodicFourierCoeff cell.period n).comp
      ((r.measurable_compatibleCutoffField χ cell.origin).comp hcvm)
  have hd := Measurable.dite hf (measurable_const (a := (0 : ℂ))) hPm
  convert hd using 1
  funext v
  by_cases hv : v ∈ P
  · rw [dif_pos hv]
    have := localizedCoeffMap_coe r χ cell w c v hv
      ⟨(c, v), admissible_mem_compat r χ cell w hv⟩ rfl
    rw [this]
  · rw [dif_neg hv, localizedCoeffMap_of_not_mem r χ cell w c v hv]
    rfl

end GenericD

section GenericE
open Set Filter Topology

/-- equal periodic coefficients of two localized fields give equal fields. -/
theorem localized_eq_of_periodic_eq (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (cv₁ cv₂ : r.collarCompatibility)
    (h : periodicFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv₁).toFun =
      periodicFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv₂).toFun) :
    (r.compatibleCutoffField χ cell.origin cv₁).toFun = (r.compatibleCutoffField χ cell.origin cv₂).toFun := by
  have hT : 0 < cell.period := lt_of_lt_of_le one_pos cell.period_ge_one
  set f₁ := (r.compatibleCutoffField χ cell.origin cv₁).toFun with hf₁
  set f₂ := (r.compatibleCutoffField χ cell.origin cv₂).toFun with hf₂
  have hz₁ : ∀ x, x ∉ Set.Ioo 0 cell.period → f₁ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (r.tsupport_compatibleCutoffField_subset χ cell cv₁ h))
  have hz₂ : ∀ x, x ∉ Set.Ioo 0 cell.period → f₂ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (r.tsupport_compatibleCutoffField_subset χ cell cv₂ h))
  have hcell : cellFourierCoeff cell.period f₁ = cellFourierCoeff cell.period f₂ := by
    rw [← periodicFourierCoeff_eq_cellFourierCoeff hT f₁ hz₁,
      ← periodicFourierCoeff_eq_cellFourierCoeff hT f₂ hz₂, h]
  have hcpt : ∀ f : ℝ → ℂ, tsupport f ⊆ Set.Ioo 0 cell.period → HasCompactSupport f :=
    fun f hs => (isCompact_Icc (a := 0) (b := cell.period)).of_isClosed_subset (isClosed_tsupport f)
      (hs.trans Set.Ioo_subset_Icc_self)
  have hc₁ := compatibleCutoffField_continuous r χ cell.origin cv₁
  have hc₂ := compatibleCutoffField_continuous r χ cell.origin cv₂
  have hk₁ := hcpt f₁ (r.tsupport_compatibleCutoffField_subset χ cell cv₁)
  have hk₂ := hcpt f₂ (r.tsupport_compatibleCutoffField_subset χ cell cv₂)
  have hdiff : f₁ - f₂ = 0 := by
    refine cell_fourier_unique hT (a := 0) (f₁ - f₂) (hc₁.sub hc₂) ?_ ?_
    · refine (tsupport_sub f₁ f₂).trans (Set.union_subset ?_ ?_)
      · simpa using r.tsupport_compatibleCutoffField_subset χ cell cv₁
      · simpa using r.tsupport_compatibleCutoffField_subset χ cell cv₂
    · intro n
      have i₁ : Integrable (fun x : ℝ => f₁ x * Complex.exp (-(Complex.I * (freq cell.period n : ℝ) * (x : ℝ)))) :=
        (hc₁.mul (by fun_prop)).integrable_of_hasCompactSupport hk₁.mul_right
      have i₂ : Integrable (fun x : ℝ => f₂ x * Complex.exp (-(Complex.I * (freq cell.period n : ℝ) * (x : ℝ)))) :=
        (hc₂.mul (by fun_prop)).integrable_of_hasCompactSupport hk₂.mul_right
      have := congrFun hcell n
      unfold cellFourierCoeff at this ⊢
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub i₁ i₂, mul_sub, this, sub_self]
  funext x
  exact sub_eq_zero.mp (congrFun hdiff x)

/-- equal localized fields give equal interior components. -/
theorem interior_eq_of_localized_eq (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (cv₁ cv₂ : r.collarCompatibility)
    (hfe : (r.compatibleCutoffField χ cell.origin cv₁).toFun = (r.compatibleCutoffField χ cell.origin cv₂).toFun) :
    cv₁.val.2 = cv₂.val.2 := by
  apply SmoothField.ext
  funext y
  by_cases hy : y ∈ r.interior
  · have h1 := congrFun hfe (y - cell.origin)
    simp only [compatibleCutoffField_apply, sub_add_cancel, cutoff_eq_one_on_interior r χ hy,
      Complex.ofReal_one, one_mul, concatenation_interior r cv₁ hy, concatenation_interior r cv₂ hy] at h1
    exact h1
  · have hy' : y ∉ (r.interiorPatch : Set ℝ) := hy
    rw [cv₁.val.2.zero_off y hy', cv₂.val.2.zero_off y hy']

/-- the collar component of the concatenation of `cv = (c, v)` is `c`. -/
theorem concatenation_collar (r : CollaredRegion) (cv : r.collarCompatibility) {y : ℝ}
    (hy : y ∈ (r.collarPatch : Set ℝ)) :
    (r.collarConcatenationEquiv.symm cv).toFun y = cv.val.1.toFun y := by
  have h := congrArg Prod.fst (patchRestrictionPair_concatenation r.collars_subset_padded
    r.interior_subset_padded r.padded_subset_closure_collars_union_interior cv)
  have h2 := congrArg (fun u : SmoothField r.collarPatch => u.toFun y) h
  simp only [patchRestrictionPair, SmoothField.restrict] at h2
  rw [← h2]
  exact (Set.indicator_of_mem hy _).symm

/-- two localized fields with the same collar datum agree off the closure of the cell interior. -/
theorem localized_eq_off_closure (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (cv₁ cv₂ : r.collarCompatibility) (hc : cv₁.val.1 = cv₂.val.1)
    (x : ℝ) (hx : x ∉ closure (cellInterior r cell.origin)) :
    (r.compatibleCutoffField χ cell.origin cv₁).toFun x = (r.compatibleCutoffField χ cell.origin cv₂).toFun x := by
  have hcl : closure (cellInterior r cell.origin) = (fun x => x + cell.origin) ⁻¹' closure r.interior := by
    unfold cellInterior
    rw [show ((fun x : ℝ => x + cell.origin) ⁻¹' r.interior) =
      ⇑(Homeomorph.addRight cell.origin) ⁻¹' r.interior from rfl,
      ← (Homeomorph.addRight cell.origin).preimage_closure]
    rfl
  rw [hcl] at hx
  have hy : x + cell.origin ∉ closure r.interior := hx
  rw [compatibleCutoffField_apply, compatibleCutoffField_apply]
  by_cases hχ : χ.toFun (x + cell.origin) = 0
  · simp [hχ]
  · have hpad : x + cell.origin ∈ (r.paddedPatch : Set ℝ) :=
      χ.support_subset (subset_closure hχ)
    have hcl2 := r.padded_subset_closure_collars_union_interior hpad
    rw [closure_union] at hcl2
    have hcol : x + cell.origin ∈ closure (r.collarPatch : Set ℝ) := by
      rcases hcl2 with h | h
      · exact h
      · exact absurd h hy
    have heqon : Set.EqOn (r.collarConcatenationEquiv.symm cv₁).toFun
        (r.collarConcatenationEquiv.symm cv₂).toFun (r.collarPatch : Set ℝ) := by
      intro z hz
      rw [concatenation_collar r cv₁ hz, concatenation_collar r cv₂ hz, hc]
    have hsub : ((r.collarPatch : Set ℝ) ∪ {x + cell.origin}) ⊆ (r.paddedPatch : Set ℝ) :=
      Set.union_subset r.collars_subset_padded (Set.singleton_subset_iff.mpr hpad)
    have hcts : ∀ k : r.collarCompatibility, ContinuousOn (r.collarConcatenationEquiv.symm k).toFun
        ((r.collarPatch : Set ℝ) ∪ {x + cell.origin}) := fun k =>
      (r.collarConcatenationEquiv.symm k).contDiffOn.continuousOn.mono hsub
    have hts : ((r.collarPatch : Set ℝ) ∪ {x + cell.origin}) ⊆ closure (r.collarPatch : Set ℝ) :=
      Set.union_subset subset_closure (Set.singleton_subset_iff.mpr hcol)
    have hfin := heqon.of_subset_closure (hcts cv₁) (hcts cv₂) Set.subset_union_left hts
    rw [hfin (Set.mem_union_right _ rfl)]

end GenericE

section GenericF
open Set Filter Topology

theorem Icc_subset_padded (c : RationalCollaredInterval) :
    Set.Icc (c.left : ℝ) c.right ⊆ c.padded := by
  intro y hy
  have h1 : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
  have h2 : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
  unfold RationalCollaredInterval.padded
  push_cast
  constructor <;> linarith [hy.1, hy.2]

/-- the cell-coordinate interior of a collared region is a finite union of intervals with disjoint closures. -/
theorem cellInterior_isFiniteIntervalUnion (r : CollaredRegion) (o : ℝ) :
    IsFiniteIntervalUnion (cellInterior r o) := by
  classical
  let e := r.components.equivFin
  refine ⟨r.components.card, fun i => (((e.symm i).1 : RationalCollaredInterval).left : ℝ) - o,
    fun i => (((e.symm i).1 : RationalCollaredInterval).right : ℝ) - o, ?_, ?_, ?_⟩
  · intro i
    have := ((e.symm i).1 : RationalCollaredInterval).left_lt_right
    have h : (((e.symm i).1 : RationalCollaredInterval).left : ℝ) <
        (((e.symm i).1 : RationalCollaredInterval).right : ℝ) := by exact_mod_cast this
    linarith
  · intro i j hij
    have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h => hij (e.symm.injective (Subtype.ext h))
    have hd := r.disjoint_padded _ (e.symm i).2 _ (e.symm j).2 hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    refine Set.disjoint_left.mp hd (Icc_subset_padded _ (a := x + o) ?_) (Icc_subset_padded _ (a := x + o) ?_)
    · constructor <;> linarith [hxi.1, hxi.2]
    · constructor <;> linarith [hxj.1, hxj.2]
  · ext x
    simp only [cellInterior, CollaredRegion.interior, RationalCollaredInterval.interior, Set.mem_preimage,
      Set.mem_iUnion, Set.mem_Ioo, exists_prop]
    constructor
    · rintro ⟨c, hc, h1, h2⟩
      exact ⟨e ⟨c, hc⟩, by simpa using (by linarith : (c.left : ℝ) - o < x),
        by simpa using (by linarith : x < (c.right : ℝ) - o)⟩
    · rintro ⟨i, h1, h2⟩
      exact ⟨(e.symm i).1, (e.symm i).2, by linarith, by linarith⟩

end GenericF

/-- SP-07, second assertion (see statement.md for the English reading of every binder). -/
theorem gevrey_harmonic_means_unique (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2) (s : ℝ)
    (r : CollaredRegion) (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ)
    (c : SmoothField r.collarPatch)
    (ν₁ ν₂ : Measure (SmoothField r.interiorPatch))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (μ₁ μ₂ : SmoothField r.interiorPatch)
    (h₁ : (c, μ₁) ∈ r.collarCompatibility) (h₂ : (c, μ₂) ∈ r.collarCompatibility)
    (G₀ : Measure (WeightedCircle (circleWeight hp hsc s) cell.period)) [IsGaussian G₀]
    (hcenter : ∀ L : WeightedCircle (circleWeight hp hsc s) cell.period →L[ℝ] ℝ, (∫ x, L x ∂G₀) = 0)
    (m₁ m₂ : WeightedCircle (circleWeight hp hsc s) cell.period) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    -- the two interior laws are carried by the admissible interiors over the common collar value
    (∀ᵐ v ∂ν₁, (c, v) ∈ r.admissibleCollarPairs χ cell (circleWeight hp hsc s)) →
    (∀ᵐ v ∂ν₂, (c, v) ∈ r.admissibleCollarPairs χ cell (circleWeight hp hsc s)) →
    -- common intrinsic centered covariance: Cameron-Martin space of `G₀` sits isometrically in `H_{S,A}`
    (∀ v : CameronMartinSpace G₀, ∃ f : ℝ → ℂ,
      SupportedCM S hS (cellInterior r cell.origin) cell.period f ∧
      (cameronMartinInclusion G₀ v : ℤ → ℂ) = cellFourierCoeff cell.period f ∧
      ‖v‖ ^ 2 = (intrinsicEnergy S hS cell.period f).toReal) →
    -- localized means lie in `X_{S,s,T}`, with coefficients `m_i`
    (m₁ : ℤ → ℂ) = periodicFourierCoeff cell.period (localizedField r χ cell c μ₁ h₁) →
    (m₂ : ℤ → ℂ) = periodicFourierCoeff cell.period (localizedField r χ cell c μ₂ h₂) →
    -- localized means are `S(D)`-harmonic in `A`
    GevreyHarmonic sc σ (cellInterior r cell.origin) (localizedField r χ cell c μ₁ h₁) →
    GevreyHarmonic sc σ (cellInterior r cell.origin) (localizedField r χ cell c μ₂ h₂) →
    -- the concatenated, cut-off image laws are the shifts of `G₀` by the localized means
    ν₁.map (localizedCoeffMap r χ cell (circleWeight hp hsc s) c) = G₀.map (fun x => m₁ + x) →
    ν₂.map (localizedCoeffMap r χ cell (circleWeight hp hsc s) c) = G₀.map (fun x => m₂ + x) →
    -- the interior laws are equivalent
    ν₁ ≪ ν₂ → ν₂ ≪ ν₁ →
    μ₁ = μ₂ ∧ m₁ = m₂ ∧ ν₁ = ν₂ := by
  intro S hS hadm₁ hadm₂ hCM hm₁ hm₂ hH₁ hH₂ hmap₁ hmap₂ hac₁ hac₂
  have hT : 0 < cell.period := lt_of_lt_of_le one_pos cell.period_ge_one
  let cv₁ : r.collarCompatibility := ⟨(c, μ₁), h₁⟩
  let cv₂ : r.collarCompatibility := ⟨(c, μ₂), h₂⟩
  have hΨ := measurable_localizedCoeffMap r χ cell (circleWeight hp hsc s) c
  have hz : ∀ cv : r.collarCompatibility, ∀ x, x ∉ Set.Ioo 0 cell.period →
      (r.compatibleCutoffField χ cell.origin cv).toFun x = 0 := fun cv x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (r.tsupport_compatibleCutoffField_subset χ cell cv h))
  have hint : ∀ cv : r.collarCompatibility, Integrable (r.compatibleCutoffField χ cell.origin cv).toFun := by
    intro cv
    exact (compatibleCutoffField_continuous r χ cell.origin cv).integrable_of_hasCompactSupport
      ((isCompact_Icc (a := 0) (b := cell.period)).of_isClosed_subset (isClosed_tsupport _)
        ((r.tsupport_compatibleCutoffField_subset χ cell cv).trans Set.Ioo_subset_Icc_self))
  have hcell₁ : (m₁ : ℤ → ℂ) = cellFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv₁).toFun :=
    hm₁.trans (periodicFourierCoeff_eq_cellFourierCoeff hT _ (hz cv₁))
  have hcell₂ : (m₂ : ℤ → ℂ) = cellFourierCoeff cell.period (r.compatibleCutoffField χ cell.origin cv₂).toFun :=
    hm₂.trans (periodicFourierCoeff_eq_cellFourierCoeff hT _ (hz cv₂))
  let coeffL : WeightedCircle (circleWeight hp hsc s) cell.period →ₗ[ℝ] (ℤ → ℂ) :=
    { toFun := fun x => (x : ℤ → ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hac₁' : G₀.map (fun x => m₁ + x) ≪ G₀.map (fun x => m₂ + x) := by
    rw [← hmap₁, ← hmap₂]; exact Measure.AbsolutelyContinuous.map hac₁ hΨ
  have hac₂' : G₀.map (fun x => m₂ + x) ≪ G₀.map (fun x => m₁ + x) := by
    rw [← hmap₁, ← hmap₂]; exact Measure.AbsolutelyContinuous.map hac₂ hΨ
  obtain ⟨hm, hshift⟩ := gevrey_harmonic_means_unique_hilbert_core p b hp hb sc hsc σ hσ₁ hσp
    (cellInterior r cell.origin) (cellInterior_isFiniteIntervalUnion r cell.origin) cell.period hT
    ⟨0, by simpa using closure_cellInterior_subset_Ioo r χ cell⟩ coeffL
    (weightedCircle_coe_injective _ _) G₀ hcenter
    (r.compatibleCutoffField χ cell.origin cv₁).toFun (r.compatibleCutoffField χ cell.origin cv₂).toFun m₁ m₂
    hCM (hint cv₁) (hint cv₂) hcell₁ hcell₂
    (Filter.Eventually.of_forall fun x hx => localized_eq_off_closure r χ cell cv₁ cv₂ rfl x hx)
    hH₁ hH₂ hac₁' hac₂'
  have hf12 := localized_eq_of_periodic_eq r χ cell cv₁ cv₂
    ((hm₁.symm.trans (congrArg _ hm)).trans hm₂)
  have hSm : MeasurableSet {v : SmoothField r.interiorPatch |
      (c, v) ∈ r.admissibleCollarPairs χ cell (circleWeight hp hsc s)} :=
    (r.measurableSet_admissibleCollarPairs χ cell _).preimage (measurable_const.prodMk measurable_id)
  exact ⟨interior_eq_of_localized_eq r χ cell cv₁ cv₂ hf12, hm,
    measure_eq_of_map_eq_of_injOn _ hΨ hSm (localizedCoeffMap_injOn r χ cell _ c) ν₁ ν₂ hadm₁ hadm₂
      (hmap₁.trans (hshift.trans hmap₂.symm))⟩

end Round6


section Final

/-- thm:SP-07, first assertion: compactly supported Gevrey functions of fixed order `1<σ<p/2` with support
strictly inside `A` are dense in `H_{S,A}` (norm = intrinsic CM norm) at the unchanged radius `b`.
`T` is any auxiliary circle length whose cell contains `closure A`. -/
theorem gevrey_core_dense (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (A : Set ℝ) (hA : IsFiniteIntervalUnion A)
    (T : ℝ) (hT : 0 < T) (hAT : ∃ e : ℝ, closure A ⊆ Set.Ioo e (e + T)) :
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∀ h : ℝ → ℂ, SupportedCM S hS A T h →
      ∀ ε : ℝ, 0 < ε → ∃ φ : ℝ → ℂ, GevreyCoreFn σ A φ ∧
        intrinsicEnergy S hS T (fun x => h x - φ x) < ENNReal.ofReal ε := by
  intro S hS h hh ε hε
  obtain ⟨e, he⟩ := hAT
  exact dense_main p b hp hb sc hsc σ hσ₁ hσp A hA T hT e he h hh ε hε

end Final

section Combined
open NlsGge.Probability
open ProbabilityTheory

/-- thm:SP-07 (both assertions): density of the Gevrey core in `H_{S,A}`, and uniqueness of the harmonic mean
(and of the interior law) for equivalent interior laws whose cut-off images are shifts of a common centered Gaussian. -/
theorem gevrey_core_harmonic_mean_unique :
    (∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2)
    (A : Set ℝ) (hA : IsFiniteIntervalUnion A)
    (T : ℝ) (hT : 0 < T) (hAT : ∃ e : ℝ, closure A ⊆ Set.Ioo e (e + T)),
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    ∀ h : ℝ → ℂ, SupportedCM S hS A T h →
      ∀ ε : ℝ, 0 < ε → ∃ φ : ℝ → ℂ, GevreyCoreFn σ A φ ∧
        intrinsicEnergy S hS T (fun x => h x - φ x) < ENNReal.ofReal ε) ∧
    (∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσ₁ : 1 < σ) (hσp : σ < p / 2) (s : ℝ)
    (r : CollaredRegion) (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ)
    (c : SmoothField r.collarPatch)
    (ν₁ ν₂ : Measure (SmoothField r.interiorPatch))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (μ₁ μ₂ : SmoothField r.interiorPatch)
    (h₁ : (c, μ₁) ∈ r.collarCompatibility) (h₂ : (c, μ₂) ∈ r.collarCompatibility)
    (G₀ : Measure (WeightedCircle (circleWeight hp hsc s) cell.period)) [IsGaussian G₀]
    (hcenter : ∀ L : WeightedCircle (circleWeight hp hsc s) cell.period →L[ℝ] ℝ, (∫ x, L x ∂G₀) = 0)
    (m₁ m₂ : WeightedCircle (circleWeight hp hsc s) cell.period),
    let S := NlsGge.Signed.evenSeries sc
    let hS : ∀ r, 0 < S r :=
      NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hsc
    (∀ᵐ v ∂ν₁, (c, v) ∈ r.admissibleCollarPairs χ cell (circleWeight hp hsc s)) →
    (∀ᵐ v ∂ν₂, (c, v) ∈ r.admissibleCollarPairs χ cell (circleWeight hp hsc s)) →
    (∀ v : CameronMartinSpace G₀, ∃ f : ℝ → ℂ,
      SupportedCM S hS (cellInterior r cell.origin) cell.period f ∧
      (cameronMartinInclusion G₀ v : ℤ → ℂ) = cellFourierCoeff cell.period f ∧
      ‖v‖ ^ 2 = (intrinsicEnergy S hS cell.period f).toReal) →
    (m₁ : ℤ → ℂ) = periodicFourierCoeff cell.period (localizedField r χ cell c μ₁ h₁) →
    (m₂ : ℤ → ℂ) = periodicFourierCoeff cell.period (localizedField r χ cell c μ₂ h₂) →
    GevreyHarmonic sc σ (cellInterior r cell.origin) (localizedField r χ cell c μ₁ h₁) →
    GevreyHarmonic sc σ (cellInterior r cell.origin) (localizedField r χ cell c μ₂ h₂) →
    ν₁.map (localizedCoeffMap r χ cell (circleWeight hp hsc s) c) = G₀.map (fun x => m₁ + x) →
    ν₂.map (localizedCoeffMap r χ cell (circleWeight hp hsc s) c) = G₀.map (fun x => m₂ + x) →
    ν₁ ≪ ν₂ → ν₂ ≪ ν₁ →
    μ₁ = μ₂ ∧ m₁ = m₂ ∧ ν₁ = ν₂) :=
  ⟨gevrey_core_dense, gevrey_harmonic_means_unique⟩

end Combined

end NlsGge.Specification
