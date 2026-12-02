import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Convolution

/-!
S2-016 prerequisite candidate. Not compiled or accepted proof evidence.

The ordinary Fourier integral on L¹∩L² is identified with mathlib's genuine
L² Fourier isometry by testing the distributional identity against compactly
supported smooth functions. No compatibility equality is an assumption.

Mathlib uses exp(-2πixη). The literal source integral uses exp(-iξx),
and the last theorem records ξ=2πη explicitly.
-/

noncomputable section

open MeasureTheory SchwartzMap FourierTransform
open scoped Topology ComplexInnerProductSpace ContDiff

namespace LLFPFourierCompatibilityCandidate

lemma integral_fourier_mul_schwartz {f : ℝ → ℂ} (hf : Integrable f)
    (g : 𝓢(ℝ, ℂ)) :
    (∫ ξ : ℝ, (𝓕 f) ξ * g ξ) = ∫ x : ℝ, f x * (𝓕 g) x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf g.integrable

lemma ordinary_fourier_continuous {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f)
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

lemma l2_fourier_schwartz_pairing {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) (g : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, g x * (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume) x) =
      ∫ x : ℝ, g x * (𝓕 f) x := by
  let u : Lp (α := ℝ) ℂ 2 volume := h₂.toLp f
  have hdist := congrArg (fun T : 𝓢'(ℝ, ℂ) => T g)
    (MeasureTheory.Lp.fourier_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourier_apply,
    MeasureTheory.Lp.toTemperedDistribution_apply, smul_eq_mul] at hdist
  have hswap : (∫ x : ℝ, g x * (𝓕 f) x) = ∫ x : ℝ, (𝓕 g) x * f x := by
    simpa only [mul_comm] using integral_fourier_mul_schwartz h₁ g
  have hcoe : (∫ x : ℝ, (𝓕 g) x * u x) = ∫ x : ℝ, (𝓕 g) x * f x := by
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx]
  exact hdist.symm.trans (hcoe.trans hswap.symm)

/-- Compatibility is a.e. equality of actual representatives, not pointwise
equality chosen by the quotient representation. -/
theorem fourier_toLp_ae_eq_fourier {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume] (𝓕 f : ℝ → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume)).locallyIntegrable
      (by norm_num)
  · exact (ordinary_fourier_continuous h₁).locallyIntegrable
  · intro g hg hc
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    have hh := l2_fourier_schwartz_pairing h₁ h₂ (hc'.toSchwartzMap hg')
    have htest : ∀ x : ℝ, (hc'.toSchwartzMap hg') x = (g x : ℂ) := fun _ => rfl
    simpa only [htest, Complex.real_smul] using hh

theorem ordinary_fourier_memLp {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    MemLp (𝓕 f : ℝ → ℂ) 2 volume := by
  exact (memLp_congr_ae (fourier_toLp_ae_eq_fourier h₁ h₂)).mp
    (Lp.memLp (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume))

theorem ordinary_fourier_toLp_eq {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    (ordinary_fourier_memLp h₁ h₂).toLp (𝓕 f : ℝ → ℂ) =
      (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume) := by
  apply Lp.ext
  exact (ordinary_fourier_memLp h₁ h₂).coeFn_toLp.trans
    (fourier_toLp_ae_eq_fourier h₁ h₂).symm

/-- The literal source Fourier phase exp(-iξx). It is consumed analytically
only after integrability has been established. -/
def sourceFourierIntegral (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (((-(ξ * x) : ℝ) : ℂ) * Complex.I) * f x

theorem sourceFourierIntegral_two_pi (f : ℝ → ℂ) (η : ℝ) :
    sourceFourierIntegral f (2 * Real.pi * η) = (𝓕 f) η := by
  unfold sourceFourierIntegral
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  have he : -((2 * Real.pi * η) * x) = -2 * Real.pi * x * η := by ring
  rw [he]
  simp only [smul_eq_mul]

theorem sourceFourierIntegral_eq_scaled_mathlib (f : ℝ → ℂ) (ξ : ℝ) :
    sourceFourierIntegral f ξ = (𝓕 f) (ξ / (2 * Real.pi)) := by
  have hπ : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have he : 2 * Real.pi * (ξ / (2 * Real.pi)) = ξ := by
    field_simp [hπ]
  simpa only [he] using sourceFourierIntegral_two_pi f (ξ / (2 * Real.pi))

theorem fourier_toLp_ae_eq_source_fourier {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume]
      (fun η : ℝ => sourceFourierIntegral f (2 * Real.pi * η)) := by
  simpa only [sourceFourierIntegral_two_pi] using fourier_toLp_ae_eq_fourier h₁ h₂

end LLFPFourierCompatibilityCandidate
