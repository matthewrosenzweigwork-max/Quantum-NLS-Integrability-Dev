import LiebLiniger.FixedPeriod.Spectral.HilbertMultiplierLimit
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
LLFP-S2-017: strong L² convergence of the same physical truncated Hilbert
integrals. Values at nonpositive cutoffs are explicit zero extensions used
only to totalize the real-parameter Lp family. No improper Bochner integral
is introduced. Classical principal-value existence remains a separate input.
-/

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology Interval

namespace LLFPTruncatedHilbertCandidate

lemma zeroCutoffMultiplier_measurable :
    Measurable (fun η : ℝ => hilbertMultiplier 0 (2 * Real.pi * η)) := by
  have hx : Measurable (fun η : ℝ => 2 * Real.pi * η) := by fun_prop
  have hs : Measurable (fun η : ℝ => Real.sign (2 * Real.pi * η)) := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt hx measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const hx) measurable_const measurable_const)
  have he : (fun η : ℝ => hilbertMultiplier 0 (2 * Real.pi * η)) =
      (fun η : ℝ => (-Complex.I * (Real.pi : ℂ)) * (Real.sign (2 * Real.pi * η) : ℂ)) := by
    funext η
    exact hilbertMultiplier_zero_cutoff (2 * Real.pi * η)
  rw [he]
  have hc : Measurable (fun η : ℝ => (Real.sign (2 * Real.pi * η) : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.continuous.measurable.comp hs
  change Measurable ((fun _ : ℝ => -Complex.I * (Real.pi : ℂ)) *
    (fun η : ℝ => (Real.sign (2 * Real.pi * η) : ℂ)))
  exact measurable_const.mul hc

lemma norm_zeroCutoffMultiplier_le (ξ : ℝ) : ‖hilbertMultiplier 0 ξ‖ ≤ 8 := by
  have ht : Tendsto (fun δ : ℝ => hilbertMultiplier δ ξ) (𝓝[>] 0)
      (𝓝 (hilbertMultiplier 0 ξ)) := by
    rw [hilbertMultiplier_zero_cutoff ξ]
    exact hilbertMultiplier_tendsto_zero_pos ξ
  apply le_of_tendsto ht.norm
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact norm_hilbertMultiplier_le hδ ξ

lemma zeroCutoff_product_memLp (u : Lp (α := ℝ) ℂ 2 volume) :
    MemLp (hilbertMultiplierProduct u 0) 2 volume :=
  bounded_multiplier_memLp u zeroCutoffMultiplier_measurable.aestronglyMeasurable
    (fun η => norm_zeroCutoffMultiplier_le (2 * Real.pi * η))

/-- Totalized cutoff product, with its source value for every δ>0. -/
def cutoffMultiplierProduct (u : Lp (α := ℝ) ℂ 2 volume) (δ : ℝ) : ℝ → ℂ :=
  if 0 < δ then hilbertMultiplierProduct u δ else 0

lemma cutoff_product_memLp (u : Lp (α := ℝ) ℂ 2 volume) (δ : ℝ) :
    MemLp (cutoffMultiplierProduct u δ) 2 volume := by
  by_cases hδ : 0 < δ
  · simpa only [cutoffMultiplierProduct, if_pos hδ] using hilbertMultiplier_product_memLp u hδ
  · simp only [cutoffMultiplierProduct, if_neg hδ]
    exact MemLp.zero

lemma cutoffMultiplierProduct_sq_bound (u : Lp (α := ℝ) ℂ 2 volume)
    {δ : ℝ} (hδ : 0 < δ) (η : ℝ) :
    ‖cutoffMultiplierProduct u δ η - hilbertMultiplierProduct u 0 η‖ ^ 2 ≤ 256 * ‖u η‖ ^ 2 := by
  simp only [cutoffMultiplierProduct, if_pos hδ]
  exact norm_mul_sub_mul_sq_le _ _ _ (norm_hilbertMultiplier_le hδ (2 * Real.pi * η))
    (norm_zeroCutoffMultiplier_le (2 * Real.pi * η))

lemma cutoffMultiplierProduct_tendsto (u : Lp (α := ℝ) ℂ 2 volume) (η : ℝ) :
    Tendsto (fun δ : ℝ => cutoffMultiplierProduct u δ η) (𝓝[>] 0)
      (𝓝 (hilbertMultiplierProduct u 0 η)) := by
  have ht : Tendsto (fun δ : ℝ => hilbertMultiplier δ (2 * Real.pi * η) * u η)
      (𝓝[>] 0) (𝓝 (hilbertMultiplier 0 (2 * Real.pi * η) * u η)) := by
    rw [hilbertMultiplier_zero_cutoff]
    exact (hilbertMultiplier_tendsto_zero_pos (2 * Real.pi * η)).mul_const (u η)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  change hilbertMultiplier δ (2 * Real.pi * η) * u η = cutoffMultiplierProduct u δ η
  rw [cutoffMultiplierProduct, if_pos hδ]
  rfl

/-- Dominated convergence in the Fourier L² space, at the positive cutoff filter. -/
theorem cutoff_product_tendsto_L2 (u : Lp (α := ℝ) ℂ 2 volume) :
    Tendsto (fun δ : ℝ => (cutoff_product_memLp u δ).toLp (cutoffMultiplierProduct u δ))
      (𝓝[>] 0) (𝓝 ((zeroCutoff_product_memLp u).toLp (hilbertMultiplierProduct u 0))) := by
  have hbi : Integrable (fun η : ℝ => 256 * ‖u η‖ ^ 2) volume :=
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)).const_mul 256)
  have hmeas (δ : ℝ) : AEStronglyMeasurable
      (fun η : ℝ => ‖cutoffMultiplierProduct u δ η - hilbertMultiplierProduct u 0 η‖ ^ 2) volume := by
    simpa only [Pi.sub_apply, Pi.pow_apply] using!
      ((cutoff_product_memLp u δ).aestronglyMeasurable.sub
        (zeroCutoff_product_memLp u).aestronglyMeasurable).norm.pow 2
  have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᵐ η : ℝ,
      ‖cutoffMultiplierProduct u δ η - hilbertMultiplierProduct u 0 η‖ ^ 2 ≤ 256 * ‖u η‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Eventually.of_forall (cutoffMultiplierProduct_sq_bound u hδ)
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (fun η : ℝ => 256 * ‖u η‖ ^ 2)
    (F := fun δ η : ℝ => ‖cutoffMultiplierProduct u δ η - hilbertMultiplierProduct u 0 η‖ ^ 2)
    (f := fun _ : ℝ => (0 : ℝ)) (Eventually.of_forall hmeas)
    (by
      filter_upwards [hb] with δ hδ
      filter_upwards [hδ] with η hη
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg
        (‖cutoffMultiplierProduct u δ η - hilbertMultiplierProduct u 0 η‖))] using hη)
    hbi (Eventually.of_forall fun η => by
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
        (((cutoffMultiplierProduct_tendsto u η).sub_const (hilbertMultiplierProduct u 0 η)).norm.pow 2))
  simp only [integral_zero] at hi
  have he (δ : ℝ) :
      ‖(cutoff_product_memLp u δ).toLp (cutoffMultiplierProduct u δ) -
        (zeroCutoff_product_memLp u).toLp (hilbertMultiplierProduct u 0)‖ ^ 2 =
      ∫ η : ℝ, ‖cutoffMultiplierProduct u δ η - hilbertMultiplierProduct u 0 η‖ ^ 2 := by
    rw [← MemLp.toLp_sub]
    exact norm_sq_toLp_eq_integral ((cutoff_product_memLp u δ).sub (zeroCutoff_product_memLp u))
  have hs : Tendsto (fun δ : ℝ =>
      ‖(cutoff_product_memLp u δ).toLp (cutoffMultiplierProduct u δ) -
        (zeroCutoff_product_memLp u).toLp (hilbertMultiplierProduct u 0)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [he] using hi
  have hn := (Real.continuous_sqrt.tendsto 0).comp hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn

/-- Canonical Hilbert transform, with source multiplier −iπ sign ξ. -/
def hilbertTransformLp (u : Lp (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume :=
  𝓕⁻ ((zeroCutoff_product_memLp (𝓕 u)).toLp (hilbertMultiplierProduct (𝓕 u) 0))

theorem hilbertTransformLp_fourier (u : Lp (α := ℝ) ℂ 2 volume) :
    (𝓕 (hilbertTransformLp u) : Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume]
      (fun η : ℝ => (-Complex.I * (Real.pi : ℂ) * (Real.sign (2 * Real.pi * η) : ℂ)) * (𝓕 u) η) := by
  rw [hilbertTransformLp, fourier_fourierInv_eq]
  filter_upwards [(zeroCutoff_product_memLp (𝓕 u)).coeFn_toLp] with η hη
  rw [hη]
  exact congrArg (fun z : ℂ => z * (𝓕 u) η) (hilbertMultiplier_zero_cutoff (2 * Real.pi * η))

/-- The literal physical Hδ in L² for δ>0, zero outside its cutoff domain. -/
def truncatedHilbertLp {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) (δ : ℝ) :
    Lp (α := ℝ) ℂ 2 volume :=
  if hδ : 0 < δ then (truncatedHilbert_memLp h₁ h₂ hδ).toLp (truncatedHilbert f δ) else 0

lemma truncatedHilbertLp_pos {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    truncatedHilbertLp h₁ h₂ δ = (truncatedHilbert_memLp h₁ h₂ hδ).toLp (truncatedHilbert f δ) := by
  simp only [truncatedHilbertLp, dif_pos hδ]

lemma truncatedHilbertLp_eq_fourierInv {f : ℝ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    truncatedHilbertLp h₁ h₂ δ =
      𝓕⁻ ((cutoff_product_memLp (𝓕 (h₂.toLp f)) δ).toLp (cutoffMultiplierProduct (𝓕 (h₂.toLp f)) δ)) := by
  rw [truncatedHilbertLp_pos h₁ h₂ hδ]
  have he : 𝓕 ((truncatedHilbert_memLp h₁ h₂ hδ).toLp (truncatedHilbert f δ)) =
      (cutoff_product_memLp (𝓕 (h₂.toLp f)) δ).toLp
        (cutoffMultiplierProduct (𝓕 (h₂.toLp f)) δ) := by
    apply Lp.ext
    filter_upwards [truncated_hilbert_fourier h₁ h₂ hδ,
      (cutoff_product_memLp (𝓕 (h₂.toLp f)) δ).coeFn_toLp] with η hη hk
    rw [hη, hk]
    simp only [cutoffMultiplierProduct, if_pos hδ, hilbertMultiplierProduct]
  rw [← he, fourierInv_fourier_eq]

/-- Strong L² convergence of the actual absolutely defined physical operators. -/
theorem truncated_hilbert_tendsto_L2 {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    Tendsto (truncatedHilbertLp h₁ h₂) (𝓝[>] 0) (𝓝 (hilbertTransformLp (h₂.toLp f))) := by
  have ht := ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _).comp
    (cutoff_product_tendsto_L2 (𝓕 (h₂.toLp f)))
  change Tendsto (fun δ : ℝ => 𝓕⁻ ((cutoff_product_memLp (𝓕 (h₂.toLp f)) δ).toLp
    (cutoffMultiplierProduct (𝓕 (h₂.toLp f)) δ))) (𝓝[>] 0)
    (𝓝 (hilbertTransformLp (h₂.toLp f))) at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact (truncatedHilbertLp_eq_fourierInv h₁ h₂ hδ).symm

/-- Scalar extension of the source real density, without changing its representative. -/
def complexDensity (ρ : ℝ → ℝ) : ℝ → ℂ := fun r => (ρ r : ℂ)

lemma complexDensity_integrable {ρ : ℝ → ℝ} (h₁ : Integrable ρ) : Integrable (complexDensity ρ) :=
  h₁.ofReal

lemma complexDensity_memLp {ρ : ℝ → ℝ} (h₂ : MemLp ρ 2 volume) :
    MemLp (complexDensity ρ) 2 volume := h₂.ofReal

lemma complexDensity_toLp {ρ : ℝ → ℝ} (h₂ : MemLp ρ 2 volume) :
    (complexDensity_memLp h₂).toLp (complexDensity ρ) = Complex.ofRealCLM.compLp (h₂.toLp ρ) := by
  apply Lp.ext
  filter_upwards [(complexDensity_memLp h₂).coeFn_toLp, Complex.ofRealCLM.coeFn_compLp (h₂.toLp ρ),
    h₂.coeFn_toLp] with r hc hp hr
  rw [hc, hp, hr]
  rfl

lemma realTruncatedHilbert_memLp {ρ : ℝ → ℝ}
    (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    MemLp (realTruncatedHilbert ρ δ) 2 volume := by
  have hr := (truncatedHilbert_memLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) hδ).re
  have he : (fun r : ℝ => RCLike.re (truncatedHilbert (complexDensity ρ) δ r)) =
      realTruncatedHilbert ρ δ := by
    funext r
    change (truncatedHilbert (fun s => (ρ s : ℂ)) δ r).re = realTruncatedHilbert ρ δ r
    rw [← realTruncatedHilbert_complex]
    rfl
  rwa [he] at hr

/-- Canonical real Hilbert transform, obtained by the continuous real-part map. -/
def realHilbertTransformLp (u : Lp (α := ℝ) ℝ 2 volume) : Lp (α := ℝ) ℝ 2 volume :=
  Complex.reCLM.compLp (hilbertTransformLp (Complex.ofRealCLM.compLp u))

/-- Literal real source integral in L² at each positive cutoff. -/
def realTruncatedHilbertLp {ρ : ℝ → ℝ} (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume) (δ : ℝ) :
    Lp (α := ℝ) ℝ 2 volume :=
  if hδ : 0 < δ then (realTruncatedHilbert_memLp h₁ h₂ hδ).toLp (realTruncatedHilbert ρ δ) else 0

lemma realTruncatedHilbertLp_pos {ρ : ℝ → ℝ} (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    realTruncatedHilbertLp h₁ h₂ δ =
      (realTruncatedHilbert_memLp h₁ h₂ hδ).toLp (realTruncatedHilbert ρ δ) := by
  simp only [realTruncatedHilbertLp, dif_pos hδ]

lemma complexTruncatedHilbertLp_real_ae {ρ : ℝ → ℝ} (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ : ℝ → ℂ) =ᵐ[volume]
      (fun r : ℝ => (realTruncatedHilbert ρ δ r : ℂ)) := by
  rw [truncatedHilbertLp_pos _ _ hδ]
  filter_upwards [(truncatedHilbert_memLp (complexDensity_integrable h₁)
    (complexDensity_memLp h₂) hδ).coeFn_toLp] with r hr
  rw [hr]
  exact (realTruncatedHilbert_complex ρ δ r).symm

lemma realTruncatedHilbertLp_eq_re {ρ : ℝ → ℝ} (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume)
    (δ : ℝ) :
    realTruncatedHilbertLp h₁ h₂ δ = Complex.reCLM.compLp
      (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ) := by
  by_cases hδ : 0 < δ
  · rw [realTruncatedHilbertLp_pos h₁ h₂ hδ]
    apply Lp.ext
    filter_upwards [(realTruncatedHilbert_memLp h₁ h₂ hδ).coeFn_toLp,
      Complex.reCLM.coeFn_compLp
        (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ),
      complexTruncatedHilbertLp_real_ae h₁ h₂ hδ] with r hl hr hc
    rw [hl, hr, hc]
    rfl
  · simp only [realTruncatedHilbertLp, truncatedHilbertLp, dif_neg hδ]
    exact (map_zero (Complex.reCLM.compLpL 2 volume)).symm

/-- Strong L² convergence in the real source carrier, with only L¹∩L² hypotheses. -/
theorem real_truncated_hilbert_tendsto_L2 {ρ : ℝ → ℝ}
    (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume) :
    Tendsto (realTruncatedHilbertLp h₁ h₂) (𝓝[>] 0)
      (𝓝 (realHilbertTransformLp (h₂.toLp ρ))) := by
  have ht := ((Complex.reCLM.compLpL 2 volume).continuous.tendsto _).comp
    (truncated_hilbert_tendsto_L2 (complexDensity_integrable h₁) (complexDensity_memLp h₂))
  change Tendsto (fun δ : ℝ => Complex.reCLM.compLp
    (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ)) (𝓝[>] 0)
    (𝓝 (Complex.reCLM.compLp (hilbertTransformLp
      ((complexDensity_memLp h₂).toLp (complexDensity ρ))))) at ht
  rw [complexDensity_toLp] at ht
  change Tendsto (fun δ : ℝ => Complex.reCLM.compLp
    (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ)) (𝓝[>] 0)
    (𝓝 (realHilbertTransformLp (h₂.toLp ρ))) at ht
  exact ht.congr' (Eventually.of_forall fun δ => (realTruncatedHilbertLp_eq_re h₁ h₂ δ).symm)

/-- The complex canonical transform is real for a real L¹∩L² source density. -/
theorem realHilbertTransformLp_complex {ρ : ℝ → ℝ}
    (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume) :
    Complex.ofRealCLM.compLp (realHilbertTransformLp (h₂.toLp ρ)) =
      hilbertTransformLp ((complexDensity_memLp h₂).toLp (complexDensity ρ)) := by
  let P : Lp (α := ℝ) ℂ 2 volume →L[ℝ] Lp (α := ℝ) ℂ 2 volume :=
    (Complex.ofRealCLM.compLpL 2 volume).comp (Complex.reCLM.compLpL 2 volume)
  have he {δ : ℝ} (hδ : 0 < δ) :
      P (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ) =
      truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ := by
    change Complex.ofRealCLM.compLp (Complex.reCLM.compLp
      (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ)) = _
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp
        (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ)),
      Complex.reCLM.coeFn_compLp
        (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂) δ),
      complexTruncatedHilbertLp_real_ae h₁ h₂ hδ] with r ho hr hc
    rw [ho, hr, hc]
    rfl
  have ht := truncated_hilbert_tendsto_L2 (complexDensity_integrable h₁) (complexDensity_memLp h₂)
  have hp := (P.continuous.tendsto _).comp ht
  have hp' : Tendsto (truncatedHilbertLp (complexDensity_integrable h₁) (complexDensity_memLp h₂))
      (𝓝[>] 0) (𝓝 (P (hilbertTransformLp ((complexDensity_memLp h₂).toLp (complexDensity ρ))))) := by
    apply hp.congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact he hδ
  have hu := tendsto_nhds_unique hp' ht
  change Complex.ofRealCLM.compLp (Complex.reCLM.compLp
    (hilbertTransformLp ((complexDensity_memLp h₂).toLp (complexDensity ρ)))) = _ at hu
  rw [complexDensity_toLp] at hu ⊢
  exact hu

/-- Source Fourier characterization of the real Hilbert transform after scalar extension. -/
theorem realHilbertTransformLp_fourier {ρ : ℝ → ℝ}
    (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume) :
    (𝓕 (Complex.ofRealCLM.compLp (realHilbertTransformLp (h₂.toLp ρ))) :
      Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume]
      (fun η : ℝ => (-Complex.I * (Real.pi : ℂ) * (Real.sign (2 * Real.pi * η) : ℂ)) *
        (𝓕 ((complexDensity_memLp h₂).toLp (complexDensity ρ))) η) := by
  rw [realHilbertTransformLp_complex h₁ h₂]
  exact hilbertTransformLp_fourier ((complexDensity_memLp h₂).toLp (complexDensity ρ))

/-- Conditional transfer only: the classical S2-006 PV provider remains OPEN.
When that provider supplies the full positive-cutoff pointwise limit, it agrees
with the canonical L² representative at ρ-almost every point. -/
theorem realHilbertTransformLp_eq_pv {ρ pv : ℝ → ℝ}
    (h₁ : Integrable ρ) (h₂ : MemLp ρ 2 volume)
    (hpv : ∀ᵐ r ∂volume.withDensity (fun s : ℝ => ENNReal.ofReal (ρ s)),
      Tendsto (fun δ : ℝ => realTruncatedHilbert ρ δ r) (𝓝[>] 0) (𝓝 (pv r))) :
    pv =ᵐ[volume.withDensity (fun s : ℝ => ENNReal.ofReal (ρ s))]
      (realHilbertTransformLp (h₂.toLp ρ) : ℝ → ℝ) := by
  obtain ⟨δ, hδ, hr⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (real_truncated_hilbert_tendsto_L2 h₁ h₂)).exists_seq_tendsto_ae'
  have hc : ∀ᵐ r : ℝ, ∀ n : ℕ, 0 < δ n →
      realTruncatedHilbertLp h₁ h₂ (δ n) r = realTruncatedHilbert ρ (δ n) r := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 0 < δ n
    · filter_upwards [(realTruncatedHilbert_memLp h₁ h₂ hn).coeFn_toLp] with r hr
      intro _
      rw [realTruncatedHilbertLp_pos h₁ h₂ hn]
      exact hr
    · exact Eventually.of_forall fun _ h => (hn h).elim
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < δ n := hδ.eventually self_mem_nhdsWithin
  have hac := withDensity_absolutelyContinuous volume (fun s : ℝ => ENNReal.ofReal (ρ s))
  filter_upwards [hpv, hac.ae_le hr, hac.ae_le hc] with r hp hr hc
  have hs : Tendsto (fun n : ℕ => realTruncatedHilbert ρ (δ n) r) atTop
      (𝓝 (realHilbertTransformLp (h₂.toLp ρ) r)) := by
    apply hr.congr'
    filter_upwards [hpos] with n hn
    exact hc n hn
  exact tendsto_nhds_unique (hp.comp hδ) hs

end LLFPTruncatedHilbertCandidate
