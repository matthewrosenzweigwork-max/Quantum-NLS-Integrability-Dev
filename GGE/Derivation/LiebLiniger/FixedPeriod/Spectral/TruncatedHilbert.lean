import LiebLiniger.FixedPeriod.Spectral.FourierCompatibility
import LiebLiniger.FixedPeriod.Spectral.DampedSine
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
Concrete reconstruction candidate for LLFP-S2-016. The physical operator and
the finite cutoff use exactly δ<|r-s| and δ<|r-s|<R. Complex-valued functions
are used for Fourier analysis; the literal real-density specialization is
recorded below. The full identification is assembled from finite cutoffs.
-/

noncomputable section

open MeasureTheory Set Filter FourierTransform
open scoped Topology Convolution Interval

namespace LLFPTruncatedHilbertCandidate

def hilbertTailKernel (δ t : ℝ) : ℂ :=
  if δ < |t| then (t : ℂ)⁻¹ else 0

def hilbertFiniteKernel (δ R t : ℝ) : ℂ :=
  if δ < |t| ∧ |t| < R then (t : ℂ)⁻¹ else 0

def truncatedHilbert (f : ℝ → ℂ) (δ r : ℝ) : ℂ :=
  ∫ s in {s : ℝ | δ < |r - s|}, f s / ((r - s : ℝ) : ℂ)

def finiteTruncatedHilbert (f : ℝ → ℂ) (δ R r : ℝ) : ℂ :=
  ∫ s in {s : ℝ | δ < |r - s| ∧ |r - s| < R}, f s / ((r - s : ℝ) : ℂ)

def realTruncatedHilbert (ρ : ℝ → ℝ) (δ r : ℝ) : ℝ :=
  ∫ s in {s : ℝ | δ < |r - s|}, ρ s / (r - s)

lemma realTruncatedHilbert_complex (ρ : ℝ → ℝ) (δ r : ℝ) :
    (realTruncatedHilbert ρ δ r : ℂ) = truncatedHilbert (fun s => (ρ s : ℂ)) δ r := by
  unfold realTruncatedHilbert truncatedHilbert
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with s
  push_cast
  rfl

lemma measurable_hilbertTailKernel (δ : ℝ) : Measurable (hilbertTailKernel δ) := by
  unfold hilbertTailKernel
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

lemma measurable_hilbertFiniteKernel (δ R : ℝ) : Measurable (hilbertFiniteKernel δ R) := by
  unfold hilbertFiniteKernel
  have hm : MeasurableSet {t : ℝ | δ < |t| ∧ |t| < R} := by
    change MeasurableSet ({t : ℝ | δ < |t|} ∩ {t : ℝ | |t| < R})
    exact (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  exact Measurable.ite hm (by fun_prop) measurable_const

lemma norm_hilbertTailKernel_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ‖hilbertTailKernel δ t‖ ≤ 1 / δ := by
  by_cases ht : δ < |t|
  · simpa only [hilbertTailKernel, if_pos ht, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, one_div] using one_div_le_one_div_of_le hδ ht.le
  · simp only [hilbertTailKernel, if_neg ht, norm_zero]
    positivity

lemma norm_hilbertFiniteKernel_le {δ : ℝ} (hδ : 0 < δ) (R t : ℝ) :
    ‖hilbertFiniteKernel δ R t‖ ≤ 1 / δ := by
  by_cases ht : δ < |t| ∧ |t| < R
  · simpa only [hilbertFiniteKernel, if_pos ht, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, one_div] using one_div_le_one_div_of_le hδ ht.1.le
  · simp only [hilbertFiniteKernel, if_neg ht, norm_zero]
    positivity

lemma hilbertFiniteKernel_integrable {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    Integrable (hilbertFiniteKernel δ R) := by
  have hb : Integrable ((Icc (-R) R).indicator (fun _ : ℝ => (1 / δ : ℝ))) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne) :
      IntegrableOn (fun _ : ℝ => (1 / δ : ℝ)) (Icc (-R) R)).integrable_indicator
      measurableSet_Icc
  refine hb.mono' (measurable_hilbertFiniteKernel δ R).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    by_cases ht : δ < |t| ∧ |t| < R
    · have htR : t ∈ Icc (-R) R := abs_le.mp ht.2.le
      rw [indicator_of_mem htR]
      exact norm_hilbertFiniteKernel_le hδ R t
    · simp only [hilbertFiniteKernel, if_neg ht, norm_zero]
      exact indicator_nonneg (fun _ _ => (one_div_pos.mpr hδ).le) t

lemma integrable_product_bounded_kernel {f k : ℝ → ℂ} (hf : Integrable f)
    (hk : Measurable k) {C : ℝ} (hC : ∀ t, ‖k t‖ ≤ C) (r : ℝ) :
    Integrable (fun s : ℝ => f s * k (r - s)) := by
  refine (hf.norm.mul_const C).mono'
    (hf.aestronglyMeasurable.mul
      (hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun s => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (r - s)) (norm_nonneg (f s))

lemma norm_integral_product_bounded_kernel {f k : ℝ → ℂ} (hf : Integrable f)
    (hk : Measurable k) {C : ℝ} (hC : ∀ t, ‖k t‖ ≤ C) (r : ℝ) :
    ‖∫ s : ℝ, f s * k (r - s)‖ ≤ (∫ s : ℝ, ‖f s‖) * C := by
  have hb := norm_integral_le_of_norm_le (f := fun s : ℝ => f s * k (r - s))
    (hf.norm.mul_const C)
    (Eventually.of_forall fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (r - s)) (norm_nonneg (f s)))
  simpa only [integral_mul_const] using hb

lemma truncatedHilbert_eq_convolution (f : ℝ → ℂ) (δ r : ℝ) :
    truncatedHilbert f δ r = (f ⋆[ContinuousLinearMap.mul ℂ ℂ] hilbertTailKernel δ) r := by
  have hm : MeasurableSet {s : ℝ | δ < |r - s|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [truncatedHilbert, ← integral_indicator hm, convolution_def]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : δ < |r - s|
  · simp [Set.indicator, hilbertTailKernel, hs, ContinuousLinearMap.mul_apply', div_eq_mul_inv]
  · simp [Set.indicator, hilbertTailKernel, hs, ContinuousLinearMap.mul_apply']

lemma finiteTruncatedHilbert_eq_convolution (f : ℝ → ℂ) (δ R r : ℝ) :
    finiteTruncatedHilbert f δ R r =
      (f ⋆[ContinuousLinearMap.mul ℂ ℂ] hilbertFiniteKernel δ R) r := by
  have hm : MeasurableSet {s : ℝ | δ < |r - s| ∧ |r - s| < R} := by
    change MeasurableSet ({s : ℝ | δ < |r - s|} ∩ {s : ℝ | |r - s| < R})
    have habs : Measurable (fun s : ℝ => |r - s|) :=
      continuous_abs.measurable.comp (measurable_const.sub measurable_id)
    exact (measurableSet_lt measurable_const habs).inter
      (measurableSet_lt habs measurable_const)
  rw [finiteTruncatedHilbert, ← integral_indicator hm, convolution_def]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : δ < |r - s| ∧ |r - s| < R
  · simp [Set.indicator, hilbertFiniteKernel, hs, ContinuousLinearMap.mul_apply', div_eq_mul_inv]
  · simp [Set.indicator, hilbertFiniteKernel, hs, ContinuousLinearMap.mul_apply']

lemma truncatedHilbert_integrableAt {f : ℝ → ℂ} (hf : Integrable f)
    {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    IntegrableOn (fun s : ℝ => f s / ((r - s : ℝ) : ℂ)) {s : ℝ | δ < |r - s|} := by
  have hm : MeasurableSet {s : ℝ | δ < |r - s|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [← integrable_indicator_iff hm]
  have hi := integrable_product_bounded_kernel hf (measurable_hilbertTailKernel δ)
    (norm_hilbertTailKernel_le hδ) r
  apply hi.congr
  exact Eventually.of_forall fun s => by
    by_cases hs : δ < |r - s|
    · simp [Set.indicator, hilbertTailKernel, hs, div_eq_mul_inv]
    · simp [Set.indicator, hilbertTailKernel, hs]

lemma finiteTruncatedHilbert_tendsto {f : ℝ → ℂ} (hf : Integrable f)
    {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Tendsto (fun R : ℝ => finiteTruncatedHilbert f δ R r) atTop
      (𝓝 (truncatedHilbert f δ r)) := by
  have hm (R : ℝ) : AEStronglyMeasurable
      (fun s : ℝ => f s * hilbertFiniteKernel δ R (r - s)) volume :=
    hf.aestronglyMeasurable.mul
      ((measurable_hilbertFiniteKernel δ R).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have ht : ∀ᵐ s : ℝ, Tendsto
      (fun R : ℝ => f s * hilbertFiniteKernel δ R (r - s)) atTop
      (𝓝 (f s * hilbertTailKernel δ (r - s))) := by
    exact Eventually.of_forall fun s => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop |r - s|] with R hR
      simp only [hilbertFiniteKernel, hilbertTailKernel, hR, and_true]
  have hl := tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => ‖f s‖ * (1 / δ)) (Eventually.of_forall hm)
    (Eventually.of_forall fun R => Eventually.of_forall fun s => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_hilbertFiniteKernel_le hδ R (r - s)) (norm_nonneg _))
    (hf.norm.mul_const (1 / δ)) ht
  simpa only [finiteTruncatedHilbert_eq_convolution, truncatedHilbert_eq_convolution,
    convolution_def, ContinuousLinearMap.mul_apply'] using hl

lemma finiteTruncatedHilbert_integrable {f : ℝ → ℂ} (hf : Integrable f)
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : Integrable (finiteTruncatedHilbert f δ R) := by
  have he : finiteTruncatedHilbert f δ R =
      f ⋆[ContinuousLinearMap.mul ℂ ℂ] hilbertFiniteKernel δ R := by
    funext r
    exact finiteTruncatedHilbert_eq_convolution f δ R r
  rw [he]
  exact hf.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
    (hilbertFiniteKernel_integrable hδ R)

lemma norm_finiteTruncatedHilbert_le {f : ℝ → ℂ} (hf : Integrable f)
    {δ : ℝ} (hδ : 0 < δ) (R r : ℝ) :
    ‖finiteTruncatedHilbert f δ R r‖ ≤ (∫ s : ℝ, ‖f s‖) * (1 / δ) := by
  rw [finiteTruncatedHilbert_eq_convolution, convolution_def]
  simpa only [ContinuousLinearMap.mul_apply'] using norm_integral_product_bounded_kernel
    hf (measurable_hilbertFiniteKernel δ R) (norm_hilbertFiniteKernel_le hδ R) r

lemma finiteTruncatedHilbert_memLp {f : ℝ → ℂ} (hf : Integrable f)
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) : MemLp (finiteTruncatedHilbert f δ R) 2 volume := by
  have hg := finiteTruncatedHilbert_integrable hf hδ R
  rw [memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable]
  refine (hg.norm.const_mul ((∫ s : ℝ, ‖f s‖) * (1 / δ))).mono'
    (hg.aestronglyMeasurable.norm.pow 2) ?_
  exact Eventually.of_forall fun r => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq] using mul_le_mul_of_nonneg_right
      (norm_finiteTruncatedHilbert_le hf hδ R r) (norm_nonneg _)

theorem finiteTruncatedHilbert_fourier_kernel {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    (𝓕 ((finiteTruncatedHilbert_memLp h₁ hδ R).toLp (finiteTruncatedHilbert f δ R)) :
      Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume]
      (fun η : ℝ => (𝓕 (hilbertFiniteKernel δ R)) η *
        (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume) η) := by
  have hg := LLFPFourierCompatibilityCandidate.fourier_toLp_ae_eq_fourier
    (finiteTruncatedHilbert_integrable h₁ hδ R) (finiteTruncatedHilbert_memLp h₁ hδ R)
  have hf := LLFPFourierCompatibilityCandidate.fourier_toLp_ae_eq_fourier h₁ h₂
  have he : finiteTruncatedHilbert f δ R =
      f ⋆[ContinuousLinearMap.mul ℂ ℂ] hilbertFiniteKernel δ R := by
    funext r
    exact finiteTruncatedHilbert_eq_convolution f δ R r
  filter_upwards [hg, hf] with η hgη hfη
  rw [hgη, he, Real.fourier_mul_convolution_eq h₁ (hilbertFiniteKernel_integrable hδ R) η,
    ← hfη, mul_comm]

def finiteSineMultiplier (δ R ξ : ℝ) : ℂ :=
  (-2 * Complex.I) * ((∫ t in δ..R, Real.sin (ξ * t) / t : ℝ) : ℂ)

theorem sourceFourier_hilbertFiniteKernel {δ R : ℝ} (hδ : 0 < δ) (hR : δ < R) (ξ : ℝ) :
    LLFPFourierCompatibilityCandidate.sourceFourierIntegral (hilbertFiniteKernel δ R) ξ =
      finiteSineMultiplier δ R ξ := by
  let h : ℝ → ℂ := fun t => Complex.exp (((-(ξ * t) : ℝ) : ℂ) * Complex.I) / (t : ℂ)
  have hn : Continuous (fun t : ℝ => Complex.exp (((-(ξ * t) : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hc : Continuous (fun t : ℝ => (t : ℂ)) := by fun_prop
  have hp : ContinuousOn h (Icc δ R) := hn.continuousOn.div hc.continuousOn
    (fun t ht => Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hδ ht.1)))
  have hm : ContinuousOn h (Icc (-R) (-δ)) := hn.continuousOn.div hc.continuousOn
    (fun t ht => Complex.ofReal_ne_zero.mpr
      (ne_of_lt (lt_of_le_of_lt ht.2 (neg_neg_of_pos hδ))))
  have hpr : ContinuousOn (fun t => h (-t)) (Icc δ R) := by
    apply hm.comp continuous_neg.continuousOn
    intro t ht
    exact ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  have hs : {t : ℝ | δ < |t| ∧ |t| < R} = Ioo δ R ∪ Ioo (-R) (-δ) := by
    ext t
    simp only [mem_setOf_eq, mem_union, mem_Ioo]
    by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg ht]
      constructor
      · intro hh
        exact Or.inl hh
      · rintro (hh | hh)
        · exact hh
        · have hnδ : -δ < 0 := neg_neg_of_pos hδ
          linarith only [hh.2, ht, hnδ]
    · have ht' : t ≤ 0 := (lt_of_not_ge ht).le
      rw [abs_of_nonpos ht']
      constructor
      · intro hh
        right
        constructor <;> linarith only [hh.1, hh.2]
      · rintro (hh | hh)
        · linarith only [hh.1, hδ, ht']
        · constructor <;> linarith only [hh.1, hh.2]
  have hdis : Disjoint (Ioo δ R) (Ioo (-R) (-δ)) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    have ht1 : δ < t := ht.1
    have ht2 : t < -δ := ht'.2
    linarith only [ht1, ht2, hδ]
  have hmeas : MeasurableSet {t : ℝ | δ < |t| ∧ |t| < R} := by
    rw [hs]
    exact measurableSet_Ioo.union measurableSet_Ioo
  have hzero : LLFPFourierCompatibilityCandidate.sourceFourierIntegral (hilbertFiniteKernel δ R) ξ =
      ∫ t in {t : ℝ | δ < |t| ∧ |t| < R}, h t := by
    unfold LLFPFourierCompatibilityCandidate.sourceFourierIntegral
    rw [← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : δ < |t| ∧ |t| < R
    · simp [Set.indicator, hilbertFiniteKernel, ht, h, div_eq_mul_inv]
    · simp [Set.indicator, hilbertFiniteKernel, ht]
  have hpos : (∫ t in Ioo δ R, h t) = ∫ t in δ..R, h t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
  have hneg : (∫ t in Ioo (-R) (-δ), h t) = ∫ t in δ..R, h (-t) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (neg_le_neg hR.le)]
    exact (intervalIntegral.integral_comp_neg h).symm
  have hsum : LLFPFourierCompatibilityCandidate.sourceFourierIntegral (hilbertFiniteKernel δ R) ξ =
      ∫ t in δ..R, h t + h (-t) := by
    rw [hzero, hs, setIntegral_union hdis measurableSet_Ioo
      (hp.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hm.integrableOn_Icc.mono_set Ioo_subset_Icc_self), hpos, hneg]
    exact (intervalIntegral.integral_add (hp.intervalIntegrable_of_Icc hR.le)
      (hpr.intervalIntegrable_of_Icc hR.le)).symm
  rw [hsum, finiteSineMultiplier, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hR.le] at ht
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ ht.1)
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  dsimp [h]
  simp only [mul_neg, neg_neg, Complex.ofReal_neg]
  rw [← Complex.cos_sub_sin_I, ← Complex.cos_add_sin_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_neg]
  field_simp [htc]
  <;> ring

theorem fourier_hilbertFiniteKernel {δ R : ℝ} (hδ : 0 < δ) (hR : δ < R) (η : ℝ) :
    (𝓕 (hilbertFiniteKernel δ R)) η = finiteSineMultiplier δ R (2 * Real.pi * η) := by
  rw [← LLFPFourierCompatibilityCandidate.sourceFourierIntegral_two_pi]
  exact sourceFourier_hilbertFiniteKernel hδ hR (2 * Real.pi * η)

lemma sine_integral_scaling {ξ : ℝ} (hξ : ξ ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.sin (ξ * t) / t) =
      ∫ t in (ξ * a)..(ξ * b), Real.sin t / t := by
  have he : (fun t : ℝ => Real.sin (ξ * t) / t) =
      (fun t : ℝ => ξ * (Real.sin (ξ * t) / (ξ * t))) := by
    funext t
    by_cases ht : t = 0
    · simp [ht]
    · field_simp [hξ, ht]
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t : ℝ => Real.sin t / t) hξ]
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hξ, one_mul]

lemma sine_integral_neg_frequency (ξ a b : ℝ) :
    (∫ t in a..b, Real.sin ((-ξ) * t) / t) =
      -(∫ t in a..b, Real.sin (ξ * t) / t) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [neg_mul, Real.sin_neg, neg_div]

lemma abs_scaled_sine_integral_le_four {δ R : ℝ} (hδ : 0 < δ) (hR : δ < R) (ξ : ℝ) :
    |∫ t in δ..R, Real.sin (ξ * t) / t| ≤ 4 := by
  have hpos (c : ℝ) (hc : 0 < c) : |∫ t in δ..R, Real.sin (c * t) / t| ≤ 4 := by
    rw [sine_integral_scaling hc.ne' δ R]
    exact LLFPVariationCandidate.sine_integral_bound_four (c * δ) (c * R)
      (mul_nonneg hc.le hδ.le) (mul_lt_mul_of_pos_left hR hc)
  rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
  · have hh := hpos (-ξ) (neg_pos.mpr hξ)
    rwa [sine_integral_neg_frequency, abs_neg] at hh
  · simp [hξ]
  · exact hpos ξ hξ

theorem norm_finiteSineMultiplier_le {δ R : ℝ} (hδ : 0 < δ) (hR : δ < R) (ξ : ℝ) :
    ‖finiteSineMultiplier δ R ξ‖ ≤ 8 := by
  calc
    ‖finiteSineMultiplier δ R ξ‖ = 2 * |∫ t in δ..R, Real.sin (ξ * t) / t| := by
      unfold finiteSineMultiplier
      rw [norm_mul]
      norm_num [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 2 * 4 := mul_le_mul_of_nonneg_left (abs_scaled_sine_integral_le_four hδ hR ξ) (by norm_num)
    _ = 8 := by norm_num

lemma positive_scaled_sine_improper_exists (δ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ l : ℝ, Tendsto (fun R : ℝ => ∫ t in δ..R, Real.sin (ξ * t) / t) atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := LLFPVariationCandidate.sine_integral_improper_exists (ξ * δ)
  refine ⟨l, ?_⟩
  have hh := hl.comp (tendsto_id.const_mul_atTop hξ)
  simpa only [Function.comp_def, id_eq, sine_integral_scaling hξ.ne'] using hh

lemma scaled_sine_improper_exists (δ ξ : ℝ) :
    ∃ l : ℝ, Tendsto (fun R : ℝ => ∫ t in δ..R, Real.sin (ξ * t) / t) atTop (𝓝 l) := by
  rcases lt_trichotomy ξ 0 with hξ | hξ | hξ
  · obtain ⟨l, hl⟩ := positive_scaled_sine_improper_exists δ (neg_pos.mpr hξ)
    refine ⟨-l, ?_⟩
    have hh := hl.neg
    simpa only [sine_integral_neg_frequency, neg_neg] using hh
  · refine ⟨0, ?_⟩
    simpa only [hξ, zero_mul, Real.sin_zero, zero_div, intervalIntegral.integral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
  · exact positive_scaled_sine_improper_exists δ hξ

/-- The source improper sine tail; its existence is proved independently above. -/
def hilbertMultiplier (δ ξ : ℝ) : ℂ :=
  Filter.limUnder atTop (fun R : ℝ => finiteSineMultiplier δ R ξ)

theorem finiteSineMultiplier_tendsto (δ ξ : ℝ) :
    Tendsto (fun R : ℝ => finiteSineMultiplier δ R ξ) atTop (𝓝 (hilbertMultiplier δ ξ)) := by
  obtain ⟨l, hl⟩ := scaled_sine_improper_exists δ ξ
  have hh := ((Complex.ofRealCLM.continuous.tendsto l).comp hl).const_mul (-2 * Complex.I)
  have ht : Tendsto (fun R : ℝ => finiteSineMultiplier δ R ξ) atTop
      (𝓝 ((-2 * Complex.I) * (l : ℂ))) := by
    simpa only [Function.comp_def, finiteSineMultiplier, Complex.ofRealCLM_apply] using hh
  have he : hilbertMultiplier δ ξ = (-2 * Complex.I) * (l : ℂ) := ht.limUnder_eq
  rwa [he]

theorem norm_hilbertMultiplier_le {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    ‖hilbertMultiplier δ ξ‖ ≤ 8 := by
  apply le_of_tendsto (finiteSineMultiplier_tendsto δ ξ).norm
  filter_upwards [eventually_gt_atTop δ] with R hR
  exact norm_finiteSineMultiplier_le hδ hR ξ

lemma hilbertMultiplier_aestronglyMeasurable {δ : ℝ} (hδ : 0 < δ) :
    AEStronglyMeasurable (fun η : ℝ => hilbertMultiplier δ (2 * Real.pi * η)) volume := by
  let R : ℕ → ℝ := fun n => (n : ℝ) + (δ + 1)
  have hRn (n : ℕ) : δ < R n := by
    dsimp [R]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [hn]
  have hRt : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop (δ + 1) tendsto_natCast_atTop_atTop
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n : ℕ => fun η : ℝ => finiteSineMultiplier δ (R n) (2 * Real.pi * η))
  · intro n
    have hc := LLFPFourierCompatibilityCandidate.ordinary_fourier_continuous
      (hilbertFiniteKernel_integrable hδ (R n))
    have he : (fun η : ℝ => finiteSineMultiplier δ (R n) (2 * Real.pi * η)) =
        (𝓕 (hilbertFiniteKernel δ (R n)) : ℝ → ℂ) := by
      funext η
      exact (fourier_hilbertFiniteKernel hδ (hRn n) η).symm
    rw [he]
    exact hc.aestronglyMeasurable
  · exact Eventually.of_forall fun η =>
      (finiteSineMultiplier_tendsto δ (2 * Real.pi * η)).comp hRt

lemma norm_fourier_hilbertFiniteKernel_le {δ : ℝ} (hδ : 0 < δ) (R η : ℝ) :
    ‖(𝓕 (hilbertFiniteKernel δ R)) η‖ ≤ 8 := by
  by_cases hR : δ < R
  · rw [fourier_hilbertFiniteKernel hδ hR]
    exact norm_finiteSineMultiplier_le hδ hR (2 * Real.pi * η)
  · have he : hilbertFiniteKernel δ R = (0 : ℝ → ℂ) := by
      funext t
      have ht : ¬(δ < |t| ∧ |t| < R) := by
        rintro ⟨ht1, ht2⟩
        exact hR (lt_trans ht1 ht2)
      simp only [hilbertFiniteKernel, if_neg ht, Pi.zero_apply]
    rw [he, Real.fourier_eq]
    simp

lemma fourier_hilbertFiniteKernel_tendsto {δ : ℝ} (hδ : 0 < δ) (η : ℝ) :
    Tendsto (fun R : ℝ => (𝓕 (hilbertFiniteKernel δ R)) η) atTop
      (𝓝 (hilbertMultiplier δ (2 * Real.pi * η))) := by
  apply (finiteSineMultiplier_tendsto δ (2 * Real.pi * η)).congr'
  filter_upwards [eventually_gt_atTop δ] with R hR
  exact (fourier_hilbertFiniteKernel hδ hR η).symm

lemma bounded_multiplier_memLp (u : Lp (α := ℝ) ℂ 2 volume) {m : ℝ → ℂ}
    (hm : AEStronglyMeasurable m volume) {C : ℝ} (hC : ∀ η, ‖m η‖ ≤ C) :
    MemLp (fun η : ℝ => m η * u η) 2 volume := by
  have ha : AEStronglyMeasurable (fun η : ℝ => m η * u η) volume := by
    simpa only [Pi.mul_apply] using! hm.mul (Lp.memLp u).aestronglyMeasurable
  apply (Lp.memLp u).of_le_mul (c := C) ha
  exact Eventually.of_forall fun η => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC η) (norm_nonneg _)

lemma norm_sq_toLp_eq_integral {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let u : Lp (α := ℝ) ℂ 2 volume := hf.toLp f
  calc
    ‖hf.toLp f‖ ^ 2 = RCLike.re (inner ℂ u u) := norm_sq_eq_re_inner u
    _ = ∫ x : ℝ, RCLike.re (inner ℂ (u x) (u x)) := by
      rw [MeasureTheory.L2.inner_def]
      exact (integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u)).symm
    _ = ∫ x : ℝ, ‖f x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm

lemma tendsto_toLp_of_dominated_sq {F : ℝ → ℝ → ℂ} {g : ℝ → ℂ}
    (hF : ∀ R, MemLp (F R) 2 volume) (hg : MemLp g 2 volume)
    (bound : ℝ → ℝ) (hbi : Integrable bound)
    (hb : ∀ᶠ R in atTop, ∀ᵐ η : ℝ, ‖F R η - g η‖ ^ 2 ≤ bound η)
    (ht : ∀ᵐ η : ℝ, Tendsto (fun R : ℝ => F R η) atTop (𝓝 (g η))) :
    Tendsto (fun R : ℝ => (hF R).toLp (F R)) atTop (𝓝 (hg.toLp g)) := by
  have hmeas (R : ℝ) : AEStronglyMeasurable (fun η : ℝ => ‖F R η - g η‖ ^ 2) volume := by
    simpa only [Pi.sub_apply, Pi.pow_apply] using!
      ((hF R).aestronglyMeasurable.sub hg.aestronglyMeasurable).norm.pow 2
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := volume) bound
    (F := fun R η : ℝ => ‖F R η - g η‖ ^ 2) (f := fun _ : ℝ => (0 : ℝ))
    (Eventually.of_forall hmeas)
    (by
      filter_upwards [hb] with R hR
      filter_upwards [hR] with η hη
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖F R η - g η‖))] using hη)
    hbi (by
      filter_upwards [ht] with η hη
      simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
        ((hη.sub_const (g η)).norm.pow 2))
  simp only [integral_zero] at hi
  have he (R : ℝ) : ‖(hF R).toLp (F R) - hg.toLp g‖ ^ 2 =
      ∫ η : ℝ, ‖F R η - g η‖ ^ 2 := by
    rw [← MemLp.toLp_sub]
    exact norm_sq_toLp_eq_integral ((hF R).sub hg)
  have hs : Tendsto (fun R : ℝ => ‖(hF R).toLp (F R) - hg.toLp g‖ ^ 2) atTop (𝓝 0) := by
    simpa only [he] using hi
  have hn := (Real.continuous_sqrt.tendsto 0).comp hs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn

/-- Named multiplier product keeps the dependent `MemLp.toLp` boundary literal. -/
def hilbertMultiplierProduct (u : Lp (α := ℝ) ℂ 2 volume) (δ : ℝ) : ℝ → ℂ :=
  fun η => hilbertMultiplier δ (2 * Real.pi * η) * u η

def finiteKernelProduct (u : Lp (α := ℝ) ℂ 2 volume) (δ R : ℝ) : ℝ → ℂ :=
  fun η => (𝓕 (hilbertFiniteKernel δ R)) η * u η

lemma hilbertMultiplier_product_memLp (u : Lp (α := ℝ) ℂ 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    MemLp (hilbertMultiplierProduct u δ) 2 volume :=
  bounded_multiplier_memLp u (hilbertMultiplier_aestronglyMeasurable hδ)
    (fun η => norm_hilbertMultiplier_le hδ (2 * Real.pi * η))

lemma finiteKernel_product_memLp (u : Lp (α := ℝ) ℂ 2 volume)
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    MemLp (finiteKernelProduct u δ R) 2 volume :=
  bounded_multiplier_memLp u
    (LLFPFourierCompatibilityCandidate.ordinary_fourier_continuous
      (hilbertFiniteKernel_integrable hδ R)).aestronglyMeasurable
    (norm_fourier_hilbertFiniteKernel_le hδ R)

lemma norm_mul_sub_mul_sq_le (a b z : ℂ) (ha : ‖a‖ ≤ 8) (hb : ‖b‖ ≤ 8) :
    ‖a * z - b * z‖ ^ 2 ≤ 256 * ‖z‖ ^ 2 := by
  have hm : ‖a - b‖ ≤ 16 := (norm_sub_le a b).trans (by
    simpa only [show (8 : ℝ) + 8 = 16 by norm_num] using add_le_add ha hb)
  have hh : ‖a * z - b * z‖ ≤ 16 * ‖z‖ := by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg z)
  calc
    ‖a * z - b * z‖ ^ 2 ≤ (16 * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
    _ = 256 * ‖z‖ ^ 2 := by ring

lemma finiteKernelProduct_sq_bound (u : Lp (α := ℝ) ℂ 2 volume)
    {δ : ℝ} (hδ : 0 < δ) (R η : ℝ) :
    ‖finiteKernelProduct u δ R η - hilbertMultiplierProduct u δ η‖ ^ 2 ≤ 256 * ‖u η‖ ^ 2 :=
  norm_mul_sub_mul_sq_le _ _ _ (norm_fourier_hilbertFiniteKernel_le hδ R η)
    (norm_hilbertMultiplier_le hδ (2 * Real.pi * η))

theorem finiteKernel_product_tendsto (u : Lp (α := ℝ) ℂ 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => (finiteKernel_product_memLp u hδ R).toLp (finiteKernelProduct u δ R)) atTop
      (𝓝 ((hilbertMultiplier_product_memLp u hδ).toLp (hilbertMultiplierProduct u δ))) := by
  have hbi : Integrable (fun η : ℝ => 256 * ‖u η‖ ^ 2) volume :=
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)).const_mul 256)
  have hb : ∀ᶠ R : ℝ in atTop, ∀ᵐ η : ℝ,
      ‖finiteKernelProduct u δ R η - hilbertMultiplierProduct u δ η‖ ^ 2 ≤ 256 * ‖u η‖ ^ 2 :=
    Eventually.of_forall fun R => Eventually.of_forall (finiteKernelProduct_sq_bound u hδ R)
  have ht : ∀ᵐ η : ℝ, Tendsto (fun R : ℝ => finiteKernelProduct u δ R η) atTop
      (𝓝 (hilbertMultiplierProduct u δ η)) :=
    Eventually.of_forall fun η => (fourier_hilbertFiniteKernel_tendsto hδ η).mul_const (u η)
  exact tendsto_toLp_of_dominated_sq
    (F := fun R : ℝ => finiteKernelProduct u δ R) (g := hilbertMultiplierProduct u δ)
    (fun R => finiteKernel_product_memLp u hδ R) (hilbertMultiplier_product_memLp u hδ)
    (fun η => 256 * ‖u η‖ ^ 2) hbi hb ht

/-- Spectral candidate used only to identify the already defined physical Hδ. -/
def hilbertSpectralLimit (u : Lp (α := ℝ) ℂ 2 volume) (δ : ℝ) (hδ : 0 < δ) :
    Lp (α := ℝ) ℂ 2 volume :=
  𝓕⁻ ((hilbertMultiplier_product_memLp (𝓕 u) hδ).toLp (hilbertMultiplierProduct (𝓕 u) δ))

theorem finiteTruncatedHilbert_tendsto_L2 {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun R : ℝ => (finiteTruncatedHilbert_memLp h₁ hδ R).toLp
      (finiteTruncatedHilbert f δ R)) atTop (𝓝 (hilbertSpectralLimit (h₂.toLp f) δ hδ)) := by
  let u : Lp (α := ℝ) ℂ 2 volume := 𝓕 (h₂.toLp f)
  have he (R : ℝ) :
      𝓕 ((finiteTruncatedHilbert_memLp h₁ hδ R).toLp (finiteTruncatedHilbert f δ R)) =
      (finiteKernel_product_memLp u hδ R).toLp (finiteKernelProduct u δ R) := by
    apply Lp.ext
    exact (finiteTruncatedHilbert_fourier_kernel h₁ h₂ hδ R).trans
      (finiteKernel_product_memLp u hδ R).coeFn_toLp.symm
  have ht := ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.tendsto _).comp
    (finiteKernel_product_tendsto u hδ)
  change Tendsto (fun R : ℝ => 𝓕⁻ ((finiteKernel_product_memLp u hδ R).toLp (finiteKernelProduct u δ R))) atTop
    (𝓝 (hilbertSpectralLimit (h₂.toLp f) δ hδ)) at ht
  apply ht.congr'
  exact Eventually.of_forall fun R => by
    change 𝓕⁻ ((finiteKernel_product_memLp u hδ R).toLp (finiteKernelProduct u δ R)) =
      (finiteTruncatedHilbert_memLp h₁ hδ R).toLp (finiteTruncatedHilbert f δ R)
    rw [← he R]
    exact fourierInv_fourier_eq _

theorem truncatedHilbert_ae_eq_spectral {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    truncatedHilbert f δ =ᵐ[volume] hilbertSpectralLimit (h₂.toLp f) δ hδ := by
  have ht := finiteTruncatedHilbert_tendsto_L2 h₁ h₂ hδ
  obtain ⟨R, hR, hr⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  have hc : ∀ᵐ r : ℝ, ∀ n : ℕ,
      ((finiteTruncatedHilbert_memLp h₁ hδ (R n)).toLp
        (finiteTruncatedHilbert f δ (R n))) r = finiteTruncatedHilbert f δ (R n) r := by
    rw [ae_all_iff]
    exact fun n => (finiteTruncatedHilbert_memLp h₁ hδ (R n)).coeFn_toLp
  filter_upwards [hr, hc] with r hpr hcr
  have hphys := (finiteTruncatedHilbert_tendsto h₁ hδ r).comp hR
  have hspec : Tendsto (fun n : ℕ => finiteTruncatedHilbert f δ (R n) r) atTop
      (𝓝 (hilbertSpectralLimit (h₂.toLp f) δ hδ r)) := by
    simpa only [hcr] using hpr
  exact tendsto_nhds_unique hphys hspec

theorem truncatedHilbert_memLp {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    MemLp (truncatedHilbert f δ) 2 volume :=
  (memLp_congr_ae (truncatedHilbert_ae_eq_spectral h₁ h₂ hδ)).mpr
    (Lp.memLp (hilbertSpectralLimit (h₂.toLp f) δ hδ))

/-- Full physical truncated-Hilbert identity, in the normalized η frequency.
The source multiplier is evaluated at ξ=2πη and is its genuine improper tail. -/
theorem truncated_hilbert_fourier {f : ℝ → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) {δ : ℝ} (hδ : 0 < δ) :
    (𝓕 ((truncatedHilbert_memLp h₁ h₂ hδ).toLp (truncatedHilbert f δ)) :
      Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume]
      (fun η : ℝ => hilbertMultiplier δ (2 * Real.pi * η) *
        (𝓕 (h₂.toLp f) : Lp (α := ℝ) ℂ 2 volume) η) := by
  have he : (truncatedHilbert_memLp h₁ h₂ hδ).toLp (truncatedHilbert f δ) =
      hilbertSpectralLimit (h₂.toLp f) δ hδ := by
    apply Lp.ext
    exact (truncatedHilbert_memLp h₁ h₂ hδ).coeFn_toLp.trans
      (truncatedHilbert_ae_eq_spectral h₁ h₂ hδ)
  rw [he, hilbertSpectralLimit, fourier_fourierInv_eq]
  exact (hilbertMultiplier_product_memLp (𝓕 (h₂.toLp f)) hδ).coeFn_toLp

end LLFPTruncatedHilbertCandidate
