import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftTestPairing

/-!
# ST-07 bridge (c1') (signed worker): the covariance vector of a weighted pairing

Part A: norm bound and tail estimate for weighted pairings.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace NlsGge.Probability.Lift

open NlsGge.Pilot

section PartA

variable (w : ℤ → ℝ) [hw : Fact (∀ n : ℤ, 0 < w n)]

theorem pairingVec_norm_sq (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) :
    ‖pairingVec w a ha‖ ^ 2 = ∑' n : ℤ, ‖a n‖ ^ 2 / w n := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (pairingVec w a ha)
  have h2 : HasSum (fun n : ℤ => ‖a n‖ ^ 2 / w n) (‖pairingVec w a ha‖ ^ 2) := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    have hfun : (fun n : ℤ => ‖(pairingVec w a ha : ℤ → ℂ) n‖ ^ 2) =
        fun n : ℤ => ‖a n‖ ^ 2 / w n := by
      funext n
      simp only [pairingVec, norm_div, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), RCLike.norm_conj, div_pow,
        Real.sq_sqrt (hw.out n).le]
    rw [hfun] at h
    exact h
  exact h2.tsum_eq.symm

theorem norm_weightedPairingC_le (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n))
    (z : WeightedHilbert w) :
    ‖weightedPairingC w a ha z‖ ≤ ‖pairingVec w a ha‖ * ‖z‖ := by
  have h : weightedPairingC w a ha z = inner ℂ (pairingVec w a ha) (weightedIsometry w z) := rfl
  rw [h]
  have := norm_inner_le_norm (𝕜 := ℂ) (pairingVec w a ha) (weightedIsometry w z)
  simpa using this

/-- The part of `a` outside the symmetric modes `|n| ≤ N`. -/
def tailSeq (N : ℕ) (a : ℤ → ℂ) : ℤ → ℂ := fun n => if n ∈ symmetricModes N then 0 else a n

theorem summable_tailSeq (N : ℕ) (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) :
    Summable (fun n : ℤ => ‖tailSeq N a n‖ ^ 2 / w n) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) ha
  · exact div_nonneg (sq_nonneg _) (hw.out n).le
  · unfold tailSeq
    split_ifs
    · exact div_le_div_of_nonneg_right (by simp) (hw.out n).le
    · exact le_rfl

theorem weightedPairing_sub_truncation (N : ℕ) (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) (z : WeightedRealHilbert w) :
    weightedPairing w a ha z - ∑ n ∈ symmetricModes N, a n * (show WeightedHilbert w from z : ℤ → ℂ) n =
      weightedPairing w (tailSeq N a) (summable_tailSeq w N a ha) z := by
  have h1 := weightedPairing_hasSum w a ha z
  have h2 := weightedPairing_hasSum w (tailSeq N a) (summable_tailSeq w N a ha) z
  have h3 : HasSum (fun n : ℤ => if n ∈ symmetricModes N then
      a n * (show WeightedHilbert w from z : ℤ → ℂ) n else 0)
      (∑ n ∈ symmetricModes N, a n * (show WeightedHilbert w from z : ℤ → ℂ) n) := by
    have : HasSum (fun n : ℤ => if n ∈ symmetricModes N then
      a n * (show WeightedHilbert w from z : ℤ → ℂ) n else 0)
      (∑ n ∈ symmetricModes N, if n ∈ symmetricModes N then
      a n * (show WeightedHilbert w from z : ℤ → ℂ) n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
    rwa [Finset.sum_congr rfl (fun n hn => by rw [if_pos hn])] at this
  have h4 := h3.add h2
  have h5 : (fun n : ℤ => (if n ∈ symmetricModes N then
      a n * (show WeightedHilbert w from z : ℤ → ℂ) n else 0) +
      tailSeq N a n * (show WeightedHilbert w from z : ℤ → ℂ) n) =
      fun n : ℤ => a n * (show WeightedHilbert w from z : ℤ → ℂ) n := by
    funext n
    unfold tailSeq
    split_ifs <;> simp
  rw [h5] at h4
  rw [← h4.unique h1]
  ring

theorem tendsto_tail_norm (a : ℤ → ℂ) (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / w n)) :
    Tendsto (fun N : ℕ => ‖pairingVec w (tailSeq N a) (summable_tailSeq w N a ha)‖)
      atTop (𝓝 0) := by
  have h0 := (tendsto_tsum_compl_atTop_zero (fun n : ℤ => ‖a n‖ ^ 2 / w n)).comp
    symmetricModes_tendsto
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h1
  refine h1.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [← Real.sqrt_sq (norm_nonneg (pairingVec w (tailSeq N a) (summable_tailSeq w N a ha))),
    pairingVec_norm_sq]
  congr 1
  refine (tsum_subtype {n : ℤ | n ∉ symmetricModes N} (fun n => ‖a n‖ ^ 2 / w n)).trans
    (tsum_congr fun n => ?_)
  simp only [Set.indicator, Set.mem_setOf_eq, tailSeq]
  split_ifs <;> simp_all

end PartA

section Coordinates

open NlsGge.Measure

/-- Integral over the complex Gaussian of a function of real and imaginary parts. -/
theorem integral_complexGaussian_re_im (a : ℝ) (f : ℝ → ℝ → ℝ) :
    ∫ z : ℂ, f z.re z.im ∂complexGaussian a =
      ∫ p : ℝ × ℝ, f p.1 p.2 ∂(gaussianReal 0 (componentVariance a)).prod
        (gaussianReal 0 (componentVariance a)) := by
  unfold complexGaussian
  rw [Complex.measurableEquivRealProd.symm.measurableEmbedding.integral_map]
  rfl

theorem integral_complexGaussian_re_sq (a : ℝ) (ha : 0 < a) :
    ∫ z : ℂ, z.re * z.re ∂complexGaussian a = 1 / (2 * a) := by
  rw [integral_complexGaussian_re_im a (fun x _ => x * x)]
  have := integral_prod_mul (L := ℝ) (μ := gaussianReal 0 (componentVariance a))
    (ν := gaussianReal 0 (componentVariance a)) (fun x => x * x) (fun _ => (1 : ℝ))
  simp only [mul_one] at this
  rw [this]
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ]
  have h2 := integral_realGaussian_sq (componentVariance a)
  simp only [pow_two] at h2
  rw [h2, componentVariance_coe a ha]

theorem integral_complexGaussian_im_sq (a : ℝ) (ha : 0 < a) :
    ∫ z : ℂ, z.im * z.im ∂complexGaussian a = 1 / (2 * a) := by
  rw [integral_complexGaussian_re_im a (fun _ y => y * y)]
  have := integral_prod_mul (L := ℝ) (μ := gaussianReal 0 (componentVariance a))
    (ν := gaussianReal 0 (componentVariance a)) (fun _ => (1 : ℝ)) (fun y => y * y)
  simp only [one_mul] at this
  rw [this]
  simp only [integral_const, smul_eq_mul, one_mul, probReal_univ]
  have h2 := integral_realGaussian_sq (componentVariance a)
  simp only [pow_two] at h2
  rw [h2, componentVariance_coe a ha]

theorem integral_complexGaussian_re_im_zero (a : ℝ) :
    ∫ z : ℂ, z.re * z.im ∂complexGaussian a = 0 := by
  rw [integral_complexGaussian_re_im a (fun x y => x * y)]
  have := integral_prod_mul (L := ℝ) (μ := gaussianReal 0 (componentVariance a))
    (ν := gaussianReal 0 (componentVariance a)) (fun x => x) (fun y => y)
  rw [this, integral_id_gaussianReal]
  simp

theorem integral_complexGaussian_re (a : ℝ) : ∫ z : ℂ, z.re ∂complexGaussian a = 0 := by
  have := integral_complexGaussian_re_im a (fun x _ => x)
  rw [this]
  have h := integral_prod_mul (L := ℝ) (μ := gaussianReal 0 (componentVariance a))
    (ν := gaussianReal 0 (componentVariance a)) (fun x => x) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, integral_id_gaussianReal]
  simp

theorem integral_complexGaussian_im (a : ℝ) : ∫ z : ℂ, z.im ∂complexGaussian a = 0 := by
  have := integral_complexGaussian_re_im a (fun _ y => y)
  rw [this]
  have h := integral_prod_mul (L := ℝ) (μ := gaussianReal 0 (componentVariance a))
    (ν := gaussianReal 0 (componentVariance a)) (fun _ => (1 : ℝ)) (fun y => y)
  simp only [one_mul] at h
  rw [h, integral_id_gaussianReal]
  simp

end Coordinates

section GammaCoordinates

open NlsGge.Measure NlsGge.Probability

variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
  (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
    countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))

/-- Real part of the `m`-th Fourier coordinate, as a continuous real-linear functional. -/
def coordRe (m : ℤ) : CMPhysicalAmbient S L s →L[ℝ] ℝ :=
  Complex.reCLM.comp (rawCoordinateCLM (cmPhysicalAmbientWeight S L s) m)

/-- Imaginary part of the `m`-th Fourier coordinate. -/
def coordIm (m : ℤ) : CMPhysicalAmbient S L s →L[ℝ] ℝ :=
  Complex.imCLM.comp (rawCoordinateCLM (cmPhysicalAmbientWeight S L s) m)

theorem coordRe_apply (m : ℤ) (x : CMPhysicalAmbient S L s) :
    coordRe S L s m x = (cmPhysicalCoefficients S L s x m).re := by
  simp only [coordRe, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, rawCoordinateCLM_apply]
  rfl

theorem coordIm_apply (m : ℤ) (x : CMPhysicalAmbient S L s) :
    coordIm S L s m x = (cmPhysicalCoefficients S L s x m).im := by
  simp only [coordIm, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, rawCoordinateCLM_apply]
  rfl

include hΓ

theorem integral_coord_comp (m : ℤ) (F : ℂ → ℝ) (hF : Measurable F) :
    ∫ x, F (cmPhysicalCoefficients S L s x m) ∂Γ =
      ∫ z, F z ∂complexGaussian (S (cmPhysicalFrequency L m)) := by
  have hm : AEMeasurable (fun x => cmPhysicalCoefficients S L s x m) Γ :=
    ((measurable_pi_apply m).comp (continuous_cmPhysicalCoefficients S L s).measurable).aemeasurable
  rw [← physicalFourierGaussian_map_coordinate S L s Γ hΓ m]
  exact (integral_map hm hF.aestronglyMeasurable).symm

theorem integral_coord_offdiag (φ ψ : ℂ → ℝ) (hφ : Measurable φ) (hψ : Measurable ψ)
    (h0φ : ∀ a : ℝ, ∫ z, φ z ∂complexGaussian a = 0)
    (h0ψ : ∀ a : ℝ, ∫ z, ψ z ∂complexGaussian a = 0) (m n : ℤ) (hmn : m ≠ n) :
    ∫ x, φ (cmPhysicalCoefficients S L s x m) * ψ (cmPhysicalCoefficients S L s x n) ∂Γ = 0 := by
  have hind := (physicalFourierGaussian_iIndepFun S L s Γ hΓ).indepFun hmn
  have hmeas : ∀ k : ℤ, Measurable (fun x => cmPhysicalCoefficients S L s x k) := fun k =>
    (measurable_pi_apply k).comp (continuous_cmPhysicalCoefficients S L s).measurable
  have hind2 := hind.comp hφ hψ
  have := hind2.integral_fun_mul_eq_mul_integral (hφ.comp (hmeas m)).aestronglyMeasurable
    (hψ.comp (hmeas n)).aestronglyMeasurable
  simp only [Function.comp_def] at this
  rw [this, integral_coord_comp S L s Γ hΓ m φ hφ, h0φ, zero_mul]

theorem cov_coordRe_coordRe (m n : ℤ) :
    ∫ x, coordRe S L s m x * coordRe S L s n x ∂Γ =
      if m = n then 1 / (2 * S (cmPhysicalFrequency L m)) else 0 := by
  simp only [coordRe_apply]
  split_ifs with h
  · subst h
    rw [integral_coord_comp S L s Γ hΓ m (fun z => z.re * z.re) (by fun_prop)]
    exact integral_complexGaussian_re_sq _ (hS.out _)
  · exact integral_coord_offdiag S L s Γ hΓ (fun z => z.re) (fun z => z.re) (by fun_prop)
      (by fun_prop) integral_complexGaussian_re integral_complexGaussian_re m n h

theorem cov_coordIm_coordIm (m n : ℤ) :
    ∫ x, coordIm S L s m x * coordIm S L s n x ∂Γ =
      if m = n then 1 / (2 * S (cmPhysicalFrequency L m)) else 0 := by
  simp only [coordIm_apply]
  split_ifs with h
  · subst h
    rw [integral_coord_comp S L s Γ hΓ m (fun z => z.im * z.im) (by fun_prop)]
    exact integral_complexGaussian_im_sq _ (hS.out _)
  · exact integral_coord_offdiag S L s Γ hΓ (fun z => z.im) (fun z => z.im) (by fun_prop)
      (by fun_prop) integral_complexGaussian_im integral_complexGaussian_im m n h

theorem cov_coordRe_coordIm (m n : ℤ) :
    ∫ x, coordRe S L s m x * coordIm S L s n x ∂Γ = 0 := by
  simp only [coordRe_apply, coordIm_apply]
  by_cases h : m = n
  · subst h
    rw [integral_coord_comp S L s Γ hΓ m (fun z => z.re * z.im) (by fun_prop)]
    exact integral_complexGaussian_re_im_zero _
  · exact integral_coord_offdiag S L s Γ hΓ (fun z => z.re) (fun z => z.im) (by fun_prop)
      (by fun_prop) integral_complexGaussian_re integral_complexGaussian_im m n h

end GammaCoordinates

section GammaPairing

open NlsGge.Measure NlsGge.Probability

variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)

/-- Finite truncation of `Re ∘ weightedPairing a` as a finite combination of coordinates. -/
def pairLN (a : ℤ → ℂ) (N : ℕ) : CMPhysicalAmbient S L s →L[ℝ] ℝ :=
  ∑ n ∈ symmetricModes N, (((a n).re • coordRe S L s n + (-(a n).im) • coordIm S L s n :
    CMPhysicalAmbient S L s →L[ℝ] ℝ))

theorem pairLN_apply (a : ℤ → ℂ) (N : ℕ) (x : CMPhysicalAmbient S L s) :
    pairLN S L s a N x =
      (∑ n ∈ symmetricModes N, a n * cmPhysicalCoefficients S L s x n).re := by
  simp only [pairLN, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, coordRe_apply, coordIm_apply, Complex.re_sum,
    Complex.mul_re, smul_eq_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- `Re ∘ weightedPairing a` for the Gaussian Hilbert carrier. -/
def rePairing (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n)) :
    CMPhysicalAmbient S L s →L[ℝ] ℝ :=
  Complex.reCLM.comp (weightedPairing (cmPhysicalAmbientWeight S L s) a ha)

theorem rePairing_sub_pairLN_le (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n)) (N : ℕ)
    (x : CMPhysicalAmbient S L s) :
    |rePairing S L s a ha x - pairLN S L s a N x| ≤
      ‖pairingVec (cmPhysicalAmbientWeight S L s) (tailSeq N a)
        (summable_tailSeq _ N a ha)‖ * ‖x‖ := by
  rw [pairLN_apply]
  have h := weightedPairing_sub_truncation (cmPhysicalAmbientWeight S L s) N a ha x
  have h2 : rePairing S L s a ha x - (∑ n ∈ symmetricModes N,
      a n * cmPhysicalCoefficients S L s x n).re =
      (weightedPairing (cmPhysicalAmbientWeight S L s) (tailSeq N a)
        (summable_tailSeq _ N a ha) x).re := by
    rw [← h]
    simp only [rePairing, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.sub_re]
    rfl
  rw [h2]
  refine (Complex.abs_re_le_norm _).trans ?_
  exact norm_weightedPairingC_le (cmPhysicalAmbientWeight S L s) (tailSeq N a)
    (summable_tailSeq _ N a ha) x

variable (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]

theorem integrable_clm_mul (hsq : Integrable (fun x : CMPhysicalAmbient S L s => ‖x‖ ^ 2) Γ)
    (f g : CMPhysicalAmbient S L s →L[ℝ] ℝ) : Integrable (fun x => f x * g x) Γ := by
  obtain ⟨Cf, hCf, hf⟩ := f.bound
  obtain ⟨Cg, hCg, hg⟩ := g.bound
  refine Integrable.mono' (hsq.const_mul (Cf * Cg))
    (f.continuous.mul g.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := hf x
  have h2 := hg x
  rw [Real.norm_eq_abs] at h1 h2
  calc |f x| * |g x| ≤ (Cf * ‖x‖) * (Cg * ‖x‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = Cf * Cg * ‖x‖ ^ 2 := by ring

/-- If `∫ M · pairLN_N` is eventually constant, it is the value of `∫ M · rePairing`. -/
theorem integral_mul_rePairing_of_eventually
    (hsq : Integrable (fun x : CMPhysicalAmbient S L s => ‖x‖ ^ 2) Γ)
    (M : CMPhysicalAmbient S L s →L[ℝ] ℝ) (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n))
    (r : ℝ) (N0 : ℕ) (hr : ∀ N, N0 ≤ N → ∫ x, M x * pairLN S L s a N x ∂Γ = r) :
    ∫ x, M x * rePairing S L s a ha x ∂Γ = r := by
  obtain ⟨CM, hCM, hM⟩ := M.bound
  set C : ℝ := ∫ x, ‖x‖ ^ 2 ∂Γ
  set ε : ℕ → ℝ := fun N => ‖pairingVec (cmPhysicalAmbientWeight S L s) (tailSeq N a)
    (summable_tailSeq _ N a ha)‖
  have hbound : ∀ N, ‖(∫ x, M x * rePairing S L s a ha x ∂Γ) - ∫ x, M x * pairLN S L s a N x ∂Γ‖ ≤
      CM * ε N * C := by
    intro N
    rw [← integral_sub (integrable_clm_mul S L s Γ hsq M _) (integrable_clm_mul S L s Γ hsq M _)]
    have : ∫ x, CM * ε N * ‖x‖ ^ 2 ∂Γ = CM * ε N * C := integral_const_mul _ _
    rw [← this]
    refine norm_integral_le_of_norm_le (hsq.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |M x| * |rePairing S L s a ha x - pairLN S L s a N x|
        ≤ (CM * ‖x‖) * (ε N * ‖x‖) :=
          mul_le_mul (by have h := hM x; rwa [Real.norm_eq_abs] at h) (rePairing_sub_pairLN_le S L s a ha N x)
            (abs_nonneg _) (by positivity)
      _ = CM * ε N * ‖x‖ ^ 2 := by ring
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_tail_norm (cmPhysicalAmbientWeight S L s) a ha
  have hlim : Tendsto (fun N => ∫ x, M x * pairLN S L s a N x ∂Γ) atTop
      (𝓝 (∫ x, M x * rePairing S L s a ha x ∂Γ)) := by
    have h3 : Tendsto (fun N => CM * ε N * C) atTop (𝓝 0) := by
      simpa using (hε.const_mul CM).mul_const C
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h3
    rw [norm_sub_rev]
    exact hbound N
  have hconst : Tendsto (fun N => ∫ x, M x * pairLN S L s a N x ∂Γ) atTop (𝓝 r) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop N0] with N hN using (hr N hN).symm)
  exact tendsto_nhds_unique hlim hconst

end GammaPairing

section CovarianceVector

open NlsGge.Measure NlsGge.Probability

variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
  (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
    countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))

theorem integral_mul_pairLN
    (hsq : Integrable (fun x : CMPhysicalAmbient S L s => ‖x‖ ^ 2) Γ)
    (M : CMPhysicalAmbient S L s →L[ℝ] ℝ) (a : ℤ → ℂ) (N : ℕ) :
    ∫ x, M x * pairLN S L s a N x ∂Γ = ∑ n ∈ symmetricModes N,
      ((a n).re * ∫ x, M x * coordRe S L s n x ∂Γ +
        (-(a n).im) * ∫ x, M x * coordIm S L s n x ∂Γ) := by
  simp only [pairLN, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun n _ => ?_)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    have h1 := (integrable_clm_mul S L s Γ hsq M (coordRe S L s n))
    have h2 := (integrable_clm_mul S L s Γ hsq M (coordIm S L s n))
    have : (fun x => M x * ((a n).re * coordRe S L s n x + -(a n).im * coordIm S L s n x)) =
        fun x => (a n).re * (M x * coordRe S L s n x) +
          (-(a n).im) * (M x * coordIm S L s n x) := by
      funext x; ring
    rw [this, integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul,
      integral_const_mul]
  · have h1 := (integrable_clm_mul S L s Γ hsq M (coordRe S L s n))
    have h2 := (integrable_clm_mul S L s Γ hsq M (coordIm S L s n))
    have : (fun x => M x * ((a n).re * coordRe S L s n x + -(a n).im * coordIm S L s n x)) =
        fun x => (a n).re * (M x * coordRe S L s n x) +
          (-(a n).im) * (M x * coordIm S L s n x) := by
      funext x; ring
    rw [this]
    exact (h1.const_mul _).add (h2.const_mul _)

include hΓ

theorem integral_coordRe_rePairing
    (hsq : Integrable (fun x : CMPhysicalAmbient S L s => ‖x‖ ^ 2) Γ) (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n)) (m : ℤ) :
    ∫ x, coordRe S L s m x * rePairing S L s a ha x ∂Γ =
      (a m).re / (2 * S (cmPhysicalFrequency L m)) := by
  refine integral_mul_rePairing_of_eventually S L s Γ hsq _ a ha _ m.natAbs fun N hN => ?_
  rw [integral_mul_pairLN S L s Γ hsq]
  have hm : m ∈ symmetricModes N := by
    simp only [symmetricModes, Finset.mem_Icc]; omega
  have key : ∀ n, (a n).re * ∫ x, coordRe S L s m x * coordRe S L s n x ∂Γ +
      (-(a n).im) * ∫ x, coordRe S L s m x * coordIm S L s n x ∂Γ =
      if m = n then (a m).re / (2 * S (cmPhysicalFrequency L m)) else 0 := by
    intro n
    rw [cov_coordRe_coordRe S L s Γ hΓ, cov_coordRe_coordIm S L s Γ hΓ]
    split_ifs with h
    · subst h; ring
    · ring
  simp only [key]
  rw [Finset.sum_ite_eq _ m, if_pos hm]

theorem integral_coordIm_rePairing
    (hsq : Integrable (fun x : CMPhysicalAmbient S L s => ‖x‖ ^ 2) Γ) (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n)) (m : ℤ) :
    ∫ x, coordIm S L s m x * rePairing S L s a ha x ∂Γ =
      -(a m).im / (2 * S (cmPhysicalFrequency L m)) := by
  refine integral_mul_rePairing_of_eventually S L s Γ hsq _ a ha _ m.natAbs fun N hN => ?_
  rw [integral_mul_pairLN S L s Γ hsq]
  have hm : m ∈ symmetricModes N := by
    simp only [symmetricModes, Finset.mem_Icc]; omega
  have key : ∀ n, (a n).re * ∫ x, coordIm S L s m x * coordRe S L s n x ∂Γ +
      (-(a n).im) * ∫ x, coordIm S L s m x * coordIm S L s n x ∂Γ =
      if m = n then -(a m).im / (2 * S (cmPhysicalFrequency L m)) else 0 := by
    intro n
    have h0 : ∫ x, coordIm S L s m x * coordRe S L s n x ∂Γ = 0 := by
      simp only [mul_comm (coordIm S L s m _)]
      exact cov_coordRe_coordIm S L s Γ hΓ n m
    rw [h0, cov_coordIm_coordIm S L s Γ hΓ]
    split_ifs with h
    · subst h; ring
    · ring
  simp only [key]
  rw [Finset.sum_ite_eq _ m, if_pos hm]

end CovarianceVector

section Representer

open NlsGge.Measure NlsGge.Probability

variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
  (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
    countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))

include hΓ

/-- (c1') The covariance vector of `Re ∘ weightedPairing a` has coefficients
`conj (a m) / (2 S(ξ_m))`. -/
theorem covVec_rePairing_coeff (hL : 0 < L) (hs : (1 : ℝ) / 2 < s) (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, ℓ x ∂Γ) = 0)
    (a : ℤ → ℂ)
    (ha : Summable (fun n : ℤ => ‖a n‖ ^ 2 / cmPhysicalAmbientWeight S L s n)) (m : ℤ) :
    cmPhysicalCoefficients S L s
      (@gaussianCovarianceVector (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ (by exact hG)
        (rePairing S L s a ha)) m =
      starRingEnd ℂ (a m) / ((2 * S (cmPhysicalFrequency L m) : ℝ) : ℂ) := by
  have hsq := physicalFourierGaussian_integrable_norm_sq S L s Γ hΓ hL hs
  have hR : (cmPhysicalCoefficients S L s
      (@gaussianCovarianceVector (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ (by exact hG)
        (rePairing S L s a ha)) m).re =
      (a m).re / (2 * S (cmPhysicalFrequency L m)) := by
    rw [← coordRe_apply]
    have hd := @gaussianCovarianceVector_dual (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ
      (by exact hG) (by exact hcenter) (rePairing S L s a ha) (coordRe S L s m)
    exact hd.trans (integral_coordRe_rePairing S L s Γ hΓ hsq a ha m)
  have hI : (cmPhysicalCoefficients S L s
      (@gaussianCovarianceVector (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ (by exact hG)
        (rePairing S L s a ha)) m).im =
      -(a m).im / (2 * S (cmPhysicalFrequency L m)) := by
    rw [← coordIm_apply]
    have hd := @gaussianCovarianceVector_dual (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ
      (by exact hG) (by exact hcenter) (rePairing S L s a ha) (coordIm S L s m)
    exact hd.trans (integral_coordIm_rePairing S L s Γ hΓ hsq a ha m)
  have hpos : (2 * S (cmPhysicalFrequency L m) : ℝ) ≠ 0 := by
    have := hS.out (cmPhysicalFrequency L m); positivity
  apply Complex.ext
  · rw [hR, Complex.div_ofReal_re]; simp [div_eq_mul_inv]
  · rw [hI, Complex.div_ofReal_im]; simp [div_eq_mul_inv]

end Representer

section TestRepresenter

open NlsGge.Measure NlsGge.Probability NlsGge.Signed.Periodic

variable (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)

theorem testPairingRe_eq_rePairing (hL : 0 < L)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)))
    (g : ℝ → ℂ)
    (ha2 : Summable (fun n : ℤ => ‖2 * starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)‖ ^ 2 /
      cmPhysicalAmbientWeight S L s n)) :
    testPairingRe S L s hL hsum g =
      rePairing S L s (fun n => 2 * starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)) ha2 := by
  ext z
  have h1 := weightedPairing_hasSum (cmPhysicalAmbientWeight S L s)
    (fun n => starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n))
    (summable_testPairing S L s hL hsum g) z
  have h2 := weightedPairing_hasSum (cmPhysicalAmbientWeight S L s)
    (fun n => 2 * starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)) ha2 z
  have h3 := h1.mul_left 2
  have h4 : (fun n : ℤ => 2 * (starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n) *
      (show WeightedHilbert (cmPhysicalAmbientWeight S L s) from z : ℤ → ℂ) n)) =
      fun n : ℤ => (2 * starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)) *
      (show WeightedHilbert (cmPhysicalAmbientWeight S L s) from z : ℤ → ℂ) n := by
    funext n; ring
  rw [h4] at h3
  have h5 := h3.unique h2
  simp only [testPairingRe_apply, rePairing, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  change 2 * (weightedPairing (cmPhysicalAmbientWeight S L s) _ _ z).re =
    (weightedPairing (cmPhysicalAmbientWeight S L s) _ _ z).re
  rw [← h5]
  simp

variable (Γ : Measure (CMPhysicalAmbient S L s)) [IsProbabilityMeasure Γ]
  (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
    countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)))

include hΓ

/-- (c1') The Cameron-Martin representer (covariance vector) of the real variable
`2 Re ∫ u conj g` has Fourier coefficients `ĝ_m / S(ξ_m)`; for `g = Q h`, i.e.
`ĝ_m = S(ξ_m) ĥ_m`, this is `ĥ_m`. -/
theorem covVec_testPairingRe_coeff (hL : 0 < L) (hs : (1 : ℝ) / 2 < s)
    (hsum : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)))
    (hG : IsGaussian Γ)
    (hcenter : ∀ ℓ : CMPhysicalAmbient S L s →L[ℝ] ℝ, (∫ x, ℓ x ∂Γ) = 0)
    (g : ℝ → ℂ) (m : ℤ) :
    cmPhysicalCoefficients S L s
      (@gaussianCovarianceVector (CMPhysicalAmbient S L s) _ _ _ _ _ _ Γ (by exact hG)
        (testPairingRe S L s hL hsum g)) m =
      NlsGge.InfiniteVolume.cellFourierCoeff L g m / ((S (cmPhysicalFrequency L m) : ℝ) : ℂ) := by
  have ha := summable_testPairing S L s hL hsum g
  have ha2 : Summable (fun n : ℤ => ‖2 * starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)‖ ^ 2 /
      cmPhysicalAmbientWeight S L s n) := by
    refine (ha.mul_left 4).congr fun n => ?_
    rw [norm_mul, mul_pow, RCLike.norm_conj]
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2]
    ring
  have heq := testPairingRe_eq_rePairing S L s hL hsum g ha2
  have h := covVec_rePairing_coeff S L s Γ hΓ hL hs hG hcenter
    (fun n => 2 * starRingEnd ℂ (NlsGge.InfiniteVolume.cellFourierCoeff L g n)) ha2 m
  rw [← heq] at h
  rw [h]
  have hpos : (S (cmPhysicalFrequency L m) : ℝ) ≠ 0 := (hS.out _).ne'
  have hpos' : ((S (cmPhysicalFrequency L m) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos
  simp only [map_mul, Complex.conj_conj, map_ofNat]
  push_cast
  field_simp

end TestRepresenter

end NlsGge.Probability.Lift
