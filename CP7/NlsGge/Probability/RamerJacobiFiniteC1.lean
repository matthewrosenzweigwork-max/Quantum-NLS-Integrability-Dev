import NlsGge.Ramer.FiniteDivergenceGrowth
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The finite Gaussian divergence estimate at C¹ regularity

Ramer §4 uses the C¹ finite-dimensional estimate before slicing an abstract Wiener
space. The existing integration-by-parts proof is C². Here normalized compact
convolution approximates a compactly supported C¹ vector field and its first
derivative, and dominated convergence passes that estimate to the C¹ limit.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiFiniteC1

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Positive normalized mollifier radii tend to zero; finite dimension also
includes the zero-dimensional space. -/
def approximationBump (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (m : ℕ) : ContDiffBump (0 : V) where
  rIn := 1 / ((m : ℝ) + 1)
  rOut := 2 / ((m : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by apply div_lt_div_of_pos_right (by norm_num); positivity

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem approximationBump_radius :
    Tendsto (fun m => (approximationBump V m).rOut) atTop (𝓝 0) := by
  simpa only [approximationBump] using
    (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop) :
      Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 1)) atTop (𝓝 0))

/-- Compact convolution of a vector field with a normalized smooth scalar bump. -/
def compactApproximation (F : V → V) (m : ℕ) : V → V :=
  (approximationBump V m).normed volume ⋆[lsmul ℝ ℝ, volume] F

theorem compactApproximation_contDiff {F : V → V} (hF : Continuous F) (m : ℕ) :
    ContDiff ℝ ∞ (compactApproximation F m) :=
  (approximationBump V m).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (approximationBump V m).contDiff_normed hF.locallyIntegrable

theorem compactApproximation_hasCompactSupport {F : V → V}
    (hc : HasCompactSupport F) (m : ℕ) :
    HasCompactSupport (compactApproximation F m) :=
  (approximationBump V m).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hc

theorem compactApproximation_fderiv {F : V → V}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (m : ℕ) (x : V) :
    fderiv ℝ (compactApproximation F m) x =
      ((approximationBump V m).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ F) x := by
  have hbil : (lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).precompR V =
      (lsmul ℝ ℝ : ℝ →L[ℝ] (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) := by
    ext r T
    rfl
  exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    (approximationBump V m).continuous_normed.locallyIntegrable hF x).fderiv.trans
      (by rw [hbil])

theorem compactApproximation_tendsto {F : V → V} (hF : Continuous F) (x : V) :
    Tendsto (fun m => compactApproximation F m x) atTop (𝓝 (F x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous approximationBump_radius hF x

theorem compactApproximation_fderiv_tendsto {F : V → V}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (x : V) :
    Tendsto (fun m => fderiv ℝ (compactApproximation F m) x)
      atTop (𝓝 (fderiv ℝ F x)) := by
  simp_rw [compactApproximation_fderiv hF hc]
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    approximationBump_radius (hF.continuous_fderiv one_ne_zero) x

theorem compactApproximation_bound {F : V → V} (hF : Continuous F) {B : ℝ}
    (hB : ∀ x, ‖F x‖ ≤ B) (m : ℕ) (x : V) :
    ‖compactApproximation F m x‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  simpa only [compactApproximation, dist_zero_right] using
    (dist_convolution_le (μ := volume) (g := F) (x₀ := x) (z₀ := (0 : V)) hB0
      (approximationBump V m).support_normed_eq.subset
      (approximationBump V m).nonneg_normed (approximationBump V m).integral_normed
      hF.aestronglyMeasurable (fun y _ => by simpa only [dist_zero_right] using hB y))

theorem compactApproximation_fderiv_bound {F : V → V}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ F x‖ ≤ B) (m : ℕ) (x : V) :
    ‖fderiv ℝ (compactApproximation F m) x‖ ≤ B := by
  rw [compactApproximation_fderiv hF hc]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  simpa only [dist_zero_right] using
    (dist_convolution_le (μ := volume) (g := fderiv ℝ F) (x₀ := x)
      (z₀ := (0 : V →L[ℝ] V)) hB0
      (approximationBump V m).support_normed_eq.subset
      (approximationBump V m).nonneg_normed (approximationBump V m).integral_normed
      (hF.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (fun y _ => by simpa only [dist_zero_right] using hB y))

open NlsGge.Ramer

omit [MeasurableSpace V] [BorelSpace V] in
/-- The finite Hilbert–Schmidt sum is continuous already as a function of the
first derivative. No second derivative is used. -/
theorem continuous_hsNormSq : Continuous (hsNormSq (V := V)) := by
  unfold hsNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_const.inner (continuous_id.clm_apply continuous_const)).pow 2

/-- Every term used in the compact C¹ estimate is integrable before its real
integral is used. -/
theorem integrable_compact_c1 {F : V → V} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    Integrable (fun x => finiteGaussianDivergence F x ^ 2) (finiteStdGaussian V) ∧
    Integrable (fun x => ‖F x‖ ^ 2) (finiteStdGaussian V) ∧
    Integrable (fun x => hsNormSq (fderiv ℝ F x)) (finiteStdGaussian V) := by
  refine ⟨?_, ?_, ?_⟩
  · refine integrable_of_continuous_of_forall_notMem hc
      ((continuous_finiteGaussianDivergence hF).pow 2) ?_
    intro x hx
    rw [finiteGaussianDivergence_eq_zero_of_notMem hx]
    norm_num
  · refine integrable_of_continuous_of_forall_notMem hc (hF.continuous.norm.pow 2) ?_
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    norm_num
  · refine integrable_of_continuous_of_forall_notMem hc
      (continuous_hsNormSq.comp (hF.continuous_fderiv one_ne_zero)) ?_
    intro x hx
    have hzero : fderiv ℝ F x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
    simp only [hzero, hsNormSq, zero_apply, inner_zero_right, zero_pow
      (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero]

/-- Ramer's finite standard Gaussian L² divergence estimate for compactly
supported C¹ fields, obtained from the checked C² estimate by C¹ convolution. -/
theorem integral_sq_divergence_le_compact_c1 {F : V → V} (hF : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    ∫ x, finiteGaussianDivergence F x ^ 2 ∂(finiteStdGaussian V) ≤
      ∫ x, ‖F x‖ ^ 2 ∂(finiteStdGaussian V) +
        ∫ x, hsNormSq (fderiv ℝ F x) ∂(finiteStdGaussian V) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hF.continuous
  obtain ⟨D, hD⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hF.continuous_fderiv one_ne_zero)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let G := compactApproximation F
  have hG2 (m : ℕ) : ContDiff ℝ 2 (G m) :=
    (compactApproximation_contDiff hF.continuous m).of_le (by simp)
  have hG1 (m : ℕ) : ContDiff ℝ 1 (G m) := (hG2 m).of_le (by norm_num)
  have hGb (m : ℕ) (x : V) : ‖G m x‖ ≤ B :=
    compactApproximation_bound hF.continuous hB m x
  have hGDb (m : ℕ) (x : V) : ‖fderiv ℝ (G m) x‖ ≤ D :=
    compactApproximation_fderiv_bound hF hc hD m x
  have hδb (m : ℕ) (x : V) : |finiteGaussianDivergence (G m) x| ≤
      (B + (Module.finrank ℝ V : ℝ) * D) * (1 + ‖x‖) := by
    simpa only [pow_zero, mul_one, zero_add, pow_one] using
      abs_finiteGaussianDivergence_le_poly (k := 0) hB0 hD0 x
        (by simpa only [pow_zero, mul_one] using hGb m x)
        (by simpa only [pow_zero, mul_one] using hGDb m x)
  have hδ (x : V) : Tendsto (fun m => finiteGaussianDivergence (G m) x)
      atTop (𝓝 (finiteGaussianDivergence F x)) := by
    simp only [finiteGaussianDivergence_eq_traceCLM]
    exact (tendsto_const_nhds.inner (compactApproximation_tendsto hF.continuous x)).sub
      (((traceCLM V).continuous.tendsto _).comp
        (compactApproximation_fderiv_tendsto hF hc x))
  have hL : Tendsto (fun m => ∫ x, finiteGaussianDivergence (G m) x ^ 2
      ∂(finiteStdGaussian V)) atTop
      (𝓝 (∫ x, finiteGaussianDivergence F x ^ 2 ∂(finiteStdGaussian V))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (B + (Module.finrank ℝ V : ℝ) * D) ^ 2 * (1 + ‖x‖) ^ (2 : ℕ))
      (fun m => ((continuous_finiteGaussianDivergence (hG1 m)).pow 2).aestronglyMeasurable)
      ((integrable_pow_one_add_norm 2).const_mul _) ?_
      (Filter.Eventually.of_forall fun x => (hδ x).pow 2)
    intro m
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Nat.mul_one] using sq_norm_le_poly 1 (by simpa only [pow_one] using hδb m x)
  have hR1 : Tendsto (fun m => ∫ x, ‖G m x‖ ^ 2 ∂(finiteStdGaussian V)) atTop
      (𝓝 (∫ x, ‖F x‖ ^ 2 ∂(finiteStdGaussian V))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
      (fun m => ((hG1 m).continuous.norm.pow 2).aestronglyMeasurable)
      (integrable_const _) ?_
      (Filter.Eventually.of_forall fun x => (compactApproximation_tendsto hF.continuous x).norm.pow 2)
    exact fun m => Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hGb m x) 2
  have hR2 : Tendsto (fun m => ∫ x, hsNormSq (fderiv ℝ (G m) x) ∂(finiteStdGaussian V))
      atTop (𝓝 (∫ x, hsNormSq (fderiv ℝ F x) ∂(finiteStdGaussian V))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (Module.finrank ℝ V : ℝ) ^ 2 * D ^ 2)
      (fun m => (continuous_hsNormSq.comp ((hG1 m).continuous_fderiv one_ne_zero)).aestronglyMeasurable)
      (integrable_const _) ?_
      (Filter.Eventually.of_forall fun x => (continuous_hsNormSq.tendsto _).comp
        (compactApproximation_fderiv_tendsto hF hc x))
    exact fun m => Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg _)]
      exact (hsNormSq_le_finrank_sq_mul _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hGDb m x) 2)
          (sq_nonneg _))
  exact le_of_tendsto_of_tendsto' hL (hR1.add hR2) fun m =>
    integral_sq_finiteGaussianDivergence_le (hG2 m)
      (compactApproximation_hasCompactSupport hc m)

/-- The C¹ finite Gaussian estimate with polynomial bounds, obtained by smooth
cutoffs of increasing radius. Bounds are hypotheses of this finite auxiliary
lemma, and are not added to the global AWS theorem. -/
theorem integral_sq_divergence_le_growth_c1 {F : V → V} (hF : ContDiff ℝ 1 F)
    (C : ℝ) (k : ℕ) (hFg : ∀ x, ‖F x‖ ≤ C * (1 + ‖x‖) ^ k)
    (hDg : ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ k) :
    Integrable (fun x => (finiteGaussianDivergence F x) ^ 2) (finiteStdGaussian V) ∧
    Integrable (fun x => ‖F x‖ ^ 2) (finiteStdGaussian V) ∧
    Integrable (fun x => hsNormSq (fderiv ℝ F x)) (finiteStdGaussian V) ∧
    ∫ x, (finiteGaussianDivergence F x) ^ 2 ∂(finiteStdGaussian V) ≤
      ∫ x, ‖F x‖ ^ 2 ∂(finiteStdGaussian V) +
        ∫ x, hsNormSq (fderiv ℝ F x) ∂(finiteStdGaussian V) := by
  set d : ℝ := (Module.finrank ℝ V : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hC : 0 ≤ C := by simpa using (norm_nonneg (F 0)).trans (hFg 0)
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hFdiff : Differentiable ℝ F := hF.differentiable (by norm_num)
  obtain ⟨M, hM0, hM⟩ := exists_norm_fderiv_cutR_le (V := V)
  -- continuity of the integrands
  have hcont_F : Continuous (fun x => ‖F x‖ ^ 2) := by
    have := hF.continuous; fun_prop
  have hcont_D : Continuous (fun x => hsNormSq (fderiv ℝ F x)) := continuous_hsNormSq.comp (hF.continuous_fderiv one_ne_zero)
  have hcont_δ : Continuous (fun x => (finiteGaussianDivergence F x) ^ 2) :=
    (continuous_finiteGaussianDivergence hF1).pow 2
  -- polynomial bounds for F itself
  have hδb : ∀ x, |finiteGaussianDivergence F x| ≤ (C + d * C) * (1 + ‖x‖) ^ (k + 1) :=
    fun x => abs_finiteGaussianDivergence_le_poly hC hC x (hFg x) (hDg x)
  have hI1 : Integrable (fun x => (finiteGaussianDivergence F x) ^ 2) (finiteStdGaussian V) :=
    integrable_of_le_poly hcont_δ.aestronglyMeasurable _ _
      (fun x => sq_norm_le_poly (k + 1) (hδb x))
  have hI2 : Integrable (fun x => ‖F x‖ ^ 2) (finiteStdGaussian V) :=
    integrable_of_le_poly hcont_F.aestronglyMeasurable (C ^ 2) (2 * k) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_poly_of_nonneg (norm_nonneg _) k (hFg x))
  have hI3 : Integrable (fun x => hsNormSq (fderiv ℝ F x)) (finiteStdGaussian V) :=
    integrable_of_le_poly hcont_D.aestronglyMeasurable (d ^ 2 * C ^ 2) (2 * k) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg _)]
      have h1 := hsNormSq_le_finrank_sq_mul (fderiv ℝ F x)
      have h2 : ‖fderiv ℝ F x‖ ^ 2 ≤ C ^ 2 * (1 + ‖x‖) ^ (2 * k) := by
        exact sq_le_poly_of_nonneg (norm_nonneg _) k (hDg x)
      calc hsNormSq (fderiv ℝ F x) ≤ d ^ 2 * ‖fderiv ℝ F x‖ ^ 2 := h1
        _ ≤ d ^ 2 * (C ^ 2 * (1 + ‖x‖) ^ (2 * k)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = d ^ 2 * C ^ 2 * (1 + ‖x‖) ^ (2 * k) := by ring)
  refine ⟨hI1, hI2, hI3, ?_⟩
  -- the cut-off sequence
  let Rn : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hRn0 : ∀ n, 0 < Rn n := fun n => by positivity
  have hRn1 : ∀ n, 1 ≤ Rn n := fun n => by simp [Rn]
  let G : ℕ → V → V := fun n y => cutR (Rn n) y • F y
  have hG2 : ∀ n, ContDiff ℝ 1 (G n) := fun n => (contDiff_cutR _ 1).smul hF
  have hGc : ∀ n, HasCompactSupport (G n) := fun n =>
    (hasCompactSupport_cutR (hRn0 n)).smul_right
  have hG1 : ∀ n, ContDiff ℝ 1 (G n) := fun n => (hG2 n).of_le (by norm_num)
  -- bounds uniform in `n`
  have hGb : ∀ n x, ‖G n x‖ ≤ C * (1 + ‖x‖) ^ k :=
    fun n x => (norm_cutR_smul_le _ F x).trans (hFg x)
  have hGDb : ∀ n x, ‖fderiv ℝ (G n) x‖ ≤ (C * (1 + M)) * (1 + ‖x‖) ^ k := by
    intro n x
    have := norm_fderiv_cutR_smul_le hFdiff (R := Rn n) (hM _ (hRn1 n)) x
    refine this.trans ?_
    calc ‖fderiv ℝ F x‖ + M * ‖F x‖ ≤ C * (1 + ‖x‖) ^ k + M * (C * (1 + ‖x‖) ^ k) :=
          add_le_add (hDg x) (mul_le_mul_of_nonneg_left (hFg x) hM0)
      _ = (C * (1 + M)) * (1 + ‖x‖) ^ k := by ring
  have hB0 : 0 ≤ C * (1 + M) := by positivity
  have hGδb : ∀ n x, |finiteGaussianDivergence (G n) x| ≤
      (C + d * (C * (1 + M))) * (1 + ‖x‖) ^ (k + 1) :=
    fun n x => abs_finiteGaussianDivergence_le_poly hC hB0 x (hGb n x) (hGDb n x)
  -- eventual equality with the uncut quantities
  have hev : ∀ x : V, ∃ N : ℕ, ∀ n ≥ N, ‖x‖ < Rn n := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    exact ⟨N, fun n hn => by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      simp only [Rn]; linarith⟩
  -- convergence of the three integrals
  have hL : Tendsto (fun n => ∫ x, (finiteGaussianDivergence (G n) x) ^ 2 ∂(finiteStdGaussian V))
      atTop (𝓝 (∫ x, (finiteGaussianDivergence F x) ^ 2 ∂(finiteStdGaussian V))) := by
    refine tendsto_integral_of_poly_bound (fun n => ?_) ((C + d * (C * (1 + M))) ^ 2) (2 * (k + 1))
      (fun n x => sq_norm_le_poly (k + 1) (hGδb n x)) (fun x => ?_)
    · exact ((continuous_finiteGaussianDivergence (hG1 n)).pow 2).aestronglyMeasurable
    · obtain ⟨N, hN⟩ := hev x
      exact ⟨N, fun n hn => by
        rw [finiteGaussianDivergence_cutR_smul (hRn0 n) F (hN n hn)]⟩
  have hR1 : Tendsto (fun n => ∫ x, ‖G n x‖ ^ 2 ∂(finiteStdGaussian V)) atTop
      (𝓝 (∫ x, ‖F x‖ ^ 2 ∂(finiteStdGaussian V))) := by
    refine tendsto_integral_of_poly_bound (fun n => ?_) (C ^ 2) (2 * k) (fun n x => ?_)
      (fun x => ?_)
    · have := (hG2 n).continuous; exact (by fun_prop : Continuous fun x => ‖G n x‖ ^ 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_poly_of_nonneg (norm_nonneg _) k (hGb n x)
    · obtain ⟨N, hN⟩ := hev x
      refine ⟨N, fun n hn => ?_⟩
      show ‖cutR (Rn n) x • F x‖ ^ 2 = _
      rw [cutR_eq_one (hRn0 n) (hN n hn), one_smul]
  have hR2 : Tendsto (fun n => ∫ x, hsNormSq (fderiv ℝ (G n) x) ∂(finiteStdGaussian V)) atTop
      (𝓝 (∫ x, hsNormSq (fderiv ℝ F x) ∂(finiteStdGaussian V))) := by
    refine tendsto_integral_of_poly_bound (fun n => ?_) (d ^ 2 * (C * (1 + M)) ^ 2) (2 * k)
      (fun n x => ?_) (fun x => ?_)
    · exact (continuous_hsNormSq.comp ((hG2 n).continuous_fderiv one_ne_zero)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg _)]
      have h1 := hsNormSq_le_finrank_sq_mul (fderiv ℝ (G n) x)
      have h2 : ‖fderiv ℝ (G n) x‖ ^ 2 ≤ (C * (1 + M)) ^ 2 * (1 + ‖x‖) ^ (2 * k) := by
        exact sq_le_poly_of_nonneg (norm_nonneg _) k (hGDb n x)
      calc hsNormSq (fderiv ℝ (G n) x) ≤ d ^ 2 * ‖fderiv ℝ (G n) x‖ ^ 2 := h1
        _ ≤ d ^ 2 * ((C * (1 + M)) ^ 2 * (1 + ‖x‖) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = d ^ 2 * (C * (1 + M)) ^ 2 * (1 + ‖x‖) ^ (2 * k) := by ring
    · obtain ⟨N, hN⟩ := hev x
      exact ⟨N, fun n hn => by
        rw [show fderiv ℝ (G n) x = fderiv ℝ F x from fderiv_cutR_smul_eq (hRn0 n) F (hN n hn)]⟩
  refine le_of_tendsto_of_tendsto' hL (hR1.add hR2) fun n => ?_
  exact integral_sq_divergence_le_compact_c1 (hG2 n) (hGc n)


/-- A nonnegative Fatou argument with convergent real upper bounds. Finiteness
of the nonnegative integral is proved before converting it to a real integral. -/
theorem integrable_integral_le_of_nonneg_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {g : ℕ → Ω → ℝ} {f : Ω → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hg : ∀ n, Integrable (g n) μ) (hgn : ∀ n x, 0 ≤ g n x)
    (hf : AEStronglyMeasurable f μ)
    (hlim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (hb : Tendsto b atTop (𝓝 B)) (hle : ∀ n, (∫ x, g n x ∂μ) ≤ b n) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hfn : ∀ x, 0 ≤ f x := fun x => le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim x) fun n => hgn n x
  have hB : 0 ≤ B := le_of_tendsto_of_tendsto' tendsto_const_nhds hb fun n =>
    (integral_nonneg (hgn n)).trans (hle n)
  have hfat : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop := by
    calc
      _ = ∫⁻ x, Filter.liminf (fun n => ENNReal.ofReal (g n x)) atTop ∂μ := by
        apply lintegral_congr_ae
        exact Filter.Eventually.of_forall fun x => (ENNReal.tendsto_ofReal (hlim x)).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' fun n => (hg n).aemeasurable.ennreal_ofReal
  have hupper : Filter.liminf (fun n => ∫⁻ x, ENNReal.ofReal (g n x) ∂μ) atTop ≤
      ENNReal.ofReal B := by
    calc
      _ ≤ Filter.liminf (fun n => ENNReal.ofReal (b n)) atTop := by
        exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => by
          rw [← ofReal_integral_eq_lintegral_ofReal (hg n) (Filter.Eventually.of_forall (hgn n))]
          exact ENNReal.ofReal_le_ofReal (hle n))
      _ = _ := (ENNReal.tendsto_ofReal hb).liminf_eq
  have hfinite : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ :=
    (hfat.trans hupper).trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable f μ :=
    (lintegral_ofReal_ne_top_iff_integrable hf (Filter.Eventually.of_forall hfn)).mp hfinite.ne
  refine ⟨hint, ?_⟩
  have hfinal := hfat.trans hupper
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hfn)] at hfinal
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp hfinal

omit [MeasurableSpace V] [BorelSpace V] in
/-- A quadratic Hilbert–Schmidt bound for adding two finite operators. -/
theorem hsNormSq_add_le (A B : V →L[ℝ] V) :
    hsNormSq (A + B) ≤ 2 * hsNormSq A + 2 * hsNormSq B := by
  unfold hsNormSq
  simp only [add_apply, inner_add_right]
  calc
    _ ≤ ∑ i, ∑ j, (2 * inner ℝ (stdOrthonormalBasis ℝ V i)
          (A (stdOrthonormalBasis ℝ V j)) ^ 2 +
        2 * inner ℝ (stdOrthonormalBasis ℝ V i) (B (stdOrthonormalBasis ℝ V j)) ^ 2) := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        nlinarith [sq_nonneg (inner ℝ (stdOrthonormalBasis ℝ V i)
          (A (stdOrthonormalBasis ℝ V j)) -
          inner ℝ (stdOrthonormalBasis ℝ V i) (B (stdOrthonormalBasis ℝ V j)))]
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]

omit [MeasurableSpace V] [BorelSpace V] in
/-- Scalar multiplication rescales the finite Hilbert–Schmidt square exactly. -/
theorem hsNormSq_smul (c : ℝ) (A : V →L[ℝ] V) : hsNormSq (c • A) = c ^ 2 * hsNormSq A := by
  unfold hsNormSq
  simp only [smul_apply, inner_smul_right, mul_pow, Finset.mul_sum]

/-- A uniform integrable bound for the HS square of the derivative of a cutoff
field. The dimension factor is harmless here and disappears in the final bound. -/
theorem hsNormSq_cutR_smul_le {F : V → V} (hF : Differentiable ℝ F) {R M : ℝ}
    (hM : ∀ x : V, ‖fderiv ℝ (cutR (V := V) R) x‖ ≤ M) (x : V) :
    hsNormSq (fderiv ℝ (fun y => cutR R y • F y) x) ≤
      2 * hsNormSq (fderiv ℝ F x) +
        2 * (Module.finrank ℝ V : ℝ) ^ 2 * M ^ 2 * ‖F x‖ ^ 2 := by
  rw [fderiv_cutR_smul hF]
  apply (hsNormSq_add_le _ _).trans
  apply add_le_add
  · rw [hsNormSq_smul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact mul_le_of_le_one_left (hsNormSq_nonneg _)
      (pow_le_one₀ (cutR_nonneg R x) (cutR_le_one R x))
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
    have hr := hsNormSq_le_finrank_sq_mul ((fderiv ℝ (cutR R) x).smulRight (F x))
    rw [ContinuousLinearMap.norm_smulRight_apply, mul_pow] at hr
    calc
      _ ≤ 2 * ((Module.finrank ℝ V : ℝ) ^ 2 *
          (‖fderiv ℝ (cutR R) x‖ ^ 2 * ‖F x‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left hr (by norm_num)
      _ ≤ 2 * ((Module.finrank ℝ V : ℝ) ^ 2 * (M ^ 2 * ‖F x‖ ^ 2)) := by
        gcongr
        exact hM x
      _ = _ := by ring


/-- Ramer Lemma 4.1 at its full C¹ regularity and L² hypotheses. There is no
polynomial growth or boundedness assumption. Integrability of the divergence
square follows from Fatou, before its real integral is compared. -/
theorem integral_sq_divergence_le_c1 {F : V → V} (hF : ContDiff ℝ 1 F)
    (hIF : Integrable (fun x => ‖F x‖ ^ 2) (finiteStdGaussian V))
    (hID : Integrable (fun x => hsNormSq (fderiv ℝ F x)) (finiteStdGaussian V)) :
    Integrable (fun x => finiteGaussianDivergence F x ^ 2) (finiteStdGaussian V) ∧
    ∫ x, finiteGaussianDivergence F x ^ 2 ∂(finiteStdGaussian V) ≤
      ∫ x, ‖F x‖ ^ 2 ∂(finiteStdGaussian V) +
        ∫ x, hsNormSq (fderiv ℝ F x) ∂(finiteStdGaussian V) := by
  obtain ⟨M, _, hM⟩ := exists_norm_fderiv_cutR_le (V := V)
  let Rn : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hRn0 (n : ℕ) : 0 < Rn n := by positivity
  have hRn1 (n : ℕ) : 1 ≤ Rn n := by simp only [Rn, le_add_iff_nonneg_left, Nat.cast_nonneg]
  let G : ℕ → V → V := fun n y => cutR (Rn n) y • F y
  have hG1 (n : ℕ) : ContDiff ℝ 1 (G n) := (contDiff_cutR _ 1).smul hF
  have hGc (n : ℕ) : HasCompactSupport (G n) :=
    (hasCompactSupport_cutR (hRn0 n)).smul_right
  have hGI (n : ℕ) := integrable_compact_c1 (hG1 n) (hGc n)
  have hev (x : V) : ∃ N : ℕ, ∀ n ≥ N, ‖x‖ < Rn n := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine ⟨N, fun n hn => ?_⟩
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    dsimp only [Rn]
    linarith
  have hFeq (x : V) : (fun n => G n x) =ᶠ[atTop] fun _ => F x := by
    obtain ⟨N, hN⟩ := hev x
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => by
      dsimp only [G]
      rw [cutR_eq_one (hRn0 n) (hN n hn), one_smul]⟩
  have hDeq (x : V) : (fun n => fderiv ℝ (G n) x) =ᶠ[atTop] fun _ => fderiv ℝ F x := by
    obtain ⟨N, hN⟩ := hev x
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => fderiv_cutR_smul_eq (hRn0 n) F (hN n hn)⟩
  have hδeq (x : V) : (fun n => finiteGaussianDivergence (G n) x) =ᶠ[atTop]
      fun _ => finiteGaussianDivergence F x := by
    obtain ⟨N, hN⟩ := hev x
    exact Filter.eventually_atTop.2 ⟨N, fun n hn =>
      finiteGaussianDivergence_cutR_smul (hRn0 n) F (hN n hn)⟩
  have hR1 : Tendsto (fun n => ∫ x, ‖G n x‖ ^ 2 ∂(finiteStdGaussian V)) atTop
      (𝓝 (∫ x, ‖F x‖ ^ 2 ∂(finiteStdGaussian V))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖ ^ 2)
      (fun n => (hGI n).2.1.aestronglyMeasurable) hIF ?_ ?_
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_cutR_smul_le (Rn n) F x) 2
    · exact Filter.Eventually.of_forall fun x =>
        tendsto_const_nhds.congr' ((hFeq x).fun_comp fun v => ‖v‖ ^ 2).symm
  have hdomI : Integrable (fun x : V => 2 * hsNormSq (fderiv ℝ F x) +
      (2 * (Module.finrank ℝ V : ℝ) ^ 2 * M ^ 2) * ‖F x‖ ^ 2) (finiteStdGaussian V) :=
    (hID.const_mul 2).add (hIF.const_mul _)
  have hR2 : Tendsto (fun n => ∫ x, hsNormSq (fderiv ℝ (G n) x) ∂(finiteStdGaussian V))
      atTop (𝓝 (∫ x, hsNormSq (fderiv ℝ F x) ∂(finiteStdGaussian V))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * hsNormSq (fderiv ℝ F x) +
        (2 * (Module.finrank ℝ V : ℝ) ^ 2 * M ^ 2) * ‖F x‖ ^ 2)
      (fun n => (hGI n).2.2.aestronglyMeasurable)
      hdomI ?_ ?_
    · exact fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg _)]
        exact hsNormSq_cutR_smul_le (hF.differentiable one_ne_zero) (hM _ (hRn1 n)) x
    · exact Filter.Eventually.of_forall fun x =>
        tendsto_const_nhds.congr' ((hDeq x).fun_comp hsNormSq).symm
  exact integrable_integral_le_of_nonneg_limit (finiteStdGaussian V)
    (fun n => (hGI n).1) (fun n x => sq_nonneg _)
    ((continuous_finiteGaussianDivergence hF).pow 2).aestronglyMeasurable
    (fun x => tendsto_const_nhds.congr' ((hδeq x).fun_comp fun r => r ^ 2).symm)
    (hR1.add hR2) (fun n => integral_sq_divergence_le_compact_c1 (hG1 n) (hGc n))

end NlsGge.Probability.RamerJacobiFiniteC1
