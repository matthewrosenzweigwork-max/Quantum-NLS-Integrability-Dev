import NlsGge.Vendor.DGPS.SharpSymmetricLSI.Paper.GaussForm19
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution

noncomputable section
namespace NlsGge.Probability

private def approximationBump (n m : ℕ) : ContDiffBump (0 : Fin n → ℝ) where
  rIn := 1 / ((m : ℝ) + 1)
  rOut := 2 / ((m : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by apply div_lt_div_of_pos_right (by norm_num); positivity

private theorem approximationBump_radius (n : ℕ) :
    Tendsto (fun m => (approximationBump n m).rOut) atTop (𝓝 0) := by
  simpa only [approximationBump] using
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop) :
      Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 1)) atTop (𝓝 0))

/-- Normalized compact convolution for the source's finite-dimensional C¹ approximation. -/
def gaussianCompactApproximation {n : ℕ} (F : (Fin n → ℝ) → ℝ) (m : ℕ) :
    (Fin n → ℝ) → ℝ :=
  (approximationBump n m).normed volume ⋆[lsmul ℝ ℝ, volume] F

theorem gaussianCompactApproximation_contDiff {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (m : ℕ) :
    ContDiff ℝ ∞ (gaussianCompactApproximation F m) :=
  (approximationBump n m).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (approximationBump n m).contDiff_normed hF.continuous.locallyIntegrable

theorem gaussianCompactApproximation_hasCompactSupport {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} (hc : HasCompactSupport F) (m : ℕ) :
    HasCompactSupport (gaussianCompactApproximation F m) :=
  (approximationBump n m).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hc

theorem gaussianCompactApproximation_fderiv {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (m : ℕ) (x : Fin n → ℝ) :
    fderiv ℝ (gaussianCompactApproximation F m) x =
      ((approximationBump n m).normed volume ⋆[lsmul ℝ ℝ, volume] fderiv ℝ F) x := by
  have hbil : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR (Fin n → ℝ) =
      (lsmul ℝ ℝ : ℝ →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ]
        ((Fin n → ℝ) →L[ℝ] ℝ)) := by
    ext r T
    rfl
  exact (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    (approximationBump n m).continuous_normed.locallyIntegrable hF x).fderiv.trans
      (by rw [hbil])

theorem gaussianCompactApproximation_tendsto {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : Continuous F) (x : Fin n → ℝ) :
    Tendsto (fun m => gaussianCompactApproximation F m x) atTop (𝓝 (F x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    (approximationBump_radius n) hF x

theorem gaussianCompactApproximation_fderiv_tendsto {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) (x : Fin n → ℝ) :
    Tendsto (fun m => fderiv ℝ (gaussianCompactApproximation F m) x)
      atTop (𝓝 (fderiv ℝ F x)) := by
  simp_rw [gaussianCompactApproximation_fderiv hF hc]
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (approximationBump_radius n) (hF.continuous_fderiv one_ne_zero) x

theorem gaussianCompactApproximation_bound {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : Continuous F) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) (m : ℕ) (x : Fin n → ℝ) :
    ‖gaussianCompactApproximation F m x‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  simpa only [gaussianCompactApproximation, dist_zero_right] using
    (dist_convolution_le (μ := volume) (g := F) (x₀ := x) (z₀ := (0 : ℝ)) hB0
      (approximationBump n m).support_normed_eq.subset
      (approximationBump n m).nonneg_normed (approximationBump n m).integral_normed
      hF.aestronglyMeasurable (fun y _ => by simpa only [dist_zero_right] using hB y))

theorem gaussianCompactApproximation_fderiv_bound {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ F x‖ ≤ B) (m : ℕ) (x : Fin n → ℝ) :
    ‖fderiv ℝ (gaussianCompactApproximation F m) x‖ ≤ B := by
  rw [gaussianCompactApproximation_fderiv hF hc]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  simpa only [dist_zero_right] using
    (dist_convolution_le (μ := volume) (g := fderiv ℝ F) (x₀ := x)
      (z₀ := (0 : (Fin n → ℝ) →L[ℝ] ℝ)) hB0
      (approximationBump n m).support_normed_eq.subset
      (approximationBump n m).nonneg_normed (approximationBump n m).integral_normed
      (hF.continuous_fderiv one_ne_zero).aestronglyMeasurable
      (fun y _ => by simpa only [dist_zero_right] using hB y))


/-- DGPS's finite covariance-block Gross inequality extended to compactly supported
C¹ functions by normalized convolution and bounded convergence. -/
theorem gross_gamma_block_compact_c1 {γ : Measure (ℕ → ℝ)} {C : ℕ → ℕ → ℝ}
    (hγ : SharpLSI.IsCenteredGaussianCov γ C) {N : ℕ}
    (hS : (SharpLSI.blockMat C N).PosSemidef) {G : (Fin N → ℝ) → ℝ}
    (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    SharpLSI.entR γ (fun z => G (SharpLSI.zBlock N z) ^ 2) ≤
      2 * ∫ z, ∑ k : Fin N, ∑ l : Fin N,
        C k l * fderiv ℝ G (SharpLSI.zBlock N z) (Pi.single k 1) *
          fderiv ℝ G (SharpLSI.zBlock N z) (Pi.single l 1) ∂γ := by
  have := hγ.1
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hG.continuous
  obtain ⟨D, hD⟩ := (hc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hG.continuous_fderiv one_ne_zero)
  let Gm := gaussianCompactApproximation G
  have hsm (m : ℕ) : ContDiff ℝ ∞ (Gm m) :=
    gaussianCompactApproximation_contDiff hG m
  have hdm (m : ℕ) (x : Fin N → ℝ) : ‖fderiv ℝ (Gm m) x‖ ≤ D :=
    gaussianCompactApproximation_fderiv_bound hG hc hD m x
  have hpd (m : ℕ) (x : Fin N → ℝ) (k : Fin N) :
      |fderiv ℝ (Gm m) x (Pi.single k 1)| ≤ D :=
    SharpLSI.abs_fderiv_single_le (hdm m) x k
  have hineq (m : ℕ) := SharpLSI.gross_gamma_block hγ hS (hsm m)
    (gaussianCompactApproximation_hasCompactSupport hc m)
  have hL : Tendsto (fun m => SharpLSI.entR γ
      (fun z => Gm m (SharpLSI.zBlock N z) ^ 2)) atTop
      (𝓝 (SharpLSI.entR γ (fun z => G (SharpLSI.zBlock N z) ^ 2))) := by
    refine SharpLSI.tendsto_entR_of_bdd (B := B ^ 2)
      (fun m => ?_) (fun m z => ?_) (fun z => ?_)
    ·
      exact (((hsm m).continuous.pow 2).measurable.comp
        (SharpLSI.measurable_zBlock N)).aestronglyMeasurable
    · rw [abs_of_nonneg (sq_nonneg _)]
      have hb := gaussianCompactApproximation_bound hG.continuous hB m
        (SharpLSI.zBlock N z)
      rw [Real.norm_eq_abs] at hb
      have := pow_le_pow_left₀ (abs_nonneg _) hb 2
      simpa only [sq_abs] using this
    · exact (gaussianCompactApproximation_tendsto hG.continuous
        (SharpLSI.zBlock N z)).pow 2
  have hR : Tendsto (fun m => ∫ z, ∑ k : Fin N, ∑ l : Fin N,
      C k l * fderiv ℝ (Gm m) (SharpLSI.zBlock N z) (Pi.single k 1) *
        fderiv ℝ (Gm m) (SharpLSI.zBlock N z) (Pi.single l 1) ∂γ) atTop
      (𝓝 (∫ z, ∑ k : Fin N, ∑ l : Fin N,
        C k l * fderiv ℝ G (SharpLSI.zBlock N z) (Pi.single k 1) *
          fderiv ℝ G (SharpLSI.zBlock N z) (Pi.single l 1) ∂γ)) := by
    apply SharpLSI.tendsto_integral_comp_of_bdd (G := id)
      (B := ∑ k : Fin N, ∑ l : Fin N, |C k l| * D * D)
    · intro m
      have hdc : Continuous (fun z : ℕ → ℝ => fderiv ℝ (Gm m) (SharpLSI.zBlock N z)) :=
        ((hsm m).continuous_fderiv (by simp)).comp
          (continuous_pi fun i => continuous_apply i.val)
      exact (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        (continuous_const.mul (hdc.clm_apply continuous_const)).mul
          (hdc.clm_apply continuous_const)).aestronglyMeasurable
    · intro m z
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro l hl
      rw [abs_mul, abs_mul]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hpd m _ k) (abs_nonneg _))
        (hpd m _ l) (abs_nonneg _)
        (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hD 0)))
    · intro z
      have hp (k : Fin N) : Tendsto
          (fun m => fderiv ℝ (Gm m) (SharpLSI.zBlock N z) (Pi.single k 1)) atTop
          (𝓝 (fderiv ℝ G (SharpLSI.zBlock N z) (Pi.single k 1))) :=
        ((continuous_id.clm_apply continuous_const).tendsto _).comp
          (gaussianCompactApproximation_fderiv_tendsto hG hc (SharpLSI.zBlock N z))
      exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
        (tendsto_const_nhds.mul (hp k)).mul (hp l)
    · exact continuous_id
  exact le_of_tendsto_of_tendsto' hL (hR.const_mul 2) hineq

end NlsGge.Probability
