import NlsGge.Probability.GaussianLogSobolevObservations
import NlsGge.Probability.GaussianLogSobolevApproximation

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ContDiff

noncomputable section
namespace NlsGge.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (Γ : Measure E) [IsGaussian Γ]

/-- Coordinate expansion of a continuous dual on a finite observation. -/
theorem finiteObservation_dual_decomposition {n : ℕ}
    (A : E →L[ℝ] (Fin n → ℝ)) (T : (Fin n → ℝ) →L[ℝ] ℝ) :
    T.comp A = ∑ k : Fin n, T (Pi.single k 1) • ((proj k).comp A) := by
  ext x
  have hx : A x = ∑ k : Fin n, A x k • Pi.single k (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [comp_apply, hx, map_sum]
  simp only [map_smul, smul_eq_mul, sum_apply, smul_apply, comp_apply]
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_comm _ _

/-- The covariance quadratic form is exactly the norm on the dual of the
existing CM space. No nondegeneracy or spectral restriction is used. -/
theorem finiteObservation_cm_dual_norm_sq {n : ℕ}
    (A : E →L[ℝ] (Fin n → ℝ)) (T : (Fin n → ℝ) →L[ℝ] ℝ) :
    ‖(T.comp A).comp (cameronMartinInclusion Γ)‖ ^ 2 =
      ∑ k : Fin n, ∑ l : Fin n,
        inner ℝ (gaussianDualToL2 Γ ((proj k).comp A))
          (gaussianDualToL2 Γ ((proj l).comp A)) *
          T (Pi.single k 1) * T (Pi.single l 1) := by
  rw [cameronMartinInclusion_comp_eq_toDual, LinearIsometry.norm_map]
  change ‖gaussianDualToL2 Γ (T.comp A)‖ ^ 2 = _
  rw [finiteObservation_dual_decomposition A T]
  have heq : gaussianDualToL2 Γ (∑ k : Fin n, T (Pi.single k 1) • ((proj k).comp A)) =
      ∑ k : Fin n, T (Pi.single k 1) • gaussianDualToL2 Γ ((proj k).comp A) := by
    change gaussianDualToL2Linear Γ _ = _
    simp only [map_sum, map_smul]
    rfl
  rw [heq, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  rw [real_inner_comm]
  ring


/-- Gross's inequality for compactly supported C¹ observations of an arbitrary
Gaussian, with the source's exact noncentered CM derivative. -/
theorem gaussian_log_sobolev_compact_observation {n : ℕ}
    (A : E →L[ℝ] (Fin n → ℝ)) {G : (Fin n → ℝ) → ℝ}
    (hG : ContDiff ℝ 1 G) (hc : HasCompactSupport G) :
    SharpLSI.entR Γ (fun x => G (A x) ^ 2) ≤
      2 * ∫ x, ‖(fderiv ℝ (fun y => G (A y)) x).comp
        (cameronMartinInclusion Γ)‖ ^ 2 ∂Γ := by
  classical
  let L : ℕ → E →L[ℝ] ℝ := fun j =>
    if h : j < n then (proj (⟨j, h⟩ : Fin n)).comp A else 0
  let a : Fin n → ℝ := fun k => ∫ x, A x k ∂Γ
  let γ := Γ.map (gaussianCenteredObservations Γ L)
  let Gshift : (Fin n → ℝ) → ℝ := fun z => G (z + a)
  have hshift : ContDiff ℝ 1 Gshift := hG.comp (contDiff_id.add contDiff_const)
  have hcshift : HasCompactSupport Gshift := hc.comp_homeomorph (Homeomorph.addRight a)
  have hγ := gaussianCenteredObservations_isCenteredGaussianCov Γ L
  have hS := gaussianObservationCovariance_block_posSemidef Γ L n
  have hblock (x : E) : SharpLSI.zBlock n (gaussianCenteredObservations Γ L x) = A x - a := by
    ext k
    simp only [SharpLSI.zBlock, gaussianCenteredObservations, L, dite_eq_left k.isLt,
      comp_apply, proj_apply, Pi.sub_apply, a]
  have htr (H : (Fin n → ℝ) → ℝ) (hH : Continuous H) :
      (∫ z, H (SharpLSI.zBlock n z) ∂γ) = ∫ x, H (A x - a) ∂Γ := by
    calc
      _ = ∫ x, H (SharpLSI.zBlock n (gaussianCenteredObservations Γ L x)) ∂Γ :=
        integral_map (μ := Γ) (φ := gaussianCenteredObservations Γ L)
          (f := fun z => H (SharpLSI.zBlock n z))
          (gaussianCenteredObservations_measurable Γ L).aemeasurable
          (hH.measurable.comp (SharpLSI.measurable_zBlock n)).aestronglyMeasurable
      _ = _ := by simp only [hblock]
  have hent : SharpLSI.entR γ (fun z => Gshift (SharpLSI.zBlock n z) ^ 2) =
      SharpLSI.entR Γ (fun x => G (A x) ^ 2) := by
    unfold SharpLSI.entR
    rw [htr (fun z => Gshift z ^ 2 * Real.log (Gshift z ^ 2))
      (Real.continuous_mul_log.comp (hshift.continuous.pow 2)),
      htr (fun z => Gshift z ^ 2) (hshift.continuous.pow 2)]
    simp only [Gshift, sub_add_cancel]
  have hshiftder (z : Fin n → ℝ) :
      fderiv ℝ Gshift z = fderiv ℝ G (z + a) := by
    exact ((hG.differentiable one_ne_zero (z + a)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const a)).fderiv
  have hder (x : E) : fderiv ℝ (fun y => G (A y)) x =
      (fderiv ℝ G (A x)).comp A :=
    ((hG.differentiable one_ne_zero (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv
  have henergy (x : E) :
      (∑ k : Fin n, ∑ l : Fin n, gaussianObservationCovariance Γ L k l *
        fderiv ℝ Gshift (A x - a) (Pi.single k 1) *
          fderiv ℝ Gshift (A x - a) (Pi.single l 1)) =
      ‖(fderiv ℝ (fun y => G (A y)) x).comp (cameronMartinInclusion Γ)‖ ^ 2 := by
    rw [hder, finiteObservation_cm_dual_norm_sq Γ A (fderiv ℝ G (A x))]
    simp only [hshiftder, sub_add_cancel, gaussianObservationCovariance, L,
      dite_eq_left (Fin.isLt _)]
  have hin := gross_gamma_block_compact_c1 hγ hS hshift hcshift
  rw [hent] at hin
  have hcont (k : Fin n) : Continuous (fun z => fderiv ℝ Gshift z (Pi.single k 1)) :=
    (hshift.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let energy (z : Fin n → ℝ) := ∑ k : Fin n, ∑ l : Fin n,
    gaussianObservationCovariance Γ L k l * fderiv ℝ Gshift z (Pi.single k 1) *
      fderiv ℝ Gshift z (Pi.single l 1)
  have hec : Continuous energy :=
    continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      (continuous_const.mul (hcont k)).mul (hcont l)
  change SharpLSI.entR Γ (fun x => G (A x) ^ 2) ≤
    2 * ∫ z, energy (SharpLSI.zBlock n z) ∂γ at hin
  rw [htr energy hec] at hin
  simpa only [energy, henergy] using hin

end NlsGge.Probability
