import NlsGge.Probability.GaussianLogSobolevCylinder
import NlsGge.Probability.GaussianLogSobolevIntegrability

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter
open scoped ContDiff Topology

noncomputable section
namespace NlsGge.Probability

/-- Remove compact support using exactly the bounds on the actual cylinder.
No global boundedness of the finite-dimensional representing function is assumed. -/
theorem gaussian_log_sobolev_bounded_observation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (Γ : Measure E) [IsGaussian Γ] {n : ℕ}
    (A : E →L[ℝ] (Fin n → ℝ)) {G : (Fin n → ℝ) → ℝ}
    (hG : ContDiff ℝ 1 G)
    (hb : ∃ B : ℝ, ∀ x, |G (A x)| ≤ B)
    (hd : ∃ D : ℝ, ∀ x, ‖fderiv ℝ (fun y => G (A y)) x‖ ≤ D) :
    SharpLSI.entR Γ (fun x => G (A x) ^ 2) ≤
      2 * ∫ x, ‖(fderiv ℝ (fun y => G (A y)) x).comp
        (cameronMartinInclusion Γ)‖ ^ 2 ∂Γ := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨D, hD⟩ := hd
  obtain ⟨M, hM0, hM⟩ := SharpLSI.exists_fderiv_chiR_bound n
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let f : E → ℝ := fun x => G (A x)
  let Gm (m : ℕ) (z : Fin n → ℝ) := SharpLSI.chiR n ((m : ℝ) + 1) z * G z
  let fm (m : ℕ) (x : E) := Gm m (A x)
  have hf : ContDiff ℝ 1 f := hG.comp A.contDiff
  have hGm (m : ℕ) : ContDiff ℝ 1 (Gm m) :=
    ((SharpLSI.contDiff_chiR n _).of_le (by simp)).mul hG
  have hfm (m : ℕ) : ContDiff ℝ 1 (fm m) := (hGm m).comp A.contDiff
  have hineq (m : ℕ) : SharpLSI.entR Γ (fun x => fm m x ^ 2) ≤
      2 * ∫ x, ‖(fderiv ℝ (fm m) x).comp (cameronMartinInclusion Γ)‖ ^ 2 ∂Γ :=
    gaussian_log_sobolev_compact_observation Γ A (hGm m)
      ((SharpLSI.hasCompactSupport_chiR (by positivity)).mul_right)
  have hfb (m : ℕ) (x : E) : |fm m x| ≤ B := by
    change |SharpLSI.chiR n ((m : ℝ) + 1) (A x) * G (A x)| ≤ B
    rw [abs_mul, abs_of_nonneg (SharpLSI.chiR_nonneg _ _ _)]
    exact (mul_le_mul (SharpLSI.chiR_le_one _ _ _) (hB x) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul B)
  have hev (x : E) : ∀ᶠ m : ℕ in atTop, ‖A x‖ < (m : ℝ) + 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖A x‖
    filter_upwards [eventually_ge_atTop N] with m hm
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hfeq (x : E) : ∀ᶠ m : ℕ in atTop, fm m =ᶠ[𝓝 x] f := by
    filter_upwards [hev x] with m hm
    have hnear : ∀ᶠ y in 𝓝 x, ‖A y‖ < (m : ℝ) + 1 :=
      (isOpen_lt A.continuous.norm continuous_const).mem_nhds hm
    filter_upwards [hnear] with y hy
    change SharpLSI.chiR n ((m : ℝ) + 1) (A y) * G (A y) = G (A y)
    rw [SharpLSI.chiR_eq_one (by positivity) hy.le, one_mul]
  have hder (m : ℕ) (x : E) :
      fderiv ℝ (fm m) x =
        SharpLSI.chiR n ((m : ℝ) + 1) (A x) • fderiv ℝ f x +
          f x • ((fderiv ℝ (SharpLSI.chiR n ((m : ℝ) + 1)) (A x)).comp A) := by
    have hc := ((SharpLSI.contDiff_chiR n ((m : ℝ) + 1)).differentiable
      (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt
    exact (hc.mul (hf.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have hdm (m : ℕ) (x : E) :
      ‖fderiv ℝ (fm m) x‖ ≤ D + B * M * ‖A‖ := by
    have hR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hRi : ((m : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    have hchi : |SharpLSI.chiR n ((m : ℝ) + 1) (A x)| ≤ 1 := by
      rw [abs_of_nonneg (SharpLSI.chiR_nonneg _ _ _)]
      exact SharpLSI.chiR_le_one _ _ _
    have hchider : ‖fderiv ℝ (SharpLSI.chiR n ((m : ℝ) + 1)) (A x)‖ ≤ M :=
      (hM _ hR _).trans ((mul_le_mul_of_nonneg_left hRi hM0).trans_eq (mul_one M))
    rw [hder]
    calc
      _ ≤ ‖SharpLSI.chiR n ((m : ℝ) + 1) (A x) • fderiv ℝ f x‖ +
          ‖f x • ((fderiv ℝ (SharpLSI.chiR n ((m : ℝ) + 1)) (A x)).comp A)‖ :=
        norm_add_le _ _
      _ ≤ 1 * D + B * (M * ‖A‖) := by
        simp only [norm_smul, Real.norm_eq_abs]
        exact add_le_add
          (mul_le_mul hchi (hD x) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hB x) ((opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right hchider (norm_nonneg _))) (norm_nonneg _) hB0)
      _ = D + B * M * ‖A‖ := by ring
  have hL : Tendsto (fun m => SharpLSI.entR Γ (fun x => fm m x ^ 2)) atTop
      (𝓝 (SharpLSI.entR Γ (fun x => f x ^ 2))) := by
    refine SharpLSI.tendsto_entR_of_bdd (B := B ^ 2)
      (fun m => ((hfm m).continuous.pow 2).aestronglyMeasurable)
      (fun m x => ?_) (fun x => ?_)
    · rw [abs_of_nonneg (sq_nonneg _)]
      have := pow_le_pow_left₀ (abs_nonneg _) (hfb m x) 2
      simpa only [sq_abs] using this
    · apply tendsto_const_nhds.congr'
      filter_upwards [hfeq x] with m hm
      rw [hm.eq_of_nhds]
  have hR : Tendsto (fun m => ∫ x,
      ‖(fderiv ℝ (fm m) x).comp (cameronMartinInclusion Γ)‖ ^ 2 ∂Γ) atTop
      (𝓝 (∫ x, ‖(fderiv ℝ f x).comp (cameronMartinInclusion Γ)‖ ^ 2 ∂Γ)) := by
    refine SharpLSI.tendsto_integral_comp_of_bdd (G := id)
      (B := ((D + B * M * ‖A‖) * ‖cameronMartinInclusion Γ‖) ^ 2)
      (fun m => ?_) (fun m x => ?_) (fun x => ?_) continuous_id
    · exact (((hfm m).continuous_fderiv one_ne_zero).clm_comp
        continuous_const).norm.pow 2 |>.aestronglyMeasurable
    · rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀
        (norm_nonneg ((fderiv ℝ (fm m) x).comp (cameronMartinInclusion Γ)))
        ((opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hdm m x) (norm_nonneg _))) 2
    · apply tendsto_const_nhds.congr'
      filter_upwards [hfeq x] with m hm
      rw [hm.fderiv_eq]
  exact le_of_tendsto_of_tendsto' hL (hR.const_mul 2) hineq

end NlsGge.Probability
