import Mathlib

set_option autoImplicit false

/-!
# NS-19, part C(a): differentiation of the localized mass under the integral

Source: `proof:NS-19`, "The cutoff is smooth with compact spatial support, so differentiation
under the integral gives `y_R ∈ C¹`, independently of whether `E_R` is finite at an exceptional
time."  For a `C¹` space-time function `W` and a continuous real weight `η` vanishing outside a
compact interval, `t ↦ ∫ ‖η(x) W(t,x)‖² dx` is `C¹`, with the derivative obtained by
differentiating the integrand.
-/

namespace NlsGge.InfiniteVolume.Nls.Difference

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

theorem hasDerivAt_time {W : ℝ × ℝ → ℂ} (hW : ContDiff ℝ 1 W) (t x : ℝ) :
    HasDerivAt (fun s => W (s, x)) (fderiv ℝ W (t, x) (1, 0)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hW.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt t h1

theorem weighted_sq_integral_C1 {W : ℝ × ℝ → ℂ} (hW : ContDiff ℝ 1 W) {η : ℝ → ℝ}
    (hη : Continuous η) {K : ℝ} (hsupp : ∀ x, x ∉ Icc (-K) K → η x = 0) :
    ContDiff ℝ 1 (fun t => ∫ x, ‖((η x : ℝ) : ℂ) * W (t, x)‖ ^ 2) ∧
    ∀ t, HasDerivAt (fun t => ∫ x, ‖((η x : ℝ) : ℂ) * W (t, x)‖ ^ 2)
      (∫ x, 2 * ⟪((η x : ℝ) : ℂ) * W (t, x),
        ((η x : ℝ) : ℂ) * deriv (fun s => W (s, x)) t⟫_ℝ) t := by
  set Wt : ℝ × ℝ → ℂ := fun z => fderiv ℝ W z (1, 0) with hWt_def
  have hWt : Continuous Wt := (hW.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd : ∀ t x, HasDerivAt (fun s => W (s, x)) (Wt (t, x)) t := fun t x => hasDerivAt_time hW t x
  set F : ℝ → ℝ → ℝ := fun t x => ‖((η x : ℝ) : ℂ) * W (t, x)‖ ^ 2 with hF_def
  set G : ℝ → ℝ → ℝ := fun t x => 2 * ⟪((η x : ℝ) : ℂ) * W (t, x), ((η x : ℝ) : ℂ) * Wt (t, x)⟫_ℝ
    with hG_def
  have hWc : Continuous W := hW.continuous
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF_def, Function.uncurry_def]
    exact ((Complex.continuous_ofReal.comp (hη.comp continuous_snd)).mul hWc).norm.pow 2
  have hGc : Continuous (Function.uncurry G) := by
    simp only [hG_def, Function.uncurry_def]
    exact continuous_const.mul
      (((Complex.continuous_ofReal.comp (hη.comp continuous_snd)).mul hWc).inner
        ((Complex.continuous_ofReal.comp (hη.comp continuous_snd)).mul hWt))
  have hFd : ∀ t x, HasDerivAt (F · x) (G t x) t := fun t x => ((hd t x).const_mul _).norm_sq
  set S : Set ℝ := Icc (-K) K with hS
  have hFS : ∀ t, ∫ x, F t x = ∫ x in S, F t x := fun t =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [hF_def, hsupp x hx])).symm
  have hGS : ∀ t, ∫ x, G t x = ∫ x in S, G t x := fun t =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [hG_def, hsupp x hx])).symm
  have hFt : ∀ t, Continuous (F t) := fun t => hFc.comp (continuous_const.prodMk continuous_id)
  have hGt : ∀ t, Continuous (G t) := fun t => hGc.comp (continuous_const.prodMk continuous_id)
  have hderiv : ∀ t₀, HasDerivAt (fun t => ∫ x, F t x) (∫ x, G t₀ x) t₀ := by
    intro t₀
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ 1).prod (isCompact_Icc (a := -K) (b := K))).exists_bound_of_continuousOn
      hGc.continuousOn
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
      (F := F) (F' := G) (x₀ := t₀) (bound := fun _ => C) (ball_mem_nhds t₀ one_pos)
      (Filter.Eventually.of_forall fun t => (hFt t).aestronglyMeasurable)
      ((hFt t₀).integrableOn_Icc) ((hGt t₀).aestronglyMeasurable)
      (by
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun x hx t ht => ?_
        exact hC (t, x) ⟨ball_subset_closedBall ht, hx⟩)
      (continuous_const.integrableOn_Icc)
      (Filter.Eventually.of_forall fun x t _ => hFd t x)
    have e1 : (fun t => ∫ x, F t x) = fun t => ∫ x in S, F t x := funext hFS
    rw [e1, hGS]
    exact h.2
  have hcont : Continuous (fun t => ∫ x, G t x) := by
    have e2 : (fun t => ∫ x, G t x) = fun t => ∫ x in S, G t x := funext hGS
    rw [e2]
    exact continuous_parametric_integral_of_continuous hGc isCompact_Icc
  have hG_eq : ∀ t, (∫ x, 2 * ⟪((η x : ℝ) : ℂ) * W (t, x),
      ((η x : ℝ) : ℂ) * deriv (fun s => W (s, x)) t⟫_ℝ) = ∫ x, G t x := by
    intro t
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hG_def, (hd t x).deriv]
  refine ⟨?_, fun t => by rw [hG_eq]; exact hderiv t⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hderiv t).differentiableAt, ?_⟩
  have e3 : deriv (fun t => ∫ x, F t x) = fun t => ∫ x, G t x := funext fun t => (hderiv t).deriv
  rw [e3]
  exact hcont

end NlsGge.InfiniteVolume.Nls.Difference
