import Mathlib

/-! CP7 HI-14 (static): differentiation of parametric interval integrals.  If `F : E × ℝ → G` is `C¹` jointly then
`q ↦ ∫_a^b F(q,t) dt` has Fréchet derivative `∫_a^b (D F)(q,t)∘ι dt` (`ι` the left inclusion), and is `C^n` when `F` is. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff Topology Interval
namespace NlsGge.InfiniteVolume.Hierarchy

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- partial Fréchet derivative in the parameter -/
def paramDeriv (F : E → ℝ → G) (q : E) (t : ℝ) : E →L[ℝ] G :=
  (fderiv ℝ (fun r : E × ℝ => F r.1 r.2) (q, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem hasFDerivAt_param_integral (F : E → ℝ → G) (hF : ContDiff ℝ 1 (fun r : E × ℝ => F r.1 r.2))
    (a b : ℝ) (p : E) :
    HasFDerivAt (fun q => ∫ t in a..b, F q t) (∫ t in a..b, paramDeriv F p t) p := by
  set Φ : E × ℝ → G := fun r => F r.1 r.2 with hΦ
  have hΦd : Differentiable ℝ Φ := hF.differentiable (by norm_num)
  have hcont : Continuous (fun r : E × ℝ => fderiv ℝ Φ r) := hF.continuous_fderiv (by norm_num)
  have hFc : ∀ q, Continuous (F q) := fun q =>
    hF.continuous.comp (Continuous.prodMk_right q) |>.congr fun t => rfl
  have hK : IsCompact (closedBall p 1 ×ˢ uIcc a b) := (isCompact_closedBall p 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hpc : ∀ q, Continuous (fun t => paramDeriv F q t) := fun q => by
    unfold paramDeriv
    exact (ContinuousLinearMap.compL ℝ E (E × ℝ) G |>.flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp
      (hcont.comp (Continuous.prodMk_right q))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (bound := fun _ => C * ‖ContinuousLinearMap.inl ℝ E ℝ‖)
    (μ := volume) (s := ball p 1) (ball_mem_nhds p one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun q => (hFc q).aestronglyMeasurable
  · exact (hFc p).intervalIntegrable a b
  · exact (hpc p).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t ht q hq => ?_)
    have ht' : t ∈ uIcc a b := uIoc_subset_uIcc ht
    have h1 := hC (q, t) ⟨ball_subset_closedBall hq, ht'⟩
    unfold paramDeriv
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  · exact intervalIntegrable_const
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun t _ q _ => ?_)
    have h1 : HasFDerivAt (fun r : E × ℝ => Φ r) (fderiv ℝ Φ (q, t)) (q, t) := (hΦd (q, t)).hasFDerivAt
    have h2 : HasFDerivAt (fun e : E => (e, t)) (ContinuousLinearMap.inl ℝ E ℝ) q :=
      hasFDerivAt_prodMk_left q t
    exact HasFDerivAt.comp q (g := Φ) (f := fun e : E => (e, t)) h1 h2

theorem continuous_param_deriv_integral (F : E → ℝ → G) (hF : ContDiff ℝ 1 (fun r : E × ℝ => F r.1 r.2))
    (a b : ℝ) : Continuous (fun q => ∫ t in a..b, paramDeriv F q t) := by
  have hcont : Continuous (fun r : E × ℝ => fderiv ℝ (fun r : E × ℝ => F r.1 r.2) r) :=
    hF.continuous_fderiv (by norm_num)
  have hc : Continuous (fun r : E × ℝ => paramDeriv F r.1 r.2) := by
    unfold paramDeriv
    exact (ContinuousLinearMap.compL ℝ E (E × ℝ) G |>.flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp hcont
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc a b

theorem contDiff_two_param_integral (F : E → ℝ → ℝ) (hF : ContDiff ℝ 2 (fun r : E × ℝ => F r.1 r.2))
    (a b : ℝ) : ContDiff ℝ 2 (fun q => ∫ t in a..b, F q t) := by
  set Φ : E × ℝ → ℝ := fun r => F r.1 r.2 with hΦ
  have h1 : ContDiff ℝ 1 Φ := hF.of_le (by norm_num)
  have hD : ∀ q, HasFDerivAt (fun q => ∫ t in a..b, F q t) (∫ t in a..b, paramDeriv F q t) q :=
    fun q => hasFDerivAt_param_integral F h1 a b q
  -- the derivative integrand as a jointly C¹ function
  obtain ⟨hL, hLeq⟩ : ∃ L : ((E × ℝ) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ),
      ∀ x, L x = x.comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    ⟨(ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ), fun x => rfl⟩
  have hF2 : ContDiff ℝ 1 (fun r : E × ℝ => paramDeriv F r.1 r.2) := by
    have h := hL.contDiff.comp (hF.fderiv_right (m := 1) (by norm_num))
    have e : (fun r : E × ℝ => paramDeriv F r.1 r.2) = hL ∘ fderiv ℝ Φ :=
      funext fun r => (hLeq _).symm
    rw [e]; exact h
  have hD2 : ∀ q, HasFDerivAt (fun q => ∫ t in a..b, paramDeriv F q t)
      (∫ t in a..b, paramDeriv (fun q t => paramDeriv F q t) q t) q :=
    fun q => hasFDerivAt_param_integral (fun q t => paramDeriv F q t) hF2 a b q
  have hfd : fderiv ℝ (fun q => ∫ t in a..b, F q t) = fun q => ∫ t in a..b, paramDeriv F q t :=
    funext fun q => (hD q).fderiv
  have hdiff : Differentiable ℝ (fun q => ∫ t in a..b, F q t) := fun q => (hD q).differentiableAt
  have hc1 : ContDiff ℝ 1 (fun q => ∫ t in a..b, paramDeriv F q t) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun q => (hD2 q).differentiableAt, ?_⟩
    have : fderiv ℝ (fun q => ∫ t in a..b, paramDeriv F q t) =
        fun q => ∫ t in a..b, paramDeriv (fun q t => paramDeriv F q t) q t := funext fun q => (hD2 q).fderiv
    rw [this]
    exact continuous_param_deriv_integral (fun q t => paramDeriv F q t) hF2 a b
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨hdiff, by simp, ?_⟩
  rw [hfd]; exact hc1

#print axioms contDiff_two_param_integral

theorem continuous_paramDeriv (F : E → ℝ → G) (hF : ContDiff ℝ 1 (fun r : E × ℝ => F r.1 r.2)) (q : E) :
    Continuous (fun t => paramDeriv F q t) := by
  have hcont : Continuous (fun r : E × ℝ => fderiv ℝ (fun r : E × ℝ => F r.1 r.2) r) :=
    hF.continuous_fderiv (by norm_num)
  unfold paramDeriv
  exact (ContinuousLinearMap.compL ℝ E (E × ℝ) G |>.flip (ContinuousLinearMap.inl ℝ E ℝ)).continuous.comp
    (hcont.comp (Continuous.prodMk_right q))

theorem hasFDerivAt_param_slice (F : E → ℝ → G) (hF : ContDiff ℝ 1 (fun r : E × ℝ => F r.1 r.2))
    (q : E) (t : ℝ) : HasFDerivAt (fun q' => F q' t) (paramDeriv F q t) q := by
  set Φ : E × ℝ → G := fun r => F r.1 r.2 with hΦ
  have h1 : HasFDerivAt Φ (fderiv ℝ Φ (q, t)) (q, t) := ((hF.differentiable (by norm_num)) (q, t)).hasFDerivAt
  have h2 : HasFDerivAt (fun e : E => (e, t)) (ContinuousLinearMap.inl ℝ E ℝ) q :=
    hasFDerivAt_prodMk_left q t
  exact HasFDerivAt.comp q (g := Φ) (f := fun e : E => (e, t)) h1 h2

end NlsGge.InfiniteVolume.Hierarchy
