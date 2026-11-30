import NlsGge.InfiniteVolume.Hierarchy.LocalizationJointParam
import NlsGge.InfiniteVolume.Hierarchy.LocalizationForcing

/-!
# HI-14: joint regularity of the time-dependent averaged coefficients, no evolution equation (hard-chain, round 67)

Let `u, v` be globally jointly smooth with ARBITRARY pointwise time derivatives `Pu, Pv` (`∂_s u = Pu`; no evolution
equation is assumed — it is imposed later only at the times where it is needed).  Then:

* `Cbar_joint_smooth`: `(s, x) ↦ C̄_ν(ϑ_L u(s), ϑ_L v(s))(x)` is jointly `C^∞` (via `contDiff_int_param_E_infty`);
* `CbarDot` := `∫₀¹ dirCoef N (base_θ(s)) (base_θ(ϑ_L Pu(s), ϑ_L Pv(s))) ν x dθ`, and
  `Cbar_hasDerivAt_gen`: `∂_s C̄_ν(s, x) = CbarDot(s, x)` (the r66 proof with `hiGenerator` replaced by `Pu, Pv`);
* `CbarDot_joint_smooth`: `CbarDot` is jointly `C^∞` (it is the time partial of a jointly smooth function), hence
  smooth in `x` for each `s` and jointly continuous — the regularity required by `hasDerivAt_opSC_fam`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set MvPolynomial
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

/-- the time derivative of a jointly smooth function (values in any normed space) is jointly smooth -/
theorem contDiff_time_deriv_gen {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : ℝ → ℝ → G}
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2)) {P : ℝ → ℝ → G}
    (hP : ∀ s x, HasDerivAt (fun τ => Φ τ x) (P s x) s) : ContDiff ℝ ∞ (fun p : ℝ × ℝ => P p.1 p.2) := by
  have hD : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => Φ q.1 q.2) p ((1 : ℝ), (0 : ℝ))) :=
    (hΦ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast le_top)).clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ => P p.1 p.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ => Φ q.1 q.2) p ((1 : ℝ), (0 : ℝ)) := by
    funext p
    have hc : HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h2 := ((hΦ.differentiable (by exact_mod_cast WithTop.coe_ne_zero.mpr (by simp))) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt
      p.1 hc
    exact (hP p.1 p.2).unique h2
  rw [heq]; exact hD

/-- the spatial jets of the truncated slice are jointly smooth in `(s, x)` -/
theorem contDiff_jets_trunc_sx {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) {u : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2)) (v : ℕ × Bool) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => jets (truncL ϑ L (u p.1)) (cf (truncL ϑ L (u p.1))) p.2 v) := by
  have hF := truncF_smooth hϑ L hu
  have hFc : ContDiff ℝ ∞ (fun p => conj (truncF ϑ L u p)) := Complex.conjCLE.contDiff.comp hF
  rcases v with ⟨k, b⟩
  cases b
  · have : (fun p : ℝ × ℝ => jets (truncL ϑ L (u p.1)) (cf (truncL ϑ L (u p.1))) p.2 (k, false)) =
        fun p => (UniquenessGeneric.pd^[k] (truncF ϑ L u)) p := by
      funext p
      simp only [jets, Bool.false_eq_true, ↓reduceIte]
      rw [show truncL ϑ L (u p.1) = fun y => truncF ϑ L u (p.1, y) from rfl,
        UniquenessGeneric.iteratedDeriv_slice k _ hF p.1]
    rw [this]; exact UniquenessGeneric.contDiff_iterate_pd hF k
  · have : (fun p : ℝ × ℝ => jets (truncL ϑ L (u p.1)) (cf (truncL ϑ L (u p.1))) p.2 (k, true)) =
        fun p => (UniquenessGeneric.pd^[k] (fun p => conj (truncF ϑ L u p))) p := by
      funext p
      simp only [jets, ↓reduceIte]
      rw [show cf (truncL ϑ L (u p.1)) = fun y => (fun p => conj (truncF ϑ L u p)) (p.1, y) from rfl,
        UniquenessGeneric.iteratedDeriv_slice k _ hFc p.1]
    rw [this]; exact UniquenessGeneric.contDiff_iterate_pd hFc k

/-- `((s, x), θ) ↦ C_ν^θ(s, x)` is jointly smooth -/
theorem contDiff_linCoef_sxθ (N : MvPolynomial (ℕ × Bool) ℂ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ)
    {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) (ν : ℕ) :
    ContDiff ℝ ∞ (fun r : (ℝ × ℝ) × ℝ =>
      linCoef N (baseθ (truncL ϑ L (u r.1.1)) (truncL ϑ L (v r.1.1)) r.2) ν r.1.2) := by
  obtain ⟨Λ, hΛ⟩ := coefCLM_contDiff
  set V : (ℝ × ℝ) × ℝ → ℕ × Bool → ℂ := fun r w =>
    jets (truncL ϑ L (v r.1.1)) (cf (truncL ϑ L (v r.1.1))) r.1.2 w + (r.2 : ℂ) *
      (jets (truncL ϑ L (u r.1.1)) (cf (truncL ϑ L (u r.1.1))) r.1.2 w -
        jets (truncL ϑ L (v r.1.1)) (cf (truncL ϑ L (v r.1.1))) r.1.2 w) with hVdef
  have hV : ∀ w, ContDiff ℝ ∞ (fun r => V r w) := fun w =>
    ((contDiff_jets_trunc_sx hϑ L hv w).comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
        (((contDiff_jets_trunc_sx hϑ L hu w).comp contDiff_fst).sub
          ((contDiff_jets_trunc_sx hϑ L hv w).comp contDiff_fst)))
  have heq : (fun r : (ℝ × ℝ) × ℝ =>
      linCoef N (baseθ (truncL ϑ L (u r.1.1)) (truncL ϑ L (v r.1.1)) r.2) ν r.1.2) =
      fun r => Λ (Complex.I * eval (V r) (pderiv (ν, false) N), Complex.I * eval (V r) (pderiv (ν, true) N)) := by
    funext r
    rw [hΛ]
    unfold linCoef
    have hj : jets (baseθ (truncL ϑ L (u r.1.1)) (truncL ϑ L (v r.1.1)) r.2)
        (cf (baseθ (truncL ϑ L (u r.1.1)) (truncL ϑ L (v r.1.1)) r.2)) r.1.2 = V r :=
      funext fun w => jets_baseθ (truncL_smooth hϑ L (slice_smooth hu r.1.1))
        (truncL_smooth hϑ L (slice_smooth hv r.1.1)) r.2 r.1.2 w
    rw [hj]
  rw [heq]
  exact Λ.contDiff.comp ((contDiff_const.mul (contDiff_eval_family V hV _)).prodMk
    (contDiff_const.mul (contDiff_eval_family V hV _)))

/-- **joint smoothness of the averaged coefficients in `(s, x)`** -/
theorem Cbar_joint_smooth (N : MvPolynomial (ℕ × Bool) ℂ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ)
    {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) (ν : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => Cbar N (truncL ϑ L (u p.1)) (truncL ϑ L (v p.1)) ν p.2) :=
  contDiff_int_param_E_infty (fun (p : ℝ × ℝ) (θ : ℝ) =>
    linCoef N (baseθ (truncL ϑ L (u p.1)) (truncL ϑ L (v p.1)) θ) ν p.2)
    (contDiff_linCoef_sxθ N hϑ L hu hv ν)

/-- the time derivative of the averaged coefficients for arbitrary time derivatives `Pu, Pv` -/
def CbarDot (N : MvPolynomial (ℕ × Bool) ℂ) (ϑ : ℝ → ℝ) (L : ℝ) (u v Pu Pv : ℝ → ℝ → ℂ) (s : ℝ) (ν : ℕ)
    (x : ℝ) : ℂ →L[ℝ] ℂ :=
  ∫ θ in (0 : ℝ)..1, dirCoef N (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ)
    (baseθ (truncL ϑ L (Pu s)) (truncL ϑ L (Pv s)) θ) ν x

/-- **time derivative of the averaged coefficients, arbitrary time-derivative fields (no evolution equation)** -/
theorem Cbar_hasDerivAt_gen (N : MvPolynomial (ℕ × Bool) ℂ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ)
    {u v Pu Pv : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) (ν : ℕ) (x t : ℝ) :
    HasDerivAt (fun s => Cbar N (truncL ϑ L (u s)) (truncL ϑ L (v s)) ν x) (CbarDot N ϑ L u v Pu Pv t ν x) t := by
  set G : ℝ → ℝ → (ℂ →L[ℝ] ℂ) := fun s θ => linCoef N (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ) ν x
    with hGdef
  have hG : ContDiff ℝ 1 (fun r : ℝ × ℝ => G r.1 r.2) :=
    (contDiff_linCoef_sθ N hϑ L hu hv ν x).of_le (by exact_mod_cast le_top)
  have hF := (hasFDerivAt_param_integral G hG 0 1 t).hasDerivAt
  obtain ⟨Λ, hΛ⟩ := coefCLM_contDiff
  have hPu : ContDiff ℝ ∞ (Pu t) := slice_smooth (contDiff_time_deriv hu hsu) t
  have hPv : ContDiff ℝ ∞ (Pv t) := slice_smooth (contDiff_time_deriv hv hsv) t
  have hdu : ∀ k y, HasDerivAt (fun s => iteratedDeriv k (u s) y) (iteratedDeriv k (Pu t) y) t :=
    fun k y => time_spatial_commute (c := t - 1) (d := t + 1) u Pu hu.contDiffOn
      (fun τ _ y => hsu τ y) k t ⟨by linarith, by linarith⟩ y
  have hdv : ∀ k y, HasDerivAt (fun s => iteratedDeriv k (v s) y) (iteratedDeriv k (Pv t) y) t :=
    fun k y => time_spatial_commute (c := t - 1) (d := t + 1) v Pv hv.contDiffOn
      (fun τ _ y => hsv τ y) k t ⟨by linarith, by linarith⟩ y
  have hθ : ∀ θ, HasDerivAt (fun s => G s θ)
      (dirCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)
        (baseθ (truncL ϑ L (Pu t)) (truncL ϑ L (Pv t)) θ) ν x) t := by
    intro θ
    have h1 := time_deriv_eval_base ϑ hϑ L u v t (t - 1) (t + 1) ⟨by linarith, by linarith⟩
      (fun s _ => slice_smooth hu s) (fun s _ => slice_smooth hv s) _ _ hPu hPv hdu hdv θ (pderiv (ν, false) N) x
    have h2 := time_deriv_eval_base ϑ hϑ L u v t (t - 1) (t + 1) ⟨by linarith, by linarith⟩
      (fun s _ => slice_smooth hu s) (fun s _ => slice_smooth hv s) _ _ hPu hPv hdu hdv θ (pderiv (ν, true) N) x
    have h3 := Λ.hasFDerivAt.comp_hasDerivAt t ((h1.const_mul Complex.I).prodMk (h2.const_mul Complex.I))
    simp only [Function.comp_def, hΛ] at h3
    exact h3
  have hpd : ∀ θ, paramDeriv G t θ 1 = dirCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)
      (baseθ (truncL ϑ L (Pu t)) (truncL ϑ L (Pv t)) θ) ν x := by
    intro θ
    have hd : HasDerivAt (fun s => G s θ) (paramDeriv G t θ 1) t := by
      have hdiff : HasFDerivAt (fun r : ℝ × ℝ => G r.1 r.2) (fderiv ℝ (fun r : ℝ × ℝ => G r.1 r.2) (t, θ)) (t, θ) :=
        (hG.differentiable (by norm_num) (t, θ)).hasFDerivAt
      have := (hdiff.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t θ)).hasDerivAt
      exact this
    exact hd.unique (hθ θ)
  have hint : ∀ s, Cbar N (truncL ϑ L (u s)) (truncL ϑ L (v s)) ν x = ∫ θ in (0 : ℝ)..1, G s θ := fun s => rfl
  simp_rw [hint]
  refine hF.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · exact intervalIntegral.integral_congr fun θ _ => hpd θ
  · exact (continuous_paramDeriv G hG t).intervalIntegrable 0 1

/-- **`CbarDot` is jointly smooth** (time partial of the jointly smooth `C̄`) -/
theorem CbarDot_joint_smooth (N : MvPolynomial (ℕ × Bool) ℂ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ)
    {u v Pu Pv : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) (ν : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => CbarDot N ϑ L u v Pu Pv p.1 ν p.2) :=
  contDiff_time_deriv_gen (Φ := fun s x => Cbar N (truncL ϑ L (u s)) (truncL ϑ L (v s)) ν x)
    (Cbar_joint_smooth N hϑ L hu hv ν) (fun s x => Cbar_hasDerivAt_gen N hϑ L hu hv hsu hsv ν x s)

theorem CbarDot_smooth (N : MvPolynomial (ℕ × Bool) ℂ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ)
    {u v Pu Pv : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (Pu s x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (Pv s x) s) (s : ℝ) (ν : ℕ) :
    ContDiff ℝ ∞ (CbarDot N ϑ L u v Pu Pv s ν) := by
  have h := CbarDot_joint_smooth N hϑ L hu hv hsu hsv ν
  have hl : ContDiff ℝ ∞ (fun x : ℝ => ((s, x) : ℝ × ℝ)) := contDiff_const.prodMk contDiff_id
  have e : CbarDot N ϑ L u v Pu Pv s ν =
      (fun p : ℝ × ℝ => CbarDot N ϑ L u v Pu Pv p.1 ν p.2) ∘ (fun x : ℝ => ((s, x) : ℝ × ℝ)) := rfl
  rw [e]
  exact ContDiff.comp h hl

end NlsGge.InfiniteVolume.Hierarchy
