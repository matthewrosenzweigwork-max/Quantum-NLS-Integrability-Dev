import NlsGge.InfiniteVolume.Hierarchy.LocalizationAvgSym
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTimeDeriv
import NlsGge.InfiniteVolume.Hierarchy.LocalizationParam
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime2
import NlsGge.InfiniteVolume.Hierarchy.UniquenessMeasurability

/-!
# HI-14: the time-dependent averaged coefficients (hard-chain, round 66)

For globally jointly smooth solutions `u, v` of the `j`-th equation (`∂_s u = P_j(u)`), the averaged linearization
coefficients `C̄_ν(s, x) = ∫₀¹ C_ν(ϑ_L u(s) + θ(ϑ_L u(s) − ϑ_L v(s))…)(x) dθ` (`Cbar`) satisfy
`∂_s C̄_ν(t, x) = ∫₀¹ dirCoef N (base_θ(t)) (ḃ_θ) ν x dθ`, `ḃ_θ = base_θ(ϑ_L P_j(u(t)), ϑ_L P_j(v(t)))`
(`Cbar_hasDerivAt`): joint smoothness of `(s, θ) ↦ C_ν^θ(s, x)` (spatial jets are iterated partials `pd^[k]`), static's
parametric differentiation `hasFDerivAt_param_integral`, and the pointwise chain rule `time_deriv_eval_base`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set MvPolynomial
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy


theorem contDiff_eval_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : Type*}
    (V : E → σ → ℂ) (hV : ∀ v, ContDiff ℝ ∞ (fun p => V p v)) (P : MvPolynomial σ ℂ) :
    ContDiff ℝ ∞ (fun p => eval (V p) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P v hP => simp only [map_mul, eval_X]; exact hP.mul (hV v)

/-- the truncated slice as a jointly smooth function -/
def truncF (ϑ : ℝ → ℝ) (L : ℝ) (u : ℝ → ℝ → ℂ) : ℝ × ℝ → ℂ := fun p => ((ϑ (p.2 / L) : ℝ) : ℂ) * u p.1 p.2

theorem truncF_smooth {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) {u : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2)) : ContDiff ℝ ∞ (truncF ϑ L u) :=
  (Complex.ofRealCLM.contDiff.comp (hϑ.comp (contDiff_snd.div_const L))).mul hu

/-- the spatial jets of the truncated slice are smooth in time -/
theorem contDiff_jets_trunc {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ) {u : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2)) (x : ℝ) (v : ℕ × Bool) :
    ContDiff ℝ ∞ (fun s => jets (truncL ϑ L (u s)) (cf (truncL ϑ L (u s))) x v) := by
  have hF := truncF_smooth hϑ L hu
  have hFc : ContDiff ℝ ∞ (fun p => conj (truncF ϑ L u p)) := Complex.conjCLE.contDiff.comp hF
  have hslice : ContDiff ℝ ∞ (fun s : ℝ => (s, x)) := contDiff_id.prodMk contDiff_const
  rcases v with ⟨k, b⟩
  cases b
  · have : (fun s => jets (truncL ϑ L (u s)) (cf (truncL ϑ L (u s))) x (k, false)) =
        fun s => (UniquenessGeneric.pd^[k] (truncF ϑ L u)) (s, x) := by
      funext s
      simp only [jets, Bool.false_eq_true, ↓reduceIte]
      rw [show truncL ϑ L (u s) = fun y => truncF ϑ L u (s, y) from rfl, UniquenessGeneric.iteratedDeriv_slice k _ hF s]
    rw [this]; exact (UniquenessGeneric.contDiff_iterate_pd hF k).comp hslice
  · have : (fun s => jets (truncL ϑ L (u s)) (cf (truncL ϑ L (u s))) x (k, true)) =
        fun s => (UniquenessGeneric.pd^[k] (fun p => conj (truncF ϑ L u p))) (s, x) := by
      funext s
      simp only [jets, ↓reduceIte]
      rw [show cf (truncL ϑ L (u s)) = fun y => (fun p => conj (truncF ϑ L u p)) (s, y) from rfl,
        UniquenessGeneric.iteratedDeriv_slice k _ hFc s]
    rw [this]; exact (UniquenessGeneric.contDiff_iterate_pd hFc k).comp hslice

theorem slice_smooth {u : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2)) (s : ℝ) :
    ContDiff ℝ ∞ (u s) := UniquenessGeneric.contDiff_slice (F := fun p : ℝ × ℝ => u p.1 p.2) hu s

/-- `(s, θ) ↦ C_ν^θ(s, x)` is jointly smooth -/
theorem contDiff_linCoef_sθ (N : MvPolynomial (ℕ × Bool) ℂ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ)
    {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2)) (ν : ℕ) (x : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      linCoef N (baseθ (truncL ϑ L (u p.1)) (truncL ϑ L (v p.1)) p.2) ν x) := by
  obtain ⟨Λ, hΛ⟩ := coefCLM_contDiff
  set V : ℝ × ℝ → ℕ × Bool → ℂ := fun p w =>
    jets (truncL ϑ L (v p.1)) (cf (truncL ϑ L (v p.1))) x w + (p.2 : ℂ) *
      (jets (truncL ϑ L (u p.1)) (cf (truncL ϑ L (u p.1))) x w -
        jets (truncL ϑ L (v p.1)) (cf (truncL ϑ L (v p.1))) x w) with hVdef
  have hV : ∀ w, ContDiff ℝ ∞ (fun p => V p w) := fun w =>
    ((contDiff_jets_trunc hϑ L hv x w).comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
        (((contDiff_jets_trunc hϑ L hu x w).comp contDiff_fst).sub ((contDiff_jets_trunc hϑ L hv x w).comp contDiff_fst)))
  have heq : (fun p : ℝ × ℝ => linCoef N (baseθ (truncL ϑ L (u p.1)) (truncL ϑ L (v p.1)) p.2) ν x) =
      fun p => Λ (Complex.I * eval (V p) (pderiv (ν, false) N), Complex.I * eval (V p) (pderiv (ν, true) N)) := by
    funext p
    rw [hΛ]
    unfold linCoef
    have hj : jets (baseθ (truncL ϑ L (u p.1)) (truncL ϑ L (v p.1)) p.2)
        (cf (baseθ (truncL ϑ L (u p.1)) (truncL ϑ L (v p.1)) p.2)) x = V p :=
      funext fun w => jets_baseθ (truncL_smooth hϑ L (slice_smooth hu p.1))
        (truncL_smooth hϑ L (slice_smooth hv p.1)) p.2 x w
    rw [hj]
  rw [heq]
  exact Λ.contDiff.comp ((contDiff_const.mul (contDiff_eval_family V hV _)).prodMk
    (contDiff_const.mul (contDiff_eval_family V hV _)))

/-- **time derivative of the averaged coefficients** -/
theorem Cbar_hasDerivAt (j : ℕ) (N : MvPolynomial (ℕ × Bool) ℂ) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (L : ℝ)
    {u v : ℝ → ℝ → ℂ} (hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2))
    (hv : ContDiff ℝ ∞ (fun p : ℝ × ℝ => v p.1 p.2))
    (hsu : ∀ s x, HasDerivAt (fun τ => u τ x) (hiGenerator j (u s) x) s)
    (hsv : ∀ s x, HasDerivAt (fun τ => v τ x) (hiGenerator j (v s) x) s) (ν : ℕ) (x t : ℝ) :
    HasDerivAt (fun s => Cbar N (truncL ϑ L (u s)) (truncL ϑ L (v s)) ν x)
      (∫ θ in (0 : ℝ)..1, dirCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)
        (baseθ (truncL ϑ L (hiGenerator j (u t))) (truncL ϑ L (hiGenerator j (v t))) θ) ν x) t := by
  set G : ℝ → ℝ → (ℂ →L[ℝ] ℂ) := fun s θ => linCoef N (baseθ (truncL ϑ L (u s)) (truncL ϑ L (v s)) θ) ν x
    with hGdef
  have hG : ContDiff ℝ 1 (fun r : ℝ × ℝ => G r.1 r.2) :=
    (contDiff_linCoef_sθ N hϑ L hu hv ν x).of_le (by exact_mod_cast le_top)
  have hF := (hasFDerivAt_param_integral G hG 0 1 t).hasDerivAt
  -- pointwise identification of the θ-derivative
  obtain ⟨Λ, hΛ⟩ := coefCLM_contDiff
  have hPu : ContDiff ℝ ∞ (hiGenerator j (u t)) := hiGenerator_smooth (slice_smooth hu t) j
  have hPv : ContDiff ℝ ∞ (hiGenerator j (v t)) := hiGenerator_smooth (slice_smooth hv t) j
  have hdu : ∀ k y, HasDerivAt (fun s => iteratedDeriv k (u s) y) (iteratedDeriv k (hiGenerator j (u t)) y) t :=
    fun k y => time_spatial_commute (c := t - 1) (d := t + 1) u (fun s y => hiGenerator j (u s) y) hu.contDiffOn
      (fun τ _ y => hsu τ y) k t ⟨by linarith, by linarith⟩ y
  have hdv : ∀ k y, HasDerivAt (fun s => iteratedDeriv k (v s) y) (iteratedDeriv k (hiGenerator j (v t)) y) t :=
    fun k y => time_spatial_commute (c := t - 1) (d := t + 1) v (fun s y => hiGenerator j (v s) y) hv.contDiffOn
      (fun τ _ y => hsv τ y) k t ⟨by linarith, by linarith⟩ y
  have hθ : ∀ θ, HasDerivAt (fun s => G s θ)
      (dirCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)
        (baseθ (truncL ϑ L (hiGenerator j (u t))) (truncL ϑ L (hiGenerator j (v t))) θ) ν x) t := by
    intro θ
    have h1 := time_deriv_eval_base ϑ hϑ L u v t (t - 1) (t + 1) ⟨by linarith, by linarith⟩
      (fun s _ => slice_smooth hu s) (fun s _ => slice_smooth hv s) _ _ hPu hPv hdu hdv θ (pderiv (ν, false) N) x
    have h2 := time_deriv_eval_base ϑ hϑ L u v t (t - 1) (t + 1) ⟨by linarith, by linarith⟩
      (fun s _ => slice_smooth hu s) (fun s _ => slice_smooth hv s) _ _ hPu hPv hdu hdv θ (pderiv (ν, true) N) x
    have h3 := Λ.hasFDerivAt.comp_hasDerivAt t ((h1.const_mul Complex.I).prodMk (h2.const_mul Complex.I))
    simp only [Function.comp_def, hΛ] at h3
    exact h3
  have hpd : ∀ θ, paramDeriv G t θ 1 = dirCoef N (baseθ (truncL ϑ L (u t)) (truncL ϑ L (v t)) θ)
      (baseθ (truncL ϑ L (hiGenerator j (u t))) (truncL ϑ L (hiGenerator j (v t))) θ) ν x := by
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

end NlsGge.InfiniteVolume.Hierarchy
