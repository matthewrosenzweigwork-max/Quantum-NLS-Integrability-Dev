import NlsGge.InfiniteVolume.Hierarchy.LocalizationPointBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationKt
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutFinal

/-!
# HI-14: uniform subpolynomial bounds for the averaged coefficients and their time derivatives (hard-chain, round 68)

* `contDiff_dirCoef_xθ`: `(x, θ) ↦ dirCoef N (base_θ(q,r)) (base_θ(q',r')) ν x` is jointly smooth;
* `avg_dirCoef_deriv_bound`: `θ`-uniform bounds on `∂_x^b dirCoef` pass to the `θ`-average (`iteratedDeriv_int_param`);
* `Cbar_KL_bound` / `CbarDot_Kt_bound`: under HI-14's hypotheses, for every `ε > 0` one constant `C` bounds
  `‖∂_x^b C̄_ν(ϑ_L u(t), ϑ_L v(t))(x)‖` and `‖∂_x^b ∂_tC̄_ν(t, x)‖` (the latter = `CbarDot` with `P_j(u t), P_j(v t)`)
  by `C L^ε` for all `L ≥ 1`, `t ∈ J`, `ν ≤ 2j−2`, `b ≤ j−1`, `x` (static's `KL_subpoly`, `Kt_subpoly`, `Cbar_deriv_bound`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set MvPolynomial
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

open LocalizationAssembly CP7HI14Probe

theorem contDiff_dirCoef_xθ (N : MvPolynomial (ℕ × Bool) ℂ) {q r q' r' : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (hr : ContDiff ℝ ∞ r) (hq' : ContDiff ℝ ∞ q') (hr' : ContDiff ℝ ∞ r') (ν : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => dirCoef N (baseθ q r p.2) (baseθ q' r' p.2) ν p.1) := by
  obtain ⟨Λ, hΛ⟩ := coefCLM_contDiff
  set V : ℝ × ℝ → ℕ × Bool → ℂ := fun p w =>
    jets r (cf r) p.1 w + (p.2 : ℂ) * (jets q (cf q) p.1 w - jets r (cf r) p.1 w) with hV
  set W : ℝ × ℝ → ℕ × Bool → ℂ := fun p w =>
    jets r' (cf r') p.1 w + (p.2 : ℂ) * (jets q' (cf q') p.1 w - jets r' (cf r') p.1 w) with hW
  have hVs : ∀ w, ContDiff ℝ ∞ (fun p => V p w) := fun w =>
    ((contDiff_jets_x hr w).comp contDiff_fst).add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (((contDiff_jets_x hq w).comp contDiff_fst).sub ((contDiff_jets_x hr w).comp contDiff_fst)))
  have hWs : ∀ w, ContDiff ℝ ∞ (fun p => W p w) := fun w =>
    ((contDiff_jets_x hr' w).comp contDiff_fst).add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (((contDiff_jets_x hq' w).comp contDiff_fst).sub ((contDiff_jets_x hr' w).comp contDiff_fst)))
  have hD : ∀ P : MvPolynomial (ℕ × Bool) ℂ, (fun p : ℝ × ℝ => dirE P (baseθ q r p.2) (baseθ q' r' p.2) p.1) =
      fun p => ∑ v ∈ P.vars, eval (V p) (pderiv v P) * W p v := by
    intro P
    funext p
    unfold dirE
    have hj : jets (baseθ q r p.2) (cf (baseθ q r p.2)) p.1 = V p :=
      funext fun w => jets_baseθ hq hr p.2 p.1 w
    have hj' : jets (baseθ q' r' p.2) (cf (baseθ q' r' p.2)) p.1 = W p :=
      funext fun w => jets_baseθ hq' hr' p.2 p.1 w
    rw [hj, hj']
  have hDs : ∀ P : MvPolynomial (ℕ × Bool) ℂ,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => dirE P (baseθ q r p.2) (baseθ q' r' p.2) p.1) := by
    intro P
    rw [hD P]
    exact ContDiff.sum fun v _ => (contDiff_eval_family V hVs _).mul (hWs v)
  have heq : (fun p : ℝ × ℝ => dirCoef N (baseθ q r p.2) (baseθ q' r' p.2) ν p.1) = fun p =>
      Λ (Complex.I * dirE (pderiv (ν, false) N) (baseθ q r p.2) (baseθ q' r' p.2) p.1,
        Complex.I * dirE (pderiv (ν, true) N) (baseθ q r p.2) (baseθ q' r' p.2) p.1) := by
    funext p; simp only [dirCoef, hΛ]
  rw [heq]
  exact Λ.contDiff.comp ((contDiff_const.mul (hDs _)).prodMk (contDiff_const.mul (hDs _)))

/-- `θ`-uniform derivative bounds pass to the average of `dirCoef` -/
theorem avg_dirCoef_deriv_bound (N : MvPolynomial (ℕ × Bool) ℂ) {q r q' r' : ℝ → ℂ} (hq : ContDiff ℝ ∞ q)
    (hr : ContDiff ℝ ∞ r) (hq' : ContDiff ℝ ∞ q') (hr' : ContDiff ℝ ∞ r') (ν b : ℕ) (K : ℝ)
    (hK : ∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → ∀ x, ‖iteratedDeriv b (dirCoef N (baseθ q r θ) (baseθ q' r' θ) ν) x‖ ≤ K)
    (x : ℝ) :
    ‖iteratedDeriv b (fun z => ∫ θ in (0 : ℝ)..1, dirCoef N (baseθ q r θ) (baseθ q' r' θ) ν z) x‖ ≤ K := by
  rw [iteratedDeriv_int_param b (fun z θ => dirCoef N (baseθ q r θ) (baseθ q' r' θ) ν z)
    (contDiff_dirCoef_xθ N hq hr hq' hr' ν) x]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun θ => iteratedDeriv b (fun z => dirCoef N (baseθ q r θ) (baseθ q' r' θ) ν z) x) (C := K) (fun θ hθ =>
      hK θ (by simpa [Set.uIoc_of_le zero_le_one] using Set.Ioc_subset_Icc_self hθ) x)
  simpa using this

/-- **`K_L`**: uniform subpolynomial bound for the averaged spatial coefficients -/
theorem Cbar_KL_bound (j : ℕ) (hj : 1 ≤ j) {a b : ℝ} {u v : ℝ → ℝ → ℂ} (hH : HI14Hyp j a b u v)
    {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑs : tsupport ϑ ⊆ Icc (-4 : ℝ) 4) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Icc a b, ∀ ν, ν + 2 ≤ 2 * j →
      ∀ b', b' ≤ j - 1 → ∀ x : ℝ,
        ‖iteratedDeriv b' (Cbar (Ncanon j) (truncL ϑ L (u t)) (truncL ϑ L (v t)) ν) x‖ ≤ C * L ^ ε := by
  intro ε hε
  have hsm := hyp_slice hH
  have hsub : ∀ m, m ≤ 3 * j - 3 → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) ∧ ‖iteratedDeriv m (v t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) :=
    fun m hm ε hε => hH.2 m (by omega) ε hε
  obtain ⟨C, hC0, hC⟩ := KL_subpoly j hj ϑ hϑ hϑs a b u v hsm hsub (Ncanon j) (Ncanon_spec j).1 ε hε
  refine ⟨C, hC0, fun L hL t ht ν hν b' hb' x => ?_⟩
  exact Cbar_deriv_bound (Ncanon j) (truncL_smooth hϑ L (hsm t ht).1) (truncL_smooth hϑ L (hsm t ht).2) ν b'
    (C * L ^ ε) (fun θ hθ x => hC L hL t ht θ hθ ν hν b' hb' x) x

/-- **`K_L`, time component**: uniform subpolynomial bound for `∂_t C̄_ν` -/
theorem CbarDot_Kt_bound (j : ℕ) {a b : ℝ} {u v : ℝ → ℝ → ℂ} (hH : HI14Hyp j a b u v)
    {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) (hϑs : tsupport ϑ ⊆ Icc (-4 : ℝ) 4) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ t ∈ Icc a b, ∀ ν, ν + 2 ≤ 2 * j →
      ∀ b', b' ≤ j - 1 → ∀ x : ℝ,
        ‖iteratedDeriv b' (CbarDot (Ncanon j) ϑ L u v (fun s => hiGenerator j (u s))
          (fun s => hiGenerator j (v s)) t ν) x‖ ≤ C * L ^ ε := by
  intro ε hε
  have hsm := hyp_slice hH
  obtain ⟨C, hC0, hC⟩ := Kt_subpoly j (Ncanon j) (Ncanon_spec j).1 (Ncanon_spec j).2.1 ϑ hϑ hϑs a b u v hsm hH.2 ε hε
  refine ⟨C, hC0, fun L hL t ht ν hν b' hb' x => ?_⟩
  have hu := (hsm t ht).1
  have hv := (hsm t ht).2
  exact avg_dirCoef_deriv_bound (Ncanon j) (truncL_smooth hϑ L hu) (truncL_smooth hϑ L hv)
    (truncL_smooth hϑ L (hiGenerator_smooth hu j)) (truncL_smooth hϑ L (hiGenerator_smooth hv j)) ν b'
    (C * L ^ ε) (fun θ hθ x => hC L hL t ht θ hθ ν hν b' hb' x) x

end NlsGge.InfiniteVolume.Hierarchy
