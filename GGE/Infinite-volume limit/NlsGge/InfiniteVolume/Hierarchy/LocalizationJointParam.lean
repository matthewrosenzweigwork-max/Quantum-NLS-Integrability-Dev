import NlsGge.InfiniteVolume.Hierarchy.LocalizationParam

/-!
# HI-14: smoothness of parametric interval integrals with a finite-dimensional parameter (hard-chain, round 67)

If `F : E × ℝ → G` is jointly `C^n` (`E` proper, e.g. `ℝ × ℝ`), then `q ↦ ∫₀¹ F(q,θ) dθ` is `C^n`
(`contDiff_int_param_E`, `contDiff_int_param_E_infty`): induction on `n` via static's `hasFDerivAt_param_integral`
(the derivative is again a parametric integral of the jointly `C^n` partial derivative `paramDeriv`).
This generalizes static's `contDiff_int_param` (parameter `ℝ`) to the time–space parameter `(s, x)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

theorem contDiff_paramDeriv {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (n : ℕ) (F : E → ℝ → G)
    (hF : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun r : E × ℝ => F r.1 r.2)) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun r : E × ℝ => paramDeriv F r.1 r.2) := by
  have h1 : ContDiff ℝ (n : WithTop ℕ∞) (fun r : E × ℝ => fderiv ℝ (fun r : E × ℝ => F r.1 r.2) r) :=
    hF.fderiv_right (by exact_mod_cast le_refl _)
  have h2 := ((ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip (ContinuousLinearMap.inl ℝ E ℝ)).contDiff.comp h1
  exact h2

theorem contDiff_int_param_E {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    ∀ (n : ℕ) (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (F : E → ℝ → G),
      ContDiff ℝ (n : WithTop ℕ∞) (fun r : E × ℝ => F r.1 r.2) →
      ContDiff ℝ (n : WithTop ℕ∞) (fun q => ∫ θ in (0 : ℝ)..1, F q θ) := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ F hF
    have hc : Continuous (fun r : E × ℝ => F r.1 r.2) := by simpa using hF.continuous
    have : Continuous (fun q => ∫ θ in (0 : ℝ)..1, F q θ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := F) hc 0 1
    simpa using this
  | succ n ih =>
    intro G _ _ _ F hF
    have h1 : ContDiff ℝ 1 (fun r : E × ℝ => F r.1 r.2) :=
      hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hd : ∀ q, HasFDerivAt (fun q => ∫ θ in (0 : ℝ)..1, F q θ) (∫ θ in (0 : ℝ)..1, paramDeriv F q θ) q :=
      hasFDerivAt_param_integral F h1 0 1
    have hder := ih (E →L[ℝ] G) (paramDeriv F) (contDiff_paramDeriv n F hF)
    rw [show (((n + 1 : ℕ)) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun q => (hd q).differentiableAt, by simp, ?_⟩
    have : fderiv ℝ (fun q => ∫ θ in (0 : ℝ)..1, F q θ) = fun q => ∫ θ in (0 : ℝ)..1, paramDeriv F q θ :=
      funext fun q => (hd q).fderiv
    rw [this]; exact hder

theorem contDiff_int_param_E_infty {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (F : E → ℝ → G)
    (hF : ContDiff ℝ ∞ (fun r : E × ℝ => F r.1 r.2)) :
    ContDiff ℝ ∞ (fun q => ∫ θ in (0 : ℝ)..1, F q θ) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_int_param_E n G F (hF.of_le (by exact_mod_cast le_top))

end NlsGge.InfiniteVolume.Hierarchy
