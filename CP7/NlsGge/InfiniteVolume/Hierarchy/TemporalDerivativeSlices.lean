import NlsGge.InfiniteVolume.Hierarchy.TemporalDerivativeWords

/-! # Joint regularity of the actual finite time derivatives -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem wordDerivative_ofFn (d : ι → E) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ∀ (r : ℕ) (v : Fin r → ι) (t : E),
      wordDerivative d (List.ofFn v) f t =
        iteratedFDeriv ℝ r f t (fun i => d (v i)) := by
  intro r
  induction r with
  | zero => intro v t; rfl
  | succ r ih =>
    intro v t
    rw [List.ofFn_succ]
    change fderiv ℝ (wordDerivative d (List.ofFn (fun i => v i.succ)) f) t (d (v 0)) = _
    rw [show wordDerivative d (List.ofFn (fun i => v i.succ)) f =
        fun y => iteratedFDeriv ℝ r f y (fun i => d (v i.succ)) from funext (ih _)]
    exact ((hf.differentiable_iteratedFDeriv
      (m := r) (by exact_mod_cast WithTop.coe_lt_top r) t).iteratedFDeriv_succ_apply_left'
        (m := fun i => d (v i))).symm

/-- Derivatives of a fixed spatial slice are restrictions of the corresponding
joint directional derivatives. All derivatives are justified by smoothness. -/
theorem wordDerivative_slice (d : ι → E) (w : List ι) {f : E × ℝ → F}
    (hf : ContDiff ℝ ∞ f) (t : E) (x : ℝ) :
    wordDerivative d w (fun s => f (s, x)) t =
      wordDerivative (fun j => (d j, 0)) w f (t, x) := by
  induction w generalizing t with
  | nil => rfl
  | cons j w ih =>
    change fderiv ℝ (wordDerivative d w (fun s => f (s, x))) t (d j) = _
    rw [show wordDerivative d w (fun s => f (s, x)) =
        fun s => wordDerivative (fun j => (d j, 0)) w f (s, x) from funext ih]
    have hd := ((contDiff_wordDerivative (fun j => (d j, 0)) w hf).differentiable (by simp) (t, x)).hasFDerivAt.comp t
        ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t))
    exact congrArg (fun A : E →L[ℝ] F => A (d j)) hd.fderiv

/-- Joint continuity and differentiability, including in the remaining spatial
variable, hold for every fixed actual time-derivative word. -/
theorem contDiff_iteratedFDeriv_time_slice {f : E × ℝ → F}
    (hf : ContDiff ℝ ∞ f) (r : ℕ) (v : Fin r → E) :
    ContDiff ℝ ∞ (fun p : E × ℝ =>
      iteratedFDeriv ℝ r (fun s => f (s, p.2)) p.1 v) := by
  have he : (fun p : E × ℝ =>
      iteratedFDeriv ℝ r (fun s => f (s, p.2)) p.1 v) =
        wordDerivative (fun i : Fin r => (v i, 0)) (List.ofFn id) f := by
    funext p
    rw [← wordDerivative_slice v (List.ofFn id) hf p.1 p.2]
    have hs : ContDiff ℝ ∞ (fun s => f (s, p.2)) :=
      hf.comp (contDiff_id.prodMk contDiff_const)
    exact (wordDerivative_ofFn v hs r id p.1).symm
  rw [he]
  exact contDiff_wordDerivative _ _ hf

end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
