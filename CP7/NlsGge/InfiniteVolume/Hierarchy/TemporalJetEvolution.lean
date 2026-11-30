import NlsGge.InfiniteVolume.Hierarchy.TemporalDerivativeSlices
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyEstimates
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariational

/-!
# Commuting time differentiation with actual spatial jets

HI-09: smooth real derivatives commute before the normalized equation is
substituted. These are actual derivatives of the concrete joint solution.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
open CP7HI09Probe

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spatial_deriv_eq_joint_fderiv {f : E × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (t : E) (x : ℝ) :
    deriv (fun y => f (t, y)) x = fderiv ℝ f (t, x) (0, 1) := by
  have hc : HasDerivAt (fun y : ℝ => (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  exact ((hf.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hc).deriv

/-- A repeated spatial word is exactly the classical spatial jet. -/
theorem spatial_word_eq_iteratedDeriv {f : E × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (v : E) (k : ℕ) (t : E) (x : ℝ) :
    wordDerivative (fun b : Bool => if b then (0, 1) else (v, 0))
      (List.replicate k true) f (t, x) = iteratedDeriv k (fun y => f (t, y)) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change fderiv ℝ (wordDerivative
      (fun b : Bool => if b then (0, 1) else (v, 0)) (List.replicate k true) f)
        (t, x) (0, 1) = _
    rw [← spatial_deriv_eq_joint_fderiv (contDiff_wordDerivative _ _ hf)]
    rw [show (fun y => wordDerivative
      (fun b : Bool => if b then (0, 1) else (v, 0)) (List.replicate k true) f (t, y)) =
        iteratedDeriv k (fun y => f (t, y)) from funext ih]
    rw [iteratedDeriv_succ]

/-- A fixed time direction commutes with every finite spatial jet. No equation,
analyticity, integrability or growth assumption is used. -/
theorem time_spatial_jet_commute {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun p : E × ℝ => u p.1 p.2))
    (v : E) (k : ℕ) (t : E) (x : ℝ) :
    fderiv ℝ (fun s => iteratedDeriv k (u s) x) t v =
      iteratedDeriv k (fun y => fderiv ℝ (fun s => u s y) t v) x := by
  let f : E × ℝ → ℂ := fun p => u p.1 p.2
  let d : Bool → E × ℝ := fun b => if b then (0, 1) else (v, 0)
  let w := List.replicate k true
  have hsp (t : E) (x : ℝ) : wordDerivative d w f (t, x) = iteratedDeriv k (u t) x :=
    spatial_word_eq_iteratedDeriv hu v k t x
  have htime (t : E) (x : ℝ) :
      wordDerivative d [false] f (t, x) = fderiv ℝ (fun s => u s x) t v := by
    exact (wordDerivative_slice (fun _ : Unit => v) [()] hu t x).symm
  have hleft : fderiv ℝ (fun s => iteratedDeriv k (u s) x) t v =
      wordDerivative d (false :: w) f (t, x) := by
    rw [show (fun s => iteratedDeriv k (u s) x) =
      (fun s => wordDerivative d w f (s, x)) from funext (fun s => (hsp s x).symm)]
    exact wordDerivative_slice (fun _ : Unit => v) [()]
      (contDiff_wordDerivative d w hu) t x
  have hright : iteratedDeriv k (fun y => fderiv ℝ (fun s => u s y) t v) x =
      wordDerivative d (w ++ [false]) f (t, x) := by
    rw [show (fun y => fderiv ℝ (fun s => u s y) t v) =
      (fun y => wordDerivative d [false] f (t, y)) from funext (fun y => (htime t y).symm)]
    rw [← spatial_word_eq_iteratedDeriv (contDiff_wordDerivative d [false] hu) v k t x]
    simp only [wordDerivative, List.foldr_append, d, w, f]
  rw [hleft, hright]
  have hp : (false :: w).Perm (w ++ [false]) := by
    simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := [false]) (l₂ := w))
  exact congrFun (wordDerivative_perm d hp hu) (t, x)

theorem timeDerivative_solution {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ}
    (hu : IsJointSolution S u) (j : S) (t : S → ℝ) (x : ℝ) :
    timeDerivative j (fun s => u s x) t = hiGenerator j.val (u t) x := by
  have hf : ContDiff ℝ ∞ (fun s => u s x) :=
    hu.1.comp (f := fun s : S → ℝ => (s, x)) (contDiff_id.prodMk contDiff_const)
  rw [timeDerivative_eq_deriv_update (hf.differentiable (by simp))]
  exact (hu.2 j t x).deriv

/-- The normalized equation is substituted only after smooth commutation of
the two actual derivative operations has been established. -/
theorem timeDerivative_spatial_jet {S : Finset ℕ} {u : (S → ℝ) → ℝ → ℂ}
    (hu : IsJointSolution S u) (j : S) (k : ℕ) (t : S → ℝ) (x : ℝ) :
    timeDerivative j (fun s => iteratedDeriv k (u s) x) t =
      iteratedDeriv k (hiGenerator j.val (u t)) x := by
  rw [timeDerivative, time_spatial_jet_commute hu.1]
  congr 1
  exact funext (fun y => timeDerivative_solution hu j t y)

end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
