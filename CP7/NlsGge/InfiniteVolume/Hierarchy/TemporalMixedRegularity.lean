import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergy

/-!
# Smoothness needed before the mixed expansion in HI-09

Source: proof:HI-09, differentiation of finite spatial jets and graded
components. These results concern actual smooth fields, before imposing the
evolution equation. No differentiation of an infinite series is used.
-/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
open NlsGge.Hierarchy.Positive CP7HI09Probe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Taking a classical spatial derivative preserves joint smoothness in
arbitrarily many time parameters. Differentiability is established first. -/
theorem contDiff_spatial_deriv {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : E × ℝ => deriv (u z.1) z.2) := by
  have he : (fun z : E × ℝ => deriv (u z.1) z.2) =
      fun z => fderiv ℝ (fun p : E × ℝ => u p.1 p.2) z (0, 1) := by
    funext z
    have hc : HasDerivAt (fun x : ℝ => (z.1, x)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((hu.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2 hc).deriv
  rw [he]
  exact (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Every finite spatial jet is jointly smooth. -/
theorem contDiff_spatial_jet {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2)) (a : ℕ) :
    ContDiff ℝ ∞ (fun z : E × ℝ => iteratedDeriv a (u z.1) z.2) := by
  induction a with
  | zero => simpa only [iteratedDeriv_zero] using hu
  | succ a ih =>
    simpa only [iteratedDeriv_succ] using contDiff_spatial_deriv (u := fun t x => iteratedDeriv a (u t) x) ih

/-- Joint smoothness of the genuine recursively defined positive components,
uniformly in the number of time coordinates. -/
theorem contDiff_gradedComponent_joint {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2)) (n m : ℕ) :
    ContDiff ℝ ∞ (fun z : E × ℝ => gradedComponent n m (u z.1) z.2) := by
  have hconj : ContDiff ℝ ∞ (fun z : E × ℝ => conj (u z.1 z.2)) :=
    Complex.conjCLE.contDiff.comp hu
  induction n generalizing m with
  | zero =>
    by_cases hm : m = 1
    · subst m
      simpa only [gradedComponent_zero_one] using hconj
    · simpa only [gradedComponent_zero_of_ne _ _ hm] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : E × ℝ => (0 : ℂ)))
  | succ n ih =>
    by_cases hm : m = 0
    · subst m
      simpa only [gradedComponent_grade_zero] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : E × ℝ => (0 : ℂ)))
    · have he : (fun z : E × ℝ => gradedComponent (n + 1) m (u z.1) z.2) =
          fun z => -(Complex.I / (m : ℂ)) *
            deriv (fun x => gradedComponent n m (u z.1) x) z.2 +
            Complex.I * conj (u z.1 z.2) * gradedComponent n (m - 1) (u z.1) z.2 -
            Complex.I * u z.1 z.2 * gradedComponent n (m + 1) (u z.1) z.2 :=
        funext fun z => gradedComponent_succ n m (by omega) (u z.1) z.2
      rw [he]
      exact ((contDiff_const.mul (contDiff_spatial_deriv (u := fun t x => gradedComponent n m (u t) x) (ih m))).add
        ((contDiff_const.mul hconj).mul (ih (m - 1)))).sub
        ((contDiff_const.mul hu).mul (ih (m + 1)))

/-- The actual approved signed coefficient is smooth at every grade,
including the identically zero boundary grades. -/
theorem contDiff_coefficient_joint {u : E → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : E × ℝ => u z.1 z.2)) (n : ℕ) (m : ℤ) :
    ContDiff ℝ ∞ (fun z : E × ℝ => coefficient n m (u z.1) z.2) := by
  unfold coefficient
  split
  · exact contDiff_gradedComponent_joint hu n m.toNat
  · exact contDiff_const

/-- A coordinate derivative of a smooth coefficient function is smooth. -/
theorem contDiff_timeDerivative {S : Finset ℕ} {f : (S → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (j : S) :
    ContDiff ℝ ∞ (timeDerivative j f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- Every finite ordered mixed derivative is justified by actual smoothness. -/
theorem contDiff_mixedTimeDerivative {S : Finset ℕ} {f : (S → ℝ) → ℂ}
    (hf : ContDiff ℝ ∞ f) (α : S → ℕ) :
    ContDiff ℝ ∞ (mixedTimeDerivative α f) := by
  have hit (j : S) (r : ℕ) {g : (S → ℝ) → ℂ} (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (((timeDerivative j)^[r]) g) := by
    induction r with
    | zero => exact hg
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact contDiff_timeDerivative ih j
  have hfold (l : List S) :
      ContDiff ℝ ∞ (l.foldr (fun j g => ((timeDerivative j)^[α j]) g) f) := by
    induction l with
    | nil => exact hf
    | cons j l ih => exact hit j (α j) ih
  exact hfold _

end NlsGge.InfiniteVolume.Hierarchy.TemporalSupport
