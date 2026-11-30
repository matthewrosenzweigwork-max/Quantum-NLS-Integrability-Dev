import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# HI-01 generic helper (hard-chain, round 43): the `j = 0` case of `proof:HI-01`

`P_0(u) = −iu`, so `∂_t(e^{it}u) = 0`; two solutions with equal fields at one time agree everywhere.
Stated for an arbitrary pair of complex paths with `∂_t u = −i u` pointwise (no hierarchy definitions used).
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

theorem eq_of_linear_phase {u v : ℝ → ℝ → ℂ}
    (hu : ∀ t x : ℝ, HasDerivAt (fun s => u s x) (-Complex.I * u t x) t)
    (hv : ∀ t x : ℝ, HasDerivAt (fun s => v s x) (-Complex.I * v t x) t)
    (t₀ : ℝ) (h₀ : u t₀ = v t₀) : ∀ t x : ℝ, u t x = v t x := by
  intro t x
  set w : ℝ → ℂ := fun s => Complex.exp (Complex.I * s) * (u s x - v s x) with hw
  have hd : ∀ s, HasDerivAt w 0 s := by
    intro s
    have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * s)) (Complex.exp (Complex.I * s) * Complex.I) s := by
      have := ((hasDerivAt_id (s : ℂ)).const_mul Complex.I).cexp.comp_ofReal
      simpa using this
    have h2 : HasDerivAt w (Complex.exp (Complex.I * s) * Complex.I * (u s x - v s x) +
        Complex.exp (Complex.I * s) * (-Complex.I * u s x - -Complex.I * v s x)) s :=
      he.mul ((hu s x).sub (hv s x))
    exact h2.congr_deriv (by ring)
  have hc : ∀ s, w s = w t₀ := fun s =>
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s t₀
  have h0 : w t₀ = 0 := by simp [hw, h₀]
  have := (hc t).trans h0
  simp only [hw, mul_eq_zero, Complex.exp_ne_zero, false_or, sub_eq_zero] at this
  exact this

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
