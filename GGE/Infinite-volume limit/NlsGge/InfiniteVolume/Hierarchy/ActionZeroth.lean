import NlsGge.InfiniteVolume.Hierarchy.ActionGroup
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic

/-!
# HI-04 corollary: the zeroth coordinate subgroup is the phase rotation (hard-chain, round 79)


scalar equation."  From HI-04 (`action_group_commute_and_solve`: `∂_s Φ_{s e_0} v = P_0(Φ_{s e_0} v) = −i Φ_{s e_0} v`,
`hiGenerator_zero`) and uniqueness for the scalar linear ODE (`e^{is} Φ_{s e_0} v` has zero derivative).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace NlsGge.InfiniteVolume.Hierarchy

open NlsGge.InfiniteVolume

theorem coordTime_zero_val (j : ℕ) : coordTime j 0 = 0 := by
  apply Subtype.ext
  funext i
  show (if h : i < j + 1 then (Pi.single (Fin.last j) (0 : ℝ) : Fin (j + 1) → ℝ) ⟨i, h⟩ else (0 : ℝ)) = 0
  split_ifs <;> simp

/-- **`Φ_{s e_0} v = e^{-is} v`** -/
theorem action_coordTime_zero (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (v : canonicalDomain c aH) (s x : ℝ) :
    (action c cminus cplus hcm hc aH haH (coordTime 0 s) v).val.toFun x =
      Complex.exp (-((s : ℂ) * Complex.I)) * v.val.toFun x := by
  have hode := ((action_group_commute_and_solve c cminus cplus hcm hc aH haH).2.2.2.2.1 0).2.2 v
  set u : ℝ → ℂ := fun s => (action c cminus cplus hcm hc aH haH (coordTime 0 s) v).val.toFun x with hu
  have hu' : ∀ t, HasDerivAt u (-Complex.I * u t) t := by
    intro t
    have h := hode t x
    rwa [hiGenerator_zero] at h
  set g : ℝ → ℂ := fun s => Complex.exp ((s : ℂ) * Complex.I) * u s with hg
  have hg' : ∀ t, HasDerivAt g 0 t := by
    intro t
    have he : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
      exact h1.cexp
    have := he.mul (hu' t)
    convert this using 1
    ring
  have hconst : ∀ t, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hg' t).differentiableAt) (fun t => (hg' t).deriv) t 0
  have h0 : u 0 = v.val.toFun x := by
    simp only [hu, coordTime_zero_val, action_zero]
  have hs := hconst s
  simp only [hg, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, h0] at hs
  show u s = _
  have hexp : Complex.exp (-((s : ℂ) * Complex.I)) * Complex.exp ((s : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc u s = Complex.exp (-((s : ℂ) * Complex.I)) * (Complex.exp ((s : ℂ) * Complex.I) * u s) := by
        rw [← mul_assoc, hexp, one_mul]
    _ = _ := by rw [hs]

end NlsGge.InfiniteVolume.Hierarchy
