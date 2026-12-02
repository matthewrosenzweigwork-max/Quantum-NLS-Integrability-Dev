import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual real Frechet derivatives of ordinary multivariate polynomial
EVALUATION. This binds algebraic pderiv to the SAME function used by the
Bernstein value approximants. No supplied-gradient identity or complex-symbol
algebra is used. UNCOMPILED source candidate for the Q4-011 realization gap. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Every ordinary real multivariate polynomial evaluates to a genuinely
smooth function on the actual finite real-coordinate space, including d=0. -/
theorem mvPolynomial_contDiff_eval (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin d → ℝ => MvPolynomial.eval x P) := by
  refine MvPolynomial.induction_on
    (motive := fun Q : MvPolynomial (Fin d) ℝ =>
      ContDiff ℝ ⊤ (fun x : Fin d → ℝ => MvPolynomial.eval x Q)) P ?_ ?_ ?_
  · intro c
    simp only [MvPolynomial.eval_C]
    exact contDiff_const
  · intro p q hp hq
    simp only [map_add]
    exact hp.add hq
  · intro p i hp
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ ℝ i)

/-- Differentiability is earned before using real fderiv identities. -/
theorem mvPolynomial_differentiable_eval (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ (fun x : Fin d → ℝ => MvPolynomial.eval x P) :=
  (mvPolynomial_contDiff_eval d P).differentiable (by simp)

/-- The algebraic polynomial partial derivative is the actual real Frechet
derivative in the source coordinate basis direction, on the SAME evaluation
function. Both the product rule and the coordinate derivative are actual
calculus theorems; no gradient representation is a premise. -/
theorem mvPolynomial_fderiv_coordinate (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) (j : Fin d) :
    fderiv ℝ (fun y : Fin d → ℝ => MvPolynomial.eval y P) x (Pi.single j (1 : ℝ)) =
      MvPolynomial.eval x (MvPolynomial.pderiv j P) := by
  classical
  refine MvPolynomial.induction_on
    (motive := fun Q : MvPolynomial (Fin d) ℝ =>
      fderiv ℝ (fun y : Fin d → ℝ => MvPolynomial.eval y Q) x (Pi.single j (1 : ℝ)) =
        MvPolynomial.eval x (MvPolynomial.pderiv j Q)) P ?_ ?_ ?_
  · intro c
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero,
      fderiv_const_apply, ContinuousLinearMap.zero_apply]
  · intro p q hp hq
    simp only [map_add]
    rw [fderiv_fun_add ((mvPolynomial_differentiable_eval d p) x)
      ((mvPolynomial_differentiable_eval d q) x)]
    simp only [ContinuousLinearMap.add_apply, hp, hq]
  · intro p i hp
    have hproj : HasFDerivAt (fun y : Fin d → ℝ => y i)
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) x :=
      hasFDerivAt_apply i x
    have hiF : fderiv ℝ (fun y : Fin d → ℝ => y i) x =
        (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) := hproj.fderiv
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X]
    rw [fderiv_fun_mul ((mvPolynomial_differentiable_eval d p) x) hproj.differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hiF, hp, ContinuousLinearMap.proj_apply]
    by_cases hij : i = j
    · subst i
      simp only [Pi.single_eq_same, MvPolynomial.pderiv_X_self, map_one, mul_one]
      ring
    · simp only [Pi.single_eq_of_ne hij, MvPolynomial.pderiv_X_of_ne hij,
        map_zero, mul_zero, add_zero, zero_add]
      ring

/-- The COMPLETE actual Frechet derivative is the finite coordinate gradient
map. The identity also applies in dimension zero, where the sum is empty. -/
theorem mvPolynomial_fderiv_eq (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) :
    fderiv ℝ (fun y : Fin d → ℝ => MvPolynomial.eval y P) x =
      ∑ j : Fin d, MvPolynomial.eval x (MvPolynomial.pderiv j P) •
        (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ) := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  calc
    _ = fderiv ℝ (fun y : Fin d → ℝ => MvPolynomial.eval y P) x
        (∑ j : Fin d, v j • Pi.single j (1 : ℝ)) :=
      congrArg (fun w : Fin d → ℝ =>
        fderiv ℝ (fun y : Fin d → ℝ => MvPolynomial.eval y P) x w) hv
    _ = ∑ j : Fin d, v j *
        fderiv ℝ (fun y : Fin d → ℝ => MvPolynomial.eval y P) x (Pi.single j (1 : ℝ)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j : Fin d, MvPolynomial.eval x (MvPolynomial.pderiv j P) * v j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [mvPolynomial_fderiv_coordinate]
      ring
    _ = _ := by
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Genuine HasFDerivAt with the explicit algebraic-gradient continuous linear
map, obtained only after actual differentiability and its full identity above. -/
theorem mvPolynomial_hasFDerivAt_eval (d : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ => MvPolynomial.eval y P)
      (∑ j : Fin d, MvPolynomial.eval x (MvPolynomial.pderiv j P) •
        (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)) x := by
  have h := ((mvPolynomial_differentiable_eval d P) x).hasFDerivAt
  rw [mvPolynomial_fderiv_eq d P x] at h
  exact h

end LiebLiniger.FixedPeriod.Quantum
