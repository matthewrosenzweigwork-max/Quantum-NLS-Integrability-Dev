import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fin.Tuple.Basic

/-! Q4-012: literal real-coordinate polynomials as polynomials in z and conjugate z.
The two formal variable blocks are evaluated on the SAME complex tuple. They are
not independent physical fields, and no holomorphicity assertion is made.
UNCOMPILED author candidate; root owns all compiler/integration gates. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- The finite-mode test algebra has both coordinate and conjugate-coordinate variables. -/
abbrev FiniteModeTestPolynomial (d : ℕ) := MvPolynomial (Fin d ⊕ Fin d) ℂ

/-- The literal real and imaginary coordinate tuple, embedded in the complex coefficient field. -/
def realModeCoordinates {d : ℕ} (z : Fin d → ℂ) : Fin d ⊕ Fin d → ℂ :=
  Sum.elim (fun j => ((z j).re : ℂ)) (fun j => ((z j).im : ℂ))

/-- The two polynomial variable blocks evaluate at z and its actual conjugate. -/
def conjugateModeCoordinates {d : ℕ} (z : Fin d → ℂ) : Fin d ⊕ Fin d → ℂ :=
  Sum.elim z (fun j => conj (z j))

def realModePolynomialFunction {d : ℕ} (p : FiniteModeTestPolynomial d)
    (z : Fin d → ℂ) : ℂ := MvPolynomial.eval (realModeCoordinates z) p

def finiteModeTestFunction {d : ℕ} (p : FiniteModeTestPolynomial d)
    (z : Fin d → ℂ) : ℂ := MvPolynomial.eval (conjugateModeCoordinates z) p

/-- Re=(z+bar z)/2 and Im=(z-bar z)/(2i), as literal polynomial substitutions. -/
def realCoordinateSubstitution (d : ℕ) : Fin d ⊕ Fin d → FiniteModeTestPolynomial d :=
  Sum.elim
    (fun j => MvPolynomial.C ((2 : ℂ)⁻¹) *
      (MvPolynomial.X (Sum.inl j) + MvPolynomial.X (Sum.inr j)))
    (fun j => MvPolynomial.C ((2 * Complex.I)⁻¹) *
      (MvPolynomial.X (Sum.inl j) - MvPolynomial.X (Sum.inr j)))

def substituteRealCoordinates {d : ℕ} (p : FiniteModeTestPolynomial d) :
    FiniteModeTestPolynomial d :=
  MvPolynomial.eval₂ MvPolynomial.C (realCoordinateSubstitution d) p

/-- Each substituted variable is exactly the corresponding real physical coordinate. -/
theorem eval_realCoordinateSubstitution {d : ℕ} (z : Fin d → ℂ)
    (i : Fin d ⊕ Fin d) :
    MvPolynomial.eval (conjugateModeCoordinates z) (realCoordinateSubstitution d i) =
      realModeCoordinates z i := by
  rcases i with j | j
  · simp only [realCoordinateSubstitution, Sum.elim_inl, map_mul, map_add,
      MvPolynomial.eval_C, MvPolynomial.eval_X, conjugateModeCoordinates,
      Sum.elim_inr, realModeCoordinates]
    calc
      (2 : ℂ)⁻¹ * (z j + conj (z j)) = (z j + conj (z j)) / 2 := by
        rw [div_eq_mul_inv, mul_comm]
      _ = ((z j).re : ℂ) := (Complex.re_eq_add_conj (z j)).symm
  · simp only [realCoordinateSubstitution, Sum.elim_inr, map_mul, map_sub,
      MvPolynomial.eval_C, MvPolynomial.eval_X, conjugateModeCoordinates,
      Sum.elim_inl, realModeCoordinates]
    calc
      (2 * Complex.I)⁻¹ * (z j - conj (z j)) =
          (z j - conj (z j)) / (2 * Complex.I) := by
        rw [div_eq_mul_inv, mul_comm]
      _ = ((z j).im : ℂ) := (Complex.im_eq_sub_conj (z j)).symm

/-- Substitution preserves the actual function on every complex tuple. -/
theorem finiteModeTestFunction_substituteRealCoordinates {d : ℕ}
    (p : FiniteModeTestPolynomial d) :
    finiteModeTestFunction (substituteRealCoordinates p) = realModePolynomialFunction p := by
  funext z
  have hc : MvPolynomial.eval (conjugateModeCoordinates z) ∘ realCoordinateSubstitution d =
      realModeCoordinates z := funext (eval_realCoordinateSubstitution z)
  exact (MvPolynomial.eval_assoc (realCoordinateSubstitution d) (conjugateModeCoordinates z) p).symm.trans
    (congrArg (fun w : (Fin d ⊕ Fin d) → ℂ => MvPolynomial.eval w p) hc)

/-- Every test polynomial has a literal FINITE sum of z^alpha bar(z)^beta terms. -/
theorem finiteModeTestFunction_eq_bidegree_sum {d : ℕ} (q : FiniteModeTestPolynomial d)
    (z : Fin d → ℂ) :
    finiteModeTestFunction q z =
      ∑ γ ∈ q.support, q.coeff γ *
        ((∏ j : Fin d, z j ^ γ (Sum.inl j)) *
          ∏ j : Fin d, conj (z j) ^ γ (Sum.inr j)) := by
  unfold finiteModeTestFunction
  rw [MvPolynomial.eval_eq']
  simp only [Fintype.prod_sum_type, conjugateModeCoordinates, Sum.elim_inl, Sum.elim_inr]

private theorem contDiff_realModeCoordinate {d : ℕ} (i : Fin d ⊕ Fin d) :
    ContDiff ℝ ⊤ (fun z : Fin d → ℂ => realModeCoordinates z i) := by
  rcases i with j | j
  · exact (Complex.ofRealCLM.comp
      (Complex.reCLM.comp (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℝ] ℂ))).contDiff
  · exact (Complex.ofRealCLM.comp
      (Complex.imCLM.comp (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℝ] ℂ))).contDiff

/-- These are actual smooth real polynomials, so preservation of their fderiv
below concerns genuine derivatives rather than a nondifferentiability default. -/
theorem contDiff_realModePolynomialFunction {d : ℕ} (p : FiniteModeTestPolynomial d) :
    ContDiff ℝ ⊤ (realModePolynomialFunction p) := by
  refine MvPolynomial.induction_on
    (motive := fun q : FiniteModeTestPolynomial d =>
      ContDiff ℝ ⊤ (realModePolynomialFunction q)) p ?_ ?_ ?_
  · intro c
    change ContDiff ℝ ⊤ (fun z : Fin d → ℂ =>
      MvPolynomial.eval (realModeCoordinates z) (MvPolynomial.C c))
    simp only [MvPolynomial.eval_C]
    exact contDiff_const
  · intro p q hp hq
    change ContDiff ℝ ⊤ (fun z : Fin d → ℂ =>
      MvPolynomial.eval (realModeCoordinates z) (p + q))
    change ContDiff ℝ ⊤ (fun z : Fin d → ℂ =>
      MvPolynomial.eval (realModeCoordinates z) p) at hp
    change ContDiff ℝ ⊤ (fun z : Fin d → ℂ =>
      MvPolynomial.eval (realModeCoordinates z) q) at hq
    simp only [map_add]
    exact hp.add hq
  · intro p i hp
    change ContDiff ℝ ⊤ (fun z : Fin d → ℂ =>
      MvPolynomial.eval (realModeCoordinates z) (p * MvPolynomial.X i))
    change ContDiff ℝ ⊤ (fun z : Fin d → ℂ =>
      MvPolynomial.eval (realModeCoordinates z) p) at hp
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_realModeCoordinate i)

/-- Source indexing of the 2d real coordinates: d real coordinates followed by d imaginary ones. -/
def realCoordinateIndexEquiv (d : ℕ) : (Fin d ⊕ Fin d) ≃ Fin (2 * d) :=
  finSumFinEquiv.trans (finCongr (two_mul d).symm)

def realCoordinateFunction {d : ℕ} (p : MvPolynomial (Fin (2 * d)) ℂ)
    (z : Fin d → ℂ) : ℂ :=
  MvPolynomial.eval (fun i => realModeCoordinates z ((realCoordinateIndexEquiv d).symm i)) p

/-- The ordinary 2d-coordinate polynomial, with only its variable indexing changed. -/
def realPolynomialInSumCoordinates {d : ℕ} (p : MvPolynomial (Fin (2 * d)) ℂ) :
    FiniteModeTestPolynomial d :=
  MvPolynomial.rename (realCoordinateIndexEquiv d).symm p

theorem realModePolynomialFunction_rename {d : ℕ} (p : MvPolynomial (Fin (2 * d)) ℂ) :
    realModePolynomialFunction (realPolynomialInSumCoordinates p) = realCoordinateFunction p := by
  funext z
  exact MvPolynomial.eval_rename (realCoordinateIndexEquiv d).symm (realModeCoordinates z) p

/-- The explicit converted polynomial; no existence/representation premise is supplied. -/
def complexPolynomialOfReal {d : ℕ} (p : MvPolynomial (Fin (2 * d)) ℂ) :
    FiniteModeTestPolynomial d :=
  substituteRealCoordinates (realPolynomialInSumCoordinates p)

theorem complexPolynomialOfReal_function_eq {d : ℕ} (p : MvPolynomial (Fin (2 * d)) ℂ) :
    realCoordinateFunction p = finiteModeTestFunction (complexPolynomialOfReal p) :=
  ((finiteModeTestFunction_substituteRealCoordinates (realPolynomialInSumCoordinates p)).trans
    (realModePolynomialFunction_rename p)).symm

/-- Whole Q4-012: literal finite bidegrees, identical function, genuine smoothness
and identical real Frechet derivative, for arbitrary d including the constant d=0 case. -/
theorem realPolynomial_to_complexBidegrees {d : ℕ} (p : MvPolynomial (Fin (2 * d)) ℂ) :
    ∃ q : FiniteModeTestPolynomial d,
      realCoordinateFunction p = finiteModeTestFunction q ∧
      ContDiff ℝ ⊤ (finiteModeTestFunction q) ∧
      fderiv ℝ (realCoordinateFunction p) = fderiv ℝ (finiteModeTestFunction q) ∧
      ∀ z : Fin d → ℂ, finiteModeTestFunction q z =
        ∑ γ ∈ q.support, q.coeff γ *
          ((∏ j : Fin d, z j ^ γ (Sum.inl j)) *
            ∏ j : Fin d, conj (z j) ^ γ (Sum.inr j)) := by
  refine ⟨complexPolynomialOfReal p, complexPolynomialOfReal_function_eq p, ?_, ?_,
    finiteModeTestFunction_eq_bidegree_sum (complexPolynomialOfReal p)⟩
  · rw [← complexPolynomialOfReal_function_eq p, ← realModePolynomialFunction_rename p]
    exact contDiff_realModePolynomialFunction (realPolynomialInSumCoordinates p)
  · exact congrArg (fun f : (Fin d → ℂ) → ℂ => fderiv ℝ f)
      (complexPolynomialOfReal_function_eq p)

/-- Direct finite-mode pullback for the C1/bracket-integral consumer: the same
continuous real-linear coordinate projection gives identical global functions
and real derivatives. No representation or derivative identity is assumed. -/
theorem realPolynomial_to_complexBidegrees_comp {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {d : ℕ}
    (C : H →L[ℝ] (Fin d → ℂ)) (p : MvPolynomial (Fin (2 * d)) ℂ) :
    (fun u : H => realCoordinateFunction p (C u)) =
      (fun u : H => finiteModeTestFunction (complexPolynomialOfReal p) (C u)) ∧
    ContDiff ℝ ⊤ (fun u : H => finiteModeTestFunction (complexPolynomialOfReal p) (C u)) ∧
    fderiv ℝ (fun u : H => realCoordinateFunction p (C u)) =
      fderiv ℝ (fun u : H => finiteModeTestFunction (complexPolynomialOfReal p) (C u)) := by
  have hf := congrArg (fun f : (Fin d → ℂ) → ℂ => fun u : H => f (C u))
    (complexPolynomialOfReal_function_eq p)
  refine ⟨hf, ?_, congrArg (fun f : H → ℂ => fderiv ℝ f) hf⟩
  obtain ⟨q, heq, hq, _, _⟩ := realPolynomial_to_complexBidegrees p
  have hr : ContDiff ℝ ⊤ (realCoordinateFunction p) := by rw [heq]; exact hq
  rw [← hf]
  exact hr.comp C.contDiff

end LiebLiniger.FixedPeriod.Quantum
