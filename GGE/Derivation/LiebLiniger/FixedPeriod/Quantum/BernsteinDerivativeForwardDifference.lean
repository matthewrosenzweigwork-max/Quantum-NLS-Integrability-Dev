import LiebLiniger.FixedPeriod.Quantum.BernsteinRealCube
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Exact Bernstein derivative algebra for the SAME literal tensor family.
The degree-(n+1) derivative is (n+1) times the degree-n forward-difference
average. No gradient approximation hypothesis appears. This is support for the
still open Q4-011 analytic uniform difference-quotient/mixed-grid step.
UNCOMPILED author candidate. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- An actual coefficient-weighted Bernstein polynomial, with all endpoint
coefficients retained. This is the one-coordinate algebraic slice of the tensor
polynomial, not a new approximation family. -/
def bernsteinWeightedPolynomial (n : ℕ) (c : Fin (n + 1) → ℝ) : Polynomial ℝ :=
  ∑ k : Fin (n + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ n k

/-- The exact forward-difference derivative identity, including both grid
endpoints, before any limit or function regularity is invoked. -/
theorem bernsteinWeightedPolynomial_derivative (n : ℕ) (c : Fin (n + 2) → ℝ) :
    Polynomial.derivative (bernsteinWeightedPolynomial (n + 1) c) =
      (n + 1 : Polynomial ℝ) *
        ∑ k : Fin (n + 1), Polynomial.C (c k.succ - c k.castSucc) *
          bernsteinPolynomial ℝ n k := by
  classical
  have hzero : bernsteinPolynomial ℝ n (n + 1) = 0 := by
    simp only [bernsteinPolynomial, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      Nat.cast_zero, zero_mul]
  have hshift :
      Polynomial.C (c 0) * bernsteinPolynomial ℝ n 0 +
        (∑ k : Fin (n + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ n (k + 1)) =
      ∑ k : Fin (n + 1), Polynomial.C (c k.castSucc) * bernsteinPolynomial ℝ n k := by
    calc
      _ = ∑ k : Fin (n + 2), Polynomial.C (c k) * bernsteinPolynomial ℝ n k := by
        exact (Fin.sum_univ_succ
          (fun k : Fin (n + 2) => Polynomial.C (c k) * bernsteinPolynomial ℝ n k)).symm
      _ = (∑ k : Fin (n + 1), Polynomial.C (c k.castSucc) * bernsteinPolynomial ℝ n k) +
          Polynomial.C (c (Fin.last (n + 1))) * bernsteinPolynomial ℝ n (n + 1) :=
        Fin.sum_univ_castSucc _
      _ = _ := by rw [hzero, mul_zero, add_zero]
  calc
    _ = Polynomial.C (c 0) * (-(n + 1) * bernsteinPolynomial ℝ n 0) +
        ∑ k : Fin (n + 1), Polynomial.C (c k.succ) *
          ((n + 1) * (bernsteinPolynomial ℝ n k - bernsteinPolynomial ℝ n (k + 1))) := by
      simp only [bernsteinWeightedPolynomial, Polynomial.derivative_sum,
        Polynomial.derivative_C_mul]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, bernsteinPolynomial.derivative_zero,
        bernsteinPolynomial.derivative_succ_aux, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    _ = (n + 1 : Polynomial ℝ) *
        ((∑ k : Fin (n + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ n k) -
          (Polynomial.C (c 0) * bernsteinPolynomial ℝ n 0 +
            ∑ k : Fin (n + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ n (k + 1))) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      simp_rw [← mul_assoc, mul_comm (Polynomial.C (c _)) (n + 1), mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ = (n + 1 : Polynomial ℝ) *
        ((∑ k : Fin (n + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ n k) -
          ∑ k : Fin (n + 1), Polynomial.C (c k.castSucc) * bernsteinPolynomial ℝ n k) := by
      rw [hshift]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_sub, sub_mul]

/-- Actual coordinate basis obtained by polynomial evaluation in the indicated
coordinate variable. Its explicit power formula is the basis in Q4-010. -/
def bernsteinCoordinateBasisPolynomial (d : ℕ) (j : Fin d) (n k : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  Polynomial.aeval (MvPolynomial.X j) (bernsteinPolynomial ℝ n k)

/-- Exact derivative of the actual weighted coordinate polynomial. This is an
identity in MvPolynomial, not a supplied derivative formula for an unknown map. -/
theorem bernsteinWeightedCoordinate_forward_difference (d n : ℕ) (j : Fin d)
    (c : Fin (n + 2) → ℝ) :
    MvPolynomial.pderiv j
        (Polynomial.aeval (MvPolynomial.X j) (bernsteinWeightedPolynomial (n + 1) c)) =
      MvPolynomial.C (n + 1 : ℝ) *
        ∑ k : Fin (n + 1), MvPolynomial.C (c k.succ - c k.castSucc) *
          bernsteinCoordinateBasisPolynomial d j n k := by
  rw [Derivation.map_aeval, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
    bernsteinWeightedPolynomial_derivative]
  simp only [map_mul, map_sum, map_add, map_natCast, map_one,
    Polynomial.aeval_C, MvPolynomial.algebraMap_eq,
    bernsteinCoordinateBasisPolynomial]

/-- Scalar calculus interpretation: the derivative of the SAME ordinary
weighted Bernstein polynomial is exactly the forward-difference polynomial
value, rather than an abstract algebraic proxy. -/
theorem bernsteinWeightedPolynomial_hasDerivAt (n : ℕ) (c : Fin (n + 2) → ℝ) (x : ℝ) :
    HasDerivAt (fun t => (bernsteinWeightedPolynomial (n + 1) c).eval t)
      ((n + 1 : ℝ) * ∑ k : Fin (n + 1), (c k.succ - c k.castSucc) *
        (bernsteinPolynomial ℝ n k).eval x) x := by
  have h := (bernsteinWeightedPolynomial (n + 1) c).hasDerivAt x
  rw [bernsteinWeightedPolynomial_derivative] at h
  simpa only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_add,
    Polynomial.eval_natCast, Polynomial.eval_one, Polynomial.eval_C] using h
end LiebLiniger.FixedPeriod.Quantum
