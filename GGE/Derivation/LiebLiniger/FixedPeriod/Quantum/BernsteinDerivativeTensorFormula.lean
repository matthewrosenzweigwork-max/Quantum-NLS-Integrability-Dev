import LiebLiniger.FixedPeriod.Quantum.BernsteinDerivativeForwardDifference

/-! The exact coordinate derivative of the SAME real-cube polynomial from
Q4-010, before the mixed-degree reindexing and analytic difference-quotient
limit. All tensor factors and the affine chain factor 1/(b-a) are literal.
UNCOMPILED author candidate; this file does not close Q4-011. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

def bernsteinAffineCoordinateVariable (d : ℕ) (a b : ℝ) (i : Fin d) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C ((b - a)⁻¹) * (MvPolynomial.X i - MvPolynomial.C a)

def bernsteinAffineCoordinateBasis (d : ℕ) (a b : ℝ) (i : Fin d) (n k : ℕ) :
    MvPolynomial (Fin d) ℝ :=
  Polynomial.aeval (bernsteinAffineCoordinateVariable d a b i) (bernsteinPolynomial ℝ n k)

/-- This is an equality with the existing literal Q4-010 polynomial, not a new
approximation construction. -/
theorem bernsteinRealCubePolynomial_eq_affine_basis (d n : ℕ) (a b : ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    bernsteinRealCubePolynomial d a b f n =
      ∑ k : Fin d → Fin (n + 1),
        MvPolynomial.C (f (bernsteinAffinePoint d a b (bernsteinCubeGrid d n k))) *
          ∏ i, bernsteinAffineCoordinateBasis d a b i n (k i) := by
  simp only [bernsteinRealCubePolynomial, bernsteinAffineCoordinateBasis,
    bernsteinPolynomial, map_mul, map_pow, map_sub, map_one, map_natCast,
    Polynomial.aeval_X, bernsteinAffineCoordinateVariable]

private theorem bernsteinAffineCoordinateVariable_pderiv (d : ℕ) (a b : ℝ)
    (i j : Fin d) :
    MvPolynomial.pderiv j (bernsteinAffineCoordinateVariable d a b i) =
      if i = j then MvPolynomial.C ((b - a)⁻¹) else 0 := by
  classical
  by_cases hij : i = j
  · subst i
    simp only [bernsteinAffineCoordinateVariable, MvPolynomial.pderiv_C_mul,
      map_sub, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_C,
      sub_zero, mul_one, ite_true]
  · simp only [bernsteinAffineCoordinateVariable, MvPolynomial.pderiv_C_mul,
      map_sub, MvPolynomial.pderiv_X_of_ne hij, MvPolynomial.pderiv_C,
      sub_zero, mul_zero, ite_false, hij]

private theorem bernsteinAffineCoordinateBasis_pderiv_other (d : ℕ) (a b : ℝ)
    (i j : Fin d) (hij : i ≠ j) (n k : ℕ) :
    MvPolynomial.pderiv j (bernsteinAffineCoordinateBasis d a b i n k) = 0 := by
  rw [bernsteinAffineCoordinateBasis, Derivation.map_aeval,
    bernsteinAffineCoordinateVariable_pderiv, if_neg hij, smul_zero]

private theorem pderiv_finite_prod_zero (d : ℕ) (j : Fin d) (s : Finset (Fin d))
    (g : Fin d → MvPolynomial (Fin d) ℝ)
    (hg : ∀ i ∈ s, MvPolynomial.pderiv j (g i) = 0) :
    MvPolynomial.pderiv j (∏ i ∈ s, g i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, MvPolynomial.pderiv_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul,
      hg i (Finset.mem_insert_self i s),
      ih (fun k hk => hg k (Finset.mem_insert_of_mem hk)), zero_mul, mul_zero, add_zero]

/-- Actual ambient coordinate partial derivative of every degree of the
literal tensor Bernstein polynomial. There is exactly one affine factor
1/(b-a); no scaling or derivative average is assumed. Positive width is needed
only in later analytic interpretation, not for this algebraic identity. -/
theorem bernsteinRealCubePolynomial_pderiv (d n : ℕ) (a b : ℝ)
    (f : (Fin d → ℝ) → ℝ) (j : Fin d) :
    MvPolynomial.pderiv j (bernsteinRealCubePolynomial d a b f n) =
      MvPolynomial.C ((b - a)⁻¹) *
        ∑ k : Fin d → Fin (n + 1),
          MvPolynomial.C (f (bernsteinAffinePoint d a b (bernsteinCubeGrid d n k))) *
            Polynomial.aeval (bernsteinAffineCoordinateVariable d a b j)
              (Polynomial.derivative (bernsteinPolynomial ℝ n (k j))) *
            ∏ i ∈ Finset.univ.erase j, bernsteinAffineCoordinateBasis d a b i n (k i) := by
  classical
  rw [bernsteinRealCubePolynomial_eq_affine_basis, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  let g : Fin d → MvPolynomial (Fin d) ℝ :=
    fun i => bernsteinAffineCoordinateBasis d a b i n (k i)
  have hrest : MvPolynomial.pderiv j (∏ i ∈ Finset.univ.erase j, g i) = 0 := by
    apply pderiv_finite_prod_zero
    intro i hi
    exact bernsteinAffineCoordinateBasis_pderiv_other d a b i j
      (Finset.mem_erase.mp hi).1 n (k i)
  have hprod : (∏ i, g i) = g j * ∏ i ∈ Finset.univ.erase j, g i :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  rw [MvPolynomial.pderiv_C_mul]
  change MvPolynomial.C _ * MvPolynomial.pderiv j (∏ i, g i) = _
  rw [hprod, MvPolynomial.pderiv_mul, hrest, mul_zero, add_zero]
  dsimp only [g]
  rw [bernsteinAffineCoordinateBasis, Derivation.map_aeval,
    bernsteinAffineCoordinateVariable_pderiv, if_pos rfl, smul_eq_mul]
  ring
end LiebLiniger.FixedPeriod.Quantum
