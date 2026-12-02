import LiebLiniger.FixedPeriod.Quantum.OccupationBasisCompletion
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Exact scalar normalization for the SAME physical count/tensor maps.
No spatial associativity, matrix marginal, or factorization is assumed here.
UNCOMPILED scratch; all compiler gates belong to the root's sole queue. -/
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Counting the same three disjoint blocks in the two orders. All particle
counts, including zero, are retained. -/
theorem nestedCountChoose_assoc (p q r : ℕ) :
    (p + q + r).choose p * (q + r).choose q =
      ((p + q) + r).choose (p + q) * (p + q).choose p := by
  have h := Nat.choose_mul (n := p + q + r) (k := p + q) (s := p)
    (Nat.le_add_right p q)
  simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using h.symm

/-- Literal square-root binomial factors in the source-normalized physical
multiplication agree under the three-block associator. -/
theorem nestedCountSqrtChoose_assoc (p q r : ℕ) :
    Real.sqrt (((p + q + r).choose p : ℕ) : ℝ) *
        Real.sqrt (((q + r).choose q : ℕ) : ℝ) =
      Real.sqrt ((((p + q) + r).choose (p + q) : ℕ) : ℝ) *
        Real.sqrt (((p + q).choose p : ℕ) : ℝ) := by
  calc
    _ = Real.sqrt (((p + q + r).choose p : ℝ) * ((q + r).choose q : ℝ)) :=
      (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
    _ = Real.sqrt ((((p + q) + r).choose (p + q) : ℝ) *
        ((p + q).choose p : ℝ)) := by
      congr 1
      exact_mod_cast nestedCountChoose_assoc p q r
    _ = _ := Real.sqrt_mul (Nat.cast_nonneg _) _

/-- The actual coefficient is complex scalar multiplication by the real
square root. This is the exact coefficient ABI of the physical map. -/
theorem nestedCountComplexSqrtChoose_assoc (p q r : ℕ) :
    (Real.sqrt (((p + q + r).choose p : ℕ) : ℝ) : ℂ) *
        (Real.sqrt (((q + r).choose q : ℕ) : ℝ) : ℂ) =
      (Real.sqrt ((((p + q) + r).choose (p + q) : ℕ) : ℝ) : ℂ) *
        (Real.sqrt (((p + q).choose p : ℕ) : ℝ) : ℂ) := by
  exact_mod_cast nestedCountSqrtChoose_assoc p q r

/-- Literal occupation factorial products split over the actual kept/added
coordinate injections; no chosen representative-word equality is presumed. -/
theorem occupationFactorialProduct_addCases {d k : ℕ}
    (alpha : Fin d → ℕ) (gamma : Fin k → ℕ) :
    (∏ j : Fin (d + k), (((Fin.addCases alpha gamma : Fin (d + k) → ℕ) j).factorial : ℝ)) =
      (∏ j : Fin d, ((alpha j).factorial : ℝ)) *
        (∏ j : Fin k, ((gamma j).factorial : ℝ)) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

/-- The literal concatenated occupations have the original total particle
count on the SAME realized-label carriers. Includes vacuum and empty modes. -/
theorem realizedOccupation_addCases_sum {p q d k : ℕ}
    (alpha : RealizedOccupation p d) (gamma : RealizedOccupation q k) :
    (∑ j : Fin (d + k), Fin.addCases alpha.val gamma.val j) = p + q := by
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, realizedOccupation_sum]

/-- Exact binomial/factorial scalar algebra behind the two occupation
normalizations. The two factorial products are positive even for zero modes. -/
theorem nestedOccupationNormalization {p q d k : ℕ}
    (alpha : RealizedOccupation p d) (gamma : RealizedOccupation q k) :
    Real.sqrt (((p + q).choose p : ℕ) : ℝ) *
        Real.sqrt ((p.factorial : ℝ) / ∏ j : Fin d, ((alpha.val j).factorial : ℝ)) *
        Real.sqrt ((q.factorial : ℝ) / ∏ j : Fin k, ((gamma.val j).factorial : ℝ)) =
      Real.sqrt (((p + q).factorial : ℝ) /
        ∏ j : Fin (d + k), (((Fin.addCases alpha.val gamma.val : Fin (d + k) → ℕ) j).factorial : ℝ)) := by
  have hA : 0 < ∏ j : Fin d, ((alpha.val j).factorial : ℝ) := by positivity
  have hB : 0 < ∏ j : Fin k, ((gamma.val j).factorial : ℝ) := by positivity
  have hchoose : ((p + q).choose p : ℝ) * (p.factorial : ℝ) *
      (q.factorial : ℝ) = ((p + q).factorial : ℝ) := by
    exact_mod_cast (show (p + q).choose p * p.factorial * q.factorial =
      (p + q).factorial by
        simpa only [Nat.add_sub_cancel_left] using
          (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)))
  rw [occupationFactorialProduct_addCases]
  calc
    _ = Real.sqrt ((((p + q).choose p : ℝ) *
        ((p.factorial : ℝ) / ∏ j : Fin d, ((alpha.val j).factorial : ℝ))) *
        ((q.factorial : ℝ) / ∏ j : Fin k, ((gamma.val j).factorial : ℝ))) := by
      rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (by positivity)),
        Real.sqrt_mul (Nat.cast_nonneg _)]
    _ = _ := by
      congr 1
      calc
        _ = (((p + q).choose p : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)) /
            ((∏ j : Fin d, ((alpha.val j).factorial : ℝ)) *
              (∏ j : Fin k, ((gamma.val j).factorial : ℝ))) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = _ := by rw [hchoose]

end LiebLiniger.FixedPeriod.Quantum
