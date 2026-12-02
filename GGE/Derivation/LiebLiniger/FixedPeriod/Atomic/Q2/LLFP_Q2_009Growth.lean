import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Algebra.MvPolynomial

/-! LLFP-Q2-009 (growth part): polynomial functions on `ℂ^d` and their growth in the radial
variable `s(z) = ∑ j, ‖z j‖²`.

A polynomial `b` on `ℂ^d` is a complex polynomial in the coordinates `z_j` and their conjugates
`z̄_j`, i.e. an element `P : MvPolynomial (Fin d ⊕ Fin d) ℂ` evaluated at `(z, z̄)`. Equivalently
it is a complex polynomial in the `2d` real coordinates `Re z_j, Im z_j`. The function is
`llfpQ2009Eval P z = P(z_1, …, z_d, z̄_1, …, z̄_d)`.

Everything here is pointwise: the growth bounds are used later with the Husimi laws. -/
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- The polynomial `P` evaluated at `(z, z̄)`. -/
def llfpQ2009Eval {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) (z : Fin d → ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim z (fun j => starRingEnd ℂ (z j))) P

/-- The sum of the absolute values of the coefficients of `P`. -/
def llfpQ2009Coeff {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) : ℝ :=
  ∑ n ∈ P.support, ‖P.coeff n‖

theorem llfpQ2009Coeff_nonneg {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) :
    0 ≤ llfpQ2009Coeff P :=
  Finset.sum_nonneg fun n _ => norm_nonneg _

/-- Each coordinate is bounded by `1 + ∑ j, ‖z j‖²`, since `t ≤ 1 + t²` for real `t`. -/
theorem llfpQ2009_norm_le_one_add {d : ℕ} (z : Fin d → ℂ) (j : Fin d) :
    ‖z j‖ ≤ 1 + ∑ i, ‖z i‖ ^ 2 := by
  have h1 : ‖z j‖ ≤ 1 + ‖z j‖ ^ 2 := by nlinarith [sq_nonneg (‖z j‖ - 1)]
  have h2 : ‖z j‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  linarith

theorem llfpQ2009_polyVar_norm_le {d : ℕ} (z : Fin d → ℂ) (i : Fin d ⊕ Fin d) :
    ‖(Sum.elim z (fun j => starRingEnd ℂ (z j)) : Fin d ⊕ Fin d → ℂ) i‖ ≤
      1 + ∑ j, ‖z j‖ ^ 2 := by
  rcases i with j | j
  · exact llfpQ2009_norm_le_one_add z j
  · simp only [Sum.elim_inr, Complex.norm_conj]
    exact llfpQ2009_norm_le_one_add z j

/-- Pointwise polynomial growth in the radial variable: `|P(z,z̄)| ≤ (∑ |coeff|) (1 + ‖z‖²)^deg P`,
where `‖z‖² = ∑ j, ‖z j‖²`. -/
theorem llfpQ2009_norm_eval_le {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) (z : Fin d → ℂ) :
    ‖llfpQ2009Eval P z‖ ≤ llfpQ2009Coeff P * (1 + ∑ j, ‖z j‖ ^ 2) ^ P.totalDegree := by
  set X : Fin d ⊕ Fin d → ℂ := Sum.elim z (fun j => starRingEnd ℂ (z j)) with hXdef
  set S : ℝ := 1 + ∑ j, ‖z j‖ ^ 2 with hS
  have hS1 : (1 : ℝ) ≤ S := by
    have : 0 ≤ ∑ j, ‖z j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  unfold llfpQ2009Eval llfpQ2009Coeff
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, norm_prod]
  have hprod : ∏ i ∈ n.support, ‖X i ^ n i‖ ≤ S ^ (∑ i ∈ n.support, n i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀
    · intro i _
      exact norm_nonneg _
    · intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (llfpQ2009_polyVar_norm_le z i) _
  have hexp : ∑ i ∈ n.support, n i ≤ P.totalDegree := by
    have h := MvPolynomial.le_totalDegree hn
    exact h
  calc ‖P.coeff n‖ * ∏ i ∈ n.support, ‖X i ^ n i‖
      ≤ ‖P.coeff n‖ * S ^ (∑ i ∈ n.support, n i) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ ≤ ‖P.coeff n‖ * S ^ P.totalDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 hexp) (norm_nonneg _)

/-- `(1 + x)^D ≤ 2^D (1 + x^(D+1))` for `x ≥ 0`: the radial power of order `D + 1` dominates. -/
theorem llfpQ2009_one_add_pow_le (x : ℝ) (hx : 0 ≤ x) (D : ℕ) :
    (1 + x) ^ D ≤ 2 ^ D * (1 + x ^ (D + 1)) := by
  have hxp : 0 ≤ x ^ (D + 1) := pow_nonneg hx _
  rcases le_total x 1 with h | h
  · have h1 : (1 + x) ^ D ≤ 2 ^ D := pow_le_pow_left₀ (by linarith) (by linarith) D
    have h2 : (2 : ℝ) ^ D ≤ 2 ^ D * (1 + x ^ (D + 1)) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · have h1 : (1 + x) ^ D ≤ (2 * x) ^ D := pow_le_pow_left₀ (by linarith) (by linarith) D
    have h2 : (2 * x) ^ D = 2 ^ D * x ^ D := mul_pow 2 x D
    have h3 : x ^ D ≤ x ^ (D + 1) := pow_le_pow_right₀ h (Nat.le_succ D)
    have h4 : (2 : ℝ) ^ D * x ^ D ≤ 2 ^ D * (1 + x ^ (D + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith

/-- The radial bound with the single power `D + 1`:
`|P(z,z̄)| ≤ (∑ |coeff|) 2^D (1 + ‖z‖^(2(D+1)))`. -/
theorem llfpQ2009_norm_eval_le_radial {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ)
    (z : Fin d → ℂ) :
    ‖llfpQ2009Eval P z‖ ≤
      llfpQ2009Coeff P * 2 ^ P.totalDegree * (1 + (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1)) := by
  have hx : 0 ≤ ∑ j, ‖z j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine (llfpQ2009_norm_eval_le P z).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (llfpQ2009_one_add_pow_le _ hx _)
    (llfpQ2009Coeff_nonneg P)

/-- The evaluation map `z ↦ P(z, z̄)` is continuous. -/
theorem llfpQ2009_continuous_eval {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ) :
    Continuous (llfpQ2009Eval P) := by
  unfold llfpQ2009Eval
  refine (MvPolynomial.continuous_eval P).comp ?_
  refine continuous_pi fun i => ?_
  rcases i with j | j
  · exact continuous_apply j
  · exact (Complex.continuous_conj.comp (continuous_apply j))

/-- Pointwise tail bound: on `{t ≤ s}` with `t ≥ 1`, the radial power `s^D` is controlled by
`s^(D+1) / t`. -/
theorem llfpQ2009_norm_eval_le_on_tail {d : ℕ} (P : MvPolynomial (Fin d ⊕ Fin d) ℂ)
    (t : ℝ) (ht : 1 ≤ t) (z : Fin d → ℂ) (hz : t ≤ ∑ j, ‖z j‖ ^ 2) :
    ‖llfpQ2009Eval P z‖ ≤
      llfpQ2009Coeff P * 2 ^ P.totalDegree / t * (∑ j, ‖z j‖ ^ 2) ^ (P.totalDegree + 1) := by
  set s : ℝ := ∑ j, ‖z j‖ ^ 2 with hs
  have hs1 : 1 ≤ s := ht.trans hz
  have hs0 : 0 ≤ s := by linarith
  have hD : (1 + s) ^ P.totalDegree ≤ 2 ^ P.totalDegree * s ^ P.totalDegree := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hsD : s ^ P.totalDegree * t ≤ s ^ (P.totalDegree + 1) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hz (pow_nonneg hs0 _)
  have htpos : 0 < t := by linarith
  have hC := llfpQ2009Coeff_nonneg P
  calc ‖llfpQ2009Eval P z‖ ≤ llfpQ2009Coeff P * (1 + s) ^ P.totalDegree :=
        llfpQ2009_norm_eval_le P z
    _ ≤ llfpQ2009Coeff P * (2 ^ P.totalDegree * s ^ P.totalDegree) :=
        mul_le_mul_of_nonneg_left hD hC
    _ = llfpQ2009Coeff P * 2 ^ P.totalDegree / t * (s ^ P.totalDegree * t) := by
        field_simp
    _ ≤ llfpQ2009Coeff P * 2 ^ P.totalDegree / t * s ^ (P.totalDegree + 1) := by
        apply mul_le_mul_of_nonneg_left hsD
        positivity

end LiebLiniger.FixedPeriod.Quantum
end
