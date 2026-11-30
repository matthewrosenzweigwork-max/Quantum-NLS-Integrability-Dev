import Mathlib
import NlsGge.Hierarchy.Positive.Definitions

set_option autoImplicit false

/-!
# IN-TOP-GRADES: the highest two grades




Proof route (source): grades above `j+1` vanish; reaching grade `j+1` in `j` steps uses only upward
multiplications (`F_{j,j+1} = i^j ū^{j+1}`); reaching grade `j` uses exactly one derivative, and the
`1/m` coefficient cancels the factor from differentiating `ū^m` (here organized as an induction in
`j`, which sums the `j` positions of the derivative).  The inequalities retain one summand of `ρ_{2j}`.
The power `i^{j-2}` is an integer power (`i^{-1} = -i` at `j = 1`).
-/

namespace NlsGge.Hierarchy.Positive

open scoped ComplexConjugate ContDiff

noncomputable section

theorem gradedVector_eq_zero_of_lt (u : ℝ → ℂ) (j : ℕ) :
    ∀ m, j + 1 < m → gradedVector u j m = 0 := by
  induction j with
  | zero =>
      intro m hm
      funext x
      have hm1 : m ≠ 1 := by omega
      simp [gradedVector_zero, oneBasedSeed, hm1]
  | succ j ih =>
      intro m hm
      funext x
      have hm0 : m ≠ 0 := by omega
      rw [gradedVector_succ]
      simp only [oneBasedOperator, hm0, ite_false]
      rw [ih m (by omega), ih (m - 1) (by omega), ih (m + 1) (by omega)]
      simp

theorem gradedVector_top (u : ℝ → ℂ) (j : ℕ) :
    gradedVector u j (j + 1) = fun x => Complex.I ^ j * conj (u x) ^ (j + 1) := by
  induction j with
  | zero =>
      funext x
      simp [gradedVector_zero, oneBasedSeed]
  | succ j ih =>
      funext x
      rw [gradedVector_succ]
      have h0 : j + 1 + 1 ≠ 0 := by omega
      simp only [oneBasedOperator, h0, ite_false, Nat.add_sub_cancel]
      rw [gradedVector_eq_zero_of_lt u j (j + 1 + 1) (by omega),
        gradedVector_eq_zero_of_lt u j (j + 1 + 1 + 1) (by omega), ih]
      have hz : deriv (0 : ℝ → ℂ) x = 0 := deriv_const x 0
      simp only [Pi.zero_apply, hz, mul_zero, zero_add, sub_zero]
      ring

theorem hasDerivAt_conj_pow {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => conj (u y) ^ (n + 1))
      (((n : ℂ) + 1) * conj (u x) ^ n * deriv (fun y => conj (u y)) x) x := by
  have hd : DifferentiableAt ℝ (fun y => conj (u y)) x := by
    have : Differentiable ℝ u := hu.differentiable (by simp)
    exact ((this x).hasDerivAt.star).differentiableAt
  have h := hd.hasDerivAt.pow (n + 1)
  convert h using 1
  push_cast
  simp

theorem gradedVector_diag {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (hj : 1 ≤ j) :
    gradedVector u j j = fun x => (j : ℂ) * Complex.I ^ ((j : ℤ) - 2) * conj (u x) ^ (j - 1) *
      deriv (fun y => conj (u y)) x := by
  induction j, hj using Nat.le_induction with
  | base =>
      funext x
      have h := gradedComponent_one_one u x
      simp only [gradedComponent] at h
      rw [h]
      simp [Complex.inv_I]
  | succ j hj ih =>
      funext x
      rw [gradedVector_succ]
      have h0 : j + 1 ≠ 0 := by omega
      simp only [oneBasedOperator, h0, ite_false, Nat.add_sub_cancel]
      rw [gradedVector_eq_zero_of_lt u j (j + 1 + 1) (by omega), gradedVector_top u j, ih]
      have hderiv : deriv (fun y => Complex.I ^ j * conj (u y) ^ (j + 1)) x =
          Complex.I ^ j * (((j : ℂ) + 1) * conj (u x) ^ j * deriv (fun y => conj (u y)) x) :=
        ((hasDerivAt_conj_pow hu j x).const_mul (Complex.I ^ j)).deriv
      rw [hderiv]
      simp only [Pi.zero_apply, mul_zero, sub_zero]
      set c : ℂ := Complex.I ^ ((j : ℤ) - 2) with hc
      have hIj : Complex.I ^ j = -c := by
        rw [hc, ← zpow_natCast, show (j : ℤ) = (j : ℤ) - 2 + 2 by ring, zpow_add₀ Complex.I_ne_zero]
        simp [Complex.I_sq]
      have hIj1 : Complex.I ^ (((j + 1 : ℕ) : ℤ) - 2) = c * Complex.I := by
        rw [hc, show (((j + 1 : ℕ) : ℤ) - 2) = (j : ℤ) - 2 + 1 by push_cast; ring,
          zpow_add_one₀ Complex.I_ne_zero]
      rw [hIj, hIj1]
      have hpow : conj (u x) ^ j = conj (u x) ^ (j - 1) * conj (u x) := by
        rw [← pow_succ, Nat.sub_add_cancel hj]
      rw [hpow]
      have hj1 : ((j : ℂ) + 1) ≠ 0 := by
        have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      push_cast
      field_simp
      ring

/-- Formal statement. -/
theorem top_two_grades :
    -- F_{j,j+1} = i^j ū^{j+1}  (every smooth field, every j ≥ 0)
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (j : ℕ) (x : ℝ),
      gradedComponent j (j + 1) u x = Complex.I ^ j * conj (u x) ^ (j + 1)) ∧
    -- F_{j,j} = j i^{j-2} ū^{j-1} ū'  (j ≥ 1; i^{j-2} is an integer power, i^{-1} = -i at j = 1)
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (j : ℕ) (x : ℝ), 1 ≤ j →
      gradedComponent j j u x =
        (j : ℂ) * Complex.I ^ ((j : ℤ) - 2) * conj (u x) ^ (j - 1) *
          deriv (fun y => conj (u y)) x) ∧
    -- ρ_{2j} ≥ |u|^{2j+2}
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (j : ℕ) (x : ℝ),
      ‖u x‖ ^ (2 * j + 2) ≤ density j u x) ∧
    -- ρ_{2j} ≥ j² |u|^{2j-2} |u'|²  (j ≥ 1)
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → ∀ (j : ℕ) (x : ℝ), 1 ≤ j →
      (j : ℝ) ^ 2 * ‖u x‖ ^ (2 * j - 2) * ‖deriv u x‖ ^ 2 ≤ density j u x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _ j x
    exact congrFun (gradedVector_top u j) x
  · intro u hu j x hj
    exact congrFun (gradedVector_diag hu j hj) x
  · intro u _ j x
    have hF : ‖gradedComponent j (j + 1) u x‖ ^ 2 = ‖u x‖ ^ (2 * j + 2) := by
      rw [gradedComponent, gradedVector_top]
      simp only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_conj]
      rw [← pow_mul]
      ring_nf
    rw [← hF, density]
    exact Finset.single_le_sum (f := fun m => ‖gradedComponent j m u x‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  · intro u hu j x hj
    have hstar : deriv (fun y => conj (u y)) x = conj (deriv u x) := deriv.star (f := u) (x := x)
    have hF : ‖gradedComponent j j u x‖ ^ 2 = (j : ℝ) ^ 2 * ‖u x‖ ^ (2 * j - 2) * ‖deriv u x‖ ^ 2 := by
      rw [gradedComponent, gradedVector_diag hu j hj]
      simp only [norm_mul, norm_pow, norm_zpow, Complex.norm_I, one_zpow, mul_one, Complex.norm_conj,
        hstar, Complex.norm_natCast]
      rw [mul_pow, mul_pow, ← pow_mul, show (j - 1) * 2 = 2 * j - 2 by omega]
    rw [← hF, density]
    exact Finset.single_le_sum (f := fun m => ‖gradedComponent j m u x‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨hj, by omega⟩)

end

end NlsGge.Hierarchy.Positive
