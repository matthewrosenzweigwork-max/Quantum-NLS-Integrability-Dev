import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Diag
import Mathlib.RingTheory.PowerSeries.Exp

/-! LLFP-Q2-004, step 12: the convolution identity behind the factorization
`B_ε(f)_{NN} = (B^K)_phys` on pure powers `E_N(p+q)`:

  D_N(γ_K+γ_⊥) = Σ_{m ≤ N} D_m(γ_K) γ_⊥^{N-m}/(N-m)!

for the diagonal-block coefficients `D_N(γ) = q2004DiagCoeff c0 κ γ η N N`. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Diagonal coefficient as a convolution of two series. -/
theorem q2004DiagCoeff_eq_antidiagonal (c0 κ γ η : ℂ) (N : ℕ) :
    q2004DiagCoeff c0 κ γ η N N =
      c0 * ∑ ij ∈ Finset.antidiagonal N, (γ ^ ij.1 / (ij.1.factorial : ℂ)) *
        ((κ * η) ^ ij.2 / ((ij.2.factorial : ℂ) ^ 2)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  unfold q2004DiagCoeff
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [if_pos hjN]
  have hnat := Nat.choose_mul_factorial_mul_factorial hjN
  have hC : ((N.choose j : ℕ) : ℂ) = (N.factorial : ℂ) / ((j.factorial : ℂ) * ((N - j).factorial : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero (by exact_mod_cast j.factorial_ne_zero)
      (by exact_mod_cast (N - j).factorial_ne_zero))]
    exact_mod_cast (by rw [← hnat]; ring : N.choose j * (j.factorial * (N - j).factorial) = N.factorial)
  have hN0 : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hj0 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hk0 : ((N - j).factorial : ℂ) ≠ 0 := by exact_mod_cast (N - j).factorial_ne_zero
  rw [hC, mul_pow]
  field_simp

/-- The series of `γ^j / j!` is the rescaled exponential. -/
theorem q2004_coeff_rescale_exp (γ : ℂ) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.rescale γ (PowerSeries.exp ℂ)) = γ ^ j / (j.factorial : ℂ) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv, mul_comm]

theorem q2004DiagCoeff_add (c0 κ γK γP η : ℂ) (N : ℕ) :
    q2004DiagCoeff c0 κ (γK + γP) η N N =
      ∑ ij ∈ Finset.antidiagonal N, q2004DiagCoeff c0 κ γK η ij.1 ij.1 *
        (γP ^ ij.2 / (ij.2.factorial : ℂ)) := by
  set Yp : PowerSeries ℂ := PowerSeries.mk (fun r => (κ * η) ^ r / ((r.factorial : ℂ) ^ 2)) with hY
  set AK : PowerSeries ℂ := PowerSeries.rescale γK (PowerSeries.exp ℂ) with hAK
  set AP : PowerSeries ℂ := PowerSeries.rescale γP (PowerSeries.exp ℂ) with hAP
  have hsum : PowerSeries.rescale (γK + γP) (PowerSeries.exp ℂ) = AK * AP := by
    rw [hAK, hAP]
    exact (PowerSeries.exp_mul_exp_eq_exp_add γK γP).symm
  have hL : ∑ ij ∈ Finset.antidiagonal N, ((γK + γP) ^ ij.1 / (ij.1.factorial : ℂ)) *
        ((κ * η) ^ ij.2 / ((ij.2.factorial : ℂ) ^ 2)) =
      PowerSeries.coeff N (AK * AP * Yp) := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij _
    rw [hY, PowerSeries.coeff_mk, ← q2004_coeff_rescale_exp, hsum]
  have hR : ∑ ij ∈ Finset.antidiagonal N, (∑ lr ∈ Finset.antidiagonal ij.1,
        (γK ^ lr.1 / (lr.1.factorial : ℂ)) * ((κ * η) ^ lr.2 / ((lr.2.factorial : ℂ) ^ 2))) *
        (γP ^ ij.2 / (ij.2.factorial : ℂ)) =
      PowerSeries.coeff N (AK * Yp * AP) := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij _
    rw [PowerSeries.coeff_mul, ← q2004_coeff_rescale_exp γP ij.2]
    congr 1
    apply Finset.sum_congr rfl
    intro lr _
    rw [hY, PowerSeries.coeff_mk, ← q2004_coeff_rescale_exp, hAK]
  rw [q2004DiagCoeff_eq_antidiagonal, hL, mul_comm (AK * AP) Yp]
  have hassoc : PowerSeries.coeff N (Yp * (AK * AP)) = PowerSeries.coeff N (AK * Yp * AP) := by
    congr 1
    ring
  rw [hassoc, ← hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [q2004DiagCoeff_eq_antidiagonal]
  ring

end LiebLiniger.FixedPeriod.Quantum
end
