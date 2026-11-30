import NlsGge.Signed.ChargeInterpolationProofFinal
import NlsGge.Hierarchy.Positive.Coercivity

/-!
# FP-05 piece: the finite polynomial charge is absorbed by any higher charge (hard-chain, round 42)

`proof:FP-05`, first line: for `k` above the degree of `P` and every finite `q > 0`,
`q |G_P| ≤ d Q_{2k,L} + C_{q,P,k} L` with `G_P = Σ_j P_j Q_{2j,L}` (any `d > 0`).
Inputs: `charge_interpolation` (IN-CHARGE-INTERPOLATION, certified/approved, built) and `periodCharge_nonneg`.
-/

set_option autoImplicit false
open NlsGge.Hierarchy.Positive

namespace NlsGge.Signed.Periodic.FiniteTiltsFP05

/-- the finite polynomial charge `G_P(u) = Σ_{j ∈ supp P} P_j Q_{2j,L}(u)` (FP-05's `polynomialCharge`, literal formula) -/
noncomputable def polyCharge (P : ℕ →₀ ℝ) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  ∑ j ∈ P.support, P j * periodCharge j L u.val.toFun

theorem polyCharge_abs_le (P : ℕ →₀ ℝ) (q d : ℝ) (hq : 0 ≤ q) (hd : 0 < d) (k : ℕ) (hk0 : 0 < k)
    (hk : ∀ j ∈ P.support, j < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L),
      q * |polyCharge P L u| ≤ d * periodCharge k L u.val.toFun + C * L := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let t : Fin (m + 1) → ℝ := fun j => q * |P j.val|
  have ht : ∀ j, 0 ≤ t j := fun j => mul_nonneg hq (abs_nonneg _)
  obtain ⟨C, hC, hCb⟩ := (charge_interpolation).2 m t ht (m + 1) (Nat.lt_succ_self m) d hd
  refine ⟨C, hC, fun L hL u => le_trans ?_ (hCb L hL u)⟩
  have hsub : P.support ⊆ Finset.range (m + 1) := fun j hj => Finset.mem_range.2 (hk j hj)
  have h1 : |polyCharge P L u| ≤ ∑ j ∈ P.support, |P j| * periodCharge j L u.val.toFun := by
    unfold polyCharge
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [abs_mul, abs_of_nonneg (NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL.le _)]
  have h2 : ∑ j ∈ P.support, |P j| * periodCharge j L u.val.toFun =
      ∑ j : Fin (m + 1), |P j.val| * periodCharge j.val L u.val.toFun := by
    rw [Finset.sum_subset hsub fun j _ hj => by
      rw [Finsupp.notMem_support_iff.1 hj, abs_zero, zero_mul]]
    exact (Fin.sum_univ_eq_sum_range (fun j => |P j| * periodCharge j L u.val.toFun) (m + 1)).symm
  calc q * |polyCharge P L u| ≤ q * ∑ j : Fin (m + 1), |P j.val| * periodCharge j.val L u.val.toFun := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hq
    _ = ∑ j : Fin (m + 1), t j * periodCharge j.val L u.val.toFun := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [t]; ring

end NlsGge.Signed.Periodic.FiniteTiltsFP05
