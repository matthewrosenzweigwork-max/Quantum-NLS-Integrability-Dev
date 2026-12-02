import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-! Scalar factorial majorants for the fixed-period transfer series (Q1-006).
The original denominator is retained; the exponential series is only a comparison.
-/

noncomputable section
open Filter
open scoped Topology

namespace LiebLiniger.FixedPeriod.Quantum

/-- The literal polynomial-weighted factorial bound in Q1-006. -/
def factorialTransferBound (d : ℕ) (c : ℝ) (r : ℕ) : ℝ :=
  (1 + (r : ℝ)) ^ d * c ^ r / Real.sqrt ((2 * r).factorial : ℝ)

/-- The tail starts at `N`, with no alteration of the factorial denominator. -/
def factorialTransferTail (d : ℕ) (c : ℝ) (N : ℕ) : ℝ :=
  ∑' r : ℕ, factorialTransferBound d c (r + N)

lemma one_add_natCast_le_two_pow (r : ℕ) : 1 + (r : ℝ) ≤ (2 : ℝ) ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      calc
        1 + ((r + 1 : ℕ) : ℝ) ≤ 2 * (1 + (r : ℝ)) := by
          push_cast
          linarith only [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
        _ ≤ 2 * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring

lemma factorial_le_sqrt_double_factorial (r : ℕ) :
    (r.factorial : ℝ) ≤ Real.sqrt ((2 * r).factorial : ℝ) := by
  have hn : r.factorial * r.factorial ≤ (2 * r).factorial := by
    simpa only [two_mul] using
      Nat.le_of_dvd (Nat.factorial_pos (r + r))
        (Nat.factorial_mul_factorial_dvd_factorial_add r r)
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  exact_mod_cast hn

lemma factorialTransferBound_nonneg (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (r : ℕ) :
    0 ≤ factorialTransferBound d c r := by
  unfold factorialTransferBound
  positivity

lemma factorialTransferBound_le_exp_majorant (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (r : ℕ) :
    factorialTransferBound d c r ≤ ((2 : ℝ) ^ d * c) ^ r / (r.factorial : ℝ) := by
  have hpow : (1 + (r : ℝ)) ^ d ≤ ((2 : ℝ) ^ d) ^ r := by
    calc
      (1 + (r : ℝ)) ^ d ≤ ((2 : ℝ) ^ r) ^ d :=
        pow_le_pow_left₀ (by positivity) (one_add_natCast_le_two_pow r) d
      _ = ((2 : ℝ) ^ d) ^ r := by rw [← pow_mul, Nat.mul_comm r d, pow_mul]
  have hfac : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  calc
    factorialTransferBound d c r ≤
        (1 + (r : ℝ)) ^ d * c ^ r / (r.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hfac (factorial_le_sqrt_double_factorial r)
    _ ≤ (((2 : ℝ) ^ d) ^ r * c ^ r) / (r.factorial : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (pow_nonneg hc r)) hfac.le
    _ = ((2 : ℝ) ^ d * c) ^ r / (r.factorial : ℝ) := by rw [mul_pow]

/-- Exact scalar convergence, including `c = 0` with the ordinary `0^0 = 1`. -/
theorem summable_factorial_transfer_bound (c : ℝ) (hc : 0 ≤ c) (d : ℕ) :
    Summable (fun r : ℕ =>
      (1 + (r : ℝ)) ^ d * c ^ r / Real.sqrt ((2 * r).factorial : ℝ)) := by
  exact Summable.of_nonneg_of_le (factorialTransferBound_nonneg d hc)
    (factorialTransferBound_le_exp_majorant d hc)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ d * c))

lemma factorialTransferBound_mono (d : ℕ) {c C : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C) (r : ℕ) :
    factorialTransferBound d c r ≤ factorialTransferBound d C r := by
  unfold factorialTransferBound
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hcC r) (by positivity))
    (Real.sqrt_nonneg _)

/-- The same summable majorant controls all parameters in a fixed bounded interval. -/
theorem tendstoUniformlyOn_factorial_transfer_partialSums (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    TendstoUniformlyOn
      (fun N c => ∑ r ∈ Finset.range N, factorialTransferBound d c r)
      (fun c => ∑' r : ℕ, factorialTransferBound d c r)
      atTop (Set.Icc 0 C) := by
  apply tendstoUniformlyOn_tsum_nat (summable_factorial_transfer_bound C hC d)
  intro r c hc
  rw [Real.norm_eq_abs, abs_of_nonneg (factorialTransferBound_nonneg d hc.1 r)]
  exact factorialTransferBound_mono d hc.1 hc.2 r

lemma summable_factorialTransferTail (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    Summable (fun r : ℕ => factorialTransferBound d c (r + N)) :=
  (summable_nat_add_iff N).2 (summable_factorial_transfer_bound c hc d)

/-- This identity is invoked only after actual summability has been proved. -/
lemma factorialTransferTail_eq_tsum_sub (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    factorialTransferTail d c N = (∑' r : ℕ, factorialTransferBound d c r) -
      ∑ r ∈ Finset.range N, factorialTransferBound d c r := by
  have hs := summable_factorial_transfer_bound c hc d
  apply (eq_sub_iff_add_eq).2
  exact (add_comm _ _).trans (hs.sum_add_tsum_nat_add N)

lemma factorialTransferTail_nonneg (d : ℕ) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    0 ≤ factorialTransferTail d c N :=
  tsum_nonneg (fun r => factorialTransferBound_nonneg d hc (r + N))

lemma factorialTransferTail_mono (d : ℕ) {c C : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C) (N : ℕ) :
    factorialTransferTail d c N ≤ factorialTransferTail d C N := by
  exact (summable_factorialTransferTail d hc N).tsum_le_tsum
    (fun r => factorialTransferBound_mono d hc hcC (r + N))
    (summable_factorialTransferTail d (hc.trans hcC) N)

/-- Scalar tails converge to zero as a consequence of the already proved summability. -/
theorem tendsto_factorialTransferTail (c : ℝ) (hc : 0 ≤ c) (d : ℕ) :
    Tendsto (factorialTransferTail d c) atTop (𝓝 0) := by
  have hs : Summable (factorialTransferBound d c) :=
    summable_factorial_transfer_bound c hc d
  have h := (tendsto_const_nhds :
    Tendsto (fun _ : ℕ => ∑' r : ℕ, factorialTransferBound d c r)
      atTop (𝓝 (∑' r : ℕ, factorialTransferBound d c r))).sub hs.hasSum.tendsto_sum_nat
  simpa only [sub_self, ← factorialTransferTail_eq_tsum_sub d hc] using h

/-- Tails tend to zero uniformly for every `0 ≤ c ≤ C`. -/
theorem tendstoUniformlyOn_factorialTransferTail (C : ℝ) (hC : 0 ≤ C) (d : ℕ) :
    TendstoUniformlyOn (fun N c => factorialTransferTail d c N)
      (fun _ => 0) atTop (Set.Icc 0 C) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have h := (tendsto_order.1 (tendsto_factorialTransferTail C hC d)).2 ε hε
  filter_upwards [h] with N hN c hc
  rw [dist_zero_left, Real.norm_eq_abs,
    abs_of_nonneg (factorialTransferTail_nonneg d hc.1 N)]
  exact (factorialTransferTail_mono d hc.1 hc.2 N).trans_lt hN

end LiebLiniger.FixedPeriod.Quantum
