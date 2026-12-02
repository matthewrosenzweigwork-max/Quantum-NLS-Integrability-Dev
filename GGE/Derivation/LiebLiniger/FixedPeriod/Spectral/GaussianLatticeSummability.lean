import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Gaussian-lattice comparison in the source free-partition proof.
These scalar lemmas have no physical imports or assumed partition bound. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

/-- A Gaussian on the entire integer lattice is summable for every positive rate. -/
theorem gaussian_lattice_summable (K : ℝ) (hK : 0 < K) :
    Summable (fun m : ℤ => Real.exp (-K * (m : ℝ) ^ 2)) := by
  have hsq (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    cases n with
    | zero => norm_num
    | succ n => have hn := Nat.cast_nonneg (α := ℝ) n; push_cast; nlinarith only [hn]
  have hn : Summable (fun n : ℕ => Real.exp (-K * (n : ℝ) ^ 2)) :=
    Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos hK) hsq
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · simpa only [Int.cast_natCast] using hn
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hn

/-- The source quadratic lower bound funds summability of the explicit
Boltzmann ratios; all constants are fixed before the integer mode. -/
theorem quadratic_exponential_lattice_summable (w : ℝ → ℝ) (a b A ε : ℝ)
    (hb : 0 < b) (hA : 0 < A) (hε : 0 < ε)
    (hw : ∀ r : ℝ, a + b * r ^ 2 ≤ w r) :
    Summable (fun m : ℤ => Real.exp (-ε * w (A * (m : ℝ)))) := by
  let K : ℝ := ε * b * A ^ 2
  have hK : 0 < K := by dsimp [K]; positivity
  apply ((gaussian_lattice_summable K hK).mul_left (Real.exp (-ε * a))).of_nonneg_of_le
    (fun m => (Real.exp_pos _).le)
  intro m
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left (hw (A * (m : ℝ))) (neg_nonpos.mpr hε.le)
  convert h using 1
  dsimp [K]
  ring

end LiebLiniger.FixedPeriod.Spectral
