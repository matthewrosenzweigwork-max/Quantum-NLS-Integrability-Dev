import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# R2: summability of the G10 shell bound

For each fixed positive C, eta, c, the literal shell summand is eventually
bounded by exp(-k) and is summable. All three constants precede the eventual
threshold. No uniform threshold over the positive constants is asserted.

The eventual-comparison route uses polynomial versus exponential domination
at t = k^(1/4). The identity t^36 = k^9 and the bound
C*(k+2)^9+k <= (C*3^9+1)*k^9 give precisely the requested exponent estimate.
This is support-only mathematics; source acceptance requires independent review.
-/

open Filter
open scoped Topology

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

/-- R2b: the literal shell summand is eventually bounded by exp(-k). -/
theorem r2_shell_eventually_le_exp_neg (C eta c : ℝ)
    (hC : 0 < C) (heta : 0 < eta) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      Real.exp (C * ((k : ℝ) + 2) ^ 9 -
        eta * c * Real.exp (c * (k : ℝ) ^ ((1 : ℝ) / 4))) ≤
      Real.exp (-(k : ℝ)) := by
  let A : ℝ := C * 3 ^ 9 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hroot : Tendsto (fun k : ℕ => (k : ℝ) ^ ((1 : ℝ) / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_pow_exp_pos_mul_atTop 36 hc).comp_tendsto hroot
  have hdom := hsmall.bound (div_pos (mul_pos heta hc) hA)
  filter_upwards [hdom, eventually_ge_atTop (1 : ℕ)] with k hk hk1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hpower : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 36 = (k : ℝ) ^ 9 := by
    rw [← Real.rpow_mul_natCast hk0]
    norm_num
  have hdom' : (k : ℝ) ^ 9 ≤
      eta * c / A * Real.exp (c * (k : ℝ) ^ ((1 : ℝ) / 4)) := by
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hk0 _) _),
      abs_of_pos (Real.exp_pos _), hpower,
      abs_of_nonneg (pow_nonneg hk0 9)] using hk
  have hshift : ((k : ℝ) + 2) ^ 9 ≤ (3 * (k : ℝ)) ^ 9 := by
    gcongr
    linarith only [hk1']
  have hp8 : (1 : ℝ) ^ 8 ≤ (k : ℝ) ^ 8 := by gcongr
  norm_num at hp8
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ 9 := by
    calc
      (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
      _ ≤ (k : ℝ) * (k : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hp8 hk0
      _ = (k : ℝ) ^ 9 := by ring
  have hpoly : C * ((k : ℝ) + 2) ^ 9 + (k : ℝ) ≤ A * (k : ℝ) ^ 9 := by
    calc
      C * ((k : ℝ) + 2) ^ 9 + (k : ℝ) ≤
          C * (3 * (k : ℝ)) ^ 9 + (k : ℝ) ^ 9 :=
        add_le_add (mul_le_mul_of_nonneg_left hshift hC.le) hkpow
      _ = A * (k : ℝ) ^ 9 := by dsimp [A]; ring
  have hcancel : A * (eta * c / A *
      Real.exp (c * (k : ℝ) ^ ((1 : ℝ) / 4))) =
      eta * c * Real.exp (c * (k : ℝ) ^ ((1 : ℝ) / 4)) := by
    field_simp [ne_of_gt hA]
  have hbound : A * (k : ℝ) ^ 9 ≤
      eta * c * Real.exp (c * (k : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [← hcancel]
    exact mul_le_mul_of_nonneg_left hdom' hA.le
  exact Real.exp_le_exp.mpr (by linarith only [hpoly, hbound])

/-- R2a: the literal shell series is summable for each fixed positive triple. -/
theorem r2_shell_summable (C eta c : ℝ)
    (hC : 0 < C) (heta : 0 < eta) (hc : 0 < c) :
    Summable (fun k : ℕ =>
      Real.exp (C * ((k : ℝ) + 2) ^ 9 -
        eta * c * Real.exp (c * (k : ℝ) ^ ((1 : ℝ) / 4)))) := by
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  filter_upwards [r2_shell_eventually_le_exp_neg C eta c hC heta hc] with k hk
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hk

end LiebLiniger.FixedPeriod.Conditional.Nls004
