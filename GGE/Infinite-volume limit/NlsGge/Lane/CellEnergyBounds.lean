import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.GlobalRecurrence

/-!
# Cell bounds for the spatial weight and a summable geometric profile (helper for MO-07)
-/
set_option autoImplicit false

open scoped ENNReal NNReal
open MeasureTheory

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Geometric profile `b_m = exp(2λ) exp(-2λ|m|)` of the cell suprema of `χ_n²`. -/
noncomputable def cellProfile (lam : ℝ) (m : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * lam) * Real.exp (-(2 * lam) * |(m : ℝ)|))

lemma chiWeight_sq_le_cellProfile {lam : ℝ} (hlam : 0 < lam) (n k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    chiWeight lam (n : ℝ) x ^ 2 ≤ Real.exp (2 * lam) * Real.exp (-(2 * lam) * |((k - n : ℤ) : ℝ)|) := by
  rw [chiWeight_sq_eq, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : |((k - n : ℤ) : ℝ)| - 1 ≤ |x - (n : ℝ)| := by
    push_cast
    have : |(k : ℝ) - n| ≤ |x - n| + 1 := by
      calc |(k : ℝ) - n| = |(x - n) - (x - k)| := by ring_nf
        _ ≤ |x - n| + |x - k| := abs_sub _ _
        _ ≤ |x - n| + 1 := by
          have : |x - (k : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
          linarith
    linarith
  have h2 : |x - (n : ℝ)| ≤ Real.sqrt (1 + (x - n) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [h1, h2]

lemma exp_two_sqrt_two_le_chiWeight_sq {lam : ℝ} (hlam : 0 < lam) (n : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    Real.exp (-(2 * lam) * Real.sqrt 2) ≤ chiWeight lam (n : ℝ) x ^ 2 := by
  rw [chiWeight_sq_eq]
  apply Real.exp_le_exp.2
  have : Real.sqrt (1 + (x - n) ^ 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
  nlinarith

lemma cellProfile_tsum_lt_top {lam : ℝ} (hlam : 0 < lam) : ∑' m : ℤ, cellProfile lam m < ⊤ := by
  set r : ℝ := Real.exp (-(2 * lam)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    have : -(2 * lam) < 0 := by linarith
    exact (Real.exp_lt_exp.2 this).trans_eq Real.exp_zero
  have hform : ∀ m : ℤ, Real.exp (2 * lam) * Real.exp (-(2 * lam) * |(m : ℝ)|) =
      Real.exp (2 * lam) * r ^ m.natAbs := by
    intro m
    rw [hr, ← Real.exp_nat_mul, Nat.cast_natAbs, Int.cast_abs]
    congr 2
    ring
  have hs : Summable fun m : ℤ => Real.exp (2 * lam) * r ^ m.natAbs := by
    refine Summable.mul_left _ ?_
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using summable_geometric_of_lt_one hr0.le hr1
    · simpa using summable_geometric_of_lt_one hr0.le hr1
  have hnn : ∀ m : ℤ, 0 ≤ Real.exp (2 * lam) * Real.exp (-(2 * lam) * |(m : ℝ)|) :=
    fun m => by positivity
  have : ∑' m : ℤ, cellProfile lam m =
      ENNReal.ofReal (∑' m : ℤ, Real.exp (2 * lam) * Real.exp (-(2 * lam) * |(m : ℝ)|)) := by
    have hs' : Summable fun m : ℤ => Real.exp (2 * lam) * Real.exp (-(2 * lam) * |(m : ℝ)|) :=
      hs.congr fun m => (hform m).symm
    rw [ENNReal.ofReal_tsum_of_nonneg hnn hs']
    rfl
  rw [this]
  exact ENNReal.ofReal_lt_top

end NlsGge.InfiniteVolume.PositiveEnergy
