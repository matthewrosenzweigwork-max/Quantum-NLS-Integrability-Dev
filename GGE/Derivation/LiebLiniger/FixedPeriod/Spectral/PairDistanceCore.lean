import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Ring

/-! The scalar S3-014 estimate isolated from the unit-interval imports. -/

namespace LiebLiniger.FixedPeriod.VariationalLimitCandidate

lemma pair_distance_shift_sub_le_core (a b c d ε : ℝ) :
    |(|a - b| + ε) - (|c - d|)| ≤ |a - c| + |b - d| + |ε| := by
  have he : (a - b) - (c - d) = (a - c) - (b - d) := by ring
  have hp : |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
    rw [he]
    exact abs_sub _ _
  calc
    |(|a - b| + ε) - (|c - d|)| = |(|a - b| - |c - d|) + ε| := by congr 1 <;> ring
    _ ≤ |(|a - b| - |c - d|)| + |ε| := abs_add_le _ _
    _ ≤ |a - c| + |b - d| + |ε| :=
      add_le_add ((abs_abs_sub_abs_le_abs_sub _ _).trans hp) (le_refl |ε|)

end LiebLiniger.FixedPeriod.VariationalLimitCandidate
