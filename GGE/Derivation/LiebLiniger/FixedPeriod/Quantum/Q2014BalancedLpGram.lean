import LiebLiniger.FixedPeriod.Quantum.FixedNReducedMatrix

/-! Same- and different-index inner products of the actual Hilbert direct-sum
single vectors used by the balanced fixed-N physical occupation consumer.
These are proved from the Hilbert-sum inner product, without state or matrix
hypotheses. -/
noncomputable section
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- The same count sector retains its actual complement inner product. -/
theorem q2014LpSingleInnerSame {ι : Type} [DecidableEq ι]
    (F : ι → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (i : ι) (x y : F i) :
    inner ℂ (lp.single (E := F) 2 i x) (lp.single (E := F) 2 i y) = inner ℂ x y := by
  rw [lp.inner_single_left, lp.single_apply_self]

/-- Distinct count sectors are orthogonal in the actual Hilbert direct sum. -/
theorem q2014LpSingleInnerNe {ι : Type} [DecidableEq ι]
    (F : ι → Type) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    (i j : ι) (x : F i) (y : F j) (h : i ≠ j) :
    inner ℂ (lp.single (E := F) 2 i x) (lp.single (E := F) 2 j y) = 0 := by
  rw [lp.inner_single_left, lp.single_apply_ne 2 j y h, inner_zero_right]

end LiebLiniger.FixedPeriod.Quantum
end
