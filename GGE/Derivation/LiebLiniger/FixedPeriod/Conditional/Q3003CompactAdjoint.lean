import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! LLFP-Q3-003 support (contract-free, generic): the adjoint of a compact operator between complex
Hilbert spaces is compact (Schauder, Hilbert-space form).  Mathlib has no such lemma at the pinned
revision.  Proof: `A A^*` is compact, and `‖A^* d‖² = Re ⟪d, A A^* d⟫ ≤ ‖d‖ ‖A A^* d‖` turns a finite
`δ`-net of `A A^* (closedBall 0 1)` into a finite `ε`-net of `A^* (closedBall 0 1)`. -/
set_option autoImplicit false
noncomputable section
open Metric Set
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ3003

theorem isCompactOperator_adjoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F) (hA : IsCompactOperator A) :
    IsCompactOperator (ContinuousLinearMap.adjoint A) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (ContinuousLinearMap.adjoint A).toLinearMap (zero_lt_one : (0 : ℝ) < 1)).2 ?_
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  -- `A A^*` is compact, so the image of the unit ball is totally bounded
  have hAA : IsCompactOperator (A ∘L ContinuousLinearMap.adjoint A) :=
    hA.comp_clm (ContinuousLinearMap.adjoint A)
  have hK : TotallyBounded ((A ∘L ContinuousLinearMap.adjoint A) '' closedBall (0 : F) 1) :=
    ((isCompactOperator_iff_isCompact_closure_image_closedBall
      (A ∘L ContinuousLinearMap.adjoint A).toLinearMap (zero_lt_one : (0 : ℝ) < 1)).1
      hAA).totallyBounded.subset subset_closure
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, hts, htfin, hcov⟩ := Metric.finite_approx_of_totallyBounded hK (ε ^ 2 / 2) (by positivity)
  have hex : ∀ y ∈ t, ∃ x ∈ closedBall (0 : F) 1, (A ∘L ContinuousLinearMap.adjoint A) x = y :=
    fun y hy => hts hy
  choose! g hg using hex
  refine ⟨(ContinuousLinearMap.adjoint A) '' (g '' t), (htfin.image g).image _, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hmem : (A ∘L ContinuousLinearMap.adjoint A) x ∈
        (A ∘L ContinuousLinearMap.adjoint A) '' closedBall (0 : F) 1 := ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hmem)
    refine Set.mem_iUnion₂.2 ⟨ContinuousLinearMap.adjoint A (g y), ⟨_, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxy ⊢
    set d : F := x - g y with hd
    have hdn : ‖d‖ ≤ 2 := by
      have h1 : ‖x‖ ≤ 1 := by simpa using hx
      have h2 : ‖g y‖ ≤ 1 := by simpa using (hg y hy).1
      calc ‖d‖ ≤ ‖x‖ + ‖g y‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hAAd : ‖A (ContinuousLinearMap.adjoint A d)‖ < ε ^ 2 / 2 := by
      have : A (ContinuousLinearMap.adjoint A d) =
          (A ∘L ContinuousLinearMap.adjoint A) x - y := by
        rw [← (hg y hy).2]
        simp [hd]
      rw [this]; exact hxy
    have hsq : ‖ContinuousLinearMap.adjoint A d‖ ^ 2 < ε ^ 2 := by
      have h3 : ‖ContinuousLinearMap.adjoint A d‖ ^ 2 =
          RCLike.re (inner ℂ d (A (ContinuousLinearMap.adjoint A d))) := by
        rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
        simp [pow_two]
      rw [h3]
      calc RCLike.re (inner ℂ d (A (ContinuousLinearMap.adjoint A d)))
          ≤ ‖inner ℂ d (A (ContinuousLinearMap.adjoint A d))‖ := RCLike.re_le_norm _
        _ ≤ ‖d‖ * ‖A (ContinuousLinearMap.adjoint A d)‖ := norm_inner_le_norm _ _
        _ ≤ 2 * ‖A (ContinuousLinearMap.adjoint A d)‖ :=
          mul_le_mul_of_nonneg_right hdn (norm_nonneg _)
        _ < ε ^ 2 := by linarith
    have hfin : ContinuousLinearMap.adjoint A x - ContinuousLinearMap.adjoint A (g y) =
        ContinuousLinearMap.adjoint A d := by rw [hd, map_sub]
    have h4 := lt_of_pow_lt_pow_left₀ 2 hε.le hsq
    rw [← hfin] at h4
    exact h4

end LLFPQ3003

end LiebLiniger.FixedPeriod.Quantum
end
