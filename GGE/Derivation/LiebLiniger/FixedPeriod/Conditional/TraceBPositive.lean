import LiebLiniger.FixedPeriod.Conditional.TraceBBochner
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# TRACEB (L part, step 13): a Bochner average of diagonal rank-one lifts is a positive operator

SUPPORT-ONLY.  For an integrable family `a ↦ tcRankOne (v a) (v a)` in the quotient trace-class
space, the operator image of its Bochner integral is a (symmetric, nonnegative) positive operator.
Not just the real part of the quadratic form: for every `x`, `⟪x, A x⟫ = ∫ ‖⟪v a, x⟫‖² ∈ [0, ∞)` as a
complex number, which is exactly the complex positivity criterion.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open scoped ComplexConjugate ComplexOrder

section Generic

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- TRACEB-13. -/
theorem LLFPB6_toOperator_integral_isPositive (v : α → K)
    (hint : Integrable (fun a => LLFPB6_tcRankOne (v a) (v a)) ν) :
    (LLFPB6_toOperator (∫ a, LLFPB6_tcRankOne (v a) (v a) ∂ν)).IsPositive := by
  have hJ : LLFPB6_toOperator (∫ a, LLFPB6_tcRankOne (v a) (v a) ∂ν) =
      ∫ a, InnerProductSpace.rankOne ℂ (v a) (v a) ∂ν := by
    rw [← ContinuousLinearMap.integral_comp_comm (LLFPB6_toOperator (H := K)) hint]
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun a => LLFPB6_tcRankOne_toOperator (v a) (v a)))
  have hint2 : Integrable (fun a => InnerProductSpace.rankOne ℂ (v a) (v a)) ν := by
    have := (LLFPB6_toOperator (H := K)).integrable_comp hint
    exact this.congr (Filter.Eventually.of_forall
      (fun a => LLFPB6_tcRankOne_toOperator (v a) (v a)))
  have key : ∀ x : K, inner ℂ x ((∫ a, InnerProductSpace.rankOne ℂ (v a) (v a) ∂ν) x) =
      ((∫ a, ‖inner ℂ (v a) x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    intro x
    let L₀ : (K →L[ℂ] K) →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ K x)
    have h1 : L₀ (∫ a, InnerProductSpace.rankOne ℂ (v a) (v a) ∂ν) =
        ∫ a, L₀ (InnerProductSpace.rankOne ℂ (v a) (v a)) ∂ν :=
      (ContinuousLinearMap.integral_comp_comm L₀ hint2).symm
    have h2 : ∀ a, L₀ (InnerProductSpace.rankOne ℂ (v a) (v a)) =
        ((‖inner ℂ (v a) x‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      simp only [L₀, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.apply_apply, InnerProductSpace.rankOne_apply, inner_smul_right]
      rw [← inner_conj_symm (v a) x, mul_comm, RCLike.mul_conj]
      push_cast
      rw [RCLike.norm_conj]
      rfl
    have h3 : L₀ (∫ a, InnerProductSpace.rankOne ℂ (v a) (v a) ∂ν) =
        inner ℂ x ((∫ a, InnerProductSpace.rankOne ℂ (v a) (v a) ∂ν) x) := rfl
    rw [← h3, h1, integral_congr_ae (Filter.Eventually.of_forall h2), integral_complex_ofReal]
  rw [hJ]
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hnn : 0 ≤ ∫ a, ‖inner ℂ (v a) x‖ ^ 2 ∂ν :=
    integral_nonneg (fun a => by positivity)
  have hk := key x
  have hk' : inner ℂ ((∫ a, InnerProductSpace.rankOne ℂ (v a) (v a) ∂ν) x) x =
      ((∫ a, ‖inner ℂ (v a) x‖ ^ 2 ∂ν : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hk, Complex.conj_ofReal]
  rw [hk']
  exact ⟨by simp, by simpa using hnn⟩

end Generic

end LiebLiniger.FixedPeriod.Conditional
