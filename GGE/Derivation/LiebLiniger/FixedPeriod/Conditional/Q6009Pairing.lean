import LiebLiniger.FixedPeriod.Conditional.TraceBNorm

/-! Bounded trace pairing on the quotient trace-class space, with an explicit
summable basis diagonal. This support module supplies the Bochner pairing used
in source lines 1196-1201; it assumes no mathematical provider contract. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem weight_bound (A : H →L[ℂ] H) (a : LLFPB6_Atom H) :
    ‖inner ℂ (a.2 : H) (A (a.1 : H))‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖(a.2 : H)‖ * ‖A (a.1 : H)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖A‖ * 1) := mul_le_mul a.2.2
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left a.1.2 (norm_nonneg _)))
      (norm_nonneg _) zero_le_one
    _ = ‖A‖ := by ring

private theorem coeff_summable (A : H →L[ℂ] H) (c : LLFPB6_Coefficients H) :
    Summable (fun a : LLFPB6_Atom H => c a * inner ℂ (a.2 : H) (A (a.1 : H))) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_)
    ((LLFPCond_aux_TB_hasSum_norm c).summable.mul_right ‖A‖)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (weight_bound A a) (norm_nonneg _)

private def coeffPairLinear (A : H →L[ℂ] H) : LLFPB6_Coefficients H →ₗ[ℂ] ℂ where
  toFun c := ∑' a : LLFPB6_Atom H, c a * inner ℂ (a.2 : H) (A (a.1 : H))
  map_add' c d := by
    rw [← (coeff_summable A c).tsum_add (coeff_summable A d)]
    apply tsum_congr
    intro a
    simp only [lp.coeFn_add, Pi.add_apply, add_mul]
  map_smul' z c := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro a
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem coeffPair_bound (A : H →L[ℂ] H) (c : LLFPB6_Coefficients H) :
    ‖coeffPairLinear A c‖ ≤ ‖A‖ * ‖c‖ := by
  calc
    _ ≤ ∑' a : LLFPB6_Atom H, ‖c a * inner ℂ (a.2 : H) (A (a.1 : H))‖ :=
      norm_tsum_le_tsum_norm (coeff_summable A c).norm
    _ ≤ ∑' a : LLFPB6_Atom H, ‖c a‖ * ‖A‖ := by
      apply Summable.tsum_le_tsum _ (coeff_summable A c).norm
        ((LLFPCond_aux_TB_hasSum_norm c).summable.mul_right ‖A‖)
      intro a
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (weight_bound A a) (norm_nonneg _)
    _ = ‖A‖ * ‖c‖ := by rw [tsum_mul_right, (LLFPCond_aux_TB_hasSum_norm c).tsum_eq, mul_comm]

private def coeffPair (A : H →L[ℂ] H) : LLFPB6_Coefficients H →L[ℂ] ℂ :=
  (coeffPairLinear A).mkContinuous ‖A‖ (coeffPair_bound A)

/-- The diagonal of `A σ(c)` is absolutely summable, for every bounded `A`. -/
theorem LLFPQ6009_coeff_diagonal_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (c : LLFPB6_Coefficients H) :
    HasSum (fun i => inner ℂ (b i) (A (LLFPB6_synthesis c (b i)))) (coeffPair A c) := by
  let r : ℝ := max ‖A‖ 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let D : H →L[ℂ] H := (r⁻¹ : ℝ) • A
  have hD : ∀ x : H, ‖D x‖ ≤ ‖x‖ := by
    intro x
    change ‖(r⁻¹ : ℝ) • A x‖ ≤ ‖x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ r⁻¹ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (inv_nonneg.mpr hr.le)
      _ ≤ r⁻¹ * (r * ‖x‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (inv_nonneg.mpr hr.le)
      _ = ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hAD : ∀ x, (r : ℂ) • D x = A x := by
    intro x
    change (r : ℂ) • ((r⁻¹ : ℝ) • A x) = A x
    rw [← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  have h := (LLFPB6_contracted_diagonal_hasSum b D hD c).mul_left (r : ℂ)
  convert h using 1
  · ext i
    rw [← inner_smul_right, hAD]
  · change (∑' a : LLFPB6_Atom H, c a * inner ℂ (a.2 : H) (A (a.1 : H))) = _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro a
    rw [← hAD (a.1 : H), inner_smul_right]
    ring

private theorem coeffPair_ker (A : H →L[ℂ] H) (c : LLFPB6_Coefficients H)
    (hc : c ∈ LinearMap.ker (LLFPB6_synthesis (H := H)).toLinearMap) : coeffPair A c = 0 := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  have h := LLFPQ6009_coeff_diagonal_hasSum b A c
  have hz : LLFPB6_synthesis c = 0 := hc
  simp only [hz, zero_apply, map_zero, inner_zero_right] at h
  exact h.unique hasSum_zero

/-- `T ↦ Tr(A J(T))` as a continuous complex linear functional. -/
def LLFPQ6009_tracePair (A : H →L[ℂ] H) : LLFPB6_TraceClass H →L[ℂ] ℂ :=
  (LinearMap.ker (LLFPB6_synthesis (H := H)).toLinearMap).liftQL (coeffPair A)
    (fun c hc => coeffPair_ker A c hc)

/-- The functional is the actual summable basis trace, independently of the basis. -/
theorem LLFPQ6009_tracePair_hasSum {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (T : LLFPB6_TraceClass H) :
    HasSum (fun i => inner ℂ (b i) (A (LLFPB6_toOperator T (b i)))) (LLFPQ6009_tracePair A T) := by
  induction T using Submodule.Quotient.induction_on with | _ c => ?_
  exact LLFPQ6009_coeff_diagonal_hasSum b A c

theorem LLFPQ6009_diagonalTrace_pair {ι : Type*} (b : HilbertBasis ι ℂ H)
    (A : H →L[ℂ] H) (T : LLFPB6_TraceClass H) :
    TraceCompression.diagonalTrace b (A ∘L LLFPB6_toOperator T) = LLFPQ6009_tracePair A T :=
  (LLFPQ6009_tracePair_hasSum b A T).tsum_eq

theorem LLFPQ6009_tracePair_rankOne (A : H →L[ℂ] H) (x y : H) :
    LLFPQ6009_tracePair A (LLFPB6_tcRankOne x y) = inner ℂ y (A x) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  have h := LLFPQ6009_tracePair_hasSum b A (LLFPB6_tcRankOne x y)
  rw [LLFPB6_tcRankOne_toOperator] at h
  apply h.unique
  convert b.hasSum_inner_mul_inner y (A x) using 1
  ext i
  simp only [InnerProductSpace.rankOne_apply, map_smul, inner_smul_right]

end LiebLiniger.FixedPeriod.Conditional
