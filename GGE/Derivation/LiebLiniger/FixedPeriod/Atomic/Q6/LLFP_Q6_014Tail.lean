import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_011
import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012
import LiebLiniger.FixedPeriod.Quantum.Q6013FiniteProjectionProductWhole

/-!
A finite-partial-sum trace-pair estimate for the actual positive trace-class
operator and the complementary blocks. It holds for every contraction on the
same original complex Hilbert space. This is a prerequisite, not Q6-014 itself.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive trace-class compression-tail estimate also controls the
finite diagonal traces against an *arbitrary* contraction, without presuming
that the contraction is a fixed test or that its product trace is positive. -/
theorem positive_tail_finite_contraction_test_bound
    (b : HilbertBasis ι ℂ H) (S P U : H →L[ℂ] H)
    (hS : S.IsPositive) (htrace : IsTraceClass b S)
    (hP : IsStarProjection P) (hU : ∀ x : H, ‖U x‖ ≤ ‖x‖)
    (s : Finset ι) :
    let Q := 1 - P
    let δ := (diagonalTrace b (Q ∘L S)).re
    (∑ i ∈ s, (inner ℂ (b i) (U ((S - P ∘L S ∘L P) (b i)))).re) ≤
      δ + 2 * Real.sqrt ((diagonalTrace b S).re * δ) := by
  let Q : H →L[ℂ] H := 1 - P
  let R : H →L[ℂ] H := CFC.sqrt S
  let A : H →L[ℂ] H := P ∘L R
  let B : H →L[ℂ] H := Q ∘L R
  have hQ : IsStarProjection Q := hP.one_sub
  have hPa : P.adjoint = P := hP.isSelfAdjoint.adjoint_eq
  have hQa : Q.adjoint = Q := hQ.isSelfAdjoint.adjoint_eq
  have hRa : R.adjoint = R := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.sqrt_nonneg S)).isSelfAdjoint.adjoint_eq
  have hsquare : R ∘L R = S :=
    CFC.sqrt_mul_sqrt_self S (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS)
  have hRfinite : NlsGge.Pilot.IsComplexHilbertSchmidt R := by
    change traceNormENN b S ≠ ∞ at htrace
    unfold traceNormENN at htrace
    rw [CFC.abs_of_nonneg S (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS),
      Quantum.positiveOperator_diagonal_eq_HS_sqrt b S hS] at htrace
    exact htrace
  have hRs := NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hRfinite
  have hPnorm (x : H) : ‖P x‖ ≤ ‖x‖ :=
    (P.le_opNorm x).trans (by nlinarith [IsStarProjection.norm_le P hP, norm_nonneg x])
  have hQnorm (x : H) : ‖Q x‖ ≤ ‖x‖ :=
    (Q.le_opNorm x).trans (by nlinarith [IsStarProjection.norm_le Q hQ, norm_nonneg x])
  have hAs : Summable (fun i => ‖A (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hPnorm (R (b i))) 2) hRs
  have hBs : Summable (fun i => ‖B (b i)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hQnorm (R (b i))) 2) hRs
  have hAsum : (∑' i, ‖A (b i)‖ ^ 2) ≤ ∑' i, ‖R (b i)‖ ^ 2 :=
    hAs.tsum_le_tsum
      (fun i => pow_le_pow_left₀ (norm_nonneg _) (hPnorm (R (b i))) 2) hRs
  have hAB : A ∘L B.adjoint = P ∘L S ∘L Q := by
    simp only [A, B, ContinuousLinearMap.adjoint_comp, hRa, hQa]
    rw [ContinuousLinearMap.comp_assoc P R,
      ← ContinuousLinearMap.comp_assoc R R Q, hsquare]
  have hBA : B ∘L A.adjoint = Q ∘L S ∘L P := by
    simp only [A, B, ContinuousLinearMap.adjoint_comp, hRa, hPa]
    rw [ContinuousLinearMap.comp_assoc Q R,
      ← ContinuousLinearMap.comp_assoc R R P, hsquare]
  have hBB : B ∘L B.adjoint = Q ∘L S ∘L Q := by
    simp only [B, ContinuousLinearMap.adjoint_comp, hRa, hQa]
    rw [ContinuousLinearMap.comp_assoc Q R,
      ← ContinuousLinearMap.comp_assoc R R Q, hsquare]
  have hRR : R ∘L R.adjoint = S := by rw [hRa, hsquare]
  obtain ⟨_, _, hBtrace, _⟩ := gram_trace_eq_column_sum b B hBs
  rw [hBB] at hBtrace
  obtain ⟨_, _, hStrace, _⟩ := gram_trace_eq_column_sum b R hRs
  rw [hRR] at hStrace
  have hδ : (diagonalTrace b (Q ∘L S)).re = ∑' i, ‖B (b i)‖ ^ 2 := by
    have hc := (positive_traceClass_complementary_product_trace b S P hS htrace hP).2.1
    rw [hc, hBtrace, Complex.ofReal_re]
  have hτ : (diagonalTrace b S).re = ∑' i, ‖R (b i)‖ ^ 2 := by
    rw [hStrace, Complex.ofReal_re]
  have hdecomp : S - P ∘L S ∘L P =
      (P ∘L S ∘L Q) + (Q ∘L S ∘L P) + (Q ∘L S ∘L Q) := by
    change S - P * S * P = P * S * (1 - P) +
      (1 - P) * S * P + (1 - P) * S * (1 - P)
    noncomm_ring
  have hab := finite_contraction_comp_adjoint_re_le b U A B hU hAs hBs s
  have hba := finite_contraction_comp_adjoint_re_le b U B A hU hBs hAs s
  have hbb := finite_contraction_comp_adjoint_re_le b U B B hU hBs hBs s
  rw [mul_comm (∑' i, ‖B (b i)‖ ^ 2)] at hba
  have hb0 : 0 ≤ ∑' i, ‖B (b i)‖ ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  rw [← pow_two, Real.sqrt_sq hb0] at hbb
  have hroot : Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) *
      (∑' i, ‖B (b i)‖ ^ 2)) ≤
      Real.sqrt ((diagonalTrace b S).re *
        (diagonalTrace b (Q ∘L S)).re) := by
    rw [hτ, hδ]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAsum hb0)
  have hexpand (i : ι) :
      (inner ℂ (b i) (U ((S - P ∘L S ∘L P) (b i)))).re =
      (inner ℂ (b i) ((U ∘L A ∘L B.adjoint) (b i))).re +
      (inner ℂ (b i) ((U ∘L B ∘L A.adjoint) (b i))).re +
      (inner ℂ (b i) ((U ∘L B ∘L B.adjoint) (b i))).re := by
    rw [hdecomp, ← hAB, ← hBA, ← hBB]
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      map_add, inner_add_right, Complex.add_re]
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

end LiebLiniger.FixedPeriod.TraceCompression
end
