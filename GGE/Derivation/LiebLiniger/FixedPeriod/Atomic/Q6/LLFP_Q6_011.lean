import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_011Bound

/-! Whole original Q6-011: positive trace-class compression tails.
The source tail is Tr((1-P)S), on the original Hilbert space and for an
arbitrary orthogonal projection. Its equality with Tr((1-P)S(1-P)) is
proved here, together with absolute summability and actual trace-norm
finiteness of the compression error. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full source-facing compression estimate, with the original product
trace delta. There is no finite-rank or separability hypothesis. -/
theorem positive_traceClass_compression_tail
    (b : HilbertBasis ι ℂ H) (S P : H →L[ℂ] H)
    (hS : S.IsPositive) (htrace : IsTraceClass b S) (hP : IsStarProjection P) :
    let Q := 1 - P
    let δ := (diagonalTrace b (Q ∘L S)).re
    Summable (fun i => ‖inner ℂ (b i) ((Q ∘L S) (b i))‖) ∧
      diagonalTrace b (Q ∘L S) = diagonalTrace b (Q ∘L S ∘L Q) ∧
      (diagonalTrace b (Q ∘L S)).im = 0 ∧
      0 ≤ δ ∧
      IsTraceClass b (S - P ∘L S ∘L P) ∧
      (traceNormENN b (S - P ∘L S ∘L P)).toReal ≤
        δ + 2 * Real.sqrt ((diagonalTrace b S).re * δ) := by
  let Q : H →L[ℂ] H := 1 - P
  let R : H →L[ℂ] H := CFC.sqrt S
  let A : H →L[ℂ] H := P ∘L R
  let B : H →L[ℂ] H := Q ∘L R
  have hQ : IsStarProjection Q := hP.one_sub
  have hPa : P.adjoint = P := hP.isSelfAdjoint.adjoint_eq
  have hQa : Q.adjoint = Q := hQ.isSelfAdjoint.adjoint_eq
  have hR : R.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg S)
  have hRa : R.adjoint = R := hR.isSelfAdjoint.adjoint_eq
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
  obtain ⟨hQSsum, hcycle, hreal, hδnonneg⟩ :=
    positive_traceClass_complementary_product_trace b S P hS htrace hP
  obtain ⟨_, _, hBtrace, _⟩ := gram_trace_eq_column_sum b B hBs
  rw [hBB] at hBtrace
  have hδtrace : diagonalTrace b (Q ∘L S) =
      ((∑' i, ‖B (b i)‖ ^ 2 : ℝ) : ℂ) := hcycle.trans hBtrace
  obtain ⟨_, _, hStrace, _⟩ := gram_trace_eq_column_sum b R hRs
  rw [hRR] at hStrace
  have hδ : (diagonalTrace b (Q ∘L S)).re = ∑' i, ‖B (b i)‖ ^ 2 := by
    rw [hδtrace, Complex.ofReal_re]
  have hτ : (diagonalTrace b S).re = ∑' i, ‖R (b i)‖ ^ 2 := by
    rw [hStrace, Complex.ofReal_re]
  have hdecomp : S - P ∘L S ∘L P =
      (P ∘L S ∘L Q) + (Q ∘L S ∘L P) + (Q ∘L S ∘L Q) := by
    change S - P * S * P = P * S * (1 - P) +
      (1 - P) * S * P + (1 - P) * S * (1 - P)
    noncomm_ring
  have hnorm := traceNormENN_crossBlock_sum_le b A B hAs hBs
  rw [hAB, hBA, hBB, ← hdecomp] at hnorm
  have hfinal : Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2)) ≤
      Real.sqrt ((diagonalTrace b S).re * (diagonalTrace b (Q ∘L S)).re) := by
    rw [hτ, hδ]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hAsum
      (tsum_nonneg (fun _ => sq_nonneg _)))
  have hfinite : IsTraceClass b (S - P ∘L S ∘L P) :=
    ne_of_lt (lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top)
  refine ⟨hQSsum, hcycle, hreal, hδnonneg, hfinite, ?_⟩
  have hreal_bound : (traceNormENN b (S - P ∘L S ∘L P)).toReal ≤
        (∑' i, ‖B (b i)‖ ^ 2) +
          2 * Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2)) := by
      have hnonneg : 0 ≤ (∑' i, ‖B (b i)‖ ^ 2) +
          2 * Real.sqrt ((∑' i, ‖A (b i)‖ ^ 2) * (∑' i, ‖B (b i)‖ ^ 2)) :=
        add_nonneg (tsum_nonneg (fun _ => sq_nonneg _))
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      simpa only [ENNReal.toReal_ofReal hnonneg] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
  rw [hδ]
  rw [hδ] at hfinal
  linarith

end LiebLiniger.FixedPeriod.TraceCompression
end
