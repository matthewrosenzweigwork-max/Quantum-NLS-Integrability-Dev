import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_010ProductTrace

/-! Complete Q6-010 including the original task's cyclic-trace hazard.
The three checked block modules are preserved. The source product trace is
proved equal to the positive compressed trace before it is used as delta. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Whole original Q6-010, including the required actual cyclic bridge.
All traces are absolutely summable where asserted; the trace norms are the
literal extended traces of CFC absolute values, proved finite here. -/
theorem positive_traceClass_offDiagonal_blocks_exact
    (b : HilbertBasis ι ℂ H) (S P : H →L[ℂ] H)
    (hS : S.IsPositive) (htrace : IsTraceClass b S) (hP : IsStarProjection P) :
    let Q := 1 - P
    let δ := (diagonalTrace b (Q ∘L S)).re
    Summable (fun i => ‖inner ℂ (b i) ((Q ∘L S) (b i))‖) ∧
      diagonalTrace b (Q ∘L S) = diagonalTrace b (Q ∘L S ∘L Q) ∧
      (diagonalTrace b (Q ∘L S)).im = 0 ∧
      (Q ∘L S ∘L Q).IsPositive ∧
      Summable (fun i => ‖inner ℂ (b i) (S (b i))‖) ∧
      Summable (fun i => ‖inner ℂ (b i) ((Q ∘L S ∘L Q) (b i))‖) ∧
      0 ≤ δ ∧
      IsTraceClass b (Q ∘L S ∘L Q) ∧
      (traceNormENN b (Q ∘L S ∘L Q)).toReal = δ ∧
      IsTraceClass b (P ∘L S ∘L Q) ∧
      IsTraceClass b (Q ∘L S ∘L P) ∧
      (traceNormENN b (P ∘L S ∘L Q)).toReal ≤
        Real.sqrt ((diagonalTrace b S).re * δ) ∧
      (traceNormENN b (Q ∘L S ∘L P)).toReal ≤
        Real.sqrt ((diagonalTrace b S).re * δ) := by
  obtain ⟨hQSsum, hcycle, hreal, hδ0⟩ :=
    positive_traceClass_complementary_product_trace b S P hS htrace hP
  obtain ⟨hQpos, hSsum, hQsum, _, hQfinite, hQnorm, hPSQfinite, hQSPfinite,
    hPSQnorm, hQSPnorm⟩ := positive_traceClass_offDiagonal_blocks b S P hS htrace hP
  refine ⟨hQSsum, hcycle, hreal, hQpos, hSsum, hQsum, hδ0, hQfinite, ?_,
    hPSQfinite, hQSPfinite, ?_, ?_⟩
  · simpa only [hcycle] using hQnorm
  · simpa only [hcycle] using hPSQnorm
  · simpa only [hcycle] using hQSPnorm

end LiebLiniger.FixedPeriod.TraceCompression
end
