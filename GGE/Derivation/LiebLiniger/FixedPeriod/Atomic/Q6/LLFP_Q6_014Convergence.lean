import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_014TraceTail

/-!
The source's compact trace tests give convergence of every finite matrix
coefficient and, together with total trace convergence, the positive tail
trace of each fixed Hilbert-basis compression. No extra uniformity in the test
operator is presumed.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal Classical
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem finiteBasis_matrix_error_tendsto
    (b : HilbertBasis ι ℂ H) {l : Filter α}
    (A : α → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hweak : ∀ B : H →L[ℂ] H, IsCompactOperator B →
      Tendsto (fun n => diagonalTrace b (B.comp (A n))) l
        (𝓝 (diagonalTrace b (B.comp T))))
    (s : Finset ι) :
    Tendsto (fun n => ∑ i ∈ s, ∑ j ∈ s,
        ‖inner ℂ (b j) ((A n - T) (b i))‖) l (𝓝 0) := by
  have hentry (i j : ι) :
      Tendsto (fun n => ‖inner ℂ (b j) ((A n - T) (b i))‖)
        l (𝓝 0) := by
    have h := matrix_coefficients_of_compact_trace_tests b A T hweak (b j) (b i)
    have hh := h.sub_const (inner ℂ (b j) (T (b i)))
    simpa only [sub_self, norm_zero, sub_apply,
      inner_sub_right] using hh.norm
  have hsum : Tendsto (fun n => ∑ i ∈ s, ∑ j ∈ s,
        ‖inner ℂ (b j) ((A n - T) (b i))‖)
      l (𝓝 (∑ i ∈ s, ∑ j ∈ s, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact hentry i j
  simpa only [Finset.sum_const_zero] using hsum

theorem positive_traceClass_finiteBasis_tail_tendsto_of_trace_tests
    (b : HilbertBasis ι ℂ H) {l : Filter α}
    (A : α → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hApos : ∀ n, (A n).IsPositive) (hTpos : T.IsPositive)
    (hAtrace : ∀ n, IsTraceClass b (A n)) (hTtrace : IsTraceClass b T)
    (hweak : ∀ B : H →L[ℂ] H, IsCompactOperator B →
      Tendsto (fun n => diagonalTrace b (B.comp (A n))) l
        (𝓝 (diagonalTrace b (B.comp T))))
    (htrace : Tendsto (fun n => diagonalTrace b (A n)) l
      (𝓝 (diagonalTrace b T)))
    (s : Finset ι) :
    Tendsto (fun n =>
      (diagonalTrace b
        ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L A n)).re)
      l (𝓝 (diagonalTrace b
        ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L T)).re) := by
  have htraceRe : Tendsto (fun n => (diagonalTrace b (A n)).re)
      l (𝓝 (diagonalTrace b T).re) := by
    simpa only [Function.comp_def] using
      (Complex.continuous_re.tendsto (diagonalTrace b T)).comp htrace
  have hcoeff (i : ι) :
      Tendsto (fun n => (inner ℂ (b i) (A n (b i))).re)
        l (𝓝 (inner ℂ (b i) (T (b i))).re) := by
    simpa only [Function.comp_def] using
      (Complex.continuous_re.tendsto (inner ℂ (b i) (T (b i)))).comp
        (matrix_coefficients_of_compact_trace_tests b A T hweak (b i) (b i))
  have hfinite : Tendsto (fun n => ∑ i ∈ s,
      (inner ℂ (b i) (A n (b i))).re) l
      (𝓝 (∑ i ∈ s, (inner ℂ (b i) (T (b i))).re)) := by
    apply tendsto_finsetSum
    intro i _
    exact hcoeff i
  have htail := htraceRe.sub hfinite
  convert htail using 1
  · funext n
    exact positive_traceClass_finiteBasis_tail_trace b (A n) (hApos n)
      (hAtrace n) s
  · exact congrArg (fun x : ℝ => (𝓝 x))
      (positive_traceClass_finiteBasis_tail_trace b T hTpos hTtrace s)

end LiebLiniger.FixedPeriod.TraceCompression
end
