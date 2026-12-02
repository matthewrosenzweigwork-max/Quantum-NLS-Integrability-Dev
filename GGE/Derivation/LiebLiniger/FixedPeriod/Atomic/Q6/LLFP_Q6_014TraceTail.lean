import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_014Estimate

/-!
The exact complementary-product trace for a finite Hilbert-basis projection
is the total positive trace minus its finite diagonal correction. No alternate
definition of trace, summability assumption, or compactness hypothesis is added.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal Classical
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positive_traceClass_finiteBasis_tail_trace
    (b : HilbertBasis ι ℂ H) (S : H →L[ℂ] H)
    (hS : S.IsPositive) (hs : IsTraceClass b S) (s : Finset ι) :
    (diagonalTrace b
      ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L S)).re =
    (diagonalTrace b S).re -
      ∑ i ∈ s, (inner ℂ (b i) (S (b i))).re := by
  let R : H →L[ℂ] H := CFC.sqrt S
  have hRfinite : NlsGge.Pilot.IsComplexHilbertSchmidt R := by
    change traceNormENN b S ≠ ∞ at hs
    unfold traceNormENN at hs
    rw [CFC.abs_of_nonneg S (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS),
      Quantum.positiveOperator_diagonal_eq_HS_sqrt b S hS] at hs
    exact hs
  have hf := (Quantum.q6013_positiveDiagonal_summable_norm b S hS hRfinite).of_norm
  have hc := Quantum.q6013_finiteProjection_correction_hasSum b b S s
  have hq : HasSum (fun i =>
      inner ℂ (b i) (((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L S) (b i)))
      (diagonalTrace b S - ∑ i ∈ s, inner ℂ (b i) (S (b i))) := by
    simpa only [diagonalTrace, ContinuousLinearMap.comp_apply,
      sub_apply, one_apply_eq_self,
      inner_sub_right] using (hf.hasSum.sub hc)
  have heq : diagonalTrace b
      ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L S) =
      diagonalTrace b S - ∑ i ∈ s, inner ℂ (b i) (S (b i)) := hq.tsum_eq
  rw [heq, Complex.sub_re, Complex.re_sum]

theorem positive_traceClass_finiteBasis_tail_nonneg
    (b : HilbertBasis ι ℂ H) (S : H →L[ℂ] H)
    (hS : S.IsPositive) (hs : IsTraceClass b S) (s : Finset ι) :
    0 ≤ (diagonalTrace b
      ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L S)).re := by
  let P : H →L[ℂ] H := Quantum.hilbertBasisFiniteProjection b s
  have hp := finiteBasisProjection_isStarProjection b s
  exact (positive_traceClass_complementary_product_trace b S P hS hs hp).2.2.2

theorem positive_traceClass_finiteBasis_tail_tendsto
    (b : HilbertBasis ι ℂ H) (S : H →L[ℂ] H)
    (hS : S.IsPositive) (hs : IsTraceClass b S) :
    Tendsto (fun s : Finset ι =>
      (diagonalTrace b
        ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L S)).re)
      atTop (𝓝 0) := by
  let R : H →L[ℂ] H := CFC.sqrt S
  have hRfinite : NlsGge.Pilot.IsComplexHilbertSchmidt R := by
    change traceNormENN b S ≠ ∞ at hs
    unfold traceNormENN at hs
    rw [CFC.abs_of_nonneg S (ContinuousLinearMap.nonneg_iff_isPositive.mpr hS),
      Quantum.positiveOperator_diagonal_eq_HS_sqrt b S hS] at hs
    exact hs
  have hf := (Quantum.q6013_positiveDiagonal_summable_norm b S hS hRfinite).of_norm
  have hsum : Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, inner ℂ (b i) (S (b i))) atTop
      (𝓝 (diagonalTrace b S)) := by
    change HasSum (fun i => inner ℂ (b i) (S (b i))) (diagonalTrace b S)
    simpa only [diagonalTrace] using hf.hasSum
  have hre : Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, (inner ℂ (b i) (S (b i))).re) atTop
      (𝓝 (diagonalTrace b S).re) := by
    simpa only [Function.comp_def, Complex.re_sum] using
      (Complex.continuous_re.tendsto (diagonalTrace b S)).comp hsum
  have ht := (tendsto_const_nhds :
      Tendsto (fun _s : Finset ι => (diagonalTrace b S).re)
        atTop (𝓝 (diagonalTrace b S).re)).sub hre
  simpa only [positive_traceClass_finiteBasis_tail_trace b S hS hs,
    sub_self] using ht

theorem positive_traceClass_finiteBasis_tail_small
    (b : HilbertBasis ι ℂ H) (S : H →L[ℂ] H)
    (hS : S.IsPositive) (hs : IsTraceClass b S)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ s : Finset ι,
      0 ≤ (diagonalTrace b
        ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L S)).re ∧
      (diagonalTrace b
        ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L S)).re < eta := by
  have hlim := positive_traceClass_finiteBasis_tail_tendsto b S hS hs
  obtain ⟨s, hsmall⟩ := ((Metric.tendsto_nhds.mp hlim) eta heta).exists
  have hnonneg := positive_traceClass_finiteBasis_tail_nonneg b S hS hs s
  refine ⟨s, hnonneg, ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hsmall

end LiebLiniger.FixedPeriod.TraceCompression
end
