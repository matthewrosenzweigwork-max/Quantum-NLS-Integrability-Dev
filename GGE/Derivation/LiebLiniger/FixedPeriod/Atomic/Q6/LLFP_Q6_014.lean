import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_014Convergence

/-!
LLFP-Q6-014: the fixed-period source's complete positive trace-class
convergence theorem. The Hilbert space is not assumed finite dimensional.
The conclusion is convergence in the *actual ambient* Schatten-one trace norm,
defined from CFC.abs and the positive diagonal sum, not merely operator norm
or finite compression. The source's compact tests and total traces remain
the only convergence hypotheses.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal Classical
namespace LiebLiniger.FixedPeriod.TraceCompression

variable {H ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The source's compact-weak-plus-trace criterion for full Schatten-one
convergence of positive trace-class operators. There is no preliminary
uniform trace-norm, finite-rank, or tail-bound hypothesis: finiteness and
the tail estimates are obtained from positivity and the actual trace. -/
theorem positive_traceClass_tendsto_of_compact_tests_and_trace
    (b : HilbertBasis ι ℂ H) {l : Filter α}
    (A : α → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hApos : ∀ n, (A n).IsPositive) (hTpos : T.IsPositive)
    (hAtrace : ∀ n, IsTraceClass b (A n)) (hTtrace : IsTraceClass b T)
    (hweak : ∀ B : H →L[ℂ] H, IsCompactOperator B →
      Tendsto (fun n => diagonalTrace b (B.comp (A n))) l
        (𝓝 (diagonalTrace b (B.comp T))))
    (htrace : Tendsto (fun n => diagonalTrace b (A n)) l
      (𝓝 (diagonalTrace b T))) :
    Tendsto (fun n => traceNorm b (A n - T)) l (𝓝 0) := by
  let τ : ℝ := (diagonalTrace b T).re
  let δ : Finset ι → ℝ := fun s =>
    (diagonalTrace b
      ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L T)).re
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ] using
      positive_traceClass_finiteBasis_tail_tendsto b T hTpos hTtrace
  have hroot : Tendsto (fun s : Finset ι => Real.sqrt (τ * δ s)) atTop (𝓝 0) := by
    have hprod : Tendsto (fun s : Finset ι => τ * δ s)
        atTop (𝓝 (τ * 0)) :=
      (tendsto_const_nhds : Tendsto (fun _s : Finset ι => τ) atTop (𝓝 τ)).mul hδ
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (τ * 0)).comp hprod
  have hsmalllimit : Tendsto (fun s : Finset ι =>
      2 * δ s + 4 * Real.sqrt (τ * δ s)) atTop (𝓝 0) := by
    have hsum := (hδ.const_mul 2).add (hroot.const_mul 4)
    simpa only [mul_zero, add_zero] using hsum
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s, hs⟩ := ((Metric.tendsto_nhds.mp hsmalllimit) ε hε).exists
  have hδnonneg : 0 ≤ δ s := by
    exact positive_traceClass_finiteBasis_tail_nonneg b T hTpos hTtrace s
  have hlimNonneg : 0 ≤ 2 * δ s + 4 * Real.sqrt (τ * δ s) :=
    add_nonneg (mul_nonneg (by norm_num) hδnonneg)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hlimlt : 2 * δ s + 4 * Real.sqrt (τ * δ s) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hlimNonneg] using hs
  let δn : α → ℝ := fun n =>
    (diagonalTrace b
      ((1 - Quantum.hilbertBasisFiniteProjection b s) ∘L A n)).re
  let mn : α → ℝ := fun n =>
    ∑ i ∈ s, ∑ j ∈ s, ‖inner ℂ (b j) ((A n - T) (b i))‖
  have hδn : Tendsto δn l (𝓝 (δ s)) := by
    simpa only [δ, δn] using
      positive_traceClass_finiteBasis_tail_tendsto_of_trace_tests
        b A T hApos hTpos hAtrace hTtrace hweak htrace s
  have hmn : Tendsto mn l (𝓝 0) := by
    simpa only [mn] using finiteBasis_matrix_error_tendsto b A T hweak s
  have hτn : Tendsto (fun n => (diagonalTrace b (A n)).re)
      l (𝓝 τ) := by
    simpa only [τ, Function.comp_def] using
      (Complex.continuous_re.tendsto (diagonalTrace b T)).comp htrace
  have hrootn : Tendsto (fun n => Real.sqrt ((diagonalTrace b (A n)).re * δn n))
      l (𝓝 (Real.sqrt (τ * δ s))) := by
    have hprod := hτn.mul hδn
    simpa only [Function.comp_def] using
      (Real.continuous_sqrt.tendsto (τ * δ s)).comp hprod
  let bound : α → ℝ := fun n =>
    mn n +
      (δn n + 2 * Real.sqrt ((diagonalTrace b (A n)).re * δn n)) +
      (δ s + 2 * Real.sqrt (τ * δ s))
  have hbound : Tendsto bound l
      (𝓝 (2 * δ s + 4 * Real.sqrt (τ * δ s))) := by
    have h1 := hδn.add (hrootn.const_mul 2)
    have h2 : Tendsto (fun _ : α => δ s + 2 * Real.sqrt (τ * δ s))
        l (𝓝 (δ s + 2 * Real.sqrt (τ * δ s))) := tendsto_const_nhds
    have h := (hmn.add h1).add h2
    convert h using 1
    congr 1
    ring
  have hev : ∀ᶠ n in l, bound n < ε :=
    hbound.eventually (eventually_lt_nhds hlimlt)
  filter_upwards [hev] with n hn
  have hpoint : traceNorm b (A n - T) ≤ bound n := by
    simpa only [bound, mn, δn, δ, τ] using
      positive_traceClass_difference_finiteBasis_bound
        b (A n) T (hApos n) hTpos (hAtrace n) hTtrace s
  have hnonneg : 0 ≤ traceNorm b (A n - T) := ENNReal.toReal_nonneg
  have hresult := lt_of_le_of_lt hpoint hn
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] using hresult

end LiebLiniger.FixedPeriod.TraceCompression
end
