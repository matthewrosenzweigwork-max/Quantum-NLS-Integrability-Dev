import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012ExtensionTrace

/-! LLFP-Q6-012, frozen source line 1207: compact trace testing implies
trace-norm convergence after any fixed finite-rank orthogonal compression.
The trace norm is the trace of the actual positive operator absolute value.
All finite-rank differences are proved trace class before their real trace
norm is used. The original trace-class premises are retained; the proof only
needs the rank-one members of the compact test family. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real trace norm on trace-class operators. Finiteness is established
separately in every use below. The preceding extended definition is primary. -/
def traceNorm {ι : Type*} (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : ℝ :=
  (traceNormENN b A).toReal

variable (K : Submodule ℂ H) [FiniteDimensional ℂ K]

theorem compression_difference_traceNormENN {ι : Type*}
    (b : HilbertBasis ι ℂ H) (A T : H →L[ℂ] H) :
    traceNormENN b
      ((K.starProjection ∘L A ∘L K.starProjection) -
       (K.starProjection ∘L T ∘L K.starProjection)) =
      ENNReal.ofReal (finiteTraceNorm (compressOperator K A - compressOperator K T)) := by
  rw [← extend_compressOperator K A, ← extend_compressOperator K T,
    ← extendOperator_sub, traceNormENN_extendOperator]

/-- Finiteness of the actual ambient trace norm for every compressed
difference, including the zero-dimensional projection. -/
theorem compression_difference_isTraceClass {ι : Type*}
    (b : HilbertBasis ι ℂ H) (A T : H →L[ℂ] H) :
    IsTraceClass b
      ((K.starProjection ∘L A ∘L K.starProjection) -
       (K.starProjection ∘L T ∘L K.starProjection)) := by
  unfold IsTraceClass
  rw [compression_difference_traceNormENN]
  exact ENNReal.ofReal_ne_top

theorem compression_difference_traceNorm {ι : Type*}
    (b : HilbertBasis ι ℂ H) (A T : H →L[ℂ] H) :
    traceNorm b
      ((K.starProjection ∘L A ∘L K.starProjection) -
       (K.starProjection ∘L T ∘L K.starProjection)) =
      finiteTraceNorm (compressOperator K A - compressOperator K T) := by
  have _hfinite := compression_difference_isTraceClass K b A T
  unfold traceNorm
  rw [compression_difference_traceNormENN,
    ENNReal.toReal_ofReal (finiteTraceNorm_nonneg _)]

/-- The complete source-facing finite-rank compression theorem.
The range of the projection is the actual finite-dimensional subspace K;
the operators in the conclusion act on the original ambient Hilbert space. -/
theorem finiteRank_compression_traceNorm_tendsto {α ι : Type*}
    (b : HilbertBasis ι ℂ H) {l : Filter α}
    (A : α → H →L[ℂ] H) (T : H →L[ℂ] H)
    (_hA : ∀ n, IsTraceClass b (A n)) (_hT : IsTraceClass b T)
    (hweak : ∀ B : H →L[ℂ] H, IsCompactOperator B →
      Tendsto (fun n => diagonalTrace b (B.comp (A n))) l
        (𝓝 (diagonalTrace b (B.comp T)))) :
    Tendsto (fun n => traceNorm b
      ((K.starProjection ∘L A n ∘L K.starProjection) -
       (K.starProjection ∘L T ∘L K.starProjection))) l (𝓝 0) := by
  let c := stdOrthonormalBasis ℂ K
  have he : ∀ i j, Tendsto
      (fun n => inner ℂ (c i) (compressOperator K (A n) (c j))) l
      (𝓝 (inner ℂ (c i) (compressOperator K T (c j)))) := by
    intro i j
    simpa only [compressOperator_inner] using
      matrix_coefficients_of_compact_trace_tests b A T hweak (c i : H) (c j : H)
  have hf := finiteTraceNorm_tendsto_of_entries c
    (fun n => compressOperator K (A n)) (compressOperator K T) he
  simpa only [compression_difference_traceNorm] using hf


/-- The same conclusion for an arbitrary given finite-rank orthogonal
projection P. Its identification with the projection onto its own range is
proved by the standard uniqueness theorem, not added as a hypothesis. -/
theorem finiteRank_orthogonalProjection_traceNorm_tendsto {α ι : Type*}
    (b : HilbertBasis ι ℂ H) {l : Filter α}
    (P : H →L[ℂ] H) (hP : IsStarProjection P) [FiniteDimensional ℂ P.range]
    (A : α → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hA : ∀ n, IsTraceClass b (A n)) (hT : IsTraceClass b T)
    (hweak : ∀ B : H →L[ℂ] H, IsCompactOperator B →
      Tendsto (fun n => diagonalTrace b (B.comp (A n))) l
        (𝓝 (diagonalTrace b (B.comp T)))) :
    Tendsto (fun n => traceNorm b ((P ∘L A n ∘L P) - (P ∘L T ∘L P)))
      l (𝓝 0) := by
  obtain ⟨hproj, heq⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  simpa only [← heq] using
    finiteRank_compression_traceNorm_tendsto P.range b A T hA hT hweak

end LiebLiniger.FixedPeriod.TraceCompression
end
