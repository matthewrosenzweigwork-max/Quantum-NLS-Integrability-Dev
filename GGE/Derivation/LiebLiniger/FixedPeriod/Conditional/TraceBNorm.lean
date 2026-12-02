import LiebLiniger.FixedPeriod.Conditional.TraceBNormPolar

/-!
# TRACEB-NORM: the quotient (nuclear) norm equals the repository's CFC trace norm

SUPPORT-ONLY.  No node credit; nothing here closes an original node.

For every Hilbert basis `b` of `H` and every `T : LLFPB6_TraceClass H` (quotient norm of `ℓ¹ ⧸ ker σ`),
the operator image `J T = LLFPB6_toOperator T` satisfies

* `IsTraceClass b (J T)`,
* `traceNormENN b (J T) = ofReal ‖T‖` and `traceNorm b (J T) = ‖T‖`;

the range of `J` is exactly `{A | IsTraceClass b A}` (every operator with finite CFC trace norm is
`J S`, `S` unique by injectivity), `J` is norm preserving for `traceNorm` of differences, convergence
in the quotient norm is equivalent to convergence in `traceNorm` of the images, and the descended
trace `LLFPB6_trace` agrees with the repository's `diagonalTrace b (J T)`.

Inequality `≤` is `TraceBNormNuclear` (polar contraction + contracted basis diagonal), inequality
`≥` is `TraceBNormPolar` (polar contraction + CFC square-root column expansion).
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- TRACEB-NORM, headline: nuclear (quotient) norm = CFC trace norm, for every Hilbert basis. -/
theorem LLFPB6_traceNorm_toOperator {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : LLFPB6_TraceClass H) :
    TraceCompression.IsTraceClass b (LLFPB6_toOperator T) ∧
      TraceCompression.traceNorm b (LLFPB6_toOperator T) = ‖T‖ :=
  ⟨LLFPB6_toOperator_isTraceClass b T,
    le_antisymm (LLFPB6_traceNorm_toOperator_le b T) (LLFPB6_norm_le_traceNorm_toOperator b T)⟩

/-- Extended form: `Tr |J T| = ofReal ‖T‖`. -/
theorem LLFPB6_traceNormENN_toOperator {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : LLFPB6_TraceClass H) :
    TraceCompression.traceNormENN b (LLFPB6_toOperator T) = ENNReal.ofReal ‖T‖ := by
  have h := LLFPB6_traceNorm_toOperator b T
  rw [← h.2]
  exact (ENNReal.ofReal_toReal h.1).symm

/-- Rank-one operators: `Tr |x⟩⟨y|` absolute value is `‖x‖ ‖y‖` in every Hilbert basis (consistent with
the accepted `rankOne_self_trace`; here for distinct vectors `x`, `y`). -/
theorem LLFPB6_traceNorm_rankOne {ι : Type*} (b : HilbertBasis ι ℂ H) (x y : H) :
    TraceCompression.IsTraceClass b (InnerProductSpace.rankOne ℂ x y) ∧
      TraceCompression.traceNorm b (InnerProductSpace.rankOne ℂ x y) = ‖x‖ * ‖y‖ := by
  have h := LLFPB6_traceNorm_toOperator b (LLFPB6_tcRankOne x y)
  rw [LLFPB6_tcRankOne_toOperator, LLFPB6_tcRankOne_norm] at h
  exact h

/-- Characterisation of the range of `J`: exactly the operators with finite CFC trace norm. -/
theorem LLFPB6_range_toOperator_eq {ι : Type*} (b : HilbertBasis ι ℂ H) :
    Set.range (LLFPB6_toOperator : LLFPB6_TraceClass H →L[ℂ] (H →L[ℂ] H)) =
      {A | TraceCompression.IsTraceClass b A} := by
  ext A
  constructor
  · rintro ⟨T, rfl⟩
    exact LLFPB6_toOperator_isTraceClass b T
  · intro hA
    obtain ⟨S, hS, -⟩ := LLFPB6_exists_preimage_of_isTraceClass b A hA
    exact ⟨S, hS⟩

/-- `J` is an isometry from the quotient norm to the CFC trace norm of differences. -/
theorem LLFPB6_traceNorm_sub_toOperator {ι : Type*} (b : HilbertBasis ι ℂ H)
    (S T : LLFPB6_TraceClass H) :
    TraceCompression.traceNorm b (LLFPB6_toOperator S - LLFPB6_toOperator T) = ‖S - T‖ := by
  rw [← map_sub]
  exact (LLFPB6_traceNorm_toOperator b (S - T)).2

/-- Distance form of the isometry. -/
theorem LLFPB6_dist_eq_traceNorm_sub {ι : Type*} (b : HilbertBasis ι ℂ H)
    (S T : LLFPB6_TraceClass H) :
    dist S T = TraceCompression.traceNorm b (LLFPB6_toOperator S - LLFPB6_toOperator T) := by
  rw [LLFPB6_traceNorm_sub_toOperator, dist_eq_norm]

/-- Convergence in the quotient norm iff convergence of the images in the CFC trace norm. -/
theorem LLFPB6_tendsto_iff_traceNorm {α ι : Type*} (b : HilbertBasis ι ℂ H) {l : Filter α}
    (f : α → LLFPB6_TraceClass H) (T : LLFPB6_TraceClass H) :
    Tendsto f l (𝓝 T) ↔
      Tendsto (fun n => TraceCompression.traceNorm b
        (LLFPB6_toOperator (f n) - LLFPB6_toOperator T)) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [LLFPB6_traceNorm_sub_toOperator]

/-- Same, for a sequence of operators presented as images of `f n` and a limit presented as `J T`. -/
theorem LLFPB6_tendsto_iff_traceNorm_of_eq {α ι : Type*} (b : HilbertBasis ι ℂ H) {l : Filter α}
    (f : α → LLFPB6_TraceClass H) (T : LLFPB6_TraceClass H)
    (A : α → H →L[ℂ] H) (A₀ : H →L[ℂ] H)
    (hf : ∀ n, LLFPB6_toOperator (f n) = A n) (hT : LLFPB6_toOperator T = A₀) :
    Tendsto f l (𝓝 T) ↔
      Tendsto (fun n => TraceCompression.traceNorm b (A n - A₀)) l (𝓝 0) := by
  rw [LLFPB6_tendsto_iff_traceNorm b f T]
  simp_rw [hf, hT]

/-- Converse direction without presented preimages: if the operators `A n` and `A₀` have finite CFC
trace norm and `traceNorm b (A n - A₀) → 0`, then there are (unique) trace-class preimages
converging in the quotient norm. -/
theorem LLFPB6_exists_tendsto_of_traceNorm {α ι : Type*} (b : HilbertBasis ι ℂ H) {l : Filter α}
    (A : α → H →L[ℂ] H) (A₀ : H →L[ℂ] H)
    (hA : ∀ n, TraceCompression.IsTraceClass b (A n)) (hA₀ : TraceCompression.IsTraceClass b A₀)
    (h : Tendsto (fun n => TraceCompression.traceNorm b (A n - A₀)) l (𝓝 0)) :
    ∃ (f : α → LLFPB6_TraceClass H) (T : LLFPB6_TraceClass H),
      (∀ n, LLFPB6_toOperator (f n) = A n) ∧ LLFPB6_toOperator T = A₀ ∧ Tendsto f l (𝓝 T) := by
  have hr := LLFPB6_range_toOperator_eq (H := H) b
  choose f hf using fun n => (hr ▸ hA n : A n ∈ Set.range
    (LLFPB6_toOperator : LLFPB6_TraceClass H →L[ℂ] (H →L[ℂ] H)))
  obtain ⟨T, hT⟩ := (hr ▸ hA₀ : A₀ ∈ Set.range
    (LLFPB6_toOperator : LLFPB6_TraceClass H →L[ℂ] (H →L[ℂ] H)))
  exact ⟨f, T, hf, hT, (LLFPB6_tendsto_iff_traceNorm_of_eq b f T A A₀ hf hT).2 h⟩

/-- The descended trace is the repository's basis-diagonal trace of the image, for every basis. -/
theorem LLFPB6_diagonalTrace_toOperator {ι : Type*} (b : HilbertBasis ι ℂ H)
    (T : LLFPB6_TraceClass H) :
    TraceCompression.diagonalTrace b (LLFPB6_toOperator T) = LLFPB6_trace T := by
  induction T using Submodule.Quotient.induction_on with | _ c => ?_
  have h := LLFPB6_diagonal_hasSum b c
  change TraceCompression.diagonalTrace b (LLFPB6_toOperator (LLFPB6_mk c)) =
    LLFPB6_trace (LLFPB6_mk c)
  rw [LLFPB6_toOperator_mk, LLFPB6_trace_mk]
  exact h.tsum_eq

end LiebLiniger.FixedPeriod.Conditional
