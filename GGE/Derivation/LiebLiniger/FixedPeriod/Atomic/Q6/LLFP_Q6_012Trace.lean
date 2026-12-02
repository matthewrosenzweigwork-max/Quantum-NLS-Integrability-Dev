import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012Finite
import LiebLiniger.FixedPeriod.Quantum.Q2003GenericPositiveBorn

/-! The actual diagonal trace and extended trace norm on a Hilbert space.
The trace norm is Tr sqrt(A†A), represented by the nonnegative diagonal sum;
its basis independence is proved through the existing Hilbert–Schmidt square
root identity. Rank-one test products are absolutely summable and their
traces are the original matrix coefficients, without a finite-rank assumption
on the tested operator. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology ENNReal
namespace LiebLiniger.FixedPeriod.TraceCompression

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The usual basis-diagonal trace. Every occurrence used in a proof below
has its actual summability established, rather than relying on totalization. -/
def diagonalTrace {ι : Type*} (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : ℂ :=
  ∑' i, inner ℂ (b i) (A (b i))

/-- Extended trace of the actual positive absolute value sqrt(A†A). -/
def traceNormENN {ι : Type*} (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (inner ℂ (b i) (CFC.abs A (b i))).re

/-- The defining Schatten-one finiteness condition, with the concrete
operator absolute value; it is independent of the Hilbert basis. -/
def IsTraceClass {ι : Type*} (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) : Prop :=
  traceNormENN b A ≠ ∞

theorem traceNormENN_basis_independent {ι κ : Type*}
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H) (A : H →L[ℂ] H) :
    traceNormENN b A = traceNormENN c A := by
  have hp : (CFC.abs A).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg A)
  rw [traceNormENN, traceNormENN,
    Quantum.positiveOperator_diagonal_eq_HS_sqrt b _ hp,
    Quantum.positiveOperator_diagonal_eq_HS_sqrt c _ hp]

omit [CompleteSpace H] in
/-- Literal rank-one observables are compact because they factor through
one complex coordinate. -/
theorem rankOne_isCompact (x y : H) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  have hi : IsCompactOperator (id : ℂ → ℂ) := isCompactOperator_id
  have h := (hi.comp_clm (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)
  simpa only [Function.comp_def, id_eq, InnerProductSpace.rankOne_def',
    ContinuousLinearMap.coe_comp] using h

/-- Rank-one observable testing is the matrix coefficient of the original
operator, in every Hilbert basis. -/
theorem diagonalTrace_rankOne_comp {ι : Type*}
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) (x y : H) :
    diagonalTrace b ((InnerProductSpace.rankOne ℂ x y).comp A) =
      inner ℂ y (A x) := by
  unfold diagonalTrace
  calc
    (∑' i, inner ℂ (b i) (((InnerProductSpace.rankOne ℂ x y).comp A) (b i))) =
        ∑' i, inner ℂ (A.adjoint y) (b i) * inner ℂ (b i) x := by
      apply tsum_congr
      intro i
      rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
        inner_smul_right, ← A.adjoint_inner_left]
    _ = inner ℂ (A.adjoint y) x := b.tsum_inner_mul_inner _ _
    _ = inner ℂ y (A x) := A.adjoint_inner_left _ _

theorem diagonalTrace_rankOne_comp_summable_norm {ι : Type*}
    (b : HilbertBasis ι ℂ H) (A : H →L[ℂ] H) (x y : H) :
    Summable (fun i => ‖inner ℂ (b i)
      (((InnerProductSpace.rankOne ℂ x y).comp A) (b i))‖) := by
  have h := (b.summable_inner_mul_inner (A.adjoint y) x).norm
  apply h.congr
  intro i
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply,
    inner_smul_right, ← A.adjoint_inner_left]

/-- The source's actual compact trace tests imply weak operator testing.
The implication uses only rank-one products, for which absolute trace
summability was just proved and the trace is basis independent. -/
theorem matrix_coefficients_of_compact_trace_tests {α ι : Type*}
    (b : HilbertBasis ι ℂ H) {l : Filter α}
    (A : α → H →L[ℂ] H) (T : H →L[ℂ] H)
    (h : ∀ B : H →L[ℂ] H, IsCompactOperator B →
      Tendsto (fun n => diagonalTrace b (B.comp (A n))) l
        (𝓝 (diagonalTrace b (B.comp T))))
    (x y : H) :
    Tendsto (fun n => inner ℂ x (A n y)) l (𝓝 (inner ℂ x (T y))) := by
  have hm := h (InnerProductSpace.rankOne ℂ y x) (rankOne_isCompact y x)
  simpa only [diagonalTrace_rankOne_comp] using hm

end LiebLiniger.FixedPeriod.TraceCompression
end
