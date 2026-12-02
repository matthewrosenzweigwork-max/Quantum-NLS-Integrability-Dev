import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic

/-! Finite-dimensional trace norm and matrix-entry convergence. The quantity
is the literal trace of sqrt(A†A), not the operator norm or an assigned
seminorm. All estimates include the zero-dimensional space. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators InnerProductSpace Topology
namespace LiebLiniger.FixedPeriod.TraceCompression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- The standard finite-dimensional trace norm, using the positive operator
absolute value obtained from the continuous functional calculus. -/
def finiteTraceNorm [FiniteDimensional ℂ E] (A : E →L[ℂ] E) : ℝ :=
  ‖(CFC.abs A).toLinearMap.trace ℂ E‖

theorem finiteTraceNorm_nonneg [FiniteDimensional ℂ E] (A : E →L[ℂ] E) : 0 ≤ finiteTraceNorm A :=
  norm_nonneg _

/-- The standard dimension times operator-norm bound for the trace norm. -/
theorem finiteTraceNorm_le [FiniteDimensional ℂ E] (A : E →L[ℂ] E) :
    finiteTraceNorm A ≤ (Module.finrank ℂ E : ℝ) * ‖A‖ := by
  classical
  let b := stdOrthonormalBasis ℂ E
  unfold finiteTraceNorm
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    ‖∑ i, inner ℂ (b i) (CFC.abs A (b i))‖ ≤
        ∑ i, ‖inner ℂ (b i) (CFC.abs A (b i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ‖b i‖ * ‖CFC.abs A (b i)‖ := norm_inner_le_norm _ _
        _ ≤ ‖b i‖ * (‖CFC.abs A‖ * ‖b i‖) :=
          mul_le_mul_of_nonneg_left ((CFC.abs A).le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ := by rw [b.norm_eq_one, one_mul, mul_one, CFC.norm_abs]
    _ = _ := by simp

omit [CompleteSpace E] in
/-- Exact matrix-unit expansion of a bounded map on a finite Hilbert space. -/
theorem finite_operator_eq_matrix_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ E) (A : E →L[ℂ] E) :
    A = ∑ i, ∑ j, inner ℂ (b i) (A (b j)) •
      InnerProductSpace.rankOne ℂ (b i) (b j) := by
  classical
  ext x
  simp only [sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul]
  rw [Finset.sum_comm]
  calc
    A x = ∑ j, inner ℂ (b j) x • A (b j) := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      simp only [map_smul]
    _ = ∑ j, ∑ i, (inner ℂ (b i) (A (b j)) * inner ℂ (b j) x) • b i := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, mul_comm]

omit [CompleteSpace E] in
/-- On a fixed finite-dimensional space, entrywise convergence implies
operator-norm convergence. No uniform bound on the original infinite
operators is needed. -/
theorem finite_operator_tendsto_of_entries {α ι : Type*} [Fintype ι]
    {l : Filter α} (b : OrthonormalBasis ι ℂ E)
    (A : α → E →L[ℂ] E) (T : E →L[ℂ] E)
    (h : ∀ i j, Tendsto (fun n => inner ℂ (b i) (A n (b j))) l
      (𝓝 (inner ℂ (b i) (T (b j))))) :
    Tendsto A l (𝓝 T) := by
  classical
  have hs : Tendsto
      (fun n => ∑ i, ∑ j, inner ℂ (b i) (A n (b j)) •
        InnerProductSpace.rankOne ℂ (b i) (b j)) l
      (𝓝 (∑ i, ∑ j, inner ℂ (b i) (T (b j)) •
        InnerProductSpace.rankOne ℂ (b i) (b j))) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact (h i j).smul tendsto_const_nhds
  simpa only [← finite_operator_eq_matrix_sum] using hs

/-- Actual finite-dimensional trace-norm convergence, obtained from the
literal CFC absolute value and finite-dimensional trace. -/
theorem finiteTraceNorm_tendsto_of_entries [FiniteDimensional ℂ E]
    {α ι : Type*} [Fintype ι]
    {l : Filter α} (b : OrthonormalBasis ι ℂ E)
    (A : α → E →L[ℂ] E) (T : E →L[ℂ] E)
    (h : ∀ i j, Tendsto (fun n => inner ℂ (b i) (A n (b j))) l
      (𝓝 (inner ℂ (b i) (T (b j))))) :
    Tendsto (fun n => finiteTraceNorm (A n - T)) l (𝓝 0) := by
  have hn : Tendsto (fun n => ‖A n - T‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((finite_operator_tendsto_of_entries b A T h).sub
        (tendsto_const_nhds : Tendsto (fun _ : α => T) l (𝓝 T))).norm
  have hm : Tendsto (fun n => (Module.finrank ℂ E : ℝ) * ‖A n - T‖) l (𝓝 0) := by
    simpa only [mul_zero] using hn.const_mul (Module.finrank ℂ E : ℝ)
  exact squeeze_zero (fun n => finiteTraceNorm_nonneg (A n - T))
    (fun n => finiteTraceNorm_le (A n - T)) hm

end LiebLiniger.FixedPeriod.TraceCompression
end
