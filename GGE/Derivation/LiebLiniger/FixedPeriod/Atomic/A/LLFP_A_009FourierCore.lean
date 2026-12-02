import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009SecondPartials

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Submodule Set Filter
namespace LiebLiniger.FixedPeriod.A009
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (w : ι → ℝ)

/-- Finite linear combinations of eigenmodes are a graph core for the maximal
real diagonal operator: both the vector and its image converge in Hilbert norm. -/
theorem diagonalOperator_graph_eq_closure_span :
    (diagonalOperator b w).graph =
      (span ℂ (range (fun i => (b i, (w i : ℂ) • b i)))).topologicalClosure := by
  let S := span ℂ (range (fun i => (b i, (w i : ℂ) • b i)))
  have hS : S ≤ (diagonalOperator b w).graph := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (b i, (w i : ℂ) • b i) ∈ (diagonalOperator b w).graph
    rw [← diagonalOperator_basis b w i]
    exact (diagonalOperator b w).mem_graph ⟨b i, basis_mem_diagonalDomain b w i⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨u, hu⟩ := ((diagonalOperator b w).mem_graph_iff').mp hz
    subst z
    have hs := (b.hasSum_repr (u : H)).prodMk (b.hasSum_repr (diagonalOperator b w u))
    have ht (i : ι) :
        (b.repr (u : H) i • b i, b.repr (diagonalOperator b w u) i • b i) =
          b.repr (u : H) i • (b i, (w i : ℂ) • b i) := by
      simp only [b.repr_apply_apply, diagonalOperator_coeff]
      simp only [Prod.smul_mk, smul_smul, mul_comm]
    simp_rw [ht] at hs
    refine mem_closure_of_tendsto hs (Eventually.of_forall ?_)
    intro s
    exact sum_mem (fun i _ => smul_mem S _ (subset_span (mem_range_self i)))
  · change closure (S : Set (H × H)) ⊆ _
    exact closure_minimal hS (diagonalOperator_isSelfAdjoint b w).isClosed

end LiebLiniger.FixedPeriod.A009
