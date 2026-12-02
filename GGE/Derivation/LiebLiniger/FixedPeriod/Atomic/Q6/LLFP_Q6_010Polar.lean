import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_012Trace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The contraction in the polar decomposition, constructed on the closure
of the actual operator range. This is an internal prerequisite for the whole
Q6-010 trace-norm estimate, not a node closure. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace Topology
namespace LiebLiniger.FixedPeriod.TraceCompression
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem norm_abs_apply_eq (A : H →L[ℂ] H) (x : H) :
    ‖CFC.abs A x‖ = ‖A x‖ := by
  have hp : (CFC.abs A).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.abs_nonneg A)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    hp.inner_left_eq_inner_right]
  have hs : (CFC.abs A) (CFC.abs A x) = A.adjoint (A x) :=
    congrArg (fun T : H →L[ℂ] H => T x) (CFC.abs_mul_abs A)
  rw [hs, A.adjoint_inner_right]

/-- The reverse polar contraction on the original Hilbert space. No
invertibility, closed range, finite rank, or separability is assumed. -/
theorem exists_contraction_comp_eq_abs (A : H →L[ℂ] H) :
    ∃ U : H →L[ℂ] H, (∀ x : H, ‖U x‖ ≤ ‖x‖) ∧ U ∘L A = CFC.abs A := by
  let K : Submodule ℂ H := A.toLinearMap.range.topologicalClosure
  let e : H →ₗ[ℂ] K := A.toLinearMap.codRestrict K
    (fun x => A.toLinearMap.range.le_topologicalClosure (LinearMap.mem_range_self _ x))
  have hd : DenseRange e := by
    intro x
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hx : (x : H) ∈ closure (Set.range A) := x.property
    obtain ⟨y, ⟨z, hz⟩, hy⟩ := Metric.mem_closure_iff.mp hx ε hε
    refine ⟨e z, ⟨z, rfl⟩, ?_⟩
    change dist (x : H) (A z) < ε
    simpa only [hz] using hy
  have he (x : H) : ‖CFC.abs A x‖ ≤ 1 * ‖e x‖ := by
    change ‖CFC.abs A x‖ ≤ 1 * ‖A x‖
    rw [one_mul, norm_abs_apply_eq]
  let V : K →L[ℂ] H := (CFC.abs A).toLinearMap.extendOfNorm e
  have hV (x : K) : ‖V x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using
      (LinearMap.norm_extendOfNorm_apply_le (f := (CFC.abs A).toLinearMap)
        (e := e) hd 1 he x)
  have hVe (x : H) : V (e x) = CFC.abs A x :=
    LinearMap.extendOfNorm_eq hd ⟨1, he⟩ x
  let U : H →L[ℂ] H := V ∘L K.orthogonalProjectionOnto
  refine ⟨U, ?_, ?_⟩
  · intro x
    exact (hV (K.orthogonalProjectionOnto x)).trans (K.norm_orthogonalProjectionOnto_apply_le x)
  · ext x
    change V (K.orthogonalProjectionOnto (A x)) = CFC.abs A x
    have hproj : K.orthogonalProjectionOnto (A x) = e x := by
      exact K.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
    rw [hproj, hVe]

end LiebLiniger.FixedPeriod.TraceCompression
end
