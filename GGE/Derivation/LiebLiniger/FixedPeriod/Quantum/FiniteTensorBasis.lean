import LiebLiniger.FixedPeriod.Quantum.CompletedTensorDensity
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Actual finite-mode coefficient decomposition of the completed spatial tensor factor. -/
noncomputable section
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Insert the actual i-th finite orthonormal mode and keep the complement vector. -/
def finiteTensorBasisInclusion (b : OrthonormalBasis ι ℂ E) (i : ι) :
    F →ₗᵢ[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) := by
  let L : F →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) :=
    (UniformSpace.Completion.toComplL : (E ⊗[ℂ] F) →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F)).comp
      (TensorProduct.mkL ℂ E F (b i))
  apply L.toLinearMap.isometryOfInner
  intro x y
  change inner ℂ ((b i ⊗ₜ[ℂ] x : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F))
    ((b i ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) = inner ℂ x y
  rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul,
    inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  norm_num

/-- Orthogonality comes from the actual finite basis, rather than an assumed coefficient formula. -/
theorem finiteTensorBasisInclusion_orthogonal (b : OrthonormalBasis ι ℂ E) :
    OrthogonalFamily ℂ (fun _ : ι => F) (finiteTensorBasisInclusion b) := by
  intro i j hij x y
  change inner ℂ ((b i ⊗ₜ[ℂ] x : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F))
    ((b j ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) = 0
  rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul,
    b.orthonormal.inner_eq_zero hij, zero_mul]

/-- Completeness is derived from actual tensor totality and the finite basis span theorem. -/
theorem finiteTensorBasis_isHilbertSum (b : OrthonormalBasis ι ℂ E) :
    IsHilbertSum ℂ (fun _ : ι => F) (finiteTensorBasisInclusion b) := by
  have hE : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ := by
    have he : Submodule.span ℂ (Set.range b) = ⊤ := b.toBasis.span_eq
    rw [he]
    exact eq_top_iff.mpr (Submodule.le_topologicalClosure ⊤)
  have hF : (Submodule.span ℂ (Set.univ : Set F)).topologicalClosure = ⊤ := by
    rw [Submodule.span_univ]
    exact eq_top_iff.mpr (Submodule.le_topologicalClosure ⊤)
  have htensor := completedTensor_dense_span (Set.range b) (Set.univ : Set F) hE hF
  have hle : Submodule.span ℂ
      {z : UniformSpace.Completion (E ⊗[ℂ] F) | ∃ a ∈ Set.range b, ∃ y ∈ (Set.univ : Set F),
        ((a ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) = z} ≤
      ⨆ i : ι, (finiteTensorBasisInclusion b i).toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro z ⟨a, ⟨i, rfl⟩, y, hy, rfl⟩
    apply (le_iSup (fun i : ι => (finiteTensorBasisInclusion b i).toLinearMap.range) i)
    exact ⟨y, rfl⟩
  have hclosure := Submodule.topologicalClosure_mono hle
  rw [htensor] at hclosure
  exact IsHilbertSum.mk (finiteTensorBasisInclusion_orthogonal b) hclosure

/-- Genuine finite-mode coefficient isometry of a completed tensor; no trace or Parseval premise is supplied. -/
def finiteTensorBasisEquiv (b : OrthonormalBasis ι ℂ E) :
    UniformSpace.Completion (E ⊗[ℂ] F) ≃ₗᵢ[ℂ] lp (fun _ : ι => F) 2 :=
  (finiteTensorBasis_isHilbertSum b).linearIsometryEquiv

/-- The inverse coefficient map reconstructs each actual mode tensor with its literal basis vector. -/
theorem finiteTensorBasisEquiv_symm_single [DecidableEq ι] (b : OrthonormalBasis ι ℂ E) (i : ι) (y : F) :
    (finiteTensorBasisEquiv b).symm (lp.single 2 i y) =
      ((b i ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) := by
  change (finiteTensorBasis_isHilbertSum (F := F) b).linearIsometryEquiv.symm
    (lp.single 2 i y) = finiteTensorBasisInclusion b i y
  exact (finiteTensorBasis_isHilbertSum (F := F) b).linearIsometryEquiv_symm_apply_single (i := i) y

end LiebLiniger.FixedPeriod.Quantum
