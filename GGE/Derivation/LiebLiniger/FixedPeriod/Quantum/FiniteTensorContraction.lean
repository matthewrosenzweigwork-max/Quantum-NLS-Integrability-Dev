import LiebLiniger.FixedPeriod.Quantum.FiniteTensorBasis

/-! Actual partial inner products on the spatial completed tensor, identified with its finite coefficients. -/
noncomputable section
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {ι E F : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The actual partial bra on a completed spatial tensor, extending <v,x> y from pure tensors. -/
def completedTensorPartialInner (v : E) :
    UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ] F :=
  ((TensorProduct.lidIsometry ℂ F).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((innerSL ℂ v).rTensor F)).fromCompletion

/-- Its pure-tensor action is the genuine Hilbert partial inner product. -/
theorem completedTensorPartialInner_tmul (v x : E) (y : F) :
    completedTensorPartialInner (F := F) v
      ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) =
      inner ℂ v x • y := by
  rw [completedTensorPartialInner, ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

/-- The proved coefficient unitary reconstructs every actual completed tensor by a finite sum. -/
theorem finiteTensorBasis_reconstruction (b : OrthonormalBasis ι ℂ E)
    (ψ : UniformSpace.Completion (E ⊗[ℂ] F)) :
    ψ = ∑ i, ((b i ⊗ₜ[ℂ] (finiteTensorBasisEquiv b ψ i) : E ⊗[ℂ] F) :
      UniformSpace.Completion (E ⊗[ℂ] F)) := by
  have h := (finiteTensorBasis_isHilbertSum b).linearIsometryEquiv_symm_apply
    (finiteTensorBasisEquiv b ψ)
  change (finiteTensorBasisEquiv b).symm (finiteTensorBasisEquiv b ψ) = _ at h
  rw [(finiteTensorBasisEquiv b).symm_apply_apply] at h
  have hinc (i : ι) (y : F) : finiteTensorBasisInclusion b i y =
      ((b i ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) := by
    rfl
  simpa only [tsum_fintype, hinc] using h

/-- Finite occupation coefficients compute the genuine tensor partial bra; no partial-trace identity is assumed. -/
theorem completedTensorPartialInner_eq_coefficients (b : OrthonormalBasis ι ℂ E)
    (v : E) (ψ : UniformSpace.Completion (E ⊗[ℂ] F)) :
    completedTensorPartialInner (F := F) v ψ =
      ∑ i, inner ℂ v (b i) • finiteTensorBasisEquiv b ψ i := by
  conv_lhs => rw [finiteTensorBasis_reconstruction b ψ]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact completedTensorPartialInner_tmul v (b i) _

end LiebLiniger.FixedPeriod.Quantum
