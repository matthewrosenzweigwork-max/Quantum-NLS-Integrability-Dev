import LiebLiniger.FixedPeriod.Quantum.FiniteTensorBasis
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The actual finite-factor reduced density matrix from concrete completed-tensor coefficients. -/
noncomputable section
open scoped TensorProduct InnerProductSpace ComplexOrder lp
namespace LiebLiniger.FixedPeriod.Quantum
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Correct complex density-matrix convention: rho_ij = <c_j,c_i>. -/
def coefficientReducedMatrix (c : ι → F) : Matrix ι ι ℂ := (Matrix.gram ℂ c).transpose

@[simp] theorem coefficientReducedMatrix_apply (c : ι → F) (i j : ι) :
    coefficientReducedMatrix c i j = inner ℂ (c j) (c i) := rfl

/-- The actual coefficient density matrix is positive, without assuming positivity as an input. -/
theorem coefficientReducedMatrix_posSemidef (c : ι → F) :
    (coefficientReducedMatrix c).PosSemidef :=
  (Matrix.posSemidef_gram ℂ c).transpose

/-- Its literal finite matrix trace is the sum of actual complement coefficient squared norms. -/
theorem coefficientReducedMatrix_trace (c : ι → F) :
    Matrix.trace (coefficientReducedMatrix c) = ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hself (i : ι) : inner ℂ (c i) (c i) = (‖c i‖ : ℂ) ^ 2 := by
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (c i))
  calc
    _ = ∑ i, (‖c i‖ : ℂ) ^ 2 := by
      simp only [coefficientReducedMatrix, Matrix.trace, Matrix.diag, Matrix.transpose_apply,
        Matrix.gram_apply, hself]
    _ = ∑ i, Complex.ofRealHom (‖c i‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (map_pow Complex.ofRealHom (‖c i‖) 2).symm
    _ = _ := (map_sum Complex.ofRealHom (fun i => ‖c i‖ ^ 2) Finset.univ).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace F]

/-- Reduced matrix obtained from the proved finite-basis coefficient unitary of an actual tensor state. -/
def finiteTensorReducedMatrix (b : OrthonormalBasis ι ℂ E)
    (ψ : UniformSpace.Completion (E ⊗[ℂ] F)) : Matrix ι ι ℂ :=
  coefficientReducedMatrix (fun i => finiteTensorBasisEquiv b ψ i)

/-- Positivity is derived from actual tensor coefficients, without a partial-trace hypothesis. -/
theorem finiteTensorReducedMatrix_posSemidef (b : OrthonormalBasis ι ℂ E)
    (ψ : UniformSpace.Completion (E ⊗[ℂ] F)) : (finiteTensorReducedMatrix b ψ).PosSemidef :=
  coefficientReducedMatrix_posSemidef _

/-- The proved coefficient isometry supplies the trace identity, rather than assuming it. -/
theorem finiteTensorReducedMatrix_trace (b : OrthonormalBasis ι ℂ E)
    (ψ : UniformSpace.Completion (E ⊗[ℂ] F)) :
    Matrix.trace (finiteTensorReducedMatrix b ψ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm := lp.norm_rpow_eq_tsum
    (by norm_num : 0 < (2 : ENNReal).toReal) (finiteTensorBasisEquiv b ψ)
  have hs : ∑ i, ‖finiteTensorBasisEquiv b ψ i‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h : ‖finiteTensorBasisEquiv b ψ‖ ^ 2 =
        ∑ i, ‖finiteTensorBasisEquiv b ψ i‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] using hnorm
    rw [(finiteTensorBasisEquiv b).norm_map] at h
    exact h.symm
  rw [finiteTensorReducedMatrix, coefficientReducedMatrix_trace, hs]

/-- Every normalized actual tensor state gives a positive finite density matrix of trace one. -/
theorem finiteTensorReducedMatrix_density (b : OrthonormalBasis ι ℂ E)
    (ψ : UniformSpace.Completion (E ⊗[ℂ] F)) (hψ : ‖ψ‖ = 1) :
    (finiteTensorReducedMatrix b ψ).PosSemidef ∧ Matrix.trace (finiteTensorReducedMatrix b ψ) = 1 := by
  refine ⟨finiteTensorReducedMatrix_posSemidef b ψ, ?_⟩
  rw [finiteTensorReducedMatrix_trace, hψ]
  norm_num

end LiebLiniger.FixedPeriod.Quantum
