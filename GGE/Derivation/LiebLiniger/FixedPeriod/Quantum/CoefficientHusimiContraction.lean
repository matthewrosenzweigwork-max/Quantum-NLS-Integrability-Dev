import LiebLiniger.FixedPeriod.Quantum.FiniteTensorReducedMatrix
import LiebLiniger.FixedPeriod.Quantum.FiniteTensorContraction
import LiebLiniger.FixedPeriod.Quantum.HusimiMatrix

/-! Coherent matrix densities are squared norms of actual complement partial bras. -/
noncomputable section
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The reversed Gram convention agrees with the actual complement-vector contraction. -/
theorem coefficientReducedMatrix_quadratic (c : ι → F) (w : ι → ℂ) :
    (∑ i, ∑ j, coefficientReducedMatrix c i j * (w j * conj (w i))) =
      ((‖∑ i, conj (w i) • c i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  calc
    _ = inner ℂ (∑ i, conj (w i) • c i) (∑ i, conj (w i) • c i) := by
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_conj]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [coefficientReducedMatrix_apply]
      ring
    _ = _ := by
      simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, conj (w i) • c i : F))

/-- With the exact Gaussian occupation waves, the matrix density is the norm of their actual complement contraction. -/
theorem coefficientReducedMatrix_husimi_density {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α : ι → Fin d → ℕ) (c : ι → F) (z : Fin d → ℂ) :
    finiteOccupationMatrixDensity ε α (coefficientReducedMatrix c) z =
      ((‖∑ i, conj (occupationWave ε (α i) z) • c i‖ ^ 2 : ℝ) : ℂ) := by
  unfold finiteOccupationMatrixDensity
  simp_rw [occupationCrossKernel_factor ε hε]
  exact coefficientReducedMatrix_quadratic c (fun i => occupationWave ε (α i) z)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace F]

/-- Finite-mode coherent vector with specified literal occupation amplitudes. -/
def finiteBasisCoherentVector (b : OrthonormalBasis ι ℂ E) (w : ι → ℂ) : E := ∑ i, w i • b i

/-- The partial bra of the actual coherent vector is computed by the actual tensor coefficients. -/
theorem completedTensorPartialInner_coherent (b : OrthonormalBasis ι ℂ E) (w : ι → ℂ)
    (ψ : UniformSpace.Completion (E ⊗[ℂ] F)) :
    completedTensorPartialInner (F := F) (finiteBasisCoherentVector b w) ψ =
      ∑ i, conj (w i) • finiteTensorBasisEquiv b ψ i := by
  classical
  rw [completedTensorPartialInner_eq_coefficients (ι := ι) (E := E) (F := F)
    b (finiteBasisCoherentVector b w) ψ]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  unfold finiteBasisCoherentVector
  rw [sum_inner]
  simp only [inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
  simp

/-- The finite reduced matrix is characterized by the genuine coherent partial bra on spatial tensor states. -/
theorem finiteTensorReducedMatrix_husimi_density {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α : ι → Fin d → ℕ) (b : OrthonormalBasis ι ℂ E)
    (ψ : UniformSpace.Completion (E ⊗[ℂ] F)) (z : Fin d → ℂ) :
    finiteOccupationMatrixDensity ε α (finiteTensorReducedMatrix b ψ) z =
      ((‖completedTensorPartialInner (F := F)
        (finiteBasisCoherentVector b (fun i => occupationWave ε (α i) z)) ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [finiteTensorReducedMatrix, coefficientReducedMatrix_husimi_density ε hε,
    completedTensorPartialInner_coherent]

end LiebLiniger.FixedPeriod.Quantum
