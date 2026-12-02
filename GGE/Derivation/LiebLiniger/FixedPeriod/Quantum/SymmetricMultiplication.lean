import LiebLiniger.FixedPeriod.Quantum.HusimiFockBridge

/-! Canonical symmetrized multiplication on genuine completed spatial tensor sectors. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Embed the completed tensor of two actual symmetric sectors into the full spatial (p+k)-particle space. -/
def symmetricSectorTensorEmbedding (p k : ℕ) :
    UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) →ₗᵢ[ℂ]
      ProductL2 μ (Fin (p + k)) :=
  (completedProductTensorEquiv μ p k).toLinearIsometry.comp
    (TensorProduct.mapIsometry (symmetricSectorInclusion μ p)
      (symmetricSectorInclusion μ k)).completion

/-- Canonical symmetrized multiplication, before the source's square-root binomial rescaling. -/
def symmetricSectorMultiplication (p k : ℕ) :
    UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) →L[ℂ]
      SymmetricSector μ (p + k) :=
  (symmetricSectorProjection μ (p + k)).comp
    (symmetricSectorTensorEmbedding μ p k).toContinuousLinearMap

/-- The multiplication is literally the normalized permutation average of the concatenated spatial kernels. -/
theorem symmetricSectorMultiplication_tmul (p k : ℕ)
    (f : SymmetricSector μ p) (g : SymmetricSector μ k) :
    (symmetricSectorMultiplication μ p k
      ((f ⊗ₜ[ℂ] g : SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) :
        UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k)) :
        ProductL2 μ (Fin (p + k))) =
      symmetrizeL2 μ (unregroupL2 μ p k
        (separatedL2 (Measure.pi fun _ : Fin p => μ)
          (Measure.pi fun _ : Fin k => μ)
          (f : ProductL2 μ (Fin p)) (g : ProductL2 μ (Fin k)))) := by
  change symmetrizeL2 μ (completedProductTensorEquiv μ p k
    ((TensorProduct.mapIsometry (symmetricSectorInclusion μ p)
      (symmetricSectorInclusion μ k)).completion _)) = _
  rw [LinearIsometry.completion_apply_coe, TensorProduct.mapIsometry_apply,
    TensorProduct.map_tmul, completedProductTensorEquiv_tmul]
  rfl

/-- This canonical map is a contraction; no isometry on mode/complement factors is assumed. -/
theorem norm_symmetricSectorMultiplication_apply_le (p k : ℕ)
    (x : UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k)) :
    ‖symmetricSectorMultiplication μ p k x‖ ≤ ‖x‖ := by
  change ‖symmetricSectorProjection μ (p + k) (symmetricSectorTensorEmbedding μ p k x)‖ ≤ ‖x‖
  exact (norm_symmetricSectorProjection_apply_le μ (p + k) _).trans_eq
    ((symmetricSectorTensorEmbedding μ p k).norm_map x)

/-- Concatenating two pure blocks of the same vector has the exact unscaled pure tensor value. -/
theorem symmetricSectorMultiplication_pure (p k : ℕ) (u : Lp ℂ 2 μ) :
    symmetricSectorMultiplication μ p k
      (((pureSymmetricTensor μ p u) ⊗ₜ[ℂ] (pureSymmetricTensor μ k u) :
          SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) :
        UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k)) =
      pureSymmetricTensor μ (p + k) u := by
  apply Subtype.ext
  change symmetrizeL2 μ (completedProductTensorEquiv μ p k
    ((TensorProduct.mapIsometry (symmetricSectorInclusion μ p)
      (symmetricSectorInclusion μ k)).completion _)) = pureTensorL2 μ u
  rw [LinearIsometry.completion_apply_coe, TensorProduct.mapIsometry_apply,
    TensorProduct.map_tmul]
  change symmetrizeL2 μ (completedProductTensorEquiv μ p k
    (((pureTensorL2 μ u) ⊗ₜ[ℂ] (pureTensorL2 μ u) :
        ProductL2 μ (Fin p) ⊗[ℂ] ProductL2 μ (Fin k)) :
      UniformSpace.Completion (ProductL2 μ (Fin p) ⊗[ℂ] ProductL2 μ (Fin k)))) = _
  rw [completedProductTensorEquiv_pureTensorL2, symmetrizeL2_pureTensorL2]

end LiebLiniger.FixedPeriod.Quantum
