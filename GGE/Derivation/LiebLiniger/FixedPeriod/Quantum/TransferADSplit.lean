import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm

/-! Exact additive split of the physical transfer coefficient; bounded support
for the whole Vlaar identification. No external operator is assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

section Additivity
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [IsFiniteMeasure μ]

-- This is used only to combine the actual two transfer constituents below.
private theorem fullTensorLift_add_for_transfer {p q : ℕ}
    (B C : ProductL2 μ (Fin p) →L[ℂ] ProductL2 μ (Fin q)) (k : ℕ) :
    fullTensorLift μ (B + C) k = fullTensorLift μ B k + fullTensorLift μ C k := by
  have hcompletion (x : UniformSpace.Completion
      (ProductL2 μ (Fin p) ⊗[ℂ] ProductL2 μ (Fin k))) :
      ((B + C).rTensor (ProductL2 μ (Fin k))).completion x =
        (B.rTensor (ProductL2 μ (Fin k))).completion x +
          (C.rTensor (ProductL2 μ (Fin k))).completion x := by
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    rw [ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.rTensor_add, ContinuousLinearMap.add_apply,
      UniformSpace.Completion.coe_add]
  apply ContinuousLinearMap.ext
  intro f
  simp only [fullTensorLift, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, hcompletion, map_add]

private theorem wickNumberMap_add_for_transfer (ε : ℝ) {r : ℕ}
    (A D : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) (n : ℕ) :
    wickNumberMap μ ε (A + D) n = wickNumberMap μ ε A n + wickNumberMap μ ε D n := by
  have hfull : fullSectorExtension μ (A + D) =
      fullSectorExtension μ A + fullSectorExtension μ D := by
    apply ContinuousLinearMap.ext
    intro f
    simp only [fullSectorExtension, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, map_add]
  have hunscaled (k : ℕ) : unscaledWickAdded μ (A + D) k =
      unscaledWickAdded μ A k + unscaledWickAdded μ D k := by
    rw [unscaledWickAdded, hfull, fullTensorLift_add_for_transfer]
    apply ContinuousLinearMap.ext
    intro f
    simp only [unscaledWickAdded, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, map_add]
  apply ContinuousLinearMap.ext
  intro f
  by_cases hn : r ≤ n
  · simp only [wickNumberMap, wickSectorMap, dif_pos hn, wickSectorAdded,
      hunscaled, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, map_add, smul_add]
  · simp only [wickNumberMap, wickSectorMap, dif_neg hn,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.add_apply, map_zero, add_zero]
end Additivity

section PhysicalCircle
variable (L : ℝ) [Fact (0 < L)]

/-- Actual positive-degree Wick coefficient splits into the two SAME kernel
components on every particle sector, including sectors below the degree. -/
theorem transferSectorCoefficient_pos_eq_A_add_D (ε : ℝ) (ζ : ℂ) (n : ℕ)
    {r : ℕ} (hr : r ≠ 0) :
    transferSectorCoefficient L ε ζ n r =
      wickNumberMap (volume : Measure (AddCircle L)) ε
        (transferCoefficientAOperator L ζ r) n +
      wickNumberMap (volume : Measure (AddCircle L)) ε
        (transferCoefficientDOperator L ζ r) n := by
  rw [transferSectorCoefficient_pos L ε ζ n hr,
    transferCoefficientOperator_eq_A_add_D L ζ hr, wickNumberMap_add_for_transfer]

end PhysicalCircle
end LiebLiniger.FixedPeriod.Quantum
