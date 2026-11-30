import Mathlib

/-!
# Integration against a probability kernel (spec `thm:IN-MEASURE-KERNEL`)

Production module for CP7 node IN-MEASURE-KERNEL (crosswalk: NlsGge/Probability/KernelIntegration.lean).


Route: Mathlib `Measure.compProd` (ν ⊗ₘ K) with its rectangle formula, uniqueness on rectangles via
`MeasureTheory.ext_of_generate_finite`, Tonelli via `Measure.lintegral_compProd` and
`Measurable.lintegral_kernel_prod_right`, signed Fubini via `Measure.integrable_compProd_iff`
and `Measure.integral_compProd`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NlsGge.Probability

theorem kernel_integral_measurable {Y X : Type*}
    [MeasurableSpace Y] [MeasurableSpace X]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : Kernel Y X) [IsMarkovKernel K] :
    IsProbabilityMeasure (ν ⊗ₘ K) ∧
    (∀ (B : Set Y) (A : Set X), MeasurableSet B → MeasurableSet A →
      (ν ⊗ₘ K) (B ×ˢ A) = ∫⁻ y in B, K y A ∂ν) ∧
    (∀ ρ : Measure (Y × X), IsProbabilityMeasure ρ →
      (∀ (B : Set Y) (A : Set X), MeasurableSet B → MeasurableSet A →
        ρ (B ×ˢ A) = ∫⁻ y in B, K y A ∂ν) → ρ = ν ⊗ₘ K) ∧
    (∀ h : Y × X → ℝ≥0∞, Measurable h →
      Measurable (fun y => ∫⁻ x, h (y, x) ∂K y) ∧
      (∫⁻ z, h z ∂(ν ⊗ₘ K)) = ∫⁻ y, ∫⁻ x, h (y, x) ∂K y ∂ν) ∧
    (∀ h : Y × X → ℝ, Integrable h (ν ⊗ₘ K) →
      (∀ᵐ y ∂ν, Integrable (fun x => h (y, x)) (K y)) ∧
      Integrable (fun y => ∫ x, h (y, x) ∂K y) ν ∧
      (∫ z, h z ∂(ν ⊗ₘ K)) = ∫ y, ∫ x, h (y, x) ∂K y ∂ν) ∧
    (∀ μ : Measure X, IsProbabilityMeasure μ →
      ν ⊗ₘ Kernel.const Y μ = ν.prod μ) := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · -- rectangle formula
    intro B A hB hA
    exact Measure.compProd_apply_prod hB hA
  · -- uniqueness on rectangles
    intro ρ hρprob hρ
    refine ext_of_generate_finite
      (image2 (· ×ˢ ·) { s : Set Y | MeasurableSet s } { t : Set X | MeasurableSet t })
      generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨B, hB, A, hA, rfl⟩
      rw [hρ B A hB hA, Measure.compProd_apply_prod hB hA]
    · rw [measure_univ, measure_univ]
  · -- Tonelli
    intro h hh
    refine ⟨?_, ?_⟩
    · exact Measurable.lintegral_kernel_prod_right (f := fun y x => h (y, x)) hh
    · exact Measure.lintegral_compProd hh
  · -- signed Fubini
    intro h hh
    have hasm : AEStronglyMeasurable h (ν ⊗ₘ K) := hh.aestronglyMeasurable
    obtain ⟨h1, h2⟩ := (Measure.integrable_compProd_iff hasm).1 hh
    have hmeas : AEStronglyMeasurable (fun y => ∫ x, h (y, x) ∂K y) ν :=
      hasm.integral_kernel_compProd
    refine ⟨h1, ?_, Measure.integral_compProd hh⟩
    exact Integrable.mono' h2 hmeas (Filter.Eventually.of_forall fun y => norm_integral_le_integral_norm _)
  · -- constant kernel
    intro μ hμ
    exact Measure.compProd_const

end NlsGge.Probability
