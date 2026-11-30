import Mathlib

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace NlsGge.Probability

theorem product_tonelli_fubini {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] :
    (∀ ρ : Measure (X × Y),
      (∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
        ρ (A ×ˢ B) = μ A * ν B) → ρ = μ.prod ν) ∧
    (∀ f : X × Y → ℝ≥0∞, Measurable f →
      Measurable (fun x => ∫⁻ y, f (x, y) ∂ν) ∧
      Measurable (fun y => ∫⁻ x, f (x, y) ∂μ) ∧
      (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ ∧
      (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν) ∧
    (∀ (𝕜 : Type) [RCLike 𝕜] (f : X × Y → 𝕜), Integrable f (μ.prod ν) →
      (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) ∧
      (∀ᵐ y ∂ν, Integrable (fun x => f (x, y)) μ) ∧
      Integrable (fun x => ∫ y, f (x, y) ∂ν) μ ∧
      Integrable (fun y => ∫ x, f (x, y) ∂μ) ν ∧
      (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ ∧
      (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν) ∧
    (∀ f : X × Y → ℝ≥0∞, Measurable f → (∫⁻ z, f z ∂μ.prod ν) < ∞ →
      (∀ᵐ x ∂μ, (∫⁻ y, f (x, y) ∂ν) < ∞) ∧
      (∀ᵐ y ∂ν, (∫⁻ x, f (x, y) ∂μ) < ∞)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact (Measure.prod_eq hρ).symm
  · intro f hf
    exact ⟨hf.lintegral_prod_right', hf.lintegral_prod_left',
      lintegral_prod f hf.aemeasurable,
      lintegral_prod_symm f hf.aemeasurable⟩
  · intro 𝕜 _ f hf
    exact ⟨hf.prod_right_ae, hf.prod_left_ae, hf.integral_prod_left,
      hf.integral_prod_right, integral_prod f hf, integral_prod_symm f hf⟩
  · intro f hf hfin
    constructor
    · apply ae_lt_top hf.lintegral_prod_right'
      rw [← lintegral_prod f hf.aemeasurable]
      exact hfin.ne
    · apply ae_lt_top hf.lintegral_prod_left'
      rw [← lintegral_prod_symm f hf.aemeasurable]
      exact hfin.ne

end NlsGge.Probability
