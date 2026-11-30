import NlsGge.Signed.ReferenceIndependenceFP07Conditional
import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly

/-! FP-07 signed standalone root `NlsGge.Signed.Periodic.reference_independent_law` (fp07-placement author, 2026-11-22).

(block sha256 00ae5bb5); file-level context :17-20 and :109-110 as in the reviewed check

conditional `reference_independent_law_of_fp01` (7c8e5ac7; review 94ecf994) applied to the proved
`NlsGge.Specification.SP05Grand.fp01_signed_holds : FP01SignedStatement`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic
open CP7FP07Probe

/-- FP-07 source target: both reference constructions exist, are full Fourier limits,
and agree with each other and with the unique law characterized by FP-01. -/
theorem reference_independent_law :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ), IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L),
    ∀ (a₀₁ a₂₁ : ℝ) (ha₀₁ : 0 ≤ a₀₁) (ha₂₁ : 0 ≤ a₂₁) (hS₁ : IsConvexReference p b (physicalCorrection β a₀₁ a₂₁)),
    ∀ (a₀₂ a₂₂ : ℝ) (ha₀₂ : 0 ≤ a₀₂) (ha₂₂ : 0 ≤ a₂₂) (hS₂ : IsConvexReference p b (physicalCorrection β a₀₂ a₂₂)),
    let S₁ := physicalCorrection β a₀₁ a₂₁
    let S₂ := physicalCorrection β a₀₂ a₂₂
    let γ₁ := physicalGaussianLaw p b hp hb S₁ hS₁ L hL
    let γ₂ := physicalGaussianLaw p b hp hb S₂ hS₂ L hL
    ∃! μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ ∧
      ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
        (f₁ f₂ : SmoothPeriodic L → ℝ),
        Measurable f₁ ∧ Measurable f₂ ∧
        (∀ u, 0 < f₁ u) ∧ (∀ u, 0 < f₂ u) ∧
        Integrable f₁ γ₁ ∧ Integrable f₂ γ₂ ∧
        0 < ∫ u, f₁ u ∂γ₁ ∧ 0 < ∫ u, f₂ u ∂γ₂ ∧
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β S₁ L N (hE N) u.val) γ₁) ∧
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          liftedFourierDensity β S₂ L N (hE N) u.val) γ₂) ∧
        Tendsto (fun N : ℕ => ∫ u,
          |liftedFourierDensity β S₁ L N (hE N) u.val - f₁ u| ∂γ₁) atTop (𝓝 0) ∧
        Tendsto (fun N : ℕ => ∫ u,
          |liftedFourierDensity β S₂ L N (hE N) u.val - f₂ u| ∂γ₂) atTop (𝓝 0) ∧
        let μ₁ := (ENNReal.ofReal (∫ u, f₁ u ∂γ₁))⁻¹ •
          γ₁.withDensity (fun u => ENNReal.ofReal (f₁ u))
        let μ₂ := (ENNReal.ofReal (∫ u, f₂ u ∂γ₂))⁻¹ •
          γ₂.withDensity (fun u => ENNReal.ofReal (f₂ u))
        IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
        IsFourierCanonicalLimit β L hL μ₁ ∧ IsFourierCanonicalLimit β L hL μ₂ ∧
        μ₁ = μ ∧ μ₂ = μ ∧ μ₁ = μ₂ := by
  exact reference_independent_law_of_fp01 NlsGge.Specification.SP05Grand.fp01_signed_holds

end NlsGge.Signed.Periodic
