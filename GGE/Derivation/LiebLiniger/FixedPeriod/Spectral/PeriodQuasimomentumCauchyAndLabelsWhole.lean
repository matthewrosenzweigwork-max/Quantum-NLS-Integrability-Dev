import LiebLiniger.FixedPeriod.Spectral.PeriodQuasimomentumLowerCauchy

/-! F0-011 for ONE actual period-L physical field. All upper and lower
Cauchy identities use the SAME actual q=L*u(L·), with the inherited q-H¹
domain; the monodromy, boundary and labeled gaps require only physical L². -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.Pilot NlsGge.Analysis NlsGge.SpectralFoundations
variable (L : ℝ) [Fact (0 < L)]

/-- The actual physical unit scaling, upper and reflected-lower Cauchy
representations, full discriminant cosine, and EVERY signed gap constant. -/
theorem periodQuasimomentumCauchyAndLabels_whole
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (periodRescaledPhysicalPotential L u =ᵐ[AddCircle.haarAddCircle]
      fun y : AddCircle (1 : ℝ) => (L : ℂ) * u (periodDilationEquiv L y)) ∧
    AnalyticOnNhd ℂ (rescaledPeriodQuasimomentum L u) {z : ℂ | 0 < z.im} ∧
    (∀ z : ℂ, 0 < z.im →
      periodRawDiscriminant L u z = 2 * Complex.cos ((L : ℂ) * rescaledPeriodQuasimomentum L u z)) ∧
    (∀ z : ℂ, z.im < 0 →
      periodRawDiscriminant L u z =
        2 * Complex.cos ((L : ℂ) * conj (rescaledPeriodQuasimomentum L u (conj z)))) ∧
    (∀ x : ℝ, Tendsto (rescaledPeriodQuasimomentum L u)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (rescaledPeriodBoundary L u x))) ∧
    (∀ n : ℤ, (rescaledPeriodGap L u n).Nonempty ∧
      ∀ x : ℝ, x ∈ rescaledPeriodGap L u n →
        rescaledPeriodRealPart L u x = (n : ℝ) * Real.pi / L) ∧
    (∀ (_hu : SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)))
      (z : ℂ), 0 < z.im →
      Integrable (fun t : ℝ => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) ∧
      rescaledPeriodQuasimomentum L u z = z +
        (1 / Real.pi : ℂ) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) ∧
    (∀ (_hu : SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)))
      (z : ℂ), z.im < 0 →
      Integrable (fun t : ℝ => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) ∧
      conj (rescaledPeriodQuasimomentum L u (conj z)) = z +
        (1 / Real.pi : ℂ) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) := by
  refine ⟨periodRescaledPhysicalPotential_coeFn L u,
    rescaledPeriodQuasimomentum_analytic L u,
    rescaledPeriodQuasimomentum_full_trace L u,
    rescaledPeriodQuasimomentum_lower_full_trace L u,
    tendsto_rescaledPeriodBoundary L u, ?_, ?_, ?_⟩
  · intro n
    exact ⟨rescaledPeriodGap_nonempty L u n, rescaledPeriodRealPart_on_gap L u n⟩
  · intro hu z hz
    exact rescaledPeriodQuasimomentum_upper_cauchy L u hu z hz
  · intro hu z hz
    exact rescaledPeriodQuasimomentum_lower_cauchy L u hu z hz
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
