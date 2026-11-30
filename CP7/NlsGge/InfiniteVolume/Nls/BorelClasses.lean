import NlsGge.InfiniteVolume.Nls.AveragedMeasures

/-! # The averaged-limit path class

CP7 DEF-NS-BOREL-CLASS. The name records the source class; its Borelness
is the separate NS-07 theorem and is not assumed by this definition.
-/

noncomputable section
open scoped ENNReal Topology CompactlySupported
open MeasureTheory Filter

namespace NlsGge.InfiniteVolume.Nls

/-- Global smooth NLS paths with local energy integrability and one locally
finite, absolutely continuous limit for all compact continuous time tests. -/
def borelPathClass (p a b : ℝ) : Set SmoothNlsPath :=
  {u | IsSolution u ∧
    ∃ h : LocalEnergyIntegrable
      (fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2),
    ∃ μ : Probability.LocalPositiveMeasure, μ.1 ≪ volume ∧
      ∀ φ : C_c(ℝ, ℝ),
        Tendsto (fun N : ℕ => ∫ t, φ t ∂(averagedEnergyMeasure p a b ⟨u, h⟩ N).1)
          atTop (𝓝 (∫ t, φ t ∂μ.1))}

/-- The local-finiteness conditions on all approximating measures are automatic
on the local-energy domain; adding them does not change the path class. -/
theorem mem_borelPathClass_iff (p a b : ℝ) (u : SmoothNlsPath) :
    u ∈ borelPathClass p a b ↔
      IsSolution u ∧
      ∃ h : LocalEnergyIntegrable
        (fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2),
      ∃ μ : Measure ℝ, IsFiniteMeasureOnCompacts μ ∧ μ ≪ volume ∧
        (∀ N : ℕ, IsFiniteMeasureOnCompacts (averagedEnergyMeasure p a b ⟨u, h⟩ N).1) ∧
        ∀ φ : C_c(ℝ, ℝ),
          Tendsto (fun N : ℕ => ∫ t, φ t ∂(averagedEnergyMeasure p a b ⟨u, h⟩ N).1)
            atTop (𝓝 (∫ t, φ t ∂μ)) := by
  constructor
  · rintro ⟨hsol, h, μ, hac, hlim⟩
    exact ⟨hsol, h, μ.1, μ.2, hac,
      fun N => averagedEnergyMeasure_isFiniteMeasureOnCompacts p a b ⟨u, h⟩ N, hlim⟩
  · rintro ⟨hsol, h, μ, hfinite, hac, _, hlim⟩
    exact ⟨hsol, h, ⟨μ, hfinite⟩, hac, hlim⟩

end NlsGge.InfiniteVolume.Nls
