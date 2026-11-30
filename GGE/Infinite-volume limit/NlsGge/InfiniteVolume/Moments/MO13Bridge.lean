import NlsGge.InfiniteVolume.Moments.MO13Interface
import NlsGge.Signed.FourierChartIdentification
import NlsGge.Signed.IdentificationUniqueness

/-! MO-01 r73 (static): Fourier-chart bridge.  A weak Sobolev limit of the MO-13 Fourier laws (`CP7MO13Probe.fourierLaw`) is an FP-01
`IsFourierCanonicalLimit`; hence (FP-01 uniqueness) it is THE FP-01 law.  Also: any FP-01 canonical limit has total mass one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.MO13Bridge
open NlsGge.Signed.Periodic.CP7MO13Probe

theorem chart_eq (L : ℝ) (hL : 0 < L) (N : ℕ) (z : CP7FP01Probe.FourierCoordinates N) :
    CP7MO13Probe.fourierChart L hL N z = CP7FP01Probe.fourierSmooth L hL.ne' N z := by
  symm
  exact FourierChart.eq_fourierChart_of_toFun L hL N z _ (fun x => rfl) |>.trans rfl

theorem synth_eq (L : ℝ) (hL : 0 < L) (N : ℕ) (z : CP7FP01Probe.FourierCoordinates N) :
    CP7FP01Probe.fourierSynthesis L N z = (CP7MO13Probe.fourierChart L hL N z).val.toFun := by
  funext x
  exact (FourierChart.fourierChart_toFun L hL N z x).symm

theorem isFourierCanonicalLimit_of_mo13 (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hE : ∀ N : ℕ, CP7MO13Probe.FourierEnergySummable β L hL N)
    (hP : ∀ N : ℕ, 0 < CP7MO13Probe.fourierPartition β L hL N (hE N))
    (hF : ∀ N : ℕ, CP7MO13Probe.fourierPartition β L hL N (hE N) < ⊤)
    (μ : Measure (SmoothPeriodic L))
    (hlim : ∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
      Tendsto (fun N : ℕ => ∫ u, H (physicalSobolevEmbedding L hL m u)
          ∂(CP7MO13Probe.fourierLaw β L hL N (hE N) (hP N) (hF N)))
        atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) :
    CP7FP01Probe.IsFourierCanonicalLimit β L hL μ := by
  have hE' : ∀ N : ℕ, CP7FP01Probe.FourierEnergySummable β L N := fun N z => by
    unfold CP7FP01Probe.HasChargeEnergy
    rw [synth_eq L hL N z]
    exact hE N z
  have hdens : ∀ (N : ℕ) (z : CP7FP01Probe.FourierCoordinates N),
      CP7FP01Probe.fourierDensity β L N (hE' N) z =
        Real.exp (-CP7MO13Probe.fourierEnergy β L hL N (hE N) z) := by
    intro N z
    unfold CP7FP01Probe.fourierDensity CP7FP01Probe.fullEnergy CP7MO13Probe.fourierEnergy
    rw [synth_eq L hL N z]
    rfl
  have hpart : ∀ N : ℕ, CP7FP01Probe.fourierPartition β L N (hE' N) =
      CP7MO13Probe.fourierPartition β L hL N (hE N) := by
    intro N
    unfold CP7FP01Probe.fourierPartition CP7MO13Probe.fourierPartition
    exact lintegral_congr fun z => by rw [hdens N z]
  have hP' : ∀ N : ℕ, 0 < CP7FP01Probe.fourierPartition β L N (hE' N) := fun N => by rw [hpart N]; exact hP N
  have hF' : ∀ N : ℕ, CP7FP01Probe.fourierPartition β L N (hE' N) < ⊤ := fun N => by rw [hpart N]; exact hF N
  refine ⟨hE', hP', hF', fun m _ G => ?_⟩
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  haveI : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
  have hGm : Measurable (fun u : SmoothPeriodic L => G (physicalSobolevEmbedding L hL m u)) :=
    G.continuous.measurable.comp (ReferenceIndependence.measurable_physicalSobolevEmbedding L hL m)
  have hlaw : ∀ N : ℕ, ∫ z, G (physicalSobolevEmbedding L hL m (CP7FP01Probe.fourierSmooth L hL.ne' N z))
        ∂(CP7FP01Probe.normalizedFourierCoordinateMeasure β L N (hE' N) (hP' N) (hF' N)) =
      ∫ u, G (physicalSobolevEmbedding L hL m u)
        ∂(CP7MO13Probe.fourierLaw β L hL N (hE N) (hP N) (hF N)) := by
    intro N
    have hchart : Measurable (CP7MO13Probe.fourierChart L hL N) := FourierChart.measurable_fourierChart L hL N
    have hmeasure : CP7FP01Probe.normalizedFourierCoordinateMeasure β L N (hE' N) (hP' N) (hF' N) =
        (CP7MO13Probe.fourierPartition β L hL N (hE N))⁻¹ •
          (volume.withDensity fun z : CP7MO13Probe.Coordinates N =>
            ENNReal.ofReal (Real.exp (-CP7MO13Probe.fourierEnergy β L hL N (hE N) z))) := by
      unfold CP7FP01Probe.normalizedFourierCoordinateMeasure
      rw [hpart N]
      congr 2
      funext z
      rw [hdens N z]
    unfold CP7MO13Probe.fourierLaw
    rw [integral_map hchart.aemeasurable hGm.aestronglyMeasurable, ← hmeasure]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [chart_eq L hL N z]
  have e : (fun N : ℕ => ∫ z, G (physicalSobolevEmbedding L hL m (CP7FP01Probe.fourierSmooth L hL.ne' N z))
        ∂(CP7FP01Probe.normalizedFourierCoordinateMeasure β L N (hE' N) (hP' N) (hF' N))) =
      fun N => ∫ u, G (physicalSobolevEmbedding L hL m u)
        ∂(CP7MO13Probe.fourierLaw β L hL N (hE N) (hP N) (hF N)) := funext hlaw
  rw [e]
  exact hlim m G


end NlsGge.InfiniteVolume.Moments.MO13Bridge
end
