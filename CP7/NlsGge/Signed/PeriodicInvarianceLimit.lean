import NlsGge.Signed.PeriodicInvarianceFourier
import NlsGge.Signed.PeriodicInvarianceSobolev

/-! Passing the actual spatial/phase symmetries to the FP-08 canonical-limit
characterization. No FP-01 existence theorem or FP-07 conclusion is assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace NlsGge.Signed.Periodic.Invariance
open CP7FP08Probe ReferenceIndependence

theorem isProbabilityMeasure_normalizedFourier (β : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hp : 0 < fourierPartition β L N hE)
    (hf : fourierPartition β L N hE < ⊤) :
    IsProbabilityMeasure (normalizedFourierCoordinateMeasure β L N hE hp hf) := by
  constructor
  rw [normalizedFourierCoordinateMeasure, Measure.smul_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hp.ne' hf.ne

/-- The usual invariant-law weak-limit argument on the exact physical H¹ carrier.
This generic analytical lemma asserts no existence or invariance of a CP7 law. -/
theorem map_eq_of_sobolev_test_limits (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) [IsFiniteMeasure μ]
    (ν : ℕ → Measure (SmoothPeriodic L))
    (T : SmoothPeriodic L → SmoothPeriodic L)
    (F : PeriodicSobolev L 1 → PeriodicSobolev L 1) (hF : Continuous F)
    (hcompat : ∀ u, F (physicalSobolevEmbedding L hL 1 u) =
      physicalSobolevEmbedding L hL 1 (T u))
    (hinv : ∀ N, (ν N).map T = ν N)
    (hlim : ∀ G : BoundedContinuousFunction (PeriodicSobolev L 1) ℝ,
      Tendsto (fun N => ∫ u, G (physicalSobolevEmbedding L hL 1 u) ∂ν N) atTop
        (𝓝 (∫ u, G (physicalSobolevEmbedding L hL 1 u) ∂μ))) : μ.map T = μ := by
  let : MeasurableSpace (PeriodicSobolev L 1) := borel _
  let : BorelSpace (PeriodicSobolev L 1) := ⟨rfl⟩
  have hT := measurable_of_sobolev_model L hL 1 T F hF hcompat
  apply measure_eq_of_integral_comp_eq (physicalSobolevEmbedding L hL 1)
    (measurable_physicalSobolevEmbedding L hL 1)
    (measurableEmbedding_physicalSobolevEmbedding L hL 1).comap_eq
  intro G
  let H : BoundedContinuousFunction (PeriodicSobolev L 1) ℝ := G.compContinuous ⟨F, hF⟩
  have he (ρ : Measure (SmoothPeriodic L)) :
      (∫ u, H (physicalSobolevEmbedding L hL 1 u) ∂ρ) =
      ∫ u, G (physicalSobolevEmbedding L hL 1 u) ∂ρ.map T := by
    calc
      _ = ∫ u, G (physicalSobolevEmbedding L hL 1 (T u)) ∂ρ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun u => congrArg G (hcompat u)
      _ = _ := (integral_map_of_stronglyMeasurable hT
        (G.continuous.stronglyMeasurable.comp_measurable
          (measurable_physicalSobolevEmbedding L hL 1))).symm
  have heN (N : ℕ) : (∫ u, H (physicalSobolevEmbedding L hL 1 u) ∂ν N) =
      ∫ u, G (physicalSobolevEmbedding L hL 1 u) ∂ν N := by rw [he, hinv]
  have hH := hlim H
  simp_rw [heN] at hH
  rw [← he]
  exact tendsto_nhds_unique hH (hlim G)

/-- An existing canonical Fourier limit is phase invariant, with the full approved
limit characterization; no existence or dependency certification is asserted. -/
theorem canonical_phase_invariant (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hlim : IsFourierCanonicalLimit β L hL μ) (α : ℝ) :
    Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ := by
  refine ⟨measurable_phaseRotate L α, ?_⟩
  obtain ⟨hE, hp, hf, htests⟩ := hlim
  let ν : ℕ → Measure (SmoothPeriodic L) := fun N =>
    (normalizedFourierCoordinateMeasure β L N (hE N) (hp N) (hf N)).map (fourierSmooth L hL.ne' N)
  apply map_eq_of_sobolev_test_limits L hL μ ν (phaseRotate L α)
    (sobolevRotate L 1 (fun _ => α)) (continuous_sobolevRotate L 1 _) (sobolevRotate_phase_embedding L hL 1 α)
  · intro N
    exact smoothFourier_phase β L hL N (hE N) (hp N) (hf N) α
  · intro G
    have he (N : ℕ) : (∫ u, G (physicalSobolevEmbedding L hL 1 u) ∂ν N) =
        ∫ z, G (physicalSobolevEmbedding L hL 1 (fourierSmooth L hL.ne' N z))
          ∂normalizedFourierCoordinateMeasure β L N (hE N) (hp N) (hf N) := by
      let : MeasurableSpace (PeriodicSobolev L 1) := borel _
      let : BorelSpace (PeriodicSobolev L 1) := ⟨rfl⟩
      exact integral_map_of_stronglyMeasurable (measurable_fourierSmooth L hL N)
        (G.continuous.stronglyMeasurable.comp_measurable (measurable_physicalSobolevEmbedding L hL 1))
    simp_rw [he]
    exact htests 1 le_rfl G

/-- An existing canonical Fourier limit is spatially translation invariant. -/
theorem canonical_translate_invariant (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hlim : IsFourierCanonicalLimit β L hL μ) (y : ℝ) :
    Measurable (periodTranslate L y) ∧ μ.map (periodTranslate L y) = μ := by
  refine ⟨measurable_periodTranslate L y, ?_⟩
  obtain ⟨hE, hp, hf, htests⟩ := hlim
  let ν : ℕ → Measure (SmoothPeriodic L) := fun N =>
    (normalizedFourierCoordinateMeasure β L N (hE N) (hp N) (hf N)).map (fourierSmooth L hL.ne' N)
  apply map_eq_of_sobolev_test_limits L hL μ ν (periodTranslate L y)
    (sobolevRotate L 1 (fun n => physicalFrequency L n * y)) (continuous_sobolevRotate L 1 _)
    (sobolevRotate_translate_embedding L hL 1 y)
  · intro N
    exact smoothFourier_translate β L hL N (hE N) (hp N) (hf N) y
  · intro G
    have he (N : ℕ) : (∫ u, G (physicalSobolevEmbedding L hL 1 u) ∂ν N) =
        ∫ z, G (physicalSobolevEmbedding L hL 1 (fourierSmooth L hL.ne' N z))
          ∂normalizedFourierCoordinateMeasure β L N (hE N) (hp N) (hf N) := by
      let : MeasurableSpace (PeriodicSobolev L 1) := borel _
      let : BorelSpace (PeriodicSobolev L 1) := ⟨rfl⟩
      exact integral_map_of_stronglyMeasurable (measurable_fourierSmooth L hL N)
        (G.continuous.stronglyMeasurable.comp_measurable (measurable_physicalSobolevEmbedding L hL 1))
    simp_rw [he]
    exact htests 1 le_rfl G
end NlsGge.Signed.Periodic.Invariance
