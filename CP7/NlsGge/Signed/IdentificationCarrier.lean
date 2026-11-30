import NlsGge.Signed.IdentificationDefinitions
import NlsGge.Sobolev.RawCoordinateEvaluation

/-!
# FP-01: the physical weighted-carrier realization (hard-chain, round 40)

Dependency-independent part of the weighted clause of `thm:FP-01`.  For a convex reference `σ` and `1/2 < s`,
the physical weighted space `X = X_{S,s,L} = WeightedCircle (convexSobolevWeight … σ s) L` (Borel) carries the
physical Gaussian law: there is a Borel measurable `K : SmoothPeriodic L → X` with `smoothFromCoefficients (K u) = u`
for `γ`-a.e. `u` (`γ = physicalGaussianLaw`).  Hence every law `μ ≪ γ` on smooth fields is the image under the
measurable field realization `smoothFromCoefficients` of a probability law on `X` (`ν = μ.map K`).
Inputs: `physicalGaussianLaw_characterization` (coefficient law), `ae_cmPhysicalCoefficients_range` (a.s. finite
weighted norm for `s > 1/2`), `smoothFromCoefficients_fourier`, `smoothFourierCoefficients_injective` (all built);
the coefficient map of the Polish space `X` is a continuous injection, hence a measurable embedding.
-/

set_option autoImplicit false
open MeasureTheory
open NlsGge.InfiniteVolume NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP01Probe

theorem weightedGaussian_section (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 1 / 2 < s) :
    ∃ K : SmoothPeriodic L → WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hσ s) L,
      @Measurable _ _ _ (borel _) K ∧
      ∀ᵐ u ∂physicalGaussianLaw p b hp hb σ hσ L hL,
        smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL (K u) = u := by
  have hp0 : 0 < p := lt_trans two_pos hp
  let X := WeightedCircle (convexSobolevWeight hp0 hσ s) L
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  let w : ℤ → ℝ := fun n => (convexSobolevWeight hp0 hσ s).toFun (freq L n)
  haveI : TopologicalSpace.SeparableSpace X :=
    (inferInstance : TopologicalSpace.SeparableSpace (NlsGge.Pilot.WeightedRealHilbert w))
  haveI : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  haveI : PolishSpace X := inferInstance
  let C : X → ℤ → ℂ := fun c => (c : ℤ → ℂ)
  have hC : Continuous C := continuous_pi fun n =>
    (NlsGge.Pilot.rawCoordinateCLM w n).continuous.congr fun c => NlsGge.Pilot.rawCoordinateCLM_apply w n c
  have hCi : Function.Injective C := fun x y h => Subtype.ext h
  have hCm : MeasurableEmbedding C := hC.measurableEmbedding hCi
  let K : SmoothPeriodic L → X := hCm.invFun ∘ smoothFourierCoefficients L
  have hK : Measurable K := hCm.measurable_invFun.comp (measurable_smoothFourierCoefficients L)
  haveI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos hp0 hσ⟩
  have hγ := (physicalGaussianLaw_characterization p b hp hb σ hσ L hL).2.1
  have hrange : ∀ᵐ z ∂(physicalGaussianLaw p b hp hb σ hσ L hL).map (smoothFourierCoefficients L),
      z ∈ Set.range C := by
    rw [hγ]
    filter_upwards [NlsGge.Probability.ae_cmPhysicalCoefficients_range (evenSeries σ) L hL s hs] with z hz
    rw [NlsGge.Probability.cmPhysicalCoefficients_range] at hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    exact (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _ (fun n => ((convexSobolevWeight hp0 hσ s).pos _).le) z).2 hz
  refine ⟨K, hK, ?_⟩
  filter_upwards [ae_of_ae_map (measurable_smoothFourierCoefficients L).aemeasurable hrange] with u hu
  obtain ⟨c, hc⟩ := hu
  have hKu : K u = c := by
    change hCm.invFun (smoothFourierCoefficients L u) = c
    rw [← hc, hCm.leftInverse_invFun c]
  rw [hKu]
  apply smoothFourierCoefficients_injective L hL
  rw [smoothFromCoefficients_fourier]
  exact hc

/-- **Weighted-carrier realization**: every probability law `μ ≪ γ` on smooth fields is carried by `X_{S,s,L}`. -/
theorem weighted_realization_of_ac (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 1 / 2 < s)
    (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hμ : μ ≪ physicalGaussianLaw p b hp hb σ hσ L hL) :
    ∃ ν : @Measure (WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hσ s) L) (borel _),
      @IsProbabilityMeasure _ (borel _) ν ∧
      @Measure.map _ _ (borel _) _ (smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) ν = μ := by
  obtain ⟨K, hK, hKs⟩ := weightedGaussian_section p b hp hb σ hσ L hL s hs
  let X := WeightedCircle (convexSobolevWeight (lt_trans two_pos hp) hσ s) L
  letI : MeasurableSpace X := borel X
  refine ⟨μ.map K, (Measure.isProbabilityMeasure_map_iff hK.aemeasurable).2 inferInstance, ?_⟩
  rw [Measure.map_map (measurable_smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL) hK]
  exact (Measure.map_congr (hμ.ae_le hKs)).trans Measure.map_id

/-- A normalized density law `μ = Z⁻¹ f γ` is absolutely continuous with respect to `γ`. -/
theorem density_law_ac (L : ℝ) (γ : Measure (SmoothPeriodic L)) (c : ℝ≥0∞) (f : SmoothPeriodic L → ℝ≥0∞) :
    c • γ.withDensity f ≪ γ :=
  (withDensity_absolutelyContinuous γ f).smul_left c

end NlsGge.Signed.Periodic.CP7FP01Probe
