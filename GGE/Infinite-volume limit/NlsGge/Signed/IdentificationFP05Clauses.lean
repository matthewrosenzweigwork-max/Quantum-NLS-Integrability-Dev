import NlsGge.Signed.IdentificationFP05Transfer
import NlsGge.Signed.IdentificationCarrier

/-!
# FP-01 clauses from FP-05 (conditional work, hard-chain, round 41)

All theorems named `*_of_FP05` take `FP05Statement` (the APPROVED FP-05 statement as a proposition) as an explicit
hypothesis; they are conditional work and never a root.  Unconditional helpers:
* `measure_eq_of_coeff_map`: a law on smooth periodic fields is determined by its Fourier-coefficient law
  (coefficients form a measurable embedding of the Polish space of smooth periodic fields).
* `gaussToX`: FP-05's weighted carrier `GaussianHilbert (evenSeries σ) L s` and FP-01's `X_{S,s,L}` are the same
  coefficient space (same weight sequence); the identity is a continuous map with the same coefficients.
* `lifted_eq_likelihood`: FP-01's lifted Fourier likelihood is FP-05's `likelihood` at the Fourier coefficients.
* `map_withDensity_comp`: push-forward of a composed density.
CONSTRUCTION (likelihood clause, recorded for review): FP-05 gives `fP > 0` only `γ_F`-a.e., FP-01 asks for an
everywhere-positive `f`.  We set `f u := fP (ĉ u)` where `fP (ĉ u) > 0` and `f u := 1` otherwise.  This is a
modification on a `γ`-null set, so every integral, every `L¹` distance and the density law are unchanged
(`ae_eq_modified`); it is a choice of representative, not a weakening of any assertion.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.InfiniteVolume
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP01Probe

noncomputable section

theorem measure_eq_of_coeff_map (L : ℝ) (hL : 0 < L) {μ ν : Measure (SmoothPeriodic L)}
    (h : μ.map (smoothFourierCoefficients L) = ν.map (smoothFourierCoefficients L)) : μ = ν := by
  letI : PolishSpace (SmoothPeriodic L) := NlsGge.Signed.Periodic.ReferenceIndependence.polishSpace_smoothPeriodic L
  exact ((measurable_smoothFourierCoefficients L).measurableEmbedding
    (smoothFourierCoefficients_injective L hL)).map_injective h

/-- the identity `GaussianHilbert (evenSeries σ) L s → X_{S,s,L}` -/
def gaussToX {p b : ℝ} (hp : 0 < p) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (L s : ℝ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] (x : GaussianHilbert (evenSeries σ) L s) :
    WeightedCircle (convexSobolevWeight hp hσ s) L := x

theorem continuous_gaussToX {p b : ℝ} (hp : 0 < p) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (L s : ℝ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] : Continuous (gaussToX hp hσ L s) := continuous_id

theorem gaussToX_coe {p b : ℝ} (hp : 0 < p) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (L s : ℝ)
    [Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ)] (x : GaussianHilbert (evenSeries σ) L s) :
    ((gaussToX hp hσ L s x : WeightedCircle (convexSobolevWeight hp hσ s) L) : ℤ → ℂ) =
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s x := rfl

/-- the coefficient map of `X_{S,s,L}` is a measurable embedding (Borel structure) -/
theorem measurableEmbedding_coeffX {p b : ℝ} (hp : 0 < p) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L s : ℝ) :
    @MeasurableEmbedding (WeightedCircle (convexSobolevWeight hp hσ s) L) (ℤ → ℂ) (borel _) _
      (fun c => (c : ℤ → ℂ)) := by
  let X := WeightedCircle (convexSobolevWeight hp hσ s) L
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  let w : ℤ → ℝ := fun n => (convexSobolevWeight hp hσ s).toFun (freq L n)
  haveI : TopologicalSpace.SeparableSpace X :=
    (inferInstance : TopologicalSpace.SeparableSpace (NlsGge.Pilot.WeightedRealHilbert w))
  haveI : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  haveI : PolishSpace X := inferInstance
  have hC : Continuous (fun c : X => (c : ℤ → ℂ)) := continuous_pi fun n =>
    (NlsGge.Pilot.rawCoordinateCLM w n).continuous.congr fun c => NlsGge.Pilot.rawCoordinateCLM_apply w n c
  exact hC.measurableEmbedding fun x y h => Subtype.ext h

theorem lifted_eq_likelihood (β σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hE5 : CP7FP05Probe.FourierEnergySummable β L hL N)
    (u : SmoothPeriodic L) :
    liftedFourierDensity β σ L N hE u.val =
      CP7FP05Probe.likelihood β σ L hL N hE5 (smoothFourierCoefficients L u) := by
  unfold liftedFourierDensity CP7FP05Probe.likelihood CP7FP05Probe.fourierEnergy fullEnergy chargeEnergy
    fourierProjection
  rw [smoothFourierCoefficients_eq_periodicFourierCoeff, ← fourierSynthesis_eq_chart L hL N]
  rfl

theorem measurable_likelihood (β σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE5 : CP7FP05Probe.FourierEnergySummable β L hL N) :
    Measurable (CP7FP05Probe.likelihood β σ L hL N hE5) := by
  unfold CP7FP05Probe.likelihood
  refine Real.measurable_exp.comp (Measurable.add ?_ ?_)
  · exact ((CP7FP05Probe.measurable_fourierEnergy β L hL N hE5).comp
      (measurable_pi_iff.2 fun n => measurable_pi_apply _)).neg
  · exact Finset.measurable_sum _ fun n _ =>
      measurable_const.mul ((measurable_pi_apply n).norm.pow_const 2)

theorem map_withDensity_comp {α β' : Type*} [MeasurableSpace α] [MeasurableSpace β'] (μ : Measure α)
    {φ : α → β'} (hφ : Measurable φ) {g : β' → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ φ)).map φ = (μ.map φ).withDensity g := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs,
    setLIntegral_map hs hg hφ]
  rfl

/-- **Construction** of an everywhere-positive representative (null-set modification). -/
def positiveRep {α : Type*} (g : α → ℝ) (x : α) : ℝ := if 0 < g x then g x else 1

theorem positiveRep_pos {α : Type*} (g : α → ℝ) (x : α) : 0 < positiveRep g x := by
  unfold positiveRep; split_ifs with h; exact h; exact one_pos

theorem measurable_positiveRep {α : Type*} [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) :
    Measurable (positiveRep g) :=
  Measurable.ite (measurableSet_lt measurable_const hg) hg measurable_const

theorem ae_eq_modified {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : ∀ᵐ x ∂μ, 0 < g x) : positiveRep g =ᵐ[μ] g :=
  hg.mono fun x hx => by unfold positiveRep; rw [if_pos hx]

end

end NlsGge.Signed.Periodic.CP7FP01Probe
