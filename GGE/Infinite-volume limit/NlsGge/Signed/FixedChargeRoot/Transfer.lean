import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.IdentificationFP05Clauses
import NlsGge.Signed.ReferenceIndependenceTrace
import NlsGge.Signed.GaussianSupport
import NlsGge.Sobolev.SourceEmbeddings
import NlsGge.Signed.FourierChartIdentification

/-! sonnet-a FP-11 root, part B (generic transfer lemmas B1+B2): generic integral-transfer lemmas between the weighted coefficient carrier and
the smooth carrier (no FP-04/FP-06 content). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NlsGge.Signed.Periodic.FixedChargeRoot
open NlsGge.Signed.Periodic

/-- Density transfer along a measurable map: if `γ.map K = Γ` and `μH = c • Γ.withDensity g`, the smooth-carrier
measure `c • γ.withDensity (g ∘ K)` is a probability law pushing forward to `μH` and absolutely continuous w.r.t. `γ`. -/
theorem exists_pullback_density {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    (γ : Measure S) (K : S → X) (hK : Measurable K) (Γ : Measure X) (hmap : γ.map K = Γ)
    (g : X → ℝ≥0∞) (hg : Measurable g) (c : ℝ≥0∞) (μH : Measure X)
    (hμ : μH = c • Γ.withDensity g) (hprob : IsProbabilityMeasure μH) :
    ∃ μ : Measure S, IsProbabilityMeasure μ ∧ μ.map K = μH ∧ μ ≪ γ := by
  refine ⟨c • γ.withDensity (g ∘ K), ?_, ?_, ?_⟩
  · have hm : (c • γ.withDensity (g ∘ K)).map K = μH := by
      rw [Measure.map_smul c hK.aemeasurable, CP7FP01Probe.map_withDensity_comp γ hK hg, hmap, hμ]
    constructor
    have := congrArg (fun m : Measure X => m Set.univ) hm
    simp only [Measure.map_apply hK MeasurableSet.univ, Set.preimage_univ] at this
    rw [this]
    exact hprob.measure_univ
  · rw [Measure.map_smul c hK.aemeasurable, CP7FP01Probe.map_withDensity_comp γ hK hg, hmap, hμ]
  · exact (withDensity_absolutelyContinuous γ _).smul_left c

/-- Order-zero Sobolev space receives order one by the identity on coefficients. -/
def sobolevComp10 (L : ℝ) : PeriodicSobolev L 1 →L[ℝ] PeriodicSobolev L 0 :=
  NlsGge.Pilot.weightedRealComparisonContinuous (physicalSobolevWeight L 1) (physicalSobolevWeight L 0) 1
    zero_le_one (fun n => by
      simp only [physicalSobolevWeight, pow_zero, pow_one, one_mul]
      nlinarith [sq_nonneg (physicalFrequency L n)])

theorem physicalSobolevEmbedding_zero (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    physicalSobolevEmbedding L hL 0 u = sobolevComp10 L (physicalSobolevEmbedding L hL 1 u) :=
  rfl

/-- A map into the weighted Gaussian carrier is measurable as soon as its coefficient sequence is. -/
theorem measurable_of_coeff_eq {S : ℝ → ℝ} [Fact (∀ ξ, 0 < S ξ)] {L s : ℝ} {Z : Type*} [MeasurableSpace Z]
    (e : Z → GaussianHilbert S L s) (c : Z → ℤ → ℂ) (hc : Measurable c)
    (he : ∀ z n, NlsGge.Probability.cmPhysicalCoefficients S L s (e z) n = c z n) : Measurable e := by
  have hemb := NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients S L s
  apply hemb.measurable_comp_iff.mp
  have : (NlsGge.Probability.cmPhysicalCoefficients S L s ∘ e) = c := funext fun z => funext fun n => he z n
  rw [this]; exact hc

theorem measurable_extZeroFun (Λ : Finset ℤ) : Measurable (fun z : Λ → ℂ => FiniteGap.extZeroFun Λ z) := by
  refine Measurable.of_eval fun n => ?_
  by_cases h : n ∈ Λ
  · simp only [FiniteGap.extZeroFun, h, dite_true]
    exact measurable_pi_apply _
  · simp only [FiniteGap.extZeroFun, h, dite_false]
    exact measurable_const

/-- Pushforward integral transfer: two measurable parametrizations of the same coefficient data. -/
theorem integral_map_transfer (L : ℝ) (hL : 0 < L) (m : ℕ) {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (P : Measure Z) (chart : Z → SmoothPeriodic L) (hchart : Measurable chart)
    (e : Z → X) (he : Measurable e) (ι : X → PeriodicSobolev L m)
    (hι : @Measurable X (PeriodicSobolev L m) _ (borel _) ι)
    (hcomm : ∀ z, physicalSobolevEmbedding L hL m (chart z) = ι (e z))
    (G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ) :
    (∫ u, G (physicalSobolevEmbedding L hL m u) ∂(P.map chart)) = ∫ x, G (ι x) ∂(P.map e) := by
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  let : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
  have h1 : (∫ u, G (physicalSobolevEmbedding L hL m u) ∂(P.map chart)) =
      ∫ z, G (physicalSobolevEmbedding L hL m (chart z)) ∂P :=
    integral_map_of_stronglyMeasurable hchart (f := fun u => G (physicalSobolevEmbedding L hL m u))
      (G.continuous.stronglyMeasurable.comp_measurable
        (NlsGge.Signed.Periodic.ReferenceIndependence.measurable_physicalSobolevEmbedding L hL m))
  have h2 : (∫ x, G (ι x) ∂(P.map e)) = ∫ z, G (ι (e z)) ∂P :=
    integral_map_of_stronglyMeasurable he (f := fun x => G (ι x))
      (G.continuous.stronglyMeasurable.comp_measurable hι)
  rw [h1, h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg G (hcomm z))

/-- Limit-side transfer: the smooth law `μ` pushes to `μH` under `K`, and `ι ∘ K` is the smooth embedding `γ`-a.e. -/
theorem integral_smooth_eq_weighted (L : ℝ) (hL : 0 < L) (m : ℕ) {X : Type*} [MeasurableSpace X]
    (γ μ : Measure (SmoothPeriodic L)) (hac : μ ≪ γ) (K : SmoothPeriodic L → X) (hK : Measurable K)
    (μH : Measure X) (hμ : μ.map K = μH) (ι : X → PeriodicSobolev L m)
    (hι : @Measurable X (PeriodicSobolev L m) _ (borel _) ι)
    (hae : ∀ᵐ u ∂γ, ι (K u) = physicalSobolevEmbedding L hL m u)
    (G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ) :
    (∫ u, G (physicalSobolevEmbedding L hL m u) ∂μ) = ∫ x, G (ι x) ∂μH := by
  let : MeasurableSpace (PeriodicSobolev L m) := borel _
  let : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
  have h2 : (∫ x, G (ι x) ∂(μ.map K)) = ∫ u, G (ι (K u)) ∂μ :=
    integral_map_of_stronglyMeasurable hK (f := fun x => G (ι x))
      (G.continuous.stronglyMeasurable.comp_measurable hι)
  rw [← hμ, h2]
  exact integral_congr_ae ((Filter.Eventually.filter_mono hac.ae_le hae).mono fun u hu => (congrArg G hu).symm)

/-- Weak convergence of laws on the smooth carrier against all bounded continuous tests of a fixed Sobolev space. -/
def WeakSob (L : ℝ) (hL : 0 < L) (m : ℕ) {ι : Type*} (l : Filter ι)
    (ν : ι → Measure (SmoothPeriodic L)) (μ : Measure (SmoothPeriodic L)) : Prop :=
  ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
    Tendsto (fun a => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂ν a) l
      (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))

/-- Order zero follows from order one. -/
theorem weakSob_zero_of_one (L : ℝ) (hL : 0 < L) {ι : Type*} (l : Filter ι)
    (ν : ι → Measure (SmoothPeriodic L)) (μ : Measure (SmoothPeriodic L))
    (h : WeakSob L hL 1 l ν μ) : WeakSob L hL 0 l ν μ := by
  intro H
  exact h (H.compContinuous ⟨sobolevComp10 L, (sobolevComp10 L).continuous⟩)

end NlsGge.Signed.Periodic.FixedChargeRoot

