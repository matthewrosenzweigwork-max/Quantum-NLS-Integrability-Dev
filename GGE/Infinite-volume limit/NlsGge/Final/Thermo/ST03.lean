import NlsGge.Signed.IdentificationDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import NlsGge.InfiniteVolume.Fields.LocalSpacesSmoothPolish
import NlsGge.InfiniteVolume.Fields.LocalSpacesInclusion
import NlsGge.InfiniteVolume.Fields.LocalSpacesExhaustion
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishClosed
import NlsGge.InfiniteVolume.Fields.LogWeighted
import NlsGge.InfiniteVolume.Fields.FourierLocalization
import NlsGge.Signed.PeriodicGaussian
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportReconstruction
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization
import NlsGge.InfiniteVolume.PositiveEnergy.MultiplierDecay
import NlsGge.InfiniteVolume.Fields.LocalizationOperators
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import NlsGge.InfiniteVolume.Nls.PathSpaces
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UrysohnsLemma
import Mathlib
import NlsGge.InfiniteVolume.Nls.Localization
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import Mathlib.Analysis.Complex.Exponential
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.MetricSpace.Polish
import NlsGge.InfiniteVolume.Probability.BorelInverse
import NlsGge.Signed.Retained.PeriodicNlsFlow
import NlsGge.Signed.PeriodicInvarianceBorel
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import NlsGge.Signed.FiniteGapChartDensity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import NlsGge.Signed.PeriodicInvarianceCharges
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedTightness
import NlsGge.Signed.SymbolDefinitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NlsGge.Sobolev.WeightedProjection
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import NlsGge.InfiniteVolume.Fields.Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import NlsGge.Signed.FP01Signed
import NlsGge.Signed.FiniteGapLimit
import NlsGge.Signed.FP06Chain
import NlsGge.Signed.FP05Main
import NlsGge.Signed.PeriodicInvarianceLimit
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import NlsGge.Probability.Disintegration
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.EnergyClass
import NlsGge.InfiniteVolume.Specification.CellToCircleAdapter
import NlsGge.Signed.ReferenceDefinitions
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly
import NlsGge.Signed.Convexification
import NlsGge.InfiniteVolume.Specification.SP01FullAssembly
import NlsGge.Signed.ReferenceIndependenceFP07Uniqueness
import NlsGge.Signed.ReferenceIndependenceFP07Root
import NlsGge.Signed.IdentificationUniqueness
import NlsGge.InfiniteVolume.Fields.LocalSpaces
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishLog
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishLogST08
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishST07
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishST08
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCompact
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportGevrey
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportGevreyFourier
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportOperators
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportRatios
import NlsGge.InfiniteVolume.Nls.Amplitude
import NlsGge.InfiniteVolume.Nls.AveragedMeasures
import NlsGge.InfiniteVolume.Nls.BorelClass
import NlsGge.InfiniteVolume.Nls.BorelClassAveraged
import NlsGge.InfiniteVolume.Nls.BorelClassBorel
import NlsGge.InfiniteVolume.Nls.BorelClassConditional
import NlsGge.InfiniteVolume.Nls.BorelClassEnergy
import NlsGge.InfiniteVolume.Nls.BorelClassInjective
import NlsGge.InfiniteVolume.Nls.BorelClassJets
import NlsGge.InfiniteVolume.Nls.BorelClassMeasurable
import NlsGge.InfiniteVolume.Nls.BorelClassRadius
import NlsGge.InfiniteVolume.Nls.BorelClassRadiusVague
import NlsGge.InfiniteVolume.Nls.BorelClassShift
import NlsGge.InfiniteVolume.Nls.BorelClassTimeShift
import NlsGge.InfiniteVolume.Nls.BorelClassVague
import NlsGge.InfiniteVolume.Nls.BorelClassVagueTools
import NlsGge.InfiniteVolume.Nls.BorelClassWindow
import NlsGge.InfiniteVolume.Nls.BorelClasses
import NlsGge.InfiniteVolume.Nls.Classes
import NlsGge.InfiniteVolume.Nls.Difference
import NlsGge.InfiniteVolume.Nls.Difference.EnergyWindow
import NlsGge.InfiniteVolume.Nls.Difference.FixedTime
import NlsGge.InfiniteVolume.Nls.Difference.FixedTimeBound
import NlsGge.InfiniteVolume.Nls.Difference.NormBounds
import NlsGge.InfiniteVolume.Nls.Difference.Spatial
import NlsGge.InfiniteVolume.Nls.Difference.Terms
import NlsGge.InfiniteVolume.Nls.Difference.TimeDerivative
import NlsGge.InfiniteVolume.Nls.Domain
import NlsGge.InfiniteVolume.Nls.DomainInverse
import NlsGge.InfiniteVolume.Nls.Flow
import NlsGge.InfiniteVolume.Nls.Interpolation
import NlsGge.InfiniteVolume.Nls.LocalNorms
import NlsGge.InfiniteVolume.Nls.LocalNormsLog
import NlsGge.InfiniteVolume.Nls.MajorantHelpers
import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalDensity
import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalRectangles
import NlsGge.InfiniteVolume.Nls.PeriodicDensityNumerics
import NlsGge.InfiniteVolume.Nls.PeriodicLawsFlowConditional
import NlsGge.InfiniteVolume.Nls.PeriodicRectangles
import NlsGge.InfiniteVolume.Nls.PeriodicStationarityConditional
import NlsGge.InfiniteVolume.Nls.PeriodicTightness
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceReduction
import NlsGge.InfiniteVolume.Nls.UniformSobolev
import NlsGge.InfiniteVolume.Nls.Uniqueness
import NlsGge.InfiniteVolume.Nls.Uniqueness.Decay
import NlsGge.InfiniteVolume.Nls.Uniqueness.Dilation
import NlsGge.InfiniteVolume.Nls.Uniqueness.DilationClass
import NlsGge.InfiniteVolume.Nls.Uniqueness.Scalar
import NlsGge.InfiniteVolume.Nls.Uniqueness.ShortInterval
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasures
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasuresAux
import NlsGge.InfiniteVolume.Probability.RieszRepresentation
import NlsGge.InfiniteVolume.Probability.TightSubsequence
import NlsGge.InfiniteVolume.Thermodynamic.ConvergenceAssembly
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCanonicalTail
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCompactEmbedding
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCompatibleProduct
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCutoffAssembly
import NlsGge.InfiniteVolume.Thermodynamic.TightnessGeneric
import NlsGge.InfiniteVolume.Thermodynamic.TightnessSmallPeriods
import NlsGge.InfiniteVolume.Thermodynamic.TightnessStaticEnergy
import NlsGge.InfiniteVolume.Thermodynamic.TightnessWeightedLift
import NlsGge.Probability.CommonSpecification
import NlsGge.Probability.ConditionalExpectation
import NlsGge.Probability.ForwardMartingale
import NlsGge.Probability.LocalPositiveMeasures
import NlsGge.Probability.MeasureConvergence
import NlsGge.Probability.MeasureUniqueness
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.UniqueWeakLimit
import NlsGge.Signed.PeriodicInvarianceFiniteGap
import NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness
import NlsGge.Final.Spine
import NlsGge.Final.CanonicalStaticLaw

noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
/-!
(i) ST-01 at integer periods gives a weighted limit `ν_s` whose pushforward is `μ_W^∞` (ST-02); ST-06 (val : X → Ω continuous
measurable embedding) gives `μ_W^∞(i_s X) = 1` and uniqueness of the lift; (ii) full real-period convergence by contradiction
with ST-01's convergent subsequences (ST-01 already contains the Prokhorov extraction, so PB-12 is not invoked separately);
(iii) the countable event `⋂_m i_{s_m}(X_{s_m})`, `s_m = 1/2 + (1/2-1/p)/(m+2)` (the source's `(m+1)` would put `s_0` at the
excluded endpoint `1-1/p`; `m+2` keeps every `s_m` in the open range), and monotonicity of `X_{S,s,loc}` in `s`. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Thermodynamic.P1ST03
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe

/-- ST-06 for the convex local weighted space: the inclusion is continuous and a measurable embedding. -/
theorem lw_embedding {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {σ : ℝ} (hσ1 : 1 < σ) (hσp : σ < p / 2) (sys : GevreyCutoffSystem σ) (s : ℝ) :
    Continuous (fun u : LocalWeighted (evenSeries sc)
        (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys => u.val) ∧
    MeasurableEmbedding (fun u : LocalWeighted (evenSeries sc)
        (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys => u.val) := by
  have hp0 : 0 < p := lt_trans two_pos hp
  have hσ : 0 < σ := lt_trans one_pos hσ1
  haveI hpol : PolishSpace (LocalWeighted (evenSeries sc) (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys) :=
    localConvexWeighted_polishSpace' sys hp hb hsc hσ hσp s
  have hcont : Continuous (fun u : LocalWeighted (evenSeries sc)
      (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys => u.val) := by
    change Continuous (fun u : LocalSpace sys (convexSobolevWeight hp0 hsc s) => u.1)
    exact continuous_localSpace_inclusion_convex hp0 hb hsc sys
  have hB := localWeighted_borel_of_polish_and_continuous_inclusion (evenSeries sc)
    (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys hpol hcont
  refine ⟨hcont, ⟨Subtype.val_injective, hcont.measurable, fun A hA => ?_⟩⟩
  have hA' : MeasurableSet[MeasurableSpace.comap (fun u : LocalWeighted (evenSeries sc)
      (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys => u.val) (borel SmoothLocal)] A := by
    rw [hB.2]
    exact hA
  obtain ⟨B, hBm, hBA⟩ := hA'
  rw [← hBA, Set.image_preimage_eq_inter_range]
  exact hBm.inter hB.1

theorem lift_unique {X : Type*} [MeasurableSpace X] {f : X → SmoothLocal} (hf : MeasurableEmbedding f)
    (l1 l2 : ProbabilityMeasure X) (h : l1.map f = l2.map f) : l1 = l2 := by
  apply Subtype.ext
  ext A hA
  have h1 := congrArg (fun μ : ProbabilityMeasure SmoothLocal => (μ : Measure SmoothLocal) (f '' A)) h
  simp only [ProbabilityMeasure.toMeasure_map] at h1
  rwa [hf.map_apply, hf.map_apply, hf.injective.preimage_image] at h1

theorem range_full {X : Type*} [MeasurableSpace X] {f : X → SmoothLocal} (hf : MeasurableEmbedding f)
    (l : ProbabilityMeasure X) (μ : ProbabilityMeasure SmoothLocal) (h : l.map f = μ) :
    (μ : Measure SmoothLocal) (Set.range f) = 1 := by
  rw [← h, ProbabilityMeasure.toMeasure_map, hf.map_apply, Set.preimage_range, measure_univ]

/-- the smooth convergence of ST-02, as convergence of the pushed-forward probability measures along any sequence of
periods tending to infinity. -/
theorem push_tendsto {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} (hβ : IsAdmissible p b β)
    (ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val)))
    (g : ℕ → {L : ℝ // 0 < L}) (hg : Tendsto g atTop atTop) :
    Tendsto (fun n => (ν (g n)).map (fun u : SmoothPeriodic (g n).val => u.val)) atTop
      (𝓝 (canonicalStaticLaw p b hp hb β hβ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h := ((canonicalStaticLaw_spec p b hp hb β hβ).1 ν hν f).comp hg
  refine h.congr fun n => ?_
  simp only [Function.comp, ProbabilityMeasure.toMeasure_map]
  rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]

theorem tendsto_subtype_of_val {g : ℕ → {L : ℝ // 0 < L}} (hg : Tendsto (fun n => (g n).val) atTop atTop) :
    Tendsto g atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro c
  obtain ⟨i, hi⟩ := tendsto_atTop_atTop.1 hg c.val
  exact ⟨i, fun a ha => Subtype.coe_le_coe.1 (hi a ha)⟩

/-- the weighted local spaces decrease as `s` grows -/
theorem range_mono {S : ℝ → ℝ} (hS : ∀ r, 0 < S r) {σ : ℝ} (sys : GevreyCutoffSystem σ) {s' s : ℝ} (hss : s' ≤ s) :
    Set.range (fun u : LocalWeighted S hS s' sys => u.val) ⊆ Set.range (fun u : LocalWeighted S hS s sys => u.val) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨⟨v.val, fun m => lt_of_le_of_lt ?_ (v.2 m)⟩, rfl⟩
  unfold localNormSq cellWeightedNormSq coeffNormSq
  refine ENNReal.tsum_le_tsum fun n => ?_
  gcongr
  show S _ * (1 + _ ^ 2) ^ (-s) ≤ S _ * (1 + _ ^ 2) ^ (-s')
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)) (hS _).le

end NlsGge.Thermodynamic.P1ST03
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe

namespace NlsGge.Thermodynamic

/-- ST-03, full-sequence weighted convergence.  Fix the convexifying precision `S = W + a₀ + a₂ r²` and the Gevrey
cutoff system defining `X_{S,s,loc}`.  (i) For every `1/2 < s < 1 - 1/p`: `μ_W^∞` gives probability one to (the image
in `Ω` of) `X_{S,s,loc}`; it has exactly one Borel lift to `X_{S,s,loc}`; and for every family of fixed-period
canonical laws and every family of their periodic-extension lifts to `X_{S,s,loc}`, the lifts converge weakly in
`X_{S,s,loc}` to that lift as the positive real period tends to infinity.  (ii) One measurable event of
`μ_W^∞`-probability one lies in `X_{S,s,loc}` for every `s` in that range simultaneously. -/
theorem canonical_weighted_weak_convergence
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    ∀ (a₀ a₂ : ℝ), 0 ≤ a₀ → 0 ≤ a₂ →
    ∀ (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
      (σ : ℝ), 1 < σ → σ < p / 2 →
    ∀ (sys : GevreyCutoffSystem σ),
    (∀ (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
      let X := LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
        (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys
      (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
          (Set.range (fun u : X => u.val)) = 1 ∧
      (∃! lamInf : ProbabilityMeasure X,
        lamInf.map (fun u : X => u.val) = canonicalStaticLaw p b hp hb β hβ) ∧
      ∀ lamInf : ProbabilityMeasure X,
        lamInf.map (fun u : X => u.val) = canonicalStaticLaw p b hp hb β hβ →
      ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ lam : {L : ℝ // 0 < L} → ProbabilityMeasure X,
        (∀ L : {L : ℝ // 0 < L}, (lam L).map (fun u : X => u.val) =
          (ν L).map (fun u : SmoothPeriodic L.val => u.val)) →
        Tendsto lam atTop (𝓝 lamInf)) ∧
    ∃ E : Set SmoothLocal, MeasurableSet E ∧
      (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) E = 1 ∧
      ∀ (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
        E ⊆ Set.range (fun u : LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
          (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys => u.val) := by
  intro a₀ a₂ ha₀ ha₂ hsc σ hσ1 hσp sys
  obtain ⟨hcanex, hrest⟩ := st01_holds_P3 p b hp hb β hβ
  choose νF hνF using fun L => (hcanex L).exists
  have hpart : ∀ (s : ℝ), 1 / 2 < s → s < 1 - 1 / p →
      (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
          (Set.range (fun u : LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
            (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys => u.val)) = 1 ∧
      ∃ lamInf : ProbabilityMeasure (LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
            (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) s sys),
        lamInf.map (fun u => u.val) = canonicalStaticLaw p b hp hb β hβ := by
    intro s hs1 hs2
    obtain ⟨-, hemb⟩ := P1ST03.lw_embedding hp hb hsc hσ1 hσp sys s
    obtain ⟨hlift, hseq⟩ := hrest a₀ a₂ ha₀ ha₂ hsc σ hσ1 hσp sys s hs1 hs2
    choose lamF hlamF using fun L => (hlift L (νF L) (hνF L)).exists
    let Ls : ℕ → {L : ℝ // 0 < L} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
    have hLs : Tendsto (fun n => (Ls n).val) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    obtain ⟨-, -, ⟨φ, μ0, hφ, -, hconvS⟩, -⟩ := hseq Ls hLs (fun n => νF (Ls n)) (fun n => hνF (Ls n))
      (fun n => lamF (Ls n)) (fun n => hlamF (Ls n))
    have hsub : Tendsto (fun k => Ls (φ k)) atTop atTop :=
      P1ST03.tendsto_subtype_of_val (hLs.comp hφ.tendsto_atTop)
    have hto := P1ST03.push_tendsto hp hb hβ νF hνF (fun k => Ls (φ k)) hsub
    have hμ0 : μ0.map (fun u => u.val) = canonicalStaticLaw p b hp hb β hβ := tendsto_nhds_unique hconvS hto
    exact ⟨P1ST03.range_full hemb μ0 _ hμ0, μ0, hμ0⟩
  refine ⟨fun s hs1 hs2 => ?_, ?_⟩
  · obtain ⟨-, hemb⟩ := P1ST03.lw_embedding hp hb hsc hσ1 hσp sys s
    obtain ⟨hlift, hseq⟩ := hrest a₀ a₂ ha₀ ha₂ hsc σ hσ1 hσp sys s hs1 hs2
    obtain ⟨hrange, μ0, hμ0⟩ := hpart s hs1 hs2
    refine ⟨hrange, ⟨μ0, hμ0, fun l hl => P1ST03.lift_unique hemb l μ0 (hl.trans hμ0.symm)⟩, ?_⟩
    intro lamInf hlamInf ν hν lam hlam
    by_contra hnot
    obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
    choose g hg using fun n : ℕ => frequently_atTop.1 hfreq ⟨(n : ℝ) + 1, by positivity⟩
    have hgv : Tendsto (fun n => (g n).val) atTop atTop :=
      tendsto_atTop_mono (fun n => (Subtype.coe_le_coe.2 (hg n).1 : ((n : ℝ) + 1) ≤ (g n).val))
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    obtain ⟨-, -, ⟨φ, μ1, hφ, hc1, hc2⟩, -⟩ := hseq g hgv (fun n => ν (g n)) (fun n => hν (g n))
      (fun n => lam (g n)) (fun n => hlam (g n))
    have hsub : Tendsto (fun k => g (φ k)) atTop atTop :=
      P1ST03.tendsto_subtype_of_val (hgv.comp hφ.tendsto_atTop)
    have hto := P1ST03.push_tendsto hp hb hβ ν hν (fun k => g (φ k)) hsub
    have hμ1 : μ1.map (fun u => u.val) = canonicalStaticLaw p b hp hb β hβ := tendsto_nhds_unique hc2 hto
    have h1 : μ1 = lamInf := P1ST03.lift_unique hemb μ1 lamInf (hμ1.trans hlamInf.symm)
    rw [h1] at hc1
    obtain ⟨k, hk⟩ := (hc1.eventually (Filter.mem_of_superset hU (fun x hx => hx))).exists
    exact (hg (φ k)).2 hk
  · -- (ii)
    set sm : ℕ → ℝ := fun m => 1 / 2 + (1 / 2 - 1 / p) / ((m : ℝ) + 2) with hsm
    have hd : 0 < 1 / 2 - 1 / p := by
      have : 1 / p < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hsm1 : ∀ m, 1 / 2 < sm m := fun m => by
      simp only [hsm]
      have : 0 < (1 / 2 - 1 / p) / ((m : ℝ) + 2) := div_pos hd (by positivity)
      linarith
    have hsm2 : ∀ m, sm m < 1 - 1 / p := fun m => by
      simp only [hsm]
      have h2 : (1 / 2 - 1 / p) / ((m : ℝ) + 2) < 1 / 2 - 1 / p := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      linarith
    refine ⟨⋂ m : ℕ, Set.range (fun u : LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
        (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) (sm m) sys => u.val), ?_, ?_, ?_⟩
    · exact MeasurableSet.iInter fun m => (P1ST03.lw_embedding hp hb hsc hσ1 hσp sys (sm m)).2.measurableSet_range
    · have hmeas : MeasurableSet (⋂ m : ℕ, Set.range (fun u : LocalWeighted (evenSeries (physicalCorrection β a₀ a₂))
          (IsConvexReference.evenSeries_pos (lt_trans two_pos hp) hsc) (sm m) sys => u.val)) :=
        MeasurableSet.iInter fun m => (P1ST03.lw_embedding hp hb hsc hσ1 hσp sys (sm m)).2.measurableSet_range
      rw [← prob_compl_eq_zero_iff hmeas, Set.compl_iInter]
      refine measure_iUnion_null fun m => ?_
      exact (prob_compl_eq_zero_iff (P1ST03.lw_embedding hp hb hsc hσ1 hσp sys (sm m)).2.measurableSet_range).2
        (hpart (sm m) (hsm1 m) (hsm2 m)).1
    · intro s hs1 hs2
      obtain ⟨m, hm⟩ := exists_nat_gt ((1 / 2 - 1 / p) / (s - 1 / 2))
      have hlt : sm m < s := by
        simp only [hsm]
        have hs0 : 0 < s - 1 / 2 := by linarith
        have h1 : (1 / 2 - 1 / p) / ((m : ℝ) + 2) < s - 1 / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hs0] at hm
          nlinarith
        linarith
      exact (Set.iInter_subset _ m).trans (P1ST03.range_mono _ sys hlt.le)

end NlsGge.Thermodynamic
end
