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
import NlsGge.Hierarchy.Positive.Coercivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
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
import NlsGge.InfiniteVolume.Nls.CanonicalSupport
import NlsGge.InfiniteVolume.Nls.CanonicalSupportCells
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
import NlsGge.InfiniteVolume.Nls.FlowDeterministic
import NlsGge.InfiniteVolume.Nls.Interpolation
import NlsGge.InfiniteVolume.Nls.LocalNorms
import NlsGge.InfiniteVolume.Nls.LocalNormsLog
import NlsGge.InfiniteVolume.Nls.MajorantHelpers
import NlsGge.InfiniteVolume.Nls.MixedDerivativeRectangles
import NlsGge.InfiniteVolume.Nls.PathLawIdentification
import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalDensity
import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalMoments
import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalRectangles
import NlsGge.InfiniteVolume.Nls.PeriodicCompactContainment
import NlsGge.InfiniteVolume.Nls.PeriodicControlComparison
import NlsGge.InfiniteVolume.Nls.PeriodicCoordinateContainment
import NlsGge.InfiniteVolume.Nls.PeriodicDensityNumerics
import NlsGge.InfiniteVolume.Nls.PeriodicExpectedRectangles
import NlsGge.InfiniteVolume.Nls.PeriodicLawsFlowConditional
import NlsGge.InfiniteVolume.Nls.PeriodicMixedMoments
import NlsGge.InfiniteVolume.Nls.PeriodicMixedPolynomials
import NlsGge.InfiniteVolume.Nls.PeriodicRectangleAssembly
import NlsGge.InfiniteVolume.Nls.PeriodicRectangles
import NlsGge.InfiniteVolume.Nls.PeriodicSpatialStationarity
import NlsGge.InfiniteVolume.Nls.PeriodicStationarityConditional
import NlsGge.InfiniteVolume.Nls.PeriodicTightness
import NlsGge.InfiniteVolume.Nls.PeriodicTightnessAssembly
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergence
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceIdentification
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceReduction
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceSupport
import NlsGge.InfiniteVolume.Nls.TrajectoryConvergenceTightness
import NlsGge.InfiniteVolume.Nls.UniformSobolev
import NlsGge.InfiniteVolume.Nls.Uniqueness
import NlsGge.InfiniteVolume.Nls.Uniqueness.Decay
import NlsGge.InfiniteVolume.Nls.Uniqueness.Dilation
import NlsGge.InfiniteVolume.Nls.Uniqueness.DilationClass
import NlsGge.InfiniteVolume.Nls.Uniqueness.Scalar
import NlsGge.InfiniteVolume.Nls.Uniqueness.ShortInterval
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasures
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasuresAux
import NlsGge.InfiniteVolume.Probability.PointwiseErgodic
import NlsGge.InfiniteVolume.Probability.PointwiseErgodicOneSided
import NlsGge.InfiniteVolume.Probability.ProductConditionalExpectation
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
import NlsGge.Probability.ProductIntegration
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.UniqueWeakLimit
import NlsGge.Signed.PeriodicInvarianceFiniteGap
import NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness
import NlsGge.Final.Spine
import NlsGge.Final.CanonicalStaticLaw
import NlsGge.Final.Moments.MO14

-- ##### P3NS04C BEGIN APPR #####
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls

theorem flow_group_and_canonical_invariant
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hPeriodicFlow : PeriodicLawsConditional.FlowStatement)
    (μ : ProbabilityMeasure SmoothLocal)
    -- Exact ST-02 output, with its unique probability witness named μ.
    (hST02 :
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)) :
    let Φ : ℝ → canonicalDomain p a b → canonicalDomain p a b := flow p a b hp hb ha₀ ha₁
    (∀ (t : ℝ) (v : canonicalDomain p a b),
      (Φ t v).val = evaluate t (trajectory p a b v.val)) ∧
    Measurable (fun z : ℝ × canonicalDomain p a b => Φ z.1 z.2) ∧
    (∀ v : canonicalDomain p a b, Φ 0 v = v) ∧
    (∀ (s t : ℝ) (v : canonicalDomain p a b), Φ (s + t) v = Φ s (Φ t v)) ∧
    (∀ v : canonicalDomain p a b, IsSolution (trajectory p a b v.val)) ∧
    (∀ y θ : ℝ,
      (fun v : SmoothLocal => SmoothField.phaseRotate θ (SmoothField.translate y v)) ''
        canonicalDomain p a b = canonicalDomain p a b) ∧
    (∀ (t y θ : ℝ) (v : canonicalDomain p a b),
      ∃ w : canonicalDomain p a b,
        w.val = SmoothField.phaseRotate θ (SmoothField.translate y v.val) ∧
        (Φ t w).val = SmoothField.phaseRotate θ (SmoothField.translate y (Φ t v).val)) ∧
    (∀ t : ℝ, (μ : Measure SmoothLocal).map (fun v : SmoothLocal => evaluate t (trajectory p a b v)) = (μ : Measure SmoothLocal)) := by
  intro Φ
  refine ⟨fun t v => flow_val p a b hp hb ha₀ ha₁ t v, measurable_flow p a b hp hb ha₀ ha₁,
    fun v => flow_zero p a b hp hb ha₀ ha₁ v, fun s t v => flow_add p a b hp hb ha₀ ha₁ s t v,
    fun v => (flow_orbit_solution p a b hp hb ha₀ ha₁ v).2,
    fun y θ => spatial_phase_image_domain p a b y θ,
    fun t y θ v => flow_spatial_phase p a b hp hb ha₀ ha₁ t y θ v, fun t => ?_⟩
  -- clause 8: the proved FP-08, MO-14 and MO-01 roots discharge the NS-05/NS-09 inputs
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO14 := NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments
  have hMO01 := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
  choose ν hν using fun L : {L : ℝ // 0 < L} => (hST02.1 L).exists
  let Lseq : ℕ → {L : ℝ // 0 < L} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hLseq : Tendsto Lseq atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun r => ⟨⌈r.val⌉₊, fun n hn => ?_⟩
    show r.val ≤ (n : ℝ) + 1
    have h1 := Nat.le_ceil r.val
    have h2 : (⌈r.val⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hconv := periodicPathLaw_tendsto p a b β hp hb ha₀ ha₁ hβ hFP08 hMO14 hMO01
    hPeriodicFlow μ hST02 ν hν Lseq hLseq
  haveI hPμ : IsProbabilityMeasure ((μ : Measure SmoothLocal).map (trajectory p a b)) :=
    trajectory_map_probability p a b hp hb ha₀ ha₁ μ
  let P : ProbabilityMeasure SmoothNlsPath := ⟨(μ : Measure SmoothLocal).map (trajectory p a b), hPμ⟩
  obtain ⟨-, -, hcl⟩ := periodic_mixed_moments_tightness_and_cluster p a b β hp hb ha₀ ha₁ hβ
    hFP08 hMO14 hPeriodicFlow μ hST02 ν hν
  obtain ⟨-, hshift, hinit⟩ :=
    hcl Lseq P hLseq (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hconv)
  have hevt : Measurable (evaluate t) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have hev0 : Measurable (evaluate 0) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have hsh : Measurable (pathShift t 0 0) :=
    (continuous_pathShift.comp ((continuous_const : Continuous fun _ : SmoothNlsPath =>
      ((t, 0, 0) : ℝ × ℝ × ℝ)).prodMk continuous_id)).measurable
  have htr : Measurable (trajectory p a b) := measurable_trajectory p a b hp hb ha₀ ha₁
  have hs : Measure.map (pathShift t 0 0) ((μ : Measure SmoothLocal).map (trajectory p a b)) =
      (μ : Measure SmoothLocal).map (trajectory p a b) := hshift t 0
  calc (μ : Measure SmoothLocal).map (fun v : SmoothLocal => evaluate t (trajectory p a b v))
      = ((μ : Measure SmoothLocal).map (trajectory p a b)).map (evaluate t) :=
        (Measure.map_map hevt htr).symm
    _ = (((μ : Measure SmoothLocal).map (trajectory p a b)).map (pathShift t 0 0)).map
          (evaluate 0) := by
        rw [Measure.map_map hev0 hsh]
        congr 1
        funext u
        exact (evaluate_zero_timeShift t u).symm
    _ = ((μ : Measure SmoothLocal).map (trajectory p a b)).map (evaluate 0) := by
        rw [hs]
    _ = (μ : Measure SmoothLocal) := hinit

end NlsGge.InfiniteVolume.Nls
end
end
-- ##### P3NS04C END APPR #####
-- ##### P3NS04C BEGIN COR #####
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls

/-- NS-04 with its binders discharged by proved producers: `hPeriodicFlow := actual_nls_flow_interface` and
`hST02` at `μ := canonicalStaticLaw p b hp hb β hβ` (ST-02 `canonical_smooth_weak_convergence` and
`canonicalStaticLaw_spec`). The approved statement is unchanged; this is a separate corollary. -/
theorem flow_group_and_canonical_invariant_at_canonicalStaticLaw
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    let Φ : ℝ → canonicalDomain p a b → canonicalDomain p a b := flow p a b hp hb ha₀ ha₁
    (∀ (t : ℝ) (v : canonicalDomain p a b),
      (Φ t v).val = evaluate t (trajectory p a b v.val)) ∧
    Measurable (fun z : ℝ × canonicalDomain p a b => Φ z.1 z.2) ∧
    (∀ v : canonicalDomain p a b, Φ 0 v = v) ∧
    (∀ (s t : ℝ) (v : canonicalDomain p a b), Φ (s + t) v = Φ s (Φ t v)) ∧
    (∀ v : canonicalDomain p a b, IsSolution (trajectory p a b v.val)) ∧
    (∀ y θ : ℝ,
      (fun v : SmoothLocal => SmoothField.phaseRotate θ (SmoothField.translate y v)) ''
        canonicalDomain p a b = canonicalDomain p a b) ∧
    (∀ (t y θ : ℝ) (v : canonicalDomain p a b),
      ∃ w : canonicalDomain p a b,
        w.val = SmoothField.phaseRotate θ (SmoothField.translate y v.val) ∧
        (Φ t w).val = SmoothField.phaseRotate θ (SmoothField.translate y (Φ t v).val)) ∧
    (∀ t : ℝ, (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map (fun v : SmoothLocal => evaluate t (trajectory p a b v)) = (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal))
 :=
  flow_group_and_canonical_invariant p a b β hp hb ha₀ ha₁ hβ
    (NlsGge.Signed.Periodic.actual_nls_flow_interface : PeriodicLawsConditional.FlowStatement)
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ)
    ⟨(NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1,
      (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ).1,
      (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ).2⟩

end NlsGge.InfiniteVolume.Nls
end
end
-- ##### P3NS04C END COR #####
