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
import NlsGge.Final.NS.NS04

-- ##### P3NS03 BEGIN DRAFT-NS03 #####
section
section P3StmtDraftsNS03
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls

/-- Formal statement. -/
def P3Draft_NS03_i : Prop :=
  ∀ (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β),
    MeasurableSet (canonicalDomain p a b) ∧
    Set.InjOn (evaluate 0) (borelPathClass p a b) ∧
    Measurable (fun u : borelPathClass p a b =>
      (⟨evaluate 0 u.1, u.1, u.2, rfl⟩ : canonicalDomain p a b)) ∧
    Measurable (fun v : canonicalDomain p a b => trajectory p a b v.1) ∧
    (∀ v ∈ canonicalDomain p a b,
      trajectory p a b v ∈ borelPathClass p a b ∧ evaluate 0 (trajectory p a b v) = v) ∧
    (∀ u ∈ borelPathClass p a b, trajectory p a b (evaluate 0 u) = u) ∧
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
      (canonicalDomain p a b) = 1

/-- DRAFT NS-03, variant (ii): a law binder `μ` with the complete ST-02 characterization `hST02`
(text identical to the approved NS-04 binder). -/
def P3Draft_NS03_ii : Prop :=
  ∀ (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (μ : ProbabilityMeasure SmoothLocal)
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
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)),
    MeasurableSet (canonicalDomain p a b) ∧
    Set.InjOn (evaluate 0) (borelPathClass p a b) ∧
    Measurable (fun u : borelPathClass p a b =>
      (⟨evaluate 0 u.1, u.1, u.2, rfl⟩ : canonicalDomain p a b)) ∧
    Measurable (fun v : canonicalDomain p a b => trajectory p a b v.1) ∧
    (∀ v ∈ canonicalDomain p a b,
      trajectory p a b v ∈ borelPathClass p a b ∧ evaluate 0 (trajectory p a b v) = v) ∧
    (∀ u ∈ borelPathClass p a b, trajectory p a b (evaluate 0 u) = u) ∧
    (μ : Measure SmoothLocal) (canonicalDomain p a b) = 1

/-- The two NS-03 variants are logically equivalent (uniqueness in ST-02 / `canonicalStaticLaw_spec`). -/
theorem P3Draft_NS03_i_iff_ii : P3Draft_NS03_i ↔ P3Draft_NS03_ii := by
  constructor
  · intro h p a b β hp hb ha₀ ha₁ hβ μ hST02
    have hμ : μ = NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ :=
      (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ).2 μ hST02.2.1
    subst hμ
    exact h p a b β hp hb ha₀ ha₁ hβ
  · intro h p a b β hp hb ha₀ ha₁ hβ
    exact h p a b β hp hb ha₀ ha₁ hβ (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ)
      ⟨(NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1,
        (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ).1,
        (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ).2⟩

end NlsGge.InfiniteVolume.Nls
end
end P3StmtDraftsNS03
end
-- ##### P3NS03 END DRAFT-NS03 #####
-- ##### P3NS03 BEGIN ROOT #####
section
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls

/-- thm:NS-03 (07_borel_flow.tex:4-11), full statement incl. the canonical probability-one clause; DRAFT variant (i)
(p3-stmt/DRAFTS.md), header = `P3Draft_NS03_i` with its binders moved before the colon (mechanical). Proof: proof:NS-03. -/
theorem borel_domain_and_trajectory_inverse
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    MeasurableSet (canonicalDomain p a b) ∧
    Set.InjOn (evaluate 0) (borelPathClass p a b) ∧
    Measurable (fun u : borelPathClass p a b =>
      (⟨evaluate 0 u.1, u.1, u.2, rfl⟩ : canonicalDomain p a b)) ∧
    Measurable (fun v : canonicalDomain p a b => trajectory p a b v.1) ∧
    (∀ v ∈ canonicalDomain p a b,
      trajectory p a b v ∈ borelPathClass p a b ∧ evaluate 0 (trajectory p a b v) = v) ∧
    (∀ u ∈ borelPathClass p a b, trajectory p a b (evaluate 0 u) = u) ∧
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
      (canonicalDomain p a b) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  -- probability one: proof:NS-03 lines 30-41, via the NS-05/NS-09 cluster at L_n = n + 1
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO14 := NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments
  have hMO01 := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
  have hFlow : PeriodicLawsConditional.FlowStatement := NlsGge.Signed.Periodic.actual_nls_flow_interface
  have hST02 := And.intro (NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1
    (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ)
  choose ν hν using fun L : {L : ℝ // 0 < L} =>
    ((NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1 L).exists
  let Lseq : ℕ → {L : ℝ // 0 < L} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  have hLseq : Tendsto Lseq atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun r => ⟨⌈r.val⌉₊, fun n hn => ?_⟩
    show r.val ≤ (n : ℝ) + 1
    have h1 := Nat.le_ceil r.val
    have h2 : (⌈r.val⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hconv := periodicPathLaw_tendsto p a b β hp hb ha₀ ha₁ hβ hFP08 hMO14 hMO01 hFlow
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ) hST02 ν hν Lseq hLseq
  haveI hPμ : IsProbabilityMeasure
      ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map
        (trajectory p a b)) :=
    trajectory_map_probability p a b hp hb ha₀ ha₁ (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ)
  let P : ProbabilityMeasure SmoothNlsPath :=
    ⟨(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map (trajectory p a b), hPμ⟩
  have hclass : (P : Measure SmoothNlsPath) (borelPathClass p a b) = 1 :=
    periodic_cluster_class_full_of_approved_inputs p a b β hp hb ha₀ ha₁ hβ hFP08 hMO14 hMO01 hFlow
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ) hST02 ν hν Lseq hLseq P
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hconv)
  obtain ⟨-, -, hcl⟩ := periodic_mixed_moments_tightness_and_cluster p a b β hp hb ha₀ ha₁ hβ
    hFP08 hMO14 hFlow (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ) hST02 ν hν
  obtain ⟨-, -, hinit⟩ := hcl Lseq P hLseq (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hconv)
  -- measurability of e₀ and of D precede the pushforward evaluation
  have hev0 : Measurable (evaluate 0) :=
    (continuous_evaluate.comp (continuous_const.prodMk continuous_id)).measurable
  have hsub : borelPathClass p a b ⊆ evaluate 0 ⁻¹' canonicalDomain p a b :=
    fun u hu => Set.mem_image_of_mem (evaluate 0) hu
  refine le_antisymm prob_le_one ?_
  calc (1 : ENNReal) = (P : Measure SmoothNlsPath) (borelPathClass p a b) := hclass.symm
    _ ≤ (P : Measure SmoothNlsPath) (evaluate 0 ⁻¹' canonicalDomain p a b) := measure_mono hsub
    _ = Measure.map (evaluate 0) (P : Measure SmoothNlsPath) (canonicalDomain p a b) :=
        (Measure.map_apply hev0 h1).symm
    _ = (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
          (canonicalDomain p a b) := by rw [hinit]

/-- Pin: the theorem proves exactly the draft-(i) Prop. -/
theorem borel_domain_and_trajectory_inverse_eq_draft_i :
    P3Draft_NS03_i = type_of% @borel_domain_and_trajectory_inverse := rfl

end NlsGge.InfiniteVolume.Nls
end
end
-- ##### P3NS03 END ROOT #####
-- ##### P3NS03 BEGIN ADM #####
section
-- ===== HI-03 scope: the hierarchy symbol is admissible (discharges the drafts' `hβ`) =====
section P3HierarchyAdmissible
set_option autoImplicit false
noncomputable section
open scoped NNReal
namespace NlsGge.InfiniteVolume.Hierarchy

/-- `β_k = c_k/(k!)^4` with `0 < c₋ ≤ c_k ≤ c₊` (`08_definitions.tex:1-5`) is admissible for `p = 4`, `b = 1`,
with `B = c₊`, `κ = c₋`, `R = 0`. -/
theorem hierarchySymbol_isAdmissible (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (β : ℕ → ℝ)
    (hβc : ∀ k, β k = (c k : ℝ) / (k.factorial : ℝ) ^ 4) :
    NlsGge.Signed.IsAdmissible 4 1 β := by
  have hw : ∀ k : ℕ, NlsGge.Signed.factorialWeight 4 1 k = 1 / (k.factorial : ℝ) ^ 4 := by
    intro k
    unfold NlsGge.Signed.factorialWeight
    rw [one_pow, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpos : ∀ k : ℕ, 0 < (k.factorial : ℝ) ^ 4 := fun k => by positivity
  have hcplus : 0 < cplus := lt_of_lt_of_le hcm ((hc 0).1.trans (hc 0).2)
  have hbound : ∀ j : ℕ, |β j| ≤ cplus * NlsGge.Signed.factorialWeight 4 1 j := by
    intro j
    rw [hβc j, hw j, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg (c j)) (hpos j).le), mul_one_div]
    exact div_le_div_of_nonneg_right (hc j).2 (hpos j).le
  refine ⟨cplus, cminus, 0, hcplus, hcm, le_rfl, hbound, fun r _ => ?_⟩
  unfold NlsGge.Signed.factorialSymbol NlsGge.Signed.evenSeries
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_)
    ((NlsGge.Signed.factorialSymbol_summable (by norm_num) 1 r).mul_left cminus)
    (NlsGge.Signed.evenSeries_summable_of_bound (by norm_num) hbound r)
  have hr : 0 ≤ r ^ (2 * j) := (even_two_mul j).pow_nonneg r
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hr
  rw [hβc j, hw j, mul_one_div]
  exact div_le_div_of_nonneg_right (hc j).1 (hpos j).le

end NlsGge.InfiniteVolume.Hierarchy
end
end P3HierarchyAdmissible
end
-- ##### P3NS03 END ADM #####
