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
import NlsGge.Final.NS.NS03
import NlsGge.Final.NS.PathLaw

-- ===== p4-ns02/NS02Statement.lean, import removed, sorry replaced by the proof =====

/-!


`NlsGge.InfiniteVolume.Nls.ae_mem_canonicalPathClass`.  The periodic path law is the DEF-NS-PERIODIC-LAWS draft
`periodicPathLaw p b hp hb β hβ L hL` (p4-pathlaw/PeriodicPathLaw.lean ec517560; R38 FAITHFUL_WITH_NOTES; owner
questions pending), used at the call site `(L n).val (L n).property`. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

theorem ae_mem_canonicalPathClass
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β) :
    ∀ P : MeasureTheory.ProbabilityMeasure SmoothNlsPath,
    (∃ L : ℕ → {r : ℝ // 0 < r},
        Tendsto (fun n => (L n).val) atTop atTop ∧
        Tendsto (fun n => periodicPathLaw p b hp hb β hβ (L n).val (L n).property) atTop (𝓝 P)) →
    (P : Measure SmoothNlsPath) (borelPathClass p a b) = 1 := by
  intro P ⟨L, hLtop, hconv⟩
  have hFP08 := NlsGge.Signed.Periodic.canonical_nls_invariant
  have hMO14 := NlsGge.InfiniteVolume.Moments.period_independent_derivative_moments
  have hMO01 := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
  have hFlow : PeriodicLawsConditional.FlowStatement := NlsGge.Signed.Periodic.actual_nls_flow_interface
  have hST02 := And.intro (NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1
    (NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ)
  let ν : (L : {L : ℝ // 0 < L}) → MeasureTheory.ProbabilityMeasure (NlsGge.Signed.Periodic.SmoothPeriodic L.val) :=
    fun L => periodicCanonicalLaw p b hp hb β hβ L.val L.property
  have hν : ∀ L : {L : ℝ // 0 < L}, NlsGge.Signed.Periodic.CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property
      (ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val)) :=
    fun L => (periodicCanonicalLaw_spec p b hp hb β hβ L.val L.property).1
  have hLseq : Tendsto L atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun r => ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hLtop r.val
    exact ⟨N, fun n hn => hN n hn⟩
  have hweak : Tendsto (fun n => (ν (L n)).map
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow (L n).val (L n).property).2.choose)
      atTop (𝓝 P) := by
    have heq : (fun n => (ν (L n)).map
        (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow (L n).val (L n).property).2.choose) =
        fun n => periodicPathLaw p b hp hb β hβ (L n).val (L n).property := by
      funext n
      apply Subtype.ext
      exact periodicPathLaw_eq_approved p b hp hb β hβ hFlow (L n).val (L n).property (ν (L n)) (hν (L n))
    rw [heq]
    exact hconv
  exact periodic_cluster_class_full_of_approved_inputs p a b β hp hb ha hap hβ hFP08 hMO14 hMO01 hFlow
    (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ) hST02 ν hν L hLseq P hweak

end NlsGge.InfiniteVolume.Nls

end

namespace NlsGge.InfiniteVolume.Nls
/-- the NS-02 class is Borel (NS-07 root, unconditional), so `P (borelPathClass p a b)` is a genuine measure value. -/
theorem ns02_borelPathClass_measurableSet (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1) :
    MeasurableSet (borelPathClass p a b) :=
  (measurableSet_canonicalPathClass_and_shift_invariant p a b hp hb ha hap).1
end NlsGge.InfiniteVolume.Nls
