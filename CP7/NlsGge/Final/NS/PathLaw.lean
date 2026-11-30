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

-- ===== p4-pathlaw/PeriodicPathLaw.lean (ec517560), imports removed =====

/-!
spec/DEFINITION_REGISTRY.md:582-601: "Pushforward of the cutoff-removed finite-period canonical law by the complete
smooth periodic cubic trajectory, extended periodically in space"; proposed `NlsGge.InfiniteVolume.Nls.periodicPathLaw`;
consumers NS-09, NS-14, NS-02, NS-05, NS-12.
Classification: the trajectory is LITERAL (the constructed physical flow `NlsFlow.physicalFlow`, written as a smooth
spacetime path); the fixed-period canonical law is a UNIQUE object (Classical.choose of the proved ∃! = ST-02's first
conjunct, i.e. FP-01 uniqueness); the path law is the LITERAL pushforward.
No competing object: the approved NS-05/NS-09 statements write the same law as `(ν L).map T` with
`T := (approved_flow_smooth_borel_trajectory hPeriodicFlow L hL).2.choose` and ν any FP-01 law; `periodicPathLaw_eq_approved`
proves that this expression IS `periodicPathLaw`, for every proof of the flow statement and every FP-01 law ν. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Nls

open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ContDiff

/-- The smooth periodic cubic trajectory of an L-periodic field, `(t, x) ↦ (S_L(t) u)(x)`, extended periodically in
space (the field is L-periodic). -/
def periodicTrajectory (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) : SmoothNlsPath :=
  ⟨fun q => (NlsGge.Signed.Periodic.NlsFlow.physicalFlow L hL q.1 u).val.toFun q.2,
    PeriodicLawsConditional.contDiff_physicalFlow L hL u⟩

/-- The approved conditional trajectory (chosen from the approved flow statement) IS the literal trajectory. -/
theorem periodicTrajectory_eq_approved (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L) :
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose =
      periodicTrajectory L hL := by
  funext u
  apply SmoothNlsPath.ext
  funext q
  rw [(PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose_spec.2.1 u q,
    PeriodicLawsConditional.approved_witness_eq_physicalFlow hFlow L hL q.1 u]
  rfl

theorem measurable_periodicTrajectory (L : ℝ) (hL : 0 < L) : Measurable (periodicTrajectory L hL) := by
  rw [← periodicTrajectory_eq_approved NlsGge.Signed.Periodic.actual_nls_flow_interface L hL]
  exact (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
    NlsGge.Signed.Periodic.actual_nls_flow_interface L hL).2.choose_spec.1

/-- `μ_{β,L}`: the unique fixed-period canonical law (FP-01 characterization), chosen from the proved ∃!. -/
def periodicCanonicalLaw (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) : ProbabilityMeasure (SmoothPeriodic L) :=
  Classical.choose ((NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1 ⟨L, hL⟩)

theorem periodicCanonicalLaw_spec (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) :
    IsFourierCanonicalLimit β L hL (periodicCanonicalLaw p b hp hb β hβ L hL : Measure (SmoothPeriodic L)) ∧
    ∀ ν : ProbabilityMeasure (SmoothPeriodic L),
      IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L)) → ν = periodicCanonicalLaw p b hp hb β hβ L hL :=
  ⟨(Classical.choose_spec ((NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1 ⟨L, hL⟩)).1,
    fun ν hν => (Classical.choose_spec
      ((NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1 ⟨L, hL⟩)).2 ν hν⟩

/-- `ℙ_{β,L}`: the pushforward of `μ_{β,L}` by the periodic trajectory (DEF-NS-PERIODIC-LAWS). -/
def periodicPathLaw (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) : ProbabilityMeasure SmoothNlsPath :=
  ⟨((periodicCanonicalLaw p b hp hb β hβ L hL : Measure (SmoothPeriodic L))).map (periodicTrajectory L hL),
    (Measure.isProbabilityMeasure_map_iff (measurable_periodicTrajectory L hL).aemeasurable).mpr inferInstance⟩

/-- Characterization / consistency with the approved NS-05 / NS-09 statements: for every proof of the approved flow
statement and every FP-01 law ν at period L, `ν` pushed forward by the approved trajectory is `periodicPathLaw`. -/
theorem periodicPathLaw_eq_approved (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (hFlow : PeriodicLawsConditional.FlowStatement) (L : ℝ) (hL : 0 < L)
    (ν : ProbabilityMeasure (SmoothPeriodic L))
    (hν : IsFourierCanonicalLimit β L hL (ν : Measure (SmoothPeriodic L))) :
    (ν : Measure (SmoothPeriodic L)).map
        (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory hFlow L hL).2.choose =
      (periodicPathLaw p b hp hb β hβ L hL : Measure SmoothNlsPath) := by
  rw [periodicTrajectory_eq_approved hFlow L hL, (periodicCanonicalLaw_spec p b hp hb β hβ L hL).2 ν hν]
  rfl

end NlsGge.InfiniteVolume.Nls

end
