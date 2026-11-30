import NlsGge.Signed.Retained.Birkhoff
import Mathlib
import NlsGge.Atomic.G6.G6024Sup2Core
import NlsGge.Atomic.G6.G6026SupCore
import NlsGge.Atomic.KST.KST065
import NlsGge.Birkhoff.BirkhoffAPI38
import NlsGge.Birkhoff.S04Moments38
import NlsGge.Hierarchy.RiccatiSmoothPeriodicSobolevCarrierFromFourierDecayRecovery30Third
import NlsGge.InfiniteVolume.Hierarchy.Classes
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalPeriodic
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariational
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms
import NlsGge.Hierarchy.Positive.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.Energy
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import NlsGge.InfiniteVolume.Hierarchy.Generators
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsJetPrincipal
import NlsGge.InfiniteVolume.Hierarchy.PathSpaces
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalForm
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormBridge
import NlsGge.Atomic.LIB.LIB035
import NlsGge.ThirdConsultation.Sobolev.Round5
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompatCore
import NlsGge.Hierarchy.Positive.Coercivity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.List.Perm.Basic
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalAnalytic
import NlsGge.Hierarchy.Positive.FormalResolvent
import NlsGge.Hierarchy.Positive.GradeChange
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Algebra.Polynomial.Degree.Operations
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalMatrix
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import NlsGge.Signed.Retained.PeriodicNlsFlow
import NlsGge.Signed.PeriodicInvarianceBorel
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import NlsGge.NLS38.ClassicalSolution38
import NlsGge.NLS38.PhaseGroup38
import NlsGge.Signed.IdentificationDefinitions
import NlsGge.Signed.PhysicalPeriodDefinitions
import NlsGge.Signed.PhysicalPeriodIdentities
import NlsGge.Signed.Retained.PeriodicNlsFlowUnit
import NlsGge.ThirdConsultation.G6.Round5
import NlsGge.ThirdConsultation.G6.SobolevBirkhoff
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompat
import NlsGge.ThirdConsultation.KO.Basic
import NlsGge.Signed.PeriodicInvarianceLimit
import NlsGge.Signed.SymbolDefinitions
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.FiniteGapChartDensity
import NlsGge.NLS38.TorusTwist38
import NlsGge.InfiniteVolume.Hierarchy.PeriodicNormalFormIdentification
import NlsGge.Signed.Retained.PeriodicNlsFlowPeriod
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FP01Signed
import NlsGge.Signed.FP05Main
import NlsGge.Signed.FP06Chain
import NlsGge.Signed.FiniteGapLimit
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import NlsGge.InfiniteVolume.Fields.LocalSpacesSmoothPolish
import NlsGge.InfiniteVolume.Fields.LocalSpacesInclusion
import NlsGge.InfiniteVolume.Fields.LocalSpacesExhaustion
import NlsGge.InfiniteVolume.Fields.LocalSpacesWeightedPolishClosed
import NlsGge.InfiniteVolume.Fields.LogWeighted
import NlsGge.InfiniteVolume.Fields.FourierLocalization
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportReconstruction
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization
import NlsGge.InfiniteVolume.PositiveEnergy.MultiplierDecay
import NlsGge.InfiniteVolume.Fields.LocalizationOperators
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import NlsGge.InfiniteVolume.Nls.PathSpaces
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UrysohnsLemma
import NlsGge.InfiniteVolume.Nls.Localization
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import Mathlib.Analysis.Complex.Exponential
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.MetricSpace.Polish
import NlsGge.InfiniteVolume.Probability.BorelInverse
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import NlsGge.Signed.PeriodicInvarianceCharges
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedTightness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NlsGge.Sobolev.WeightedProjection
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import NlsGge.InfiniteVolume.Fields.Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import NlsGge.Probability.Disintegration
import NlsGge.InfiniteVolume.Specification.Exterior
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Specification.GaussianClass
import NlsGge.InfiniteVolume.Specification.EnergyClass
import NlsGge.InfiniteVolume.Specification.CellToCircleAdapter
import NlsGge.Signed.ReferenceDefinitions
import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly
import NlsGge.Signed.Convexification
import NlsGge.InfiniteVolume.Specification.SP01FullAssembly
import NlsGge.Signed.ReferenceIndependenceFP07Uniqueness
import NlsGge.Signed.ReferenceIndependenceFP07Root
import NlsGge.Signed.IdentificationUniqueness
import NlsGge.InfiniteVolume.Hierarchy.BorelClassEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Set.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Function.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalLocal
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NlsGge.InfiniteVolume.Hierarchy.BorelClassShift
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
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic
import NlsGge.InfiniteVolume.Hierarchy.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAverage
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBilinear
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBridge
import NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound
import NlsGge.InfiniteVolume.Hierarchy.LocalizationInterpolation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationJoint
import NlsGge.InfiniteVolume.Hierarchy.LocalizationOperator
import NlsGge.InfiniteVolume.Hierarchy.LocalizationParam
import NlsGge.InfiniteVolume.Hierarchy.LocalizationSobolev
import NlsGge.InfiniteVolume.Hierarchy.LocalizationStructure
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTail
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime2
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTruncation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationVariation
import NlsGge.InfiniteVolume.Hierarchy.SobolevEmbedCLM
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxAssembly
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxCutoff
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxSobolev
import NlsGge.InfiniteVolume.Hierarchy.TemporalCompactSmooth
import NlsGge.InfiniteVolume.Hierarchy.TemporalDerivativeSlices
import NlsGge.InfiniteVolume.Hierarchy.TemporalDerivativeWords
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergy
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyEstimates
import NlsGge.InfiniteVolume.Hierarchy.TemporalEnergyWeights
import NlsGge.InfiniteVolume.Hierarchy.TemporalFiniteCoordinates
import NlsGge.InfiniteVolume.Hierarchy.TemporalGradedPowers
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertCutoff
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertFourier
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertPlancherel
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertSmooth
import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertSobolev
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetBounds
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalJetSup
import NlsGge.InfiniteVolume.Hierarchy.TemporalMixedRegularity
import NlsGge.InfiniteVolume.Hierarchy.TemporalMultilinearCoordinates
import NlsGge.InfiniteVolume.Hierarchy.TemporalPolynomialEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalRadiusOneFin
import NlsGge.InfiniteVolume.Hierarchy.TemporalRiccati
import NlsGge.InfiniteVolume.Hierarchy.TemporalRiccatiEvolution
import NlsGge.InfiniteVolume.Hierarchy.TemporalTimeBoxSobolev
import NlsGge.InfiniteVolume.Hierarchy.TemporalWeightedMixed
import NlsGge.InfiniteVolume.Hierarchy.TemporalWeightedWords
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
import NlsGge.Final.HI.PathLaw
import NlsGge.Final.HI.HI16

/-! ===== P3 HI-13 stage 1 (author P3, CP7, 2026-11-24).  Helper lemmas for `thm:HI-13` (08_periodic.tex:288-302 and
proof:HI-13): (i) Θ_{h,y}-invariance of Π_L and of every subsequential weak limit; (ii) Π(component-solution set) = 1
for every subsequential weak limit (closed set of Π_L-full measure, portmanteau); (iii) the moment bound
`E_μ ρ_{2k}(u;x) ≤ C (k+1)(k!)^4` for every μ with the ST-02 characterization (MO-01 at p = 4, b = 1, FP-08 translation
invariance, Tonelli, static convergence of the truncations `min(M, ρ_{2k}(·;x))`, monotone convergence).
Route deviation (recorded): weak-limit uniqueness uses mathlib `ext_of_forall_integral_eq_of_IsFiniteMeasure`
(HasOuterApproxClosed) in place of the source's closed-set pi-system argument (IN-MEASURE-UNIQUENESS); the full-measure
closed-set step uses mathlib portmanteau `ProbabilityMeasure.limsup_measure_closed_le_of_tendsto` in place of the
distance-function argument. -/

section P3HI13Stage1
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI13

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

/-! ### (i) invariance -/

theorem p3hi13_pathLaw_shift (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (L : ℝ) (hL : 0 < L)
    (h : FiniteTimes) (y : ℝ) :
    (hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL).map (shift h y) =
      hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL :=
  CP7HierarchyPeriodicR97.shiftInvariant_of_flowInvariant_and_translationInvariant hIN L hL _ h y
    (CP7HierarchyPeriodicR97.p2_flowInvarianceInput hIN c cminus cplus hcm hc L hL _
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).2.1 h)
    (CP7HierarchyPeriodicR97.p2_translate_invariant (CP7HierarchyPeriodicR97.positiveFactorialFour c) L hL _
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).2.1 y)

/-- a weak limit of shift-invariant laws is shift invariant (continuity of `shift h y`, HI-11) -/
theorem p3hi13_limit_shift_invariant (Λ : ℕ → Measure CompatiblePath) (P : Measure CompatiblePath)
    [IsProbabilityMeasure P]
    (hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun k => ∫ g, F g ∂(Λ k)) atTop (𝓝 (∫ g, F g ∂P)))
    (h : FiniteTimes) (y : ℝ) (hΛ : ∀ k, (Λ k).map (shift h y) = Λ k) :
    P.map (shift h y) = P := by
  have hcont := continuous_shift h y
  haveI : IsProbabilityMeasure (P.map (shift h y)) :=
    (Measure.isProbabilityMeasure_map_iff hcont.measurable.aemeasurable).2 inferInstance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map hcont.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  have h1 := hconv (F.compContinuous ⟨shift h y, hcont⟩)
  have heq : ∀ k, ∫ g, (F.compContinuous ⟨shift h y, hcont⟩) g ∂(Λ k) = ∫ g, F g ∂(Λ k) := by
    intro k
    show ∫ g, F (shift h y g) ∂(Λ k) = _
    rw [← integral_map hcont.measurable.aemeasurable F.continuous.aestronglyMeasurable, hΛ k]
  simp only [heq] at h1
  exact tendsto_nhds_unique h1 (hconv F)

/-- a closed set of full measure for every approximant has full measure for the weak limit (portmanteau) -/
theorem p3hi13_limit_closed_full (Λ : ℕ → Measure CompatiblePath) (hΛp : ∀ k, IsProbabilityMeasure (Λ k))
    (P : Measure CompatiblePath) [IsProbabilityMeasure P]
    (hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun k => ∫ g, F g ∂(Λ k)) atTop (𝓝 (∫ g, F g ∂P)))
    (S : Set CompatiblePath) (hS : IsClosed S) (hΛS : ∀ k, Λ k S = 1) : P S = 1 := by
  let μs : ℕ → ProbabilityMeasure CompatiblePath := fun k => ⟨Λ k, hΛp k⟩
  let μ : ProbabilityMeasure CompatiblePath := ⟨P, inferInstance⟩
  have hlim : Tendsto μs atTop (𝓝 μ) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hconv
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hS
  have hle : (1 : ℝ≥0∞) ≤ P S := by
    calc (1 : ℝ≥0∞) = atTop.limsup (fun _ : ℕ => (1 : ℝ≥0∞)) := (limsup_const 1).symm
      _ = atTop.limsup (fun k => ((μs k : ProbabilityMeasure CompatiblePath) : Measure CompatiblePath) S) := by
          congr 1
          funext k
          exact (hΛS k).symm
      _ ≤ _ := h
  exact le_antisymm prob_le_one hle

theorem p3hi13_pathLaw_componentSolution (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0)
    (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (L : ℝ) (hL : 0 < L) :
    hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL {f | IsComponentSolution f} = 1 := by
  haveI := (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
  rw [hierarchyPeriodicPathLaw, Measure.map_apply (CP7HierarchyPeriodicR97.measurable_rawCompatiblePath hIN L hL)
    isClosed_componentSolution.measurableSet]
  have hpre : CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL ⁻¹' {f | IsComponentSolution f} = Set.univ :=
    Set.eq_univ_of_forall fun u => CP7PeriodicLawsRawProbe.rawCompatiblePath_isComponentSolution hIN L hL u
  rw [hpre, measure_univ]

/-! ### (iii) the moment bound under every μ with the ST-02 characterization -/

theorem p3hi13_density_nonneg (k : ℕ) (u : ℝ → ℂ) (x : ℝ) : 0 ≤ NlsGge.Hierarchy.Positive.density k u x := by
  unfold NlsGge.Hierarchy.Positive.density
  exact Finset.sum_nonneg fun m _ => pow_nonneg (norm_nonneg _) 2

theorem p3hi13_smoothLocal_contDiff (v : NlsGge.InfiniteVolume.SmoothLocal) : ContDiff ℝ ∞ v.toFun :=
  contDiffOn_univ.mp (by simpa only [TopologicalSpace.Opens.coe_top] using v.contDiffOn)

theorem p3hi13_continuous_deriv_local (m : ℕ) (x : ℝ) :
    Continuous (fun v : NlsGge.InfiniteVolume.SmoothLocal => iteratedDeriv m v.toFun x) := by
  have hj : Continuous (fun v : NlsGge.InfiniteVolume.SmoothLocal => NlsGge.InfiniteVolume.SmoothField.jet m v) :=
    NlsGge.InfiniteVolume.SmoothField.continuous_jet m
  exact (continuous_eval_const (⟨x, Set.mem_univ x⟩ : ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))).comp hj

theorem p3hi13_continuous_density_local (k : ℕ) (x : ℝ) :
    Continuous (fun v : NlsGge.InfiniteVolume.SmoothLocal => NlsGge.Hierarchy.Positive.density k v.toFun x) := by
  have e : (fun v : NlsGge.InfiniteVolume.SmoothLocal => NlsGge.Hierarchy.Positive.density k v.toFun x) =
      fun v => MvPolynomial.eval (NlsGge.Hierarchy.Positive.realJet k v.toFun x) (NlsGge.Hierarchy.Positive.rhoPoly k) :=
    funext fun v => NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly (p3hi13_smoothLocal_contDiff v) k x
  rw [e]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun w => ?_)
  rcases w with ⟨i, b⟩
  cases b
  · simp only [NlsGge.Hierarchy.Positive.realJet, Bool.false_eq_true, ↓reduceIte]
    exact Complex.continuous_re.comp (p3hi13_continuous_deriv_local (i : ℕ) x)
  · simp only [NlsGge.Hierarchy.Positive.realJet, ↓reduceIte]
    exact Complex.continuous_im.comp (p3hi13_continuous_deriv_local (i : ℕ) x)

theorem p3hi13_continuous_density_periodic (L : ℝ) (k : ℕ) :
    Continuous (fun q : NlsGge.Signed.Periodic.SmoothPeriodic L × ℝ =>
      NlsGge.Hierarchy.Positive.density k q.1.val.toFun q.2) := by
  have e : (fun q : NlsGge.Signed.Periodic.SmoothPeriodic L × ℝ =>
      NlsGge.Hierarchy.Positive.density k q.1.val.toFun q.2) =
      fun q => MvPolynomial.eval (NlsGge.Hierarchy.Positive.realJet k q.1.val.toFun q.2)
        (NlsGge.Hierarchy.Positive.rhoPoly k) :=
    funext fun q => NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly
      (NlsGge.Signed.Periodic.smoothPeriodic_contDiff L q.1) k q.2
  rw [e]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun w => ?_)
  rcases w with ⟨i, b⟩
  cases b
  · simp only [NlsGge.Hierarchy.Positive.realJet, Bool.false_eq_true, ↓reduceIte]
    exact Complex.continuous_re.comp (NlsGge.InfiniteVolume.Moments.P1MO14.continuous_deriv_eval L (i : ℕ))
  · simp only [NlsGge.Hierarchy.Positive.realJet, ↓reduceIte]
    exact Complex.continuous_im.comp (NlsGge.InfiniteVolume.Moments.P1MO14.continuous_deriv_eval L (i : ℕ))

/-- FP-08 translation invariance of the pointwise density mean -/
theorem p3hi13_density_mean_translate (c : ℕ → ℝ≥0) (L : ℝ) (hL : 0 < L)
    (μ : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L)) (hμp : IsProbabilityMeasure μ)
    (hcan : NlsGge.Signed.Periodic.CP7FP01Probe.IsFourierCanonicalLimit
      (CP7HierarchyPeriodicR97.positiveFactorialFour c) L hL μ) (k : ℕ) (x y : ℝ) :
    ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun y) ∂μ =
      ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x) ∂μ := by
  have hcont := p3hi13_continuous_density_periodic L k
  have hgm : Measurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x)) :=
    ENNReal.measurable_ofReal.comp (hcont.comp (Continuous.prodMk continuous_id continuous_const)).measurable
  have hT := CP7HierarchyPeriodicR97.p2_translate_invariant (CP7HierarchyPeriodicR97.positiveFactorialFour c)
    L hL μ hμp hcan (y - x)
  conv_rhs => rw [← hT]
  rw [lintegral_map hgm (CP7HierarchyPeriodicR97.measurable_periodTranslate L (y - x))]
  refine lintegral_congr fun u => ?_
  have htf : (NlsGge.Signed.Periodic.periodTranslate L (y - x) u).val.toFun =
      fun z => u.val.toFun (z + (y - x)) := rfl
  rw [htf, NlsGge.Signed.Periodic.Invariance.density_translate, add_sub_cancel]

/-- one period of the density integrates to the charge (IN-POSITIVE-DENSITIES is definitional here) -/
theorem p3hi13_density_Ioc (L : ℝ) (hL : 0 < L) (k : ℕ) (u : NlsGge.Signed.Periodic.SmoothPeriodic L) :
    ∫⁻ y in Set.Ioc 0 L, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun y) =
      ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge k L u.val.toFun) := by
  have hcu : Continuous (NlsGge.Hierarchy.Positive.density k u.val.toFun) :=
    NlsGge.Hierarchy.Positive.continuous_density (NlsGge.Signed.Periodic.smoothPeriodic_contDiff L u) k
  have hint : IntegrableOn (NlsGge.Hierarchy.Positive.density k u.val.toFun) (Set.Ioc 0 L) :=
    (hcu.integrableOn_Icc (a := 0) (b := L)).mono_set Set.Ioc_subset_Icc_self
  rw [NlsGge.Hierarchy.Positive.periodCharge, intervalIntegral.integral_of_le hL.le,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => p3hi13_density_nonneg k _ y)]

/-- Tonelli: (pointwise mean) × L = charge mean -/
theorem p3hi13_density_mean_mul (c : ℕ → ℝ≥0) (L : ℝ) (hL : 0 < L)
    (μ : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L)) (hμp : IsProbabilityMeasure μ)
    (hcan : NlsGge.Signed.Periodic.CP7FP01Probe.IsFourierCanonicalLimit
      (CP7HierarchyPeriodicR97.positiveFactorialFour c) L hL μ) (k : ℕ) (x : ℝ) :
    (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x) ∂μ) * ENNReal.ofReal L =
      NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt k L μ := by
  haveI := hμp
  have hjoint : Measurable (Function.uncurry fun (u : NlsGge.Signed.Periodic.SmoothPeriodic L) (y : ℝ) =>
      ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun y)) :=
    ENNReal.measurable_ofReal.comp (p3hi13_continuous_density_periodic L k).measurable
  have hton := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc (0 : ℝ) L))
    (f := fun (u : NlsGge.Signed.Periodic.SmoothPeriodic L) (y : ℝ) =>
      ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun y)) hjoint.aemeasurable
  have hy : ∀ y : ℝ, (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x) ∂μ) =
      ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun y) ∂μ :=
    fun y => (p3hi13_density_mean_translate c L hL μ hμp hcan k x y).symm
  have hper : ∀ u : NlsGge.Signed.Periodic.SmoothPeriodic L,
      ∫⁻ y in Set.Ioc 0 L, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun y) =
        ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge k L u.val.toFun) := p3hi13_density_Ioc L hL k
  calc (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x) ∂μ) * ENNReal.ofReal L
      = ∫⁻ _ in Set.Ioc (0 : ℝ) L, ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x) ∂μ := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ = ∫⁻ y in Set.Ioc (0 : ℝ) L, ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun y) ∂μ :=
        lintegral_congr hy
    _ = ∫⁻ u, (∫⁻ y in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun y)) ∂μ :=
        hton.symm
    _ = ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge k L u.val.toFun) ∂μ := lintegral_congr hper
    _ = NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt k L μ := by
        unfold NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt
        rfl

/-- the real algebra: `I·L = cm`, `cm < ⊤`, MO-01 at `p = 4, b = 1` give `I ≤ CW (k+1)(k!)^4` -/
theorem p3hi13_mean_bound_of_mul (I cm : ℝ≥0∞) (L CW : ℝ) (hL : 0 < L) (k : ℕ)
    (hkey : I * ENNReal.ofReal L = cm) (hfin : cm < ⊤)
    (hb : NlsGge.Signed.factorialWeight 4 1 k / L * cm.toReal ≤ CW * ((k : ℝ) + 1) ^ ((4 : ℝ) / 2 - 1)) :
    I ≤ ENNReal.ofReal (CW * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4)) := by
  have hL0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  have hItop : I < ⊤ := ENNReal.lt_top_of_mul_ne_top_left (by rw [hkey]; exact hfin.ne) hL0
  have hIL : I.toReal * L = cm.toReal := by
    rw [← hkey, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]
  have hw : NlsGge.Signed.factorialWeight 4 1 k = 1 / ((k.factorial : ℝ) ^ 4) := by
    unfold NlsGge.Signed.factorialWeight
    rw [one_pow, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hf : (0 : ℝ) < (k.factorial : ℝ) ^ 4 := by
    have : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  rw [hw, show (4 : ℝ) / 2 - 1 = 1 by norm_num, Real.rpow_one, ← hIL] at hb
  have hLne : L ≠ 0 := hL.ne'
  have e : 1 / (k.factorial : ℝ) ^ 4 / L * (I.toReal * L) = I.toReal / (k.factorial : ℝ) ^ 4 := by
    field_simp
  rw [e, div_le_iff₀ hf] at hb
  rw [← ENNReal.ofReal_toReal hItop.ne]
  exact ENNReal.ofReal_le_ofReal hb

/-- fixed-period pointwise density mean (MO-01 + FP-08 translation invariance + Tonelli); finiteness first -/
theorem p3hi13_density_mean_le (c : ℕ → ℝ≥0) (L : ℝ) (hL : 0 < L)
    (μ : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L)) (hμp : IsProbabilityMeasure μ)
    (hcan : NlsGge.Signed.Periodic.CP7FP01Probe.IsFourierCanonicalLimit
      (CP7HierarchyPeriodicR97.positiveFactorialFour c) L hL μ)
    (CW : ℝ) (k : ℕ) (x : ℝ)
    (hfin : NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt k L μ < ⊤)
    (hb : NlsGge.Signed.factorialWeight 4 1 k / L *
      (NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt k L μ).toReal ≤ CW * ((k : ℝ) + 1) ^ ((4 : ℝ) / 2 - 1)) :
    ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x) ∂μ ≤
      ENNReal.ofReal (CW * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4)) :=
  p3hi13_mean_bound_of_mul _ _ L CW hL k (p3hi13_density_mean_mul c L hL μ hμp hcan k x) hfin hb

/-- **the moment conjunct of HI-13** (one constant before `μ, k, x`) -/
theorem p3hi13_moment (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) :
    ∃ C : ℝ, ∀ μ : MeasureTheory.ProbabilityMeasure NlsGge.InfiniteVolume.SmoothLocal,
      (∀ ν : (L : {L : ℝ // 0 < L}) → MeasureTheory.ProbabilityMeasure (NlsGge.Signed.Periodic.SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, NlsGge.Signed.Periodic.CP7FP01Probe.IsFourierCanonicalLimit
          (CP7HierarchyPeriodicR97.positiveFactorialFour c) L.val L.property
          (ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction NlsGge.InfiniteVolume.SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : NlsGge.Signed.Periodic.SmoothPeriodic L.val, f u.val
              ∂(ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val)))
            atTop (𝓝 (∫ v : NlsGge.InfiniteVolume.SmoothLocal, f v ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal)))) →
      ∀ (k : ℕ) (x : ℝ),
        ∫⁻ v, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x)
            ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) ≤
          ENNReal.ofReal (C * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4)) := by
  obtain ⟨CW, hCW0, hMO⟩ := NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds.1 4 1 (by norm_num) one_pos _
    (CP7HierarchyPeriodicR97.p2_positiveFactorialFour_admissible c cminus cplus hcm hc)
  refine ⟨CW, fun μ hμ k x => ?_⟩
  have hC'0 : 0 ≤ CW * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4) :=
    mul_nonneg (mul_nonneg hCW0 (by positivity)) (by positivity)
  have hA : ∀ (L : ℝ) (hL1 : 1 ≤ L), ∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x)
      ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L (lt_of_lt_of_le one_pos hL1)) ≤
        ENNReal.ofReal (CW * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4)) := by
    intro L hL1
    obtain ⟨hfin, hb⟩ := hMO k L hL1 _
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L (lt_of_lt_of_le one_pos hL1)).2.1
    exact p3hi13_density_mean_le c L (lt_of_lt_of_le one_pos hL1) _
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L (lt_of_lt_of_le one_pos hL1)).1
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L (lt_of_lt_of_le one_pos hL1)).2.1 CW k x hfin hb
  let ν : (L : {L : ℝ // 0 < L}) → MeasureTheory.ProbabilityMeasure (NlsGge.Signed.Periodic.SmoothPeriodic L.val) :=
    fun L => ⟨hierarchyCanonicalLaw c cminus cplus hcm hc L.val L.property,
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L.val L.property).1⟩
  have hlim := hμ ν (fun L => (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L.val L.property).2.1)
  have hdc := p3hi13_continuous_density_local k x
  have htr : ∀ M : ℕ, ∫⁻ v, ENNReal.ofReal (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x))
      ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) ≤
        ENNReal.ofReal (CW * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4)) := by
    intro M
    have hmn : ∀ v : NlsGge.InfiniteVolume.SmoothLocal,
        0 ≤ min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x) := fun v =>
      le_min (Nat.cast_nonneg M) (p3hi13_density_nonneg k _ x)
    let g : BoundedContinuousFunction NlsGge.InfiniteVolume.SmoothLocal ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun v => min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x), continuous_const.min hdc⟩ M
        (fun v w => by
          show dist (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x))
            (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k w.toFun x)) ≤ M
          have h1 := min_le_left (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x)
          have h2 := min_le_left (M : ℝ) (NlsGge.Hierarchy.Positive.density k w.toFun x)
          have h3 := hmn v
          have h4 := hmn w
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith)
    have hgn : ∀ v, 0 ≤ g v := hmn
    have hev : ∀ᶠ L in (atTop : Filter {L : ℝ // 0 < L}),
        ∫ u : NlsGge.Signed.Periodic.SmoothPeriodic L.val, g u.val
          ∂(ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val)) ≤
            CW * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4) := by
      refine Filter.eventually_atTop.2 ⟨⟨1, one_pos⟩, fun L hL => ?_⟩
      have hL1 : (1 : ℝ) ≤ L.val := hL
      haveI : IsProbabilityMeasure (ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val)) :=
        (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L.val L.property).1
      have hgi : Integrable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L.val => g u.val)
          (ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val)) :=
        (g.compContinuous ⟨Subtype.val, continuous_subtype_val⟩).integrable _
      have hmono : ∀ u : NlsGge.Signed.Periodic.SmoothPeriodic L.val, ENNReal.ofReal (g u.val) ≤
          ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k u.val.toFun x) := fun u =>
        ENNReal.ofReal_le_ofReal (min_le_right _ _)
      calc ∫ u : NlsGge.Signed.Periodic.SmoothPeriodic L.val, g u.val
            ∂(ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val))
          = (∫⁻ u, ENNReal.ofReal (g u.val) ∂(ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val))).toReal :=
            integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => hgn _) hgi.aestronglyMeasurable
        _ ≤ (ENNReal.ofReal (CW * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top ((lintegral_mono hmono).trans (hA L.val hL1))
        _ = CW * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4) := ENNReal.toReal_ofReal hC'0
    have hle := le_of_tendsto (hlim g) hev
    calc ∫⁻ v, ENNReal.ofReal (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x))
          ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal)
        = ∫⁻ v, ENNReal.ofReal (g v) ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) := rfl
      _ = ENNReal.ofReal (∫ v, g v ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal)) :=
          (ofReal_integral_eq_lintegral_ofReal (g.integrable _) (Eventually.of_forall hgn)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hle
  have hsup : ∀ v : NlsGge.InfiniteVolume.SmoothLocal,
      ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x) =
        ⨆ M : ℕ, ENNReal.ofReal (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x)) := fun v =>
    le_antisymm
      (le_iSup_of_le ⌈NlsGge.Hierarchy.Positive.density k v.toFun x⌉₊
        (ENNReal.ofReal_le_ofReal (le_min (Nat.le_ceil _) le_rfl)))
      (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  have hmeas : ∀ M : ℕ, Measurable (fun v : NlsGge.InfiniteVolume.SmoothLocal =>
      ENNReal.ofReal (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x))) := fun M =>
    ENNReal.measurable_ofReal.comp (continuous_const.min hdc).measurable
  have hmon : Monotone (fun (M : ℕ) (v : NlsGge.InfiniteVolume.SmoothLocal) =>
      ENNReal.ofReal (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x))) := by
    intro M N hMN v
    exact ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.2 hMN))
  calc ∫⁻ v, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x)
        ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal)
      = ∫⁻ v, ⨆ M : ℕ, ENNReal.ofReal (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x))
          ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) := lintegral_congr hsup
    _ = ⨆ M : ℕ, ∫⁻ v, ENNReal.ofReal (min (M : ℝ) (NlsGge.Hierarchy.Positive.density k v.toFun x))
          ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) := lintegral_iSup hmeas hmon
    _ ≤ _ := iSup_le htr

end NlsGge.InfiniteVolume.Hierarchy.P3HI13
end
end P3HI13Stage1


/-! ===== P3 HI-13 stage 2a (author P3, CP7, 2026-11-24): the marginal conjunct, from ST-02
(`NlsGge.Thermodynamic.canonical_smooth_weak_convergence`, integrated base) and IN-HP (flow invariance + the evaluation
identity).  For a subsequential weak limit P of Π_{L(φ k)}: ∫ f d(P ∘ E_h⁻¹) = lim ∫ f∘E_h dΠ_{L(φk)} = lim ∫ f dμ_{β,L(φk)}
= ∫ f dμ_β^∞, so every FP-01 family converges to the marginal (ST-02 convergence along all periods). -/

section P3HI13Stage2a
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI13

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

theorem p3hi13_continuous_evalShift (h : FiniteTimes) :
    Continuous (fun g : CompatiblePath => evaluateZero (shift h 0 g)) :=
  continuous_evaluateZero.comp (continuous_shift h 0)

/-- the time-`h` marginal of Π_L integrates every bounded continuous field test like μ_{β,L} -/
theorem p3hi13_pathLaw_marginal_integral (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0)
    (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (L : ℝ) (hL : 0 < L)
    (h : FiniteTimes) (f : BoundedContinuousFunction NlsGge.InfiniteVolume.SmoothLocal ℝ) :
    ∫ g, f (evaluateZero (shift h 0 g)) ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL) =
      ∫ u : NlsGge.Signed.Periodic.SmoothPeriodic L, f u.val ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := by
  have hE := p3hi13_continuous_evalShift h
  have hflow := CP7HierarchyPeriodicR97.p2_flowInvarianceInput hIN c cminus cplus hcm hc L hL _
    (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1 (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).2.1 h
  have hfv : Continuous (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L => f u.val) :=
    f.continuous.comp continuous_subtype_val
  have hfm : AEStronglyMeasurable (fun g : CompatiblePath => f (evaluateZero (shift h 0 g)))
      ((hierarchyCanonicalLaw c cminus cplus hcm hc L hL).map (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL)) :=
    (f.continuous.comp hE).aestronglyMeasurable
  rw [hierarchyPeriodicPathLaw, integral_map (CP7HierarchyPeriodicR97.measurable_rawCompatiblePath hIN L hL).aemeasurable
    hfm]
  have e : ∀ u : NlsGge.Signed.Periodic.SmoothPeriodic L,
      f (evaluateZero (shift h 0 (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u))) =
        f (CP7PeriodicLawsRawProbe.periodicFlow hIN L hL h u).val := fun u => by
    rw [CP7PeriodicLawsRawProbe.evaluateZero_shift_rawCompatiblePath]
  rw [integral_congr_ae (Eventually.of_forall e)]
  conv_rhs => rw [← hflow]
  rw [integral_map (CP7HierarchyPeriodicR97.measurable_periodicFlow hIN L hL h).aemeasurable hfv.aestronglyMeasurable]

/-- **the marginal conjunct of HI-13** for one subsequential weak limit -/
theorem p3hi13_marginal (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLt : Tendsto L atTop atTop) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (P : Measure CompatiblePath) [IsProbabilityMeasure P]
    (hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
        atTop (𝓝 (∫ g, F g ∂P))) :
    ∀ h : FiniteTimes,
      ∀ ν : (L : {L : ℝ // 0 < L}) → MeasureTheory.ProbabilityMeasure (NlsGge.Signed.Periodic.SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, NlsGge.Signed.Periodic.CP7FP01Probe.IsFourierCanonicalLimit
          (CP7HierarchyPeriodicR97.positiveFactorialFour c) L.val L.property
          (ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction NlsGge.InfiniteVolume.SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : NlsGge.Signed.Periodic.SmoothPeriodic L.val, f u.val
              ∂(ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val)))
            atTop (𝓝 (∫ v : NlsGge.InfiniteVolume.SmoothLocal, f v ∂(P.map
              (fun g => evaluateZero (shift h 0 g))))) := by
  intro h ν hν f
  obtain ⟨μinf, hμinf, -⟩ := (NlsGge.Thermodynamic.canonical_smooth_weak_convergence 4 1 (by norm_num) one_pos
    (CP7HierarchyPeriodicR97.positiveFactorialFour c)
    (CP7HierarchyPeriodicR97.p2_positiveFactorialFour_admissible c cminus cplus hcm hc)).2
  have hE := p3hi13_continuous_evalShift h
  let ν0 : (L : {L : ℝ // 0 < L}) → MeasureTheory.ProbabilityMeasure (NlsGge.Signed.Periodic.SmoothPeriodic L.val) :=
    fun L => ⟨hierarchyCanonicalLaw c cminus cplus hcm hc L.val L.property,
      (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L.val L.property).1⟩
  have h0 := hμinf ν0 (fun L => (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L.val L.property).2.1) f
  have hsub : Tendsto (fun k => (⟨L (φ k), hL (φ k)⟩ : {L : ℝ // 0 < L})) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 (hLt.comp hφ.tendsto_atTop)) b.val
    exact ⟨N, fun k hk => Subtype.coe_le_coe.1 (hN k hk)⟩
  have hseq := h0.comp hsub
  have hP := hconv (f.compContinuous ⟨fun g => evaluateZero (shift h 0 g), hE⟩)
  have heq : ∀ k, ∫ g, (f.compContinuous ⟨fun g => evaluateZero (shift h 0 g), hE⟩) g
      ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))) =
      ∫ u : NlsGge.Signed.Periodic.SmoothPeriodic (L (φ k)), f u.val
        ∂(hierarchyCanonicalLaw c cminus cplus hcm hc (L (φ k)) (hL (φ k))) := fun k =>
    p3hi13_pathLaw_marginal_integral hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k)) h f
  simp only [heq] at hP
  have hlimeq : ∫ g, (f.compContinuous ⟨fun g => evaluateZero (shift h 0 g), hE⟩) g ∂P =
      ∫ u : NlsGge.InfiniteVolume.SmoothLocal, f u ∂(μinf : Measure NlsGge.InfiniteVolume.SmoothLocal) :=
    tendsto_nhds_unique hP hseq
  have hmap : ∫ v : NlsGge.InfiniteVolume.SmoothLocal, f v ∂(P.map (fun g => evaluateZero (shift h 0 g))) =
      ∫ u : NlsGge.InfiniteVolume.SmoothLocal, f u ∂(μinf : Measure NlsGge.InfiniteVolume.SmoothLocal) := by
    rw [integral_map hE.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    exact hlimeq
  rw [hmap]
  exact hμinf ν hν f

end NlsGge.InfiniteVolume.Hierarchy.P3HI13
end
end P3HI13Stage2a


/-! ===== P3 HI-13 stage 2b (author P3, CP7, 2026-11-24): fixed-level compactness (proof:HI-13, "K_n is compact").
For bounds `A k m ≥ 0`, the set of level paths whose full `k`-th differential is bounded by `A k m` on the closed ball of
radius `m` is compact.  Route: the closed full-jet embedding of HI-11 (`isEmbedding_fullJet`, `isClosed_range_fullJet`);
each coordinate family is bounded and uniformly Lipschitz on every ball (mean value with
`‖fderiv (D^k f)‖ = ‖D^{k+1} f‖`), hence relatively compact by Arzelà–Ascoli (mathlib
`ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`, compact-open = uniform convergence on compacts); Tychonoff;
closed subset.  This is the source's sequential argument in its standard compact form (route note). -/

section P3HI13Stage2b
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI13

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal ContDiff

theorem p3hi13_isClosedEmbedding_uniformOnFun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [NormedAddCommGroup F] :
    IsClosedEmbedding (UniformOnFun.ofFun {K : Set E | IsCompact K} ∘ (DFunLike.coe : C(E, F) → E → F)) := by
  refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
  have h : Set.range (UniformOnFun.ofFun {K : Set E | IsCompact K} ∘ (DFunLike.coe : C(E, F) → E → F)) =
      Set.range (ContinuousMap.toUniformOnFunIsCompact (α := E) (β := F)) := rfl
  rw [h, ContinuousMap.range_toUniformOnFunIsCompact]
  exact UniformOnFun.isClosed_setOfPred_continuous
    (IsCoherentWith.of_nhds fun x => ⟨closedBall x 1, isCompact_closedBall x 1, closedBall_mem_nhds x one_pos⟩)

/-- the coordinate set: bounded by `A k m` and `A (k+1) m`-Lipschitz on the ball of radius `m`, for every `m` -/
def p3hi13_S (n k : ℕ) (A : ℕ → ℕ → ℝ) : Set C((Fin (n + 1) → ℝ) × ℝ, LevelPath.FullDerivative n k) :=
  {g | ∀ (m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m → ‖g z‖ ≤ A k m ∧
    ∀ w : (Fin (n + 1) → ℝ) × ℝ, ‖w‖ ≤ m → ‖g z - g w‖ ≤ A (k + 1) m * ‖z - w‖}

theorem p3hi13_isCompact_closure_S (n k : ℕ) (A : ℕ → ℕ → ℝ) (hA : ∀ k m, 0 ≤ A k m) :
    IsCompact (closure (p3hi13_S n k A)) := by
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := {K : Set ((Fin (n + 1) → ℝ) × ℝ) | IsCompact K})
    (fun K hK => hK) p3hi13_isClosedEmbedding_uniformOnFun ?_ ?_
  · intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    have hKm : K ⊆ closedBall (0 : (Fin (n + 1) → ℝ) × ℝ) (⌈r⌉₊ : ℝ) :=
      hr.trans (closedBall_subset_closedBall (Nat.le_ceil r))
    have hL : ∀ g : p3hi13_S n k A, LipschitzOnWith ⟨A (k + 1) ⌈r⌉₊, hA _ _⟩
        (⇑(g : C((Fin (n + 1) → ℝ) × ℝ, LevelPath.FullDerivative n k))) (closedBall 0 (⌈r⌉₊ : ℝ)) := by
      intro g
      refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact (g.2 ⌈r⌉₊ z (mem_closedBall_zero_iff.1 hz)).2 w (mem_closedBall_zero_iff.1 hw)
    exact ((LipschitzOnWith.uniformEquicontinuousOn _ _ hL).equicontinuousOn).mono hKm
  · intro K _ x _
    refine ⟨closedBall 0 (A k ⌈‖x‖⌉₊), isCompact_closedBall _ _, fun g hg => ?_⟩
    exact mem_closedBall_zero_iff.2 (hg ⌈‖x‖⌉₊ x (Nat.le_ceil _)).1

theorem p3hi13_fullJet_mem_S {n : ℕ} (A : ℕ → ℕ → ℝ) (u : LevelPath n)
    (hu : ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m → ‖LevelPath.fullJet k u z‖ ≤ A k m) (k : ℕ) :
    LevelPath.fullJet k u ∈ p3hi13_S n k A := by
  intro m z hz
  refine ⟨hu k m z hz, fun w hw => ?_⟩
  have hdiff : ∀ x ∈ closedBall (0 : (Fin (n + 1) → ℝ) × ℝ) (m : ℝ),
      DifferentiableAt ℝ (iteratedFDeriv ℝ k u.toFun) x := fun x _ =>
    u.contDiff.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top k) x
  have hbd : ∀ x ∈ closedBall (0 : (Fin (n + 1) → ℝ) × ℝ) (m : ℝ),
      ‖fderiv ℝ (iteratedFDeriv ℝ k u.toFun) x‖ ≤ A (k + 1) m := fun x hx => by
    rw [norm_fderiv_iteratedFDeriv]
    exact hu (k + 1) m x (mem_closedBall_zero_iff.1 hx)
  exact (convex_closedBall (0 : (Fin (n + 1) → ℝ) × ℝ) (m : ℝ)).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hz)

/-- **fixed-level compactness**: the full-differential bound set is compact in the HI-11 level space -/
theorem p3hi13_isCompact_levelSet (n : ℕ) (A : ℕ → ℕ → ℝ) (hA : ∀ k m, 0 ≤ A k m) :
    IsCompact {u : LevelPath n | ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m →
      ‖LevelPath.fullJet k u z‖ ≤ A k m} := by
  rw [(LevelPath.isEmbedding_fullJet (n := n)).isCompact_iff]
  have hC : IsClosed {G : ∀ k, C((Fin (n + 1) → ℝ) × ℝ, LevelPath.FullDerivative n k) |
      ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m → ‖G k z‖ ≤ A k m} := by
    have e : {G : ∀ k, C((Fin (n + 1) → ℝ) × ℝ, LevelPath.FullDerivative n k) |
        ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m → ‖G k z‖ ≤ A k m} =
        ⋂ (k : ℕ), ⋂ (m : ℕ), ⋂ (z : (Fin (n + 1) → ℝ) × ℝ), ⋂ (_ : ‖z‖ ≤ (m : ℝ)),
          {G : ∀ k, C((Fin (n + 1) → ℝ) × ℝ, LevelPath.FullDerivative n k) | ‖G k z‖ ≤ A k m} := by
      ext G
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [e]
    exact isClosed_iInter fun k => isClosed_iInter fun m => isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le (((continuous_eval_const z).comp (continuous_apply k)).norm) continuous_const
  have himg : (fun u : LevelPath n => fun k => LevelPath.fullJet k u) ''
      {u : LevelPath n | ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m → ‖LevelPath.fullJet k u z‖ ≤ A k m} =
      Set.range (fun u : LevelPath n => fun k => LevelPath.fullJet k u) ∩
        {G : ∀ k, C((Fin (n + 1) → ℝ) × ℝ, LevelPath.FullDerivative n k) |
          ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m → ‖G k z‖ ≤ A k m} := by
    ext G
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, rfl⟩, hu⟩
    · rintro ⟨⟨u, rfl⟩, hG⟩
      exact ⟨u, hG, rfl⟩
  have hsub : (fun u : LevelPath n => fun k => LevelPath.fullJet k u) ''
      {u : LevelPath n | ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m → ‖LevelPath.fullJet k u z‖ ≤ A k m} ⊆
      Set.pi Set.univ (fun k => closure (p3hi13_S n k A)) := by
    rintro _ ⟨u, hu, rfl⟩ k _
    exact subset_closure (p3hi13_fullJet_mem_S A u hu k)
  refine (isCompact_univ_pi fun k => p3hi13_isCompact_closure_S n k A hA).of_isClosed_subset ?_ hsub
  rw [himg]
  exact (LevelPath.isClosed_range_fullJet (n := n)).inter hC

end NlsGge.InfiniteVolume.Hierarchy.P3HI13
end
end P3HI13Stage2b


/-! ===== P3 HI-13 stage 2c (author P3, CP7, 2026-11-24): fixed-level tightness of Π_L on the tail L ≥ 1.
`‖D^k f‖ ≤ C_k Σ_words |∂^w f|` (finite-dimensional injectivity of the word values, HI-11), the HI-16 box conjunct at
`r = 1` over the unit spatial cells covering each ball, Markov, and a geometric choice of the bounds
(proof:HI-13: "choose finite bounds A_{n,k} ... failure probability at most η_n 2^{-k}"). -/

section P3HI13Stage2c
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI13

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal ContDiff

theorem p3hi13_opNorm_le_words (n k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ D : LevelPath.FullDerivative n k,
    ‖D‖ ≤ C * ∑ w : Fin k → Fin (n + 2), ‖D (fun i => LevelPath.coordinateDirection (w i))‖ := by
  obtain ⟨K, hK0, hK⟩ := (LevelPath.wordValues n k).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr (LevelPath.wordValues_injective n k))
  refine ⟨K, NNReal.coe_pos.2 hK0, fun D => ?_⟩
  have h1 := hK.le_mul_dist D 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun w _ => norm_nonneg _)).2 fun w => ?_
  exact Finset.single_le_sum (f := fun w : Fin k → Fin (n + 2) => ‖D (fun i => LevelPath.coordinateDirection (w i))‖)
    (fun w _ => norm_nonneg _) (Finset.mem_univ w)

theorem p3hi13_measurable_levelBoxSup (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ) (hr : 0 < r)
    (a b : Fin (n + 1) → ℝ) (j : ℤ) :
    Measurable (fun P : LevelPath n => ⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (j : ℝ) (j + 1),
      ENNReal.ofReal (‖P.jet α (t, x)‖ ^ r)) := by
  have hlsc : LowerSemicontinuous (fun P : LevelPath n => ⨆ t ∈ Set.Icc a b, ⨆ x ∈ Set.Icc (j : ℝ) (j + 1),
      ENNReal.ofReal (‖P.jet α (t, x)‖ ^ r)) := by
    refine lowerSemicontinuous_iSup fun t => lowerSemicontinuous_iSup fun _ =>
      lowerSemicontinuous_iSup fun x => lowerSemicontinuous_iSup fun _ => ?_
    exact (ENNReal.continuous_ofReal.comp ((((continuous_eval_const (t, x)).comp
      (LevelPath.continuous_jet α)).norm).rpow_const fun _ => Or.inr hr.le)).lowerSemicontinuous
  exact hlsc.measurable

/-- the cell functional dominating the full `k`-th differential on the ball of radius `m` -/
def p3hi13_g (n k m : ℕ) (C : ℝ) (P : LevelPath n) : ℝ≥0∞ :=
  ENNReal.ofReal C * ∑ w : Fin k → Fin (n + 2), ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
    ⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(m : ℝ)) (fun _ => (m : ℝ)), ⨆ x ∈ Set.Icc (j : ℝ) (j + 1),
      ENNReal.ofReal (‖P.jet ⟨k, w⟩ (t, x)‖ ^ (1 : ℝ))

theorem p3hi13_measurable_g (n k m : ℕ) (C : ℝ) : Measurable (p3hi13_g n k m C) :=
  (Finset.measurable_sum _ fun w _ => Finset.measurable_sum _ fun j _ =>
    p3hi13_measurable_levelBoxSup n ⟨k, w⟩ 1 one_pos _ _ j).const_mul _

theorem p3hi13_fullJet_le_g (n k m : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ D : LevelPath.FullDerivative n k,
      ‖D‖ ≤ C * ∑ w : Fin k → Fin (n + 2), ‖D (fun i => LevelPath.coordinateDirection (w i))‖)
    (P : LevelPath n) (z : (Fin (n + 1) → ℝ) × ℝ) (hz : ‖z‖ ≤ m) :
    ENNReal.ofReal ‖LevelPath.fullJet k P z‖ ≤ p3hi13_g n k m C P := by
  obtain ⟨t, x⟩ := z
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht : t ∈ Set.Icc (fun _ : Fin (n + 1) => -(m : ℝ)) (fun _ => (m : ℝ)) := by
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    have hti : ∀ i, |t i| ≤ m := fun i =>
      ((Real.norm_eq_abs (t i)).symm.le.trans (norm_le_pi_norm t i)).trans ((norm_fst_le (t, x)).trans hz)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · show -(m : ℝ) ≤ t i
      linarith [neg_abs_le (t i), hti i]
    · show t i ≤ (m : ℝ)
      linarith [le_abs_self (t i), hti i]
  have hx : |x| ≤ m := (Real.norm_eq_abs x).symm.le.trans ((norm_snd_le (t, x)).trans hz)
  have hj : ⌊x⌋ ∈ Finset.Icc (-(m : ℤ)) m := by
    rw [Finset.mem_Icc]
    constructor
    · exact Int.le_floor.2 (by push_cast; linarith [neg_abs_le x])
    · have : (⌊x⌋ : ℝ) ≤ m := (Int.floor_le x).trans (by linarith [le_abs_self x])
      exact_mod_cast this
  have hxj : x ∈ Set.Icc (⌊x⌋ : ℝ) (⌊x⌋ + 1) := ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hD := hC (LevelPath.fullJet k P (t, x))
  calc ENNReal.ofReal ‖LevelPath.fullJet k P (t, x)‖
      ≤ ENNReal.ofReal (C * ∑ w : Fin k → Fin (n + 2), ‖P.jet ⟨k, w⟩ (t, x)‖) := ENNReal.ofReal_le_ofReal hD
    _ = ENNReal.ofReal C * ∑ w : Fin k → Fin (n + 2), ENNReal.ofReal ‖P.jet ⟨k, w⟩ (t, x)‖ := by
        rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_sum_of_nonneg (fun w _ => norm_nonneg _)]
    _ ≤ p3hi13_g n k m C P := by
        unfold p3hi13_g
        gcongr with w _
        refine le_trans ?_ (Finset.single_le_sum (f := fun j : ℤ =>
          ⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(m : ℝ)) (fun _ => (m : ℝ)), ⨆ x ∈ Set.Icc (j : ℝ) (j + 1),
            ENNReal.ofReal (‖P.jet ⟨k, w⟩ (t, x)‖ ^ (1 : ℝ))) (fun _ _ => zero_le) hj)
        refine le_iSup₂_of_le t ht (le_iSup₂_of_le x hxj ?_)
        rw [Real.rpow_one]

theorem p3hi13_g_lintegral (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (n k m : ℕ) (C : ℝ) (hC0 : 0 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∫⁻ f, p3hi13_g n k m C (f.val n) ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL) ≤
        ENNReal.ofReal M := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb := fun w : Fin k → Fin (n + 2) =>
    P3HI16.p3hi16_box hIN c cminus cplus hcm hc n ⟨k, w⟩ 1 one_pos (fun _ => -(m : ℝ)) (fun _ => (m : ℝ))
      (fun _ => by linarith)
  choose Cw hCw using hb
  have hnn : 0 ≤ ∑ w : Fin k → Fin (n + 2), ∑ j ∈ Finset.Icc (-(m : ℤ)) m, max (Cw w) 0 :=
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun j _ => le_max_right _ _
  refine ⟨C * ∑ w : Fin k → Fin (n + 2), ∑ j ∈ Finset.Icc (-(m : ℤ)) m, max (Cw w) 0, mul_nonneg hC0 hnn,
    fun L hL hL1 => ?_⟩
  haveI := (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
  have hlev : Measurable (fun f : CompatiblePath => f.val n) := (measurable_pi_apply n).comp measurable_subtype_coe
  have hmeasS : ∀ (w : Fin k → Fin (n + 2)) (j : ℤ), Measurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic L =>
      ⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(m : ℝ)) (fun _ => (m : ℝ)), ⨆ x ∈ Set.Icc (j : ℝ) (j + 1),
          ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet ⟨k, w⟩ (t, x)‖ ^ (1 : ℝ))) :=
    fun w j => (p3hi13_measurable_levelBoxSup n ⟨k, w⟩ 1 one_pos _ _ j).comp
      (hlev.comp (CP7HierarchyPeriodicR97.measurable_rawCompatiblePath hIN L hL))
  rw [hierarchyPeriodicPathLaw, lintegral_map (f := fun x : CompatiblePath => p3hi13_g n k m C (x.val n))
    ((p3hi13_measurable_g n k m C).comp hlev)
    (CP7HierarchyPeriodicR97.measurable_rawCompatiblePath hIN L hL)]
  calc _ = ∫⁻ u, ENNReal.ofReal C * ∑ w : Fin k → Fin (n + 2), ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          (⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(m : ℝ)) (fun _ => (m : ℝ)), ⨆ x ∈ Set.Icc (j : ℝ) (j + 1),
          ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet ⟨k, w⟩ (t, x)‖ ^ (1 : ℝ))) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := rfl
    _ = ENNReal.ofReal C * ∑ w : Fin k → Fin (n + 2), ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          ∫⁻ u, (⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(m : ℝ)) (fun _ => (m : ℝ)), ⨆ x ∈ Set.Icc (j : ℝ) (j + 1),
          ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL u).val n).jet ⟨k, w⟩ (t, x)‖ ^ (1 : ℝ))) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ (fun w _ => (Finset.measurable_sum _ fun j _ => hmeasS w j).aemeasurable)]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        exact lintegral_finsetSum' _ (fun j _ => (hmeasS w j).aemeasurable)
    _ ≤ ENNReal.ofReal C * ∑ w : Fin k → Fin (n + 2), ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          ENNReal.ofReal (max (Cw w) 0) := by
        gcongr with w _ j _
        exact (hCw w L hL hL1 j).2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = ENNReal.ofReal (C * ∑ w : Fin k → Fin (n + 2), ∑ j ∈ Finset.Icc (-(m : ℤ)) m, max (Cw w) 0) := by
        rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_sum_of_nonneg
          (fun w _ => Finset.sum_nonneg fun j _ => le_max_right _ _)]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => le_max_right _ _)]

/-- choice of geometric bounds: one failure set of measure `≤ η` for all the measures at once -/
theorem p3hi13_tail_choice {X ι : Type*} [MeasurableSpace X] (μs : ι → Measure X) (g : ℕ → X → ℝ≥0∞)
    (M : ℕ → ℝ) (hM : ∀ i j, ∫⁻ x, g j x ∂(μs i) ≤ ENNReal.ofReal (M j)) (hgm : ∀ j, Measurable (g j))
    (η : ℝ) (hη : 0 < η) :
    ∃ a : ℕ → ℝ, (∀ j, 0 < a j) ∧ ∀ i, μs i {x | ∃ j, ENNReal.ofReal (a j) ≤ g j x} ≤ ENNReal.ofReal η := by
  refine ⟨fun j => (max (M j) 0 + 1) * (2 * 2 ^ j) / η, fun j => by positivity, fun i => ?_⟩
  have hj : ∀ j, μs i {x | ENNReal.ofReal ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) ≤ g j x} ≤
      ENNReal.ofReal (η / 2 / 2 ^ j) := by
    intro j
    have ha : 0 < (max (M j) 0 + 1) * (2 * 2 ^ j) / η := by positivity
    have hX : 0 < max (M j) 0 + 1 := by positivity
    calc μs i {x | ENNReal.ofReal ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) ≤ g j x}
        ≤ (∫⁻ x, g j x ∂(μs i)) / ENNReal.ofReal ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) :=
          meas_ge_le_lintegral_div (hgm j).aemeasurable (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M j) / ENNReal.ofReal ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) :=
          ENNReal.div_le_div_right (hM i j) _
      _ = ENNReal.ofReal (M j / ((max (M j) 0 + 1) * (2 * 2 ^ j) / η)) := (ENNReal.ofReal_div_of_pos ha).symm
      _ ≤ ENNReal.ofReal (η / 2 / 2 ^ j) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : M j / ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) ≤
              (max (M j) 0 + 1) / ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) :=
            div_le_div_of_nonneg_right (by linarith [le_max_left (M j) 0]) ha.le
          have h2 : (max (M j) 0 + 1) / ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) = η / 2 / 2 ^ j := by
            field_simp
          linarith
  rw [Set.setOf_exists]
  calc μs i (⋃ j, {x | ENNReal.ofReal ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) ≤ g j x})
      ≤ ∑' j, μs i {x | ENNReal.ofReal ((max (M j) 0 + 1) * (2 * 2 ^ j) / η) ≤ g j x} := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (η / 2 / 2 ^ j) := ENNReal.tsum_le_tsum hj
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_geometric_two' η),
          tsum_geometric_two' η]

/-- **fixed-level tightness on the tail `L ≥ 1`** -/
theorem p3hi13_level_tight (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ K : Set (LevelPath n), IsCompact K ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL {f | f.val n ∉ K} ≤ ENNReal.ofReal η := by
  have hop := fun k => p3hi13_opNorm_le_words n k
  choose Ck hCk0 hCk using hop
  have hM := fun km : ℕ × ℕ => p3hi13_g_lintegral hIN c cminus cplus hcm hc n km.1 km.2 (Ck km.1) (hCk0 km.1).le
  choose M hM0 hMb using hM
  have hlev : Measurable (fun f : CompatiblePath => f.val n) := (measurable_pi_apply n).comp measurable_subtype_coe
  obtain ⟨a, ha0, hbad⟩ := p3hi13_tail_choice
    (fun L : {L : ℝ // 1 ≤ L} => hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L.val
      (lt_of_lt_of_le one_pos L.property))
    (fun j (f : CompatiblePath) => p3hi13_g n (Nat.pairEquiv.symm j).1 (Nat.pairEquiv.symm j).2
      (Ck (Nat.pairEquiv.symm j).1) (f.val n))
    (fun j => M (Nat.pairEquiv.symm j))
    (fun L j => hMb (Nat.pairEquiv.symm j) L.val (lt_of_lt_of_le one_pos L.property) L.property)
    (fun j => (p3hi13_measurable_g n _ _ _).comp hlev) η hη
  refine ⟨{u : LevelPath n | ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m →
      ‖LevelPath.fullJet k u z‖ ≤ a (Nat.pairEquiv (k, m))},
    p3hi13_isCompact_levelSet n (fun k m => a (Nat.pairEquiv (k, m))) (fun k m => (ha0 _).le),
    fun L hL hL1 => (measure_mono ?_).trans (hbad ⟨L, hL1⟩)⟩
  intro f hf
  have hf' : ¬ ∀ (k m : ℕ) (z : (Fin (n + 1) → ℝ) × ℝ), ‖z‖ ≤ m →
      ‖LevelPath.fullJet k (f.val n) z‖ ≤ a (Nat.pairEquiv (k, m)) := hf
  push_neg at hf'
  obtain ⟨k, m, z, hz, hlt⟩ := hf'
  refine ⟨Nat.pairEquiv (k, m), ?_⟩
  have e : Nat.pairEquiv.symm (Nat.pairEquiv (k, m)) = (k, m) := Equiv.symm_apply_apply _ _
  show ENNReal.ofReal (a (Nat.pairEquiv (k, m))) ≤ p3hi13_g n (Nat.pairEquiv.symm (Nat.pairEquiv (k, m))).1
    (Nat.pairEquiv.symm (Nat.pairEquiv (k, m))).2 (Ck (Nat.pairEquiv.symm (Nat.pairEquiv (k, m))).1) (f.val n)
  rw [e]
  exact (ENNReal.ofReal_le_ofReal hlt.le).trans (p3hi13_fullJet_le_g n k m (Ck k) (hCk0 k).le (hCk k) (f.val n) z hz)

end NlsGge.InfiniteVolume.Hierarchy.P3HI13
end
end P3HI13Stage2c


/-! ===== P3 HI-13 stage 3 (author P3, CP7, 2026-11-24): tightness of {Π_{L_n}} on 𝒞.
Level compacts `K_n` with `η_n = η/2/2^n` (stage 2c, tail `L ≥ 1`), the compact `𝒞 ∩ ∏ K_n` (closed subtype embedding,
Tychonoff), the union bound; the finitely many periods with `L_n < 1` are tight individually on the Polish space `𝒞`
(mathlib `isTightMeasureSet_singleton`; PB-12's individual-tightness clause), and a finite union of compacts is added. -/

section P3HI13Stage3
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI13

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

theorem p3hi13_exists_real_le (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
  by_cases htop : ε = ⊤
  · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
  · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩

/-- the tail bound on 𝒞: one compact for all `L ≥ 1` -/
theorem p3hi13_tail_tight (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (η : ℝ) (hη : 0 < η) :
    ∃ K : Set CompatiblePath, IsCompact K ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL Kᶜ ≤ ENNReal.ofReal η := by
  have hlt := fun n : ℕ => p3hi13_level_tight hIN c cminus cplus hcm hc n (η / 2 / 2 ^ n) (by positivity)
  choose Kn hKn hKnb using hlt
  refine ⟨Subtype.val ⁻¹' Set.pi Set.univ Kn,
    isClosed_isCompatible.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_univ_pi hKn),
    fun L hL hL1 => ?_⟩
  have hsub : (Subtype.val ⁻¹' Set.pi Set.univ Kn : Set CompatiblePath)ᶜ ⊆ ⋃ n, {f : CompatiblePath | f.val n ∉ Kn n} := by
    intro f hf
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hf
    obtain ⟨n, hn⟩ := hf
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  calc hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL (Subtype.val ⁻¹' Set.pi Set.univ Kn)ᶜ
      ≤ hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL (⋃ n, {f : CompatiblePath | f.val n ∉ Kn n}) :=
        measure_mono hsub
    _ ≤ ∑' n, hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL {f : CompatiblePath | f.val n ∉ Kn n} :=
        measure_iUnion_le _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (η / 2 / 2 ^ n) := ENNReal.tsum_le_tsum fun n => hKnb n L hL hL1
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_two' η),
          tsum_geometric_two' η]

/-- **the tightness conjunct of HI-13** -/
theorem p3hi13_tight (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLt : Tendsto L atTop atTop) :
    IsTightMeasureSet (Set.range fun n => hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := p3hi13_exists_real_le ε hε
  obtain ⟨Kt, hKt, hKtb⟩ := p3hi13_tail_tight hIN c cminus cplus hcm hc η hη
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 hLt) 1
  have hsingle : ∀ n : ℕ, ∃ K : Set CompatiblePath, IsCompact K ∧
      hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n) Kᶜ ≤ ε := by
    intro n
    haveI := hierarchyPeriodicPathLaw_isProbability hIN c cminus cplus hcm hc (L n) (hL n)
    obtain ⟨K, hK, hKb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n))) ε hε
    exact ⟨K, hK, hKb _ (Set.mem_singleton _)⟩
  choose Ks hKs hKsb using hsingle
  refine ⟨Kt ∪ ⋃ i ∈ Finset.range N, Ks i, hKt.union ((Finset.range N).isCompact_biUnion fun i _ => hKs i), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · calc hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n) (Kt ∪ ⋃ i ∈ Finset.range N, Ks i)ᶜ
        ≤ hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n) Ktᶜ :=
          measure_mono (Set.compl_subset_compl.2 Set.subset_union_left)
      _ ≤ ENNReal.ofReal η := hKtb (L n) (hL n) (hN n hn)
      _ ≤ ε := hηε
  · push_neg at hn
    calc hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n) (Kt ∪ ⋃ i ∈ Finset.range N, Ks i)ᶜ
        ≤ hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n) (Ks n)ᶜ := by
          refine measure_mono (Set.compl_subset_compl.2 ?_)
          exact Set.subset_union_of_subset_right
            (Set.subset_iUnion₂_of_subset (s := Ks n) (t := fun i (_ : i ∈ Finset.range N) => Ks i) n
              (Finset.mem_range.2 hn) le_rfl) _
      _ ≤ ε := hKsb n

end NlsGge.InfiniteVolume.Hierarchy.P3HI13
end
end P3HI13Stage3


/-! ===== P3 HI-13 stage 4 (author P3, CP7, 2026-11-24): Π(𝒢) = 1 for every subsequential weak limit.
Equation half: stage 1 (closed full-measure set, portmanteau).  Growth half (HasMixedJetBounds), for each fixed
`n, α, T ≥ 1, k ≥ 1`: cell events `U_a = {∃ (t,x) ∈ [-T,T]^{n+1} × [a,a+1], |∂^α f_n(t,x)| > ⟨a⟩^{1/k}}`, Markov with the
HI-16 box moment at `r = 2k` (`Π_L(U_a) ≤ C/⟨a⟩²`, uniform in `L ≥ 1` and `a`), Borel–Cantelli over the cells
(`measure_limsup_cofinite_eq_zero`), the deterministic bound (finitely many exceptional cells are bounded by compactness;
`1 + a² ≤ 3(1 + x²)` for `a = ⌊x⌋`), and the countable intersection over `(n, α, T, k)`.

ROUTE DEVIATION (explicit, for review): the source transfers the cell moments to the limit Π by weak convergence of the
bounded continuous truncations `min(S_a^r, M)` followed by monotone convergence, then applies Markov under Π.  Here the
cell events `U_a` are OPEN in 𝒞, and the portmanteau inequality for open sets
(`ProbabilityMeasure.le_liminf_measure_open_of_tendsto`) gives `Π(U_a) ≤ liminf Π_L(U_a) ≤ sup_{L≥1} Π_L(U_a)` directly; the
Markov bound is applied under Π_L.  This avoids proving continuity of the cell supremum; the estimate obtained
(`Π(U_a) ≤ C⟨a⟩^{-2}`) is the same.  Both routes use only HI-16, weak convergence and Markov. -/

section P3HI13Stage4
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI13

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

theorem p3hi13_continuous_jetAt (n : ℕ) (α : LevelPath.JetIndex n) (z : (Fin (n + 1) → ℝ) × ℝ) :
    Continuous (fun f : CompatiblePath => (f.val n).jet α z) :=
  ((continuous_eval_const z).comp (LevelPath.continuous_jet α)).comp ((continuous_apply n).comp continuous_subtype_val)

/-- the cell event -/
def p3hi13_U (n : ℕ) (α : LevelPath.JetIndex n) (T k : ℕ) (a : ℤ) : Set CompatiblePath :=
  {f | ∃ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(T : ℝ)) (fun _ => (T : ℝ)), ∃ x ∈ Set.Icc (a : ℝ) (a + 1),
    (1 + (a : ℝ) ^ 2) ^ ((1 / (k : ℝ)) / 2) < ‖(f.val n).jet α (t, x)‖}

theorem p3hi13_isOpen_U (n : ℕ) (α : LevelPath.JetIndex n) (T k : ℕ) (a : ℤ) : IsOpen (p3hi13_U n α T k a) := by
  have e : p3hi13_U n α T k a = ⋃ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(T : ℝ)) (fun _ => (T : ℝ)),
      ⋃ x ∈ Set.Icc (a : ℝ) (a + 1),
        {f : CompatiblePath | (1 + (a : ℝ) ^ 2) ^ ((1 / (k : ℝ)) / 2) < ‖(f.val n).jet α (t, x)‖} := by
    ext f
    simp only [p3hi13_U, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [e]
  exact isOpen_biUnion fun t _ => isOpen_biUnion fun x _ =>
    isOpen_lt continuous_const (p3hi13_continuous_jetAt n α (t, x)).norm

/-- Markov with the HI-16 box moment at `r = 2k`: one constant for all `L ≥ 1` and all cells -/
theorem p3hi13_pathLaw_U_le (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (n : ℕ) (α : LevelPath.JetIndex n)
    (T k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ a : ℤ,
      hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL (p3hi13_U n α T k a) ≤
        ENNReal.ofReal C / ENNReal.ofReal (1 + (a : ℝ) ^ 2) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hr : (0 : ℝ) < 2 * (k : ℝ) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  obtain ⟨C, hC⟩ := P3HI16.p3hi16_box hIN c cminus cplus hcm hc n α (2 * (k : ℝ)) hr
    (fun _ => -(T : ℝ)) (fun _ => (T : ℝ)) (fun _ => by linarith)
  refine ⟨C, fun L hL hL1 a => ?_⟩
  haveI := (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
  have hlev : Measurable (fun f : CompatiblePath => f.val n) := (measurable_pi_apply n).comp measurable_subtype_coe
  have hGm : Measurable (fun f : CompatiblePath =>
      ⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(T : ℝ)) (fun _ => (T : ℝ)), ⨆ x ∈ Set.Icc (a : ℝ) (a + 1),
        ENNReal.ofReal (‖(f.val n).jet α (t, x)‖ ^ (2 * (k : ℝ)))) :=
    (p3hi13_measurable_levelBoxSup n α (2 * (k : ℝ)) hr _ _ a).comp hlev
  have hq : (0 : ℝ) < 1 + (a : ℝ) ^ 2 := by positivity
  have hpow : ((1 + (a : ℝ) ^ 2) ^ ((1 / (k : ℝ)) / 2)) ^ (2 * (k : ℝ)) = 1 + (a : ℝ) ^ 2 := by
    rw [← Real.rpow_mul hq.le]
    have : (1 / (k : ℝ)) / 2 * (2 * (k : ℝ)) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hsub : p3hi13_U n α T k a ⊆ {f : CompatiblePath | ENNReal.ofReal (1 + (a : ℝ) ^ 2) ≤
      ⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(T : ℝ)) (fun _ => (T : ℝ)), ⨆ x ∈ Set.Icc (a : ℝ) (a + 1),
        ENNReal.ofReal (‖(f.val n).jet α (t, x)‖ ^ (2 * (k : ℝ)))} := by
    rintro f ⟨t, ht, x, hx, hlt⟩
    have hlam0 : 0 ≤ (1 + (a : ℝ) ^ 2) ^ ((1 / (k : ℝ)) / 2) := Real.rpow_nonneg hq.le _
    calc ENNReal.ofReal (1 + (a : ℝ) ^ 2)
        = ENNReal.ofReal (((1 + (a : ℝ) ^ 2) ^ ((1 / (k : ℝ)) / 2)) ^ (2 * (k : ℝ))) := by rw [hpow]
      _ ≤ ENNReal.ofReal (‖(f.val n).jet α (t, x)‖ ^ (2 * (k : ℝ))) :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlam0 hlt.le hr.le)
      _ ≤ _ := by
          refine le_iSup₂_of_le t ht ?_
          exact le_iSup₂ (f := fun x (_ : x ∈ Set.Icc (a : ℝ) (a + 1)) =>
            ENNReal.ofReal (‖(f.val n).jet α (t, x)‖ ^ (2 * (k : ℝ)))) x hx
  calc hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL (p3hi13_U n α T k a)
      ≤ hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL {f : CompatiblePath | ENNReal.ofReal (1 + (a : ℝ) ^ 2) ≤
          ⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(T : ℝ)) (fun _ => (T : ℝ)), ⨆ x ∈ Set.Icc (a : ℝ) (a + 1),
            ENNReal.ofReal (‖(f.val n).jet α (t, x)‖ ^ (2 * (k : ℝ)))} := measure_mono hsub
    _ ≤ (∫⁻ f, (⨆ t ∈ Set.Icc (fun _ : Fin (n + 1) => -(T : ℝ)) (fun _ => (T : ℝ)), ⨆ x ∈ Set.Icc (a : ℝ) (a + 1),
            ENNReal.ofReal (‖(f.val n).jet α (t, x)‖ ^ (2 * (k : ℝ))))
          ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL)) / ENNReal.ofReal (1 + (a : ℝ) ^ 2) :=
        meas_ge_le_lintegral_div hGm.aemeasurable (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal (1 + (a : ℝ) ^ 2) := by
        refine ENNReal.div_le_div_right ?_ _
        rw [hierarchyPeriodicPathLaw, lintegral_map hGm (CP7HierarchyPeriodicR97.measurable_rawCompatiblePath hIN L hL)]
        exact (hC L hL hL1 a).2

/-- portmanteau for an open set: an eventual bound on the approximants bounds the limit -/
theorem p3hi13_limit_open_le (Λ : ℕ → Measure CompatiblePath) (hΛp : ∀ k, IsProbabilityMeasure (Λ k))
    (P : Measure CompatiblePath) [IsProbabilityMeasure P]
    (hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun k => ∫ g, F g ∂(Λ k)) atTop (𝓝 (∫ g, F g ∂P)))
    (S : Set CompatiblePath) (hS : IsOpen S) (B : ℝ≥0∞) (hB : ∀ᶠ k in atTop, Λ k S ≤ B) : P S ≤ B := by
  let μs : ℕ → ProbabilityMeasure CompatiblePath := fun k => ⟨Λ k, hΛp k⟩
  let μ : ProbabilityMeasure CompatiblePath := ⟨P, inferInstance⟩
  have hlim : Tendsto μs atTop (𝓝 μ) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hconv
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hS).trans
    (liminf_le_of_frequently_le' hB.frequently)

theorem p3hi13_tsum_cells_ne_top (C : ℝ) :
    ∑' a : ℤ, ENNReal.ofReal C / ENNReal.ofReal (1 + (a : ℝ) ^ 2) ≠ ⊤ := by
  have hg : Summable (fun a : ℤ => 1 / (a : ℝ) ^ 2 + (if a = 0 then (1 : ℝ) else 0)) :=
    (Real.summable_one_div_int_pow.2 one_lt_two).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  have hf : Summable (fun a : ℤ => max C 0 * (1 / (1 + (a : ℝ) ^ 2))) := by
    refine (hg.mul_left (max C 0)).of_nonneg_of_le (fun a => mul_nonneg (le_max_right _ _) (by positivity))
      (fun a => mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    by_cases ha : a = 0
    · subst ha
      simp
    · have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha
      have h1 : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
      rw [if_neg ha, add_zero]
      exact one_div_le_one_div_of_le h1 (by linarith)
  have hle : ∀ a : ℤ, ENNReal.ofReal C / ENNReal.ofReal (1 + (a : ℝ) ^ 2) ≤
      ENNReal.ofReal (max C 0 * (1 / (1 + (a : ℝ) ^ 2))) := by
    intro a
    have hq : (0 : ℝ) < 1 + (a : ℝ) ^ 2 := by positivity
    calc ENNReal.ofReal C / ENNReal.ofReal (1 + (a : ℝ) ^ 2)
        ≤ ENNReal.ofReal (max C 0) / ENNReal.ofReal (1 + (a : ℝ) ^ 2) :=
          ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
      _ = ENNReal.ofReal (max C 0 / (1 + (a : ℝ) ^ 2)) := (ENNReal.ofReal_div_of_pos hq).symm
      _ = ENNReal.ofReal (max C 0 * (1 / (1 + (a : ℝ) ^ 2))) := by rw [mul_one_div]
  have hEq : ∑' a : ℤ, ENNReal.ofReal (max C 0 * (1 / (1 + (a : ℝ) ^ 2))) =
      ENNReal.ofReal (∑' a : ℤ, max C 0 * (1 / (1 + (a : ℝ) ^ 2))) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (le_max_right _ _) (by positivity)) hf).symm
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum hle).trans hEq.le)

/-- Borel–Cantelli under the limit law -/
theorem p3hi13_limit_frequently_null (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0)
    (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLt : Tendsto L atTop atTop) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (P : Measure CompatiblePath) [IsProbabilityMeasure P]
    (hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
        atTop (𝓝 (∫ g, F g ∂P)))
    (n : ℕ) (α : LevelPath.JetIndex n) (T k : ℕ) (hk : 1 ≤ k) :
    P {f | ∃ᶠ a in cofinite, f ∈ p3hi13_U n α T k a} = 0 := by
  obtain ⟨C, hC⟩ := p3hi13_pathLaw_U_le hIN c cminus cplus hcm hc n α T k hk
  have hev : ∀ᶠ j in atTop, 1 ≤ L (φ j) := (hLt.comp hφ.tendsto_atTop).eventually_ge_atTop 1
  have hPa : ∀ a : ℤ, P (p3hi13_U n α T k a) ≤ ENNReal.ofReal C / ENNReal.ofReal (1 + (a : ℝ) ^ 2) := fun a =>
    p3hi13_limit_open_le (fun j => hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ j)) (hL (φ j)))
      (fun j => hierarchyPeriodicPathLaw_isProbability hIN c cminus cplus hcm hc (L (φ j)) (hL (φ j))) P hconv
      _ (p3hi13_isOpen_U n α T k a) _ (hev.mono fun j hj => hC _ _ hj a)
  have h0 := measure_limsup_cofinite_eq_zero (μ := P) (s := fun a => p3hi13_U n α T k a)
    (ne_top_of_le_ne_top (p3hi13_tsum_cells_ne_top C) (ENNReal.tsum_le_tsum hPa))
  have e : {f | ∃ᶠ a in cofinite, f ∈ p3hi13_U n α T k a} = limsup (fun a => p3hi13_U n α T k a) cofinite := by
    ext f
    exact mem_limsup_iff_frequently_mem.symm
  rw [e]
  exact h0

/-- the deterministic step: finitely many exceptional cells give the weighted mixed-jet bound -/
theorem p3hi13_bound_of_not_frequently (n : ℕ) (α : LevelPath.JetIndex n) (T k : ℕ) (hk : 1 ≤ k)
    (f : CompatiblePath) (hf : ¬ ∃ᶠ a in cofinite, f ∈ p3hi13_U n α T k a) :
    ∃ M : ℕ, ∀ R : ℕ, 1 ≤ R → ∀ t : Fin (n + 1) → ℝ, (∀ i, t i ∈ Set.Icc (-(T : ℝ)) T) → ∀ x : ℝ, |x| ≤ R →
      (1 + x ^ 2) ^ (-(1 / (k : ℝ)) / 2) * ‖(f.val n).jet α (t, x)‖ ≤ M := by
  rw [Filter.not_frequently] at hf
  have hfin : {a : ℤ | f ∈ p3hi13_U n α T k a}.Finite := by
    have h := Filter.eventually_cofinite.1 hf
    simpa only [not_not] using h
  obtain ⟨A0, hA0⟩ := (hfin.image Int.natAbs).bddAbove
  have hA : ∀ a : ℤ, f ∈ p3hi13_U n α T k a → -(A0 : ℝ) ≤ a ∧ (a : ℝ) ≤ A0 := by
    intro a ha
    have h1 : a.natAbs ≤ A0 := hA0 (Set.mem_image_of_mem _ ha)
    have h2 : |a| ≤ (A0 : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    have h3 := abs_le.1 h2
    constructor
    · exact_mod_cast h3.1
    · exact_mod_cast h3.2
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (fun _ : Fin (n + 1) => -(T : ℝ)) (fun _ => (T : ℝ)) ×ˢ
        Set.Icc (-(A0 : ℝ) - 1) ((A0 : ℝ) + 2))).exists_bound_of_continuousOn
    ((f.val n).jet α).continuous.continuousOn
  refine ⟨⌈max B 3⌉₊, fun R _ t ht x _ => ?_⟩
  have htbox : t ∈ Set.Icc (fun _ : Fin (n + 1) => -(T : ℝ)) (fun _ => (T : ℝ)) := by
    rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
    exact ⟨fun i => (ht i).1, fun i => (ht i).2⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he0 : 0 ≤ (1 / (k : ℝ)) / 2 := by positivity
  have he1 : (1 / (k : ℝ)) / 2 ≤ 1 := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk1
    linarith
  have hneg : -(1 / (k : ℝ)) / 2 = -((1 / (k : ℝ)) / 2) := by ring
  rw [hneg]
  have hx1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
  have hw0 : 0 ≤ (1 + x ^ 2) ^ (-((1 / (k : ℝ)) / 2)) := Real.rpow_nonneg (by linarith) _
  have hw1 : (1 + x ^ 2) ^ (-((1 / (k : ℝ)) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hceil : max B 3 ≤ (⌈max B 3⌉₊ : ℝ) := Nat.le_ceil _
  have hfl1 := Int.floor_le x
  have hfl2 := Int.lt_floor_add_one x
  by_cases ha : f ∈ p3hi13_U n α T k ⌊x⌋
  · have hb := hA _ ha
    have hxa : x ∈ Set.Icc (-(A0 : ℝ) - 1) ((A0 : ℝ) + 2) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hbd := hB (t, x) ⟨htbox, hxa⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hbd
    calc (1 + x ^ 2) ^ (-((1 / (k : ℝ)) / 2)) * ‖(f.val n).jet α (t, x)‖ ≤ 1 * B :=
          mul_le_mul hw1 hbd (norm_nonneg _) zero_le_one
      _ ≤ (⌈max B 3⌉₊ : ℝ) := by linarith [le_max_left B 3]
  · have hjl : ‖(f.val n).jet α (t, x)‖ ≤ (1 + ((⌊x⌋ : ℤ) : ℝ) ^ 2) ^ ((1 / (k : ℝ)) / 2) := by
      by_contra hcon
      push_neg at hcon
      exact ha ⟨t, htbox, x, ⟨hfl1, hfl2.le⟩, hcon⟩
    have hd : (((⌊x⌋ : ℤ) : ℝ) - x) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ x - ((⌊x⌋ : ℤ) : ℝ) := by linarith
      have h1 : x - ((⌊x⌋ : ℤ) : ℝ) ≤ 1 := by linarith
      nlinarith
    have hq : 1 + ((⌊x⌋ : ℤ) : ℝ) ^ 2 ≤ 3 * (1 + x ^ 2) := by
      nlinarith [sq_nonneg (x - (((⌊x⌋ : ℤ) : ℝ) - x)), hd]
    have hpos : (0 : ℝ) < 1 + x ^ 2 := by linarith
    calc (1 + x ^ 2) ^ (-((1 / (k : ℝ)) / 2)) * ‖(f.val n).jet α (t, x)‖
        ≤ (1 + x ^ 2) ^ (-((1 / (k : ℝ)) / 2)) * (1 + ((⌊x⌋ : ℤ) : ℝ) ^ 2) ^ ((1 / (k : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_left hjl hw0
      _ ≤ (1 + x ^ 2) ^ (-((1 / (k : ℝ)) / 2)) * (3 * (1 + x ^ 2)) ^ ((1 / (k : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hq he0) hw0
      _ = (3 : ℝ) ^ ((1 / (k : ℝ)) / 2) := by
          rw [Real.mul_rpow (by norm_num) hpos.le, Real.rpow_neg hpos.le, mul_comm ((3 : ℝ) ^ ((1 / (k : ℝ)) / 2)),
            ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos _).ne', one_mul]
      _ ≤ 3 := by
          have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he1
          rwa [Real.rpow_one] at h3
      _ ≤ (⌈max B 3⌉₊ : ℝ) := by linarith [le_max_right B 3]

/-- **the 𝒢 conjunct of HI-13** for one subsequential weak limit -/
theorem p3hi13_limit_mixedJetClass (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0)
    (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLt : Tendsto L atTop atTop) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (P : Measure CompatiblePath) [IsProbabilityMeasure P]
    (hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
        atTop (𝓝 (∫ g, F g ∂P))) :
    P mixedJetClass = 1 := by
  have hcs : P {f | IsComponentSolution f} = 1 :=
    p3hi13_limit_closed_full (fun j => hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ j)) (hL (φ j)))
      (fun j => hierarchyPeriodicPathLaw_isProbability hIN c cminus cplus hcm hc (L (φ j)) (hL (φ j))) P hconv
      _ isClosed_componentSolution
      (fun j => p3hi13_pathLaw_componentSolution hIN c cminus cplus hcm hc (L (φ j)) (hL (φ j)))
  have hcsc : P {f | IsComponentSolution f}ᶜ = 0 :=
    (prob_compl_eq_zero_iff isClosed_componentSolution.measurableSet).2 hcs
  have hnull : P (⋃ (n : ℕ), ⋃ (α : LevelPath.JetIndex n), ⋃ (T : ℕ), ⋃ (k : ℕ),
      {f | ∃ᶠ a in cofinite, f ∈ p3hi13_U n α T (k + 1) a}) = 0 :=
    measure_iUnion_null fun n => measure_iUnion_null fun α => measure_iUnion_null fun T =>
      measure_iUnion_null fun k =>
        p3hi13_limit_frequently_null hIN c cminus cplus hcm hc L hL hLt φ hφ P hconv n α T (k + 1) (by omega)
  have hsub : mixedJetClassᶜ ⊆ {f | IsComponentSolution f}ᶜ ∪ ⋃ (n : ℕ), ⋃ (α : LevelPath.JetIndex n),
      ⋃ (T : ℕ), ⋃ (k : ℕ), {f | ∃ᶠ a in cofinite, f ∈ p3hi13_U n α T (k + 1) a} := by
    intro f hf
    by_contra hcon
    have hcsf : IsComponentSolution f := by
      by_contra h
      exact hcon (Or.inl h)
    have hgood : ∀ (n : ℕ) (α : LevelPath.JetIndex n) (T k' : ℕ),
        ¬ ∃ᶠ a in cofinite, f ∈ p3hi13_U n α T (k' + 1) a := fun n α T k' hfr =>
      hcon (Or.inr (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨α, Set.mem_iUnion.2 ⟨T,
        Set.mem_iUnion.2 ⟨k', hfr⟩⟩⟩⟩))
    apply hf
    show IsComponentSolution f ∧ HasMixedJetBounds f
    refine ⟨hcsf, ?_⟩
    intro n α T k _ hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact p3hi13_bound_of_not_frequently n α T (k' + 1) (by omega) f (hgood n α T k')
  have hc0 : P mixedJetClassᶜ = 0 := measure_mono_null hsub (measure_union_null hcsc hnull)
  apply le_antisymm prob_le_one
  calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ ≤ P mixedJetClass + P mixedJetClassᶜ := by
        rw [← Set.union_compl_self mixedJetClass]
        exact measure_union_le _ _
    _ = P mixedJetClass := by rw [hc0, add_zero]

end NlsGge.InfiniteVolume.Hierarchy.P3HI13
end
end P3HI13Stage4


/-! ===== P3 HI-13 FINAL (author P3, CP7, 2026-11-24): the approved HI-13 statement (p4-hi/HI13HI02Statements.lean
e41d02b3, HI-13 block, R38 APPROVED_WITH_NOTES), text VERBATIM; only the proof line is supplied. =====-/
section P3HI13Final
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft

/-- Formal statement. -/
theorem periodic_tightness_and_cluster_properties (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    -- for every sequence of real periods tending to infinity
    (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      -- the actual laws Π_L are tight on 𝒞
      IsTightMeasureSet (Set.range fun n => hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n)) ∧
      -- every subsequential weak limit Π ...
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : Measure CompatiblePath, IsProbabilityMeasure P →
        (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
          Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
            atTop (𝓝 (∫ g, F g ∂P))) →
        -- ... has marginal μ_β^∞ at every fixed finite-support time (ST-02 characterization of μ_β^∞)
        (∀ h : FiniteTimes,
          ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
            (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (positiveFactorialFour c) L.val L.property
              (ν L : Measure (SmoothPeriodic L.val))) →
            ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
              Tendsto (fun L : {L : ℝ // 0 < L} =>
                ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
                atTop (𝓝 (∫ v : SmoothLocal, f v ∂(P.map
                  (fun g => evaluateZero (shift h 0 g)))))) ∧
        -- ... is invariant under every fixed Θ_{h,y}
        (∀ (h : FiniteTimes) (y : ℝ), P.map (shift h y) = P) ∧
        -- ... and has Π(𝒢) = 1
        P mixedJetClass = 1) ∧
    -- E_{μ_β^∞} ρ_{2k}(u;x) ≤ C (k+1) (k!)^4, one constant independent of k, x
    (∃ C : ℝ, ∀ μ : ProbabilityMeasure SmoothLocal,
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (positiveFactorialFour c) L.val L.property
          (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ v : SmoothLocal, f v ∂(μ : Measure SmoothLocal)))) →
      ∀ (k : ℕ) (x : ℝ),
        ∫⁻ v, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x) ∂(μ : Measure SmoothLocal) ≤
          ENNReal.ofReal (C * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4))) := by
  intro c cminus cplus hcm hc
  refine ⟨fun L hL hLt => ⟨P3HI13.p3hi13_tight hIN c cminus cplus hcm hc L hL hLt, fun φ hφ P hP hconv => ?_⟩,
    P3HI13.p3hi13_moment c cminus cplus hcm hc⟩
  haveI := hP
  exact ⟨P3HI13.p3hi13_marginal hIN c cminus cplus hcm hc L hL hLt φ hφ P hconv,
    fun h y => P3HI13.p3hi13_limit_shift_invariant _ P hconv h y
      (fun k => P3HI13.p3hi13_pathLaw_shift hIN c cminus cplus hcm hc _ _ h y),
    P3HI13.p3hi13_limit_mixedJetClass hIN c cminus cplus hcm hc L hL hLt φ hφ P hconv⟩

end NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft
end
end P3HI13Final


/-! ===== P3 HI-02 (author P3, CP7, 2026-11-24): `Π(𝓗) = 1` for every subsequential limit of HI-13.

(1) first moment `E_{μ_β^∞} e^H_1(u;x) ≤ C_{a_H}` from the HI-13 moment bound and `Σ (k+1)^{1-a_H} < ∞` (`a_H > 2`);
(2) every time-`t` level-`n` slice of a limit Π has law μ_β^∞ (the HI-13 marginal at the finite time `(t,0,…)`);
(3) Tonelli: `E_Π X_L ≤ C|B'|·2L` for `X_L(f) = ∫_{B'}∫_{-L}^{L} e^H_1(f_n(t);x)`;
(4) Markov on the dyadic radii `L = 2^b`, Borel–Cantelli, finiteness a.s., monotonicity in `L`: `X_L ≤ D(f) L^{1+δ}`;
(5) on `𝒢` (HI-13) HI-10 (`timeBox_energy_controls_all_times`) gives the radius-1/2 box bound, and the HI-12
characterization `mem_canonicalPathClass_iff` gives membership in `𝓗`; countable intersection over `(n, T, δ = 1/(k+1))`.
Route notes: the HI-08-style bridges `IsComponentSolution → IsJointSolution` and `HasMixedJetBounds → MixedSubpolynomial`
are re-proved here for the HI-10 (`Fin (n+1)`-indexed) probe objects (cf. frozen BorelClassInjective, which cannot be
imported into this lineage); the dyadic exceptional-index argument is the source's, with the explicit thresholds
`2^b (2^b)^δ`. -/

section P3HI02Stage1
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI02

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

/-! ### (1) the first moment of `e^H_1` under μ_β^∞ -/

theorem p3hi02_first_moment (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : MeasureTheory.ProbabilityMeasure NlsGge.InfiniteVolume.SmoothLocal,
      (∀ ν : (L : {L : ℝ // 0 < L}) → MeasureTheory.ProbabilityMeasure (NlsGge.Signed.Periodic.SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, NlsGge.Signed.Periodic.CP7FP01Probe.IsFourierCanonicalLimit
          (CP7HierarchyPeriodicR97.positiveFactorialFour c) L.val L.property
          (ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction NlsGge.InfiniteVolume.SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : NlsGge.Signed.Periodic.SmoothPeriodic L.val, f u.val
              ∂(ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val)))
            atTop (𝓝 (∫ v : NlsGge.InfiniteVolume.SmoothLocal, f v ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal)))) →
      ∀ x : ℝ, ∫⁻ v, positiveEnergy c aH 1 v.toFun x ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) ≤
        ENNReal.ofReal C := by
  obtain ⟨C0, hC0⟩ := P3HI13.p3hi13_moment c cminus cplus hcm hc
  have hcp : 0 ≤ cplus := (NNReal.coe_nonneg _).trans (hc 0).2
  have hsum : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ)) ^ (1 - aH)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  have hS0 : 0 ≤ ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) ^ (1 - aH) :=
    tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨cplus * max C0 0 * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) ^ (1 - aH),
    mul_nonneg (mul_nonneg hcp (le_max_right _ _)) hS0, fun μ hμ x => ?_⟩
  have hm := hC0 μ hμ
  have hmeasT : ∀ k : ℕ, AEMeasurable (fun v : NlsGge.InfiniteVolume.SmoothLocal =>
      ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
        NlsGge.Hierarchy.Positive.density k v.toFun x)) (μ : Measure NlsGge.InfiniteVolume.SmoothLocal) := fun k =>
    (ENNReal.measurable_ofReal.comp
      (continuous_const.mul (P3HI13.p3hi13_continuous_density_local k x)).measurable).aemeasurable
  have hterm : ∀ k : ℕ, ∫⁻ v, ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
        NlsGge.Hierarchy.Positive.density k v.toFun x) ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) ≤
      ENNReal.ofReal (cplus * max C0 0 * (((k + 1 : ℕ) : ℝ)) ^ (1 - aH)) := by
    intro k
    have hf : (0 : ℝ) < (k.factorial : ℝ) ^ 4 := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ha0 : 0 ≤ (c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) := by positivity
    have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
    have hE : (c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
        (max C0 0 * ((k : ℝ) + 1) * (k.factorial : ℝ) ^ 4) =
        (c k : ℝ) * max C0 0 * (((k + 1 : ℕ) : ℝ)) ^ (1 - aH) := by
      rw [hcast, Real.rpow_sub hk1, Real.rpow_one, one_pow]
      have : ((k : ℝ) + 1) ^ aH ≠ 0 := (Real.rpow_pos_of_pos hk1 aH).ne'
      field_simp
    have hreal : (c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
        (C0 * ((k : ℝ) + 1) * (k.factorial : ℝ) ^ 4) ≤ cplus * max C0 0 * (((k + 1 : ℕ) : ℝ)) ^ (1 - aH) := by
      calc (c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
            (C0 * ((k : ℝ) + 1) * (k.factorial : ℝ) ^ 4)
          ≤ (c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
            (max C0 0 * ((k : ℝ) + 1) * (k.factorial : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hk1.le) hf.le) ha0
        _ = (c k : ℝ) * max C0 0 * (((k + 1 : ℕ) : ℝ)) ^ (1 - aH) := hE
        _ ≤ cplus * max C0 0 * (((k + 1 : ℕ) : ℝ)) ^ (1 - aH) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc k).2 (le_max_right _ _))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hmul : ∀ v : NlsGge.InfiniteVolume.SmoothLocal,
        ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
          NlsGge.Hierarchy.Positive.density k v.toFun x) =
        ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
          ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x) := fun v => ENNReal.ofReal_mul ha0
    calc ∫⁻ v, ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
            NlsGge.Hierarchy.Positive.density k v.toFun x) ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal)
        = ∫⁻ v, ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
            ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x)
            ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) := lintegral_congr hmul
      _ = ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
            ∫⁻ v, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x)
              ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
            ENNReal.ofReal (C0 * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4)) := by gcongr; exact hm k x
      _ = ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
            (C0 * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4))) := (ENNReal.ofReal_mul ha0).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  have hnn : ∀ k : ℕ, 0 ≤ cplus * max C0 0 * (((k + 1 : ℕ) : ℝ)) ^ (1 - aH) := fun k =>
    mul_nonneg (mul_nonneg hcp (le_max_right _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc ∫⁻ v, positiveEnergy c aH 1 v.toFun x ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal)
      = ∑' k : ℕ, ∫⁻ v, ENNReal.ofReal ((c k : ℝ) * 1 ^ (2 * k) / ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH) *
          NlsGge.Hierarchy.Positive.density k v.toFun x) ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal) := by
        unfold positiveEnergy
        exact lintegral_tsum hmeasT
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (cplus * max C0 0 * (((k + 1 : ℕ) : ℝ)) ^ (1 - aH)) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ, cplus * max C0 0 * (((k + 1 : ℕ) : ℝ)) ^ (1 - aH)) :=
        (ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left _)).symm
    _ = ENNReal.ofReal (cplus * max C0 0 * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) ^ (1 - aH)) := by rw [tsum_mul_left]

/-! ### (2) the slice law of a limit -/

theorem p3hi02_levelSlice_eq_evalShift (f : CompatiblePath) (n : ℕ) (t : Fin (n + 1) → ℝ) :
    levelSlice f n t = (evaluateZero (shift (P3HI16.p3hi16_timesOf t) 0 f)).toFun := by
  funext x
  show (f.val n).toFun (t, x) = ((shift (P3HI16.p3hi16_timesOf t) 0 f).val 0).toFun ((fun _ => 0), x)
  rw [shift_apply, rawShift_eq_at_level (P3HI16.p3hi16_timesOf t) 0 f 0 n (Nat.zero_le n)
    (P3HI16.p3hi16_timesOf_supportBound t), add_zero]
  have h0 : timeLift 0 n (fun _ : Fin (0 + 1) => (0 : ℝ)) = 0 := map_zero (timeLift 0 n)
  rw [h0, zero_add, P3HI16.p3hi16_timesOf_restrict]

theorem p3hi02_measurable_energy_local (c : ℕ → ℝ≥0) (aH rH : ℝ) (x : ℝ) :
    Measurable (fun v : NlsGge.InfiniteVolume.SmoothLocal => positiveEnergy c aH rH v.toFun x) := by
  unfold positiveEnergy
  exact Measurable.ennreal_tsum fun k => ENNReal.measurable_ofReal.comp
    (continuous_const.mul (P3HI13.p3hi13_continuous_density_local k x)).measurable

/-- every time-`t` slice energy of a limit Π has the μ_β^∞ first-moment bound (HI-13 marginal) -/
theorem p3hi02_slice_energy_le (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop → ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ (P : Measure CompatiblePath) [IsProbabilityMeasure P],
      (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
        Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
          atTop (𝓝 (∫ g, F g ∂P))) →
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ),
        ∫⁻ f, positiveEnergy c aH 1 (levelSlice f n t) x ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC0, hC⟩ := p3hi02_first_moment c cminus cplus hcm hc aH haH
  refine ⟨C, hC0, fun L hL hLt φ hφ P _ hconv n t x => ?_⟩
  have hE := P3HI13.p3hi13_continuous_evalShift (P3HI16.p3hi16_timesOf t)
  have hmar := P3HI13.p3hi13_marginal hIN c cminus cplus hcm hc L hL hLt φ hφ P hconv (P3HI16.p3hi16_timesOf t)
  haveI : IsProbabilityMeasure (P.map (fun g => evaluateZero (shift (P3HI16.p3hi16_timesOf t) 0 g))) :=
    (Measure.isProbabilityMeasure_map_iff hE.measurable.aemeasurable).2 inferInstance
  have hb := hC ⟨P.map (fun g => evaluateZero (shift (P3HI16.p3hi16_timesOf t) 0 g)), inferInstance⟩ hmar x
  have hcongr : ∀ f : CompatiblePath, positiveEnergy c aH 1 (levelSlice f n t) x =
      positiveEnergy c aH 1 (evaluateZero (shift (P3HI16.p3hi16_timesOf t) 0 f)).toFun x := fun f => by
    rw [p3hi02_levelSlice_eq_evalShift]
  calc ∫⁻ f, positiveEnergy c aH 1 (levelSlice f n t) x ∂P
      = ∫⁻ f, positiveEnergy c aH 1 (evaluateZero (shift (P3HI16.p3hi16_timesOf t) 0 f)).toFun x ∂P :=
        lintegral_congr hcongr
    _ = ∫⁻ v, positiveEnergy c aH 1 v.toFun x
          ∂(P.map (fun g => evaluateZero (shift (P3HI16.p3hi16_timesOf t) 0 g))) :=
        (lintegral_map (p3hi02_measurable_energy_local c aH 1 x) hE.measurable).symm
    _ ≤ ENNReal.ofReal C := hb

/-! ### (3) joint measurability and Tonelli -/

theorem p3hi02_continuous_density_joint (n k : ℕ) :
    Continuous (fun p : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ) =>
      NlsGge.Hierarchy.Positive.density k (levelSlice p.1 n p.2.1) p.2.2) := by
  have e := funext fun p : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ) => density_levelSlice_eq p.1 n k p.2.1 p.2.2
  rw [e]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun v => ?_)
  rcases v with ⟨i, b⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Complex.continuous_re.comp (continuous_levelJet n (spatialWord n i))
  · simp only [↓reduceIte]
    exact Complex.continuous_im.comp (continuous_levelJet n (spatialWord n i))

theorem p3hi02_measurable_energy_joint (c : ℕ → ℝ≥0) (aH rH : ℝ) (n : ℕ) :
    Measurable (fun p : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ) =>
      positiveEnergy c aH rH (levelSlice p.1 n p.2.1) p.2.2) := by
  unfold positiveEnergy
  exact Measurable.ennreal_tsum fun k => ENNReal.measurable_ofReal.comp
    (continuous_const.mul (p3hi02_continuous_density_joint n k)).measurable

/-- the joint energy density (a named function, so that elaboration never unfolds the infinite sum) -/
def p3hi02_F (c : ℕ → ℝ≥0) (aH : ℝ) (n : ℕ) (p : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ)) : ℝ≥0∞ :=
  positiveEnergy c aH 1 (levelSlice p.1 n p.2.1) p.2.2

theorem p3hi02_measurable_F (c : ℕ → ℝ≥0) (aH : ℝ) (n : ℕ) : Measurable (p3hi02_F c aH n) :=
  p3hi02_measurable_energy_joint c aH 1 n

/-- `X_L(f) = ∫_{B'} ∫_{-L}^{L} e^H_1(f_n(t);x) dx dt`, `B' = [-T-1,T+1]^{n+1}` -/
def p3hi02_X (c : ℕ → ℝ≥0) (aH : ℝ) (n : ℕ) (T L : ℝ) (f : CompatiblePath) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1),
    ∫⁻ x in Set.Icc (-L) L, p3hi02_F c aH n (f, (t, x))

theorem p3hi02_measurable_G (c : ℕ → ℝ≥0) (aH : ℝ) (n : ℕ) (L : ℝ) :
    Measurable (fun p : CompatiblePath × (Fin (n + 1) → ℝ) =>
      ∫⁻ x in Set.Icc (-L) L, p3hi02_F c aH n (p.1, (p.2, x))) := by
  have hm : Measurable (fun q : (CompatiblePath × (Fin (n + 1) → ℝ)) × ℝ =>
      ((q.1.1, (q.1.2, q.2)) : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ))) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hF : Measurable (fun q : (CompatiblePath × (Fin (n + 1) → ℝ)) × ℝ =>
      p3hi02_F c aH n (q.1.1, (q.1.2, q.2))) := (p3hi02_measurable_F c aH n).comp hm
  exact hF.lintegral_prod_right'

theorem p3hi02_measurable_X (c : ℕ → ℝ≥0) (aH : ℝ) (n : ℕ) (T L : ℝ) : Measurable (p3hi02_X c aH n T L) :=
  (p3hi02_measurable_G c aH n L).lintegral_prod_right'

theorem p3hi02_X_mean (c : ℕ → ℝ≥0) (aH : ℝ) (n : ℕ) (T L : ℝ) (P : Measure CompatiblePath)
    [IsProbabilityMeasure P] (C : ℝ)
    (hC : ∀ (t : Fin (n + 1) → ℝ) (x : ℝ), ∫⁻ f, p3hi02_F c aH n (f, (t, x)) ∂P ≤ ENNReal.ofReal C) :
    ∫⁻ f, p3hi02_X c aH n T L f ∂P ≤ ENNReal.ofReal C *
      (volume (Set.Icc (-L) L) * volume (Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1))) := by
  have hF2 : ∀ t : Fin (n + 1) → ℝ, Measurable (fun q : CompatiblePath × ℝ => p3hi02_F c aH n (q.1, (t, q.2))) := by
    intro t
    have hm2 : Measurable (fun q : CompatiblePath × ℝ =>
        ((q.1, (t, q.2)) : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ))) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    exact (p3hi02_measurable_F c aH n).comp hm2
  have hswap2 : ∀ t : Fin (n + 1) → ℝ,
      ∫⁻ f, (∫⁻ x in Set.Icc (-L) L, p3hi02_F c aH n (f, (t, x))) ∂P =
        ∫⁻ x in Set.Icc (-L) L, ∫⁻ f, p3hi02_F c aH n (f, (t, x)) ∂P := fun t =>
    lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Set.Icc (-L) L))
      (f := fun (f : CompatiblePath) (x : ℝ) => p3hi02_F c aH n (f, (t, x))) (hF2 t).aemeasurable
  have hin : ∀ t : Fin (n + 1) → ℝ, ∫⁻ x in Set.Icc (-L) L, ∫⁻ f, p3hi02_F c aH n (f, (t, x)) ∂P ≤
      ∫⁻ _ in Set.Icc (-L) L, ENNReal.ofReal C := fun t => lintegral_mono (hC t)
  calc ∫⁻ f, p3hi02_X c aH n T L f ∂P
      = ∫⁻ f, (∫⁻ t in Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1),
          ∫⁻ x in Set.Icc (-L) L, p3hi02_F c aH n (f, (t, x))) ∂P := rfl
    _ = ∫⁻ t in Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1),
          ∫⁻ f, (∫⁻ x in Set.Icc (-L) L, p3hi02_F c aH n (f, (t, x))) ∂P :=
        lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1)))
          (f := fun (f : CompatiblePath) (t : Fin (n + 1) → ℝ) =>
            ∫⁻ x in Set.Icc (-L) L, p3hi02_F c aH n (f, (t, x))) (p3hi02_measurable_G c aH n L).aemeasurable
    _ = ∫⁻ t in Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1),
          ∫⁻ x in Set.Icc (-L) L, ∫⁻ f, p3hi02_F c aH n (f, (t, x)) ∂P := lintegral_congr hswap2
    _ ≤ ∫⁻ t in Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1),
          ∫⁻ _ in Set.Icc (-L) L, ENNReal.ofReal C := lintegral_mono hin
    _ = ENNReal.ofReal C *
          (volume (Set.Icc (-L) L) * volume (Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1))) := by
        rw [setLIntegral_const, setLIntegral_const, mul_assoc]

/-! ### (4) dyadic Borel–Cantelli and the deterministic growth bound -/

theorem p3hi02_growth_of_good (X : ℝ → ℝ≥0∞) (hmono : ∀ L L' : ℝ, L ≤ L' → X L ≤ X L') (δ : ℝ) (hδ : 0 < δ)
    (hfin : ∀ b : ℕ, X ((2 : ℝ) ^ b) ≠ ⊤)
    (hev : ∀ᶠ b in atTop, X ((2 : ℝ) ^ b) < ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℝ, 1 ≤ L → X L ≤ ENNReal.ofReal (D * L ^ (1 + δ)) := by
  obtain ⟨B0, hB0⟩ := eventually_atTop.1 hev
  have hD0 : 0 ≤ ∑ b ∈ Finset.range B0, (X ((2 : ℝ) ^ b)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hall : ∀ b : ℕ, X ((2 : ℝ) ^ b) ≤ ENNReal.ofReal
      ((∑ b ∈ Finset.range B0, (X ((2 : ℝ) ^ b)).toReal + 1) * ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ)) := by
    intro b
    have h2b : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
    have hθ1 : 1 ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ :=
      one_le_mul_of_one_le_of_one_le h2b (Real.one_le_rpow h2b hδ.le)
    by_cases hb : B0 ≤ b
    · exact (hB0 b hb).le.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    · push_neg at hb
      have h1 : (X ((2 : ℝ) ^ b)).toReal ≤ ∑ b ∈ Finset.range B0, (X ((2 : ℝ) ^ b)).toReal :=
        Finset.single_le_sum (f := fun b => (X ((2 : ℝ) ^ b)).toReal) (fun _ _ => ENNReal.toReal_nonneg)
          (Finset.mem_range.2 hb)
      calc X ((2 : ℝ) ^ b) = ENNReal.ofReal (X ((2 : ℝ) ^ b)).toReal := (ENNReal.ofReal_toReal (hfin b)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  refine ⟨(∑ b ∈ Finset.range B0, (X ((2 : ℝ) ^ b)).toReal + 1) * (2 * (2 : ℝ) ^ δ), by positivity,
    fun L hL => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := exists_nat_pow_near hL (by norm_num : (1 : ℝ) < 2)
  have hL0 : 0 < L := by linarith
  have h2 : (2 : ℝ) ^ (b + 1) ≤ 2 * L := by rw [pow_succ]; linarith
  have h3 : ((2 : ℝ) ^ (b + 1)) ^ δ ≤ (2 * L) ^ δ := Real.rpow_le_rpow (by positivity) h2 hδ.le
  have h4 : (2 * L) ^ δ = (2 : ℝ) ^ δ * L ^ δ := Real.mul_rpow (by norm_num) hL0.le
  have h5 : L ^ (1 + δ) = L * L ^ δ := by rw [Real.rpow_add hL0, Real.rpow_one]
  calc X L ≤ X ((2 : ℝ) ^ (b + 1)) := hmono _ _ hb2.le
    _ ≤ _ := hall (b + 1)
    _ ≤ ENNReal.ofReal ((∑ b ∈ Finset.range B0, (X ((2 : ℝ) ^ b)).toReal + 1) * (2 * (2 : ℝ) ^ δ) * L ^ (1 + δ)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [h5]
        calc (∑ b ∈ Finset.range B0, (X ((2 : ℝ) ^ b)).toReal + 1) * ((2 : ℝ) ^ (b + 1) * ((2 : ℝ) ^ (b + 1)) ^ δ)
            ≤ (∑ b ∈ Finset.range B0, (X ((2 : ℝ) ^ b)).toReal + 1) * ((2 * L) * ((2 : ℝ) ^ δ * L ^ δ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h2 (h3.trans h4.le) (by positivity) (by positivity))
                (by positivity)
          _ = (∑ b ∈ Finset.range B0, (X ((2 : ℝ) ^ b)).toReal + 1) * (2 * (2 : ℝ) ^ δ) * (L * L ^ δ) := by ring

theorem p3hi02_ratio (CE δ : ℝ) (hCE : 0 ≤ CE) (b : ℕ) :
    ENNReal.ofReal (CE * (2 : ℝ) ^ b) / ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) =
      ENNReal.ofReal (CE * ((2 : ℝ) ^ δ)⁻¹ ^ b) := by
  have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ := mul_pos h2b (Real.rpow_pos_of_pos h2b δ)
  rw [← ENNReal.ofReal_div_of_pos hpos]
  congr 1
  have hc : ((2 : ℝ) ^ b) ^ δ = ((2 : ℝ) ^ δ) ^ b := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  rw [hc, inv_pow]
  have : ((2 : ℝ) ^ δ) ^ b ≠ 0 := (pow_pos (Real.rpow_pos_of_pos (by norm_num) δ) b).ne'
  field_simp

theorem p3hi02_bad_null (c : ℕ → ℝ≥0) (aH : ℝ) (n : ℕ) (T : ℝ) (P : Measure CompatiblePath)
    [IsProbabilityMeasure P] (CE : ℝ) (hCE : 0 ≤ CE)
    (hEX : ∀ L : ℝ, 0 ≤ L → ∫⁻ f, p3hi02_X c aH n T L f ∂P ≤ ENNReal.ofReal (CE * L)) (δ : ℝ) (hδ : 0 < δ) :
    P ({f | ∃ᶠ b in atTop, ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) ≤ p3hi02_X c aH n T ((2 : ℝ) ^ b) f} ∪
      ⋃ b : ℕ, {f | p3hi02_X c aH n T ((2 : ℝ) ^ b) f = ⊤}) = 0 := by
  have hr0 : (0 : ℝ) ≤ ((2 : ℝ) ^ δ)⁻¹ := inv_nonneg.2 (Real.rpow_nonneg (by norm_num) δ)
  have hr1 : ((2 : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hδ)
  have hgeo : Summable (fun b : ℕ => CE * ((2 : ℝ) ^ δ)⁻¹ ^ b) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left CE
  have hb : ∀ b : ℕ, P {f | ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) ≤ p3hi02_X c aH n T ((2 : ℝ) ^ b) f} ≤
      ENNReal.ofReal (CE * ((2 : ℝ) ^ δ)⁻¹ ^ b) := by
    intro b
    have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hpos : (0 : ℝ) < (2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ := mul_pos h2b (Real.rpow_pos_of_pos h2b δ)
    calc P {f | ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) ≤ p3hi02_X c aH n T ((2 : ℝ) ^ b) f}
        ≤ (∫⁻ f, p3hi02_X c aH n T ((2 : ℝ) ^ b) f ∂P) / ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) :=
          meas_ge_le_lintegral_div (p3hi02_measurable_X c aH n T _).aemeasurable (ENNReal.ofReal_pos.2 hpos).ne'
            ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (CE * (2 : ℝ) ^ b) / ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) :=
          ENNReal.div_le_div_right (hEX _ h2b.le) _
      _ = ENNReal.ofReal (CE * ((2 : ℝ) ^ δ)⁻¹ ^ b) := p3hi02_ratio CE δ hCE b
  have hsum : ∑' b : ℕ, P {f | ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) ≤ p3hi02_X c aH n T ((2 : ℝ) ^ b) f}
      ≠ ⊤ := by
    have hEq : ∑' b : ℕ, ENNReal.ofReal (CE * ((2 : ℝ) ^ δ)⁻¹ ^ b) =
        ENNReal.ofReal (∑' b : ℕ, CE * ((2 : ℝ) ^ δ)⁻¹ ^ b) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun b => mul_nonneg hCE (pow_nonneg hr0 b)) hgeo).symm
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.tsum_le_tsum hb).trans hEq.le)
  have h1 : P {f | ∃ᶠ b in atTop, ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) ≤
      p3hi02_X c aH n T ((2 : ℝ) ^ b) f} = 0 := by
    have e : {f | ∃ᶠ b in atTop, ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) ≤
        p3hi02_X c aH n T ((2 : ℝ) ^ b) f} = limsup (fun b : ℕ =>
          {f | ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ δ) ≤ p3hi02_X c aH n T ((2 : ℝ) ^ b) f}) atTop := by
      ext f
      rw [mem_limsup_iff_frequently_mem]
      rfl
    rw [e]
    exact measure_limsup_atTop_eq_zero hsum
  have h2 : ∀ b : ℕ, P {f | p3hi02_X c aH n T ((2 : ℝ) ^ b) f = ⊤} = 0 := by
    intro b
    have hlt := ae_lt_top (p3hi02_measurable_X c aH n T ((2 : ℝ) ^ b))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hEX _ (by positivity)))
    rw [ae_iff] at hlt
    refine measure_mono_null (fun f hf => ?_) hlt
    simp only [Set.mem_setOf_eq] at hf ⊢
    rw [hf]
    exact lt_irrefl _
  exact measure_union_null h1 (measure_iUnion_null h2)

/-! ### (5) the HI-10 bridges for one compatible path -/

theorem p3hi02_isJointSolution {f : CompatiblePath} (hf : IsComponentSolution f) (n : ℕ) :
    CP7HI10Probe.IsJointSolution (fun j : Fin (n + 1) => j.val) (fun t x => (f.val n).toFun (t, x)) :=
  ⟨(f.val n).contDiff, fun j t x => hf n j t x⟩

/-- the HI-11 word of an HI-10 direction word -/
def p3hi02_word (n : ℕ) {k : ℕ} (α : Fin k → Option (Fin (n + 1))) : LevelPath.JetIndex n :=
  ⟨k, fun i => match α i with
    | some j => j.castSucc
    | none => Fin.last (n + 1)⟩

theorem p3hi02_mixedJet_eq (f : CompatiblePath) (n : ℕ) {k : ℕ} (α : Fin k → Option (Fin (n + 1)))
    (t : Fin (n + 1) → ℝ) (x : ℝ) :
    CP7HI10Probe.mixedJet (fun t x => (f.val n).toFun (t, x)) α t x = (f.val n).jet (p3hi02_word n α) (t, x) := by
  unfold CP7HI10Probe.mixedJet
  show iteratedFDeriv ℝ k (f.val n).toFun (t, x) (fun i => CP7HI10Probe.coordinateDirection (α i)) =
    iteratedFDeriv ℝ k (f.val n).toFun (t, x) (fun i => LevelPath.coordinateDirection
      (match α i with
        | some j => j.castSucc
        | none => Fin.last (n + 1)))
  congr 1
  funext i
  cases hα : α i with
  | none => exact LevelPath.coordinateDirection_last.symm
  | some j =>
    have hb : ¬ (Fin.castSucc j).val = n + 1 := by
      rw [Fin.coe_castSucc]
      have := j.isLt
      omega
    exact (P3HI16.p3hi16_coordinateDirection_time (Fin.castSucc j) hb j (Fin.coe_castSucc j).symm).symm

theorem p3hi02_mixedSubpolynomial {f : CompatiblePath} (hf : HasMixedJetBounds f) (n : ℕ) :
    CP7HI10Probe.MixedSubpolynomial (fun t x => (f.val n).toFun (t, x)) := by
  intro k α a b hab ε hε
  set T : ℕ := ⌈∑ i, (|a i| + |b i|)⌉₊ + 1 with hT
  have hk : 1 ≤ ⌈1 / ε⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hkε : 1 / ((⌈1 / ε⌉₊ : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast Nat.lt_of_lt_of_le one_pos hk)]
    have := Nat.le_ceil (1 / ε)
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨M, hM⟩ := hf n (p3hi02_word n α) T ⌈1 / ε⌉₊ (by omega) hk
  refine ⟨M, fun t ht x => ?_⟩
  rw [p3hi02_mixedJet_eq]
  have hbox : ∀ i, t i ∈ Set.Icc (-(T : ℝ)) T := by
    intro i
    have h1 := ht.1 i
    have h2 := ht.2 i
    have hs : |a i| + |b i| ≤ ∑ i, (|a i| + |b i|) :=
      Finset.single_le_sum (f := fun i => |a i| + |b i|) (fun i _ => by positivity) (Finset.mem_univ i)
    have hc := Nat.le_ceil (∑ i, (|a i| + |b i|))
    have hT1 : (T : ℝ) = (⌈∑ i, (|a i| + |b i|)⌉₊ : ℝ) + 1 := by rw [hT]; push_cast; ring
    have := neg_abs_le (a i); have := le_abs_self (b i)
    have := abs_nonneg (a i); have := abs_nonneg (b i)
    constructor <;> linarith
  have hR : 1 ≤ ⌈|x|⌉₊ + 1 := by omega
  have hxR : |x| ≤ ((⌈|x|⌉₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil |x|]
  have hb := hM (⌈|x|⌉₊ + 1) hR t hbox x hxR
  set e : ℝ := 1 / ((⌈1 / ε⌉₊ : ℕ) : ℝ)
  have h1x : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have hinv : (1 + x ^ 2) ^ (-e / 2) * (1 + x ^ 2) ^ (e / 2) = 1 := by
    rw [← Real.rpow_add (by linarith), show -e / 2 + e / 2 = 0 by ring, Real.rpow_zero]
  have hJ : ‖(f.val n).jet (p3hi02_word n α) (t, x)‖ ≤ M * (1 + x ^ 2) ^ (e / 2) := by
    have hq : 0 ≤ (1 + x ^ 2) ^ (e / 2) := by positivity
    have := mul_le_mul_of_nonneg_right hb hq
    calc _ = (1 + x ^ 2) ^ (-e / 2) * ‖(f.val n).jet (p3hi02_word n α) (t, x)‖ * (1 + x ^ 2) ^ (e / 2) := by
          rw [mul_comm ((1 + x ^ 2) ^ (-e / 2)), mul_assoc, hinv, mul_one]
      _ ≤ _ := this
  exact hJ.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1x (by linarith)) (Nat.cast_nonneg M))

end NlsGge.InfiniteVolume.Hierarchy.P3HI02
end
end P3HI02Stage1


/-! ===== P3 HI-02 stage 2: assembly `P(𝓗) = 1` (author P3, CP7, 2026-11-24). -/

section P3HI02Stage2
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI02

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

theorem p3hi02_X_mono (c : ℕ → ℝ≥0) (aH : ℝ) (n : ℕ) (T : ℝ) (f : CompatiblePath) :
    ∀ L1 L2 : ℝ, L1 ≤ L2 → p3hi02_X c aH n T L1 f ≤ p3hi02_X c aH n T L2 f := by
  intro L1 L2 h
  have hin : ∀ t : Fin (n + 1) → ℝ, ∫⁻ x in Set.Icc (-L1) L1, p3hi02_F c aH n (f, (t, x)) ≤
      ∫⁻ x in Set.Icc (-L2) L2, p3hi02_F c aH n (f, (t, x)) := fun t =>
    lintegral_mono_set (Set.Icc_subset_Icc (neg_le_neg h) h)
  exact lintegral_mono hin

/-- **HI-02 core**: every subsequential limit of HI-13 gives `𝓗` probability one -/
theorem p3hi02_main (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLt : Tendsto L atTop atTop) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (P : Measure CompatiblePath) [IsProbabilityMeasure P]
    (hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
        atTop (𝓝 (∫ g, F g ∂P))) :
    P (canonicalPathClass c aH) = 1 := by
  obtain ⟨C, hC0, hCs⟩ := p3hi02_slice_energy_le hIN c cminus cplus hcm hc aH haH
  have hslice := hCs L hL hLt φ hφ P hconv
  have hcmp : cminus ≤ cplus := (hc 0).1.trans (hc 0).2
  have hEX : ∀ (n : ℕ) (T L' : ℝ), 0 ≤ L' → ∫⁻ f, p3hi02_X c aH n T L' f ∂P ≤
      ENNReal.ofReal (C * 2 * (volume (Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1))).toReal * L') := by
    intro n T L' hL'
    have hBfin : volume (Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1)) ≠ ⊤ :=
      isCompact_Icc.measure_lt_top.ne
    refine (p3hi02_X_mean c aH n T L' P C (fun t x => hslice n t x)).trans (le_of_eq ?_)
    calc ENNReal.ofReal C * (volume (Set.Icc (-L') L') *
          volume (Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1)))
        = ENNReal.ofReal C * (ENNReal.ofReal (L' - -L') *
          ENNReal.ofReal (volume (Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1))).toReal) := by
          rw [Real.volume_Icc, ENNReal.ofReal_toReal hBfin]
      _ = ENNReal.ofReal (C * 2 * (volume (Set.Icc (fun _ : Fin (n + 1) => -T - 1) (fun _ => T + 1))).toReal * L') := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hC0]
          congr 1
          ring
  have hnull : P (⋃ (n : ℕ), ⋃ (T' : ℕ), ⋃ (k : ℕ),
      ({f | ∃ᶠ b in atTop, ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ (1 / ((k : ℝ) + 1))) ≤
          p3hi02_X c aH n ((T' : ℝ) + 1) ((2 : ℝ) ^ b) f} ∪
        ⋃ b : ℕ, {f | p3hi02_X c aH n ((T' : ℝ) + 1) ((2 : ℝ) ^ b) f = ⊤})) = 0 :=
    measure_iUnion_null fun n => measure_iUnion_null fun T' => measure_iUnion_null fun k =>
      p3hi02_bad_null c aH n ((T' : ℝ) + 1) P _
        (mul_nonneg (mul_nonneg hC0 zero_le_two) ENNReal.toReal_nonneg)
        (fun L' hL' => hEX n _ L' hL') _ (by positivity)
  have hG := P3HI13.p3hi13_limit_mixedJetClass hIN c cminus cplus hcm hc L hL hLt φ hφ P hconv
  have hGc : P mixedJetClassᶜ = 0 := (prob_compl_eq_zero_iff measurableSet_mixedJetClass).2 hG
  have hsub : (canonicalPathClass c aH)ᶜ ⊆ mixedJetClassᶜ ∪ ⋃ (n : ℕ), ⋃ (T' : ℕ), ⋃ (k : ℕ),
      ({f | ∃ᶠ b in atTop, ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ (1 / ((k : ℝ) + 1))) ≤
          p3hi02_X c aH n ((T' : ℝ) + 1) ((2 : ℝ) ^ b) f} ∪
        ⋃ b : ℕ, {f | p3hi02_X c aH n ((T' : ℝ) + 1) ((2 : ℝ) ^ b) f = ⊤}) := by
    intro f hf
    by_contra hcon
    have hfG : f ∈ mixedJetClass := by
      by_contra h
      exact hcon (Or.inl h)
    have hgood : ∀ (n T' k : ℕ), f ∉ ({f | ∃ᶠ b in atTop, ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ (1 / ((k : ℝ) + 1))) ≤
          p3hi02_X c aH n ((T' : ℝ) + 1) ((2 : ℝ) ^ b) f} ∪
        ⋃ b : ℕ, {f | p3hi02_X c aH n ((T' : ℝ) + 1) ((2 : ℝ) ^ b) f = ⊤}) := fun n T' k hb =>
      hcon (Or.inr (Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨T', Set.mem_iUnion.2 ⟨k, hb⟩⟩⟩))
    apply hf
    rw [mem_canonicalPathClass_iff]
    refine ⟨hfG, fun n T hT ε hε => ?_⟩
    have hfG' : IsComponentSolution f ∧ HasMixedJetBounds f := hfG
    have hT'0 : (0 : ℝ) ≤ (⌈T⌉₊ : ℝ) := Nat.cast_nonneg _
    have hTr1 : (1 : ℝ) ≤ (⌈T⌉₊ : ℝ) + 1 := by linarith
    have hTT : T ≤ (⌈T⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil T]
    obtain ⟨A, M, C10, hC10, h10⟩ :=
      timeBox_energy_controls_all_times aH cminus cplus haH hcm hcmp n ((⌈T⌉₊ : ℝ) + 1) hTr1
    have hbox : ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ L' : ℝ, 1 ≤ L' →
        CP7HI10Probe.boxIntegral c aH 1 (fun t x => (f.val n).toFun (t, x))
          (fun _ => -((⌈T⌉₊ : ℝ) + 1) - 1) (fun _ => ((⌈T⌉₊ : ℝ) + 1) + 1) L' ≤ ENNReal.ofReal (D * L' ^ (1 + δ)) := by
      intro δ hδ
      have hkδ : 1 / ((⌈1 / δ⌉₊ : ℝ) + 1) ≤ δ := by
        have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : 1 ≤ (⌈1 / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ).1 h1
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hbad := hgood n ⌈T⌉₊ ⌈1 / δ⌉₊
      have hnf : ¬ ∃ᶠ b in atTop, ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ (1 / ((⌈1 / δ⌉₊ : ℝ) + 1))) ≤
          p3hi02_X c aH n ((⌈T⌉₊ : ℝ) + 1) ((2 : ℝ) ^ b) f := fun h => hbad (Or.inl h)
      have hfin : ∀ b : ℕ, p3hi02_X c aH n ((⌈T⌉₊ : ℝ) + 1) ((2 : ℝ) ^ b) f ≠ ⊤ := fun b h =>
        hbad (Or.inr (Set.mem_iUnion.2 ⟨b, h⟩))
      have hev : ∀ᶠ b in atTop, p3hi02_X c aH n ((⌈T⌉₊ : ℝ) + 1) ((2 : ℝ) ^ b) f <
          ENNReal.ofReal ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ (1 / ((⌈1 / δ⌉₊ : ℝ) + 1))) :=
        (not_frequently.1 hnf).mono fun b hb => not_le.1 hb
      obtain ⟨D, hD0, hD⟩ := p3hi02_growth_of_good (fun L' => p3hi02_X c aH n ((⌈T⌉₊ : ℝ) + 1) L' f)
        (p3hi02_X_mono c aH n ((⌈T⌉₊ : ℝ) + 1) f) (1 / ((⌈1 / δ⌉₊ : ℝ) + 1)) (by positivity) hfin hev
      refine ⟨D, fun L' hL' => (hD L' hL').trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL' (by linarith)) hD0))⟩
    obtain ⟨D, hD⟩ := (h10 c hc _ (p3hi02_isJointSolution hfG'.1 n)).2 (p3hi02_mixedSubpolynomial hfG'.2 n)
      hbox ε hε
    refine ⟨D, fun L' hL' => le_trans ?_ (hD L' hL')⟩
    refine iSup₂_le fun t ht => ?_
    have ht2 : ∀ i, t i ∈ Set.Icc (-T) T := ht
    have ht' : t ∈ Set.Icc (fun _ : Fin (n + 1) => -((⌈T⌉₊ : ℝ) + 1)) (fun _ => (⌈T⌉₊ : ℝ) + 1) := by
      rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · show -((⌈T⌉₊ : ℝ) + 1) ≤ t i
        linarith [(ht2 i).1]
      · show t i ≤ (⌈T⌉₊ : ℝ) + 1
        linarith [(ht2 i).2]
    exact le_iSup₂ (f := fun t (_ : t ∈ Set.Icc (fun _ : Fin (n + 1) => -((⌈T⌉₊ : ℝ) + 1))
      (fun _ => (⌈T⌉₊ : ℝ) + 1)) =>
        CP7HI10Probe.spatialEnergy c aH (1 / 2) (fun t x => (f.val n).toFun (t, x)) t L') t ht'
  have hc0 : P (canonicalPathClass c aH)ᶜ = 0 := measure_mono_null hsub (measure_union_null hGc hnull)
  apply le_antisymm prob_le_one
  calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ ≤ P (canonicalPathClass c aH) + P (canonicalPathClass c aH)ᶜ := by
        rw [← Set.union_compl_self (canonicalPathClass c aH)]
        exact measure_union_le _ _
    _ = P (canonicalPathClass c aH) := by rw [hc0, add_zero]

end NlsGge.InfiniteVolume.Hierarchy.P3HI02
end
end P3HI02Stage2


/-! ===== P3 HI-02 FINAL (author P3, CP7, 2026-11-24): the approved HI-02 statement (p4-hi/HI13HI02Statements.lean
e41d02b3, HI-02 block; file-level opens verbatim), text VERBATIM; only the proof line is supplied. =====-/
section P3HI02Final
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft

/-- Formal statement. -/
theorem ae_mem_common_canonicalPathClass (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    ∀ (aH : ℝ), 2 < aH →
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : Measure CompatiblePath, IsProbabilityMeasure P →
      (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
        Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
          atTop (𝓝 (∫ g, F g ∂P))) →
      P (canonicalPathClass c aH) = 1 := by
  intro c cminus cplus hcm hc aH haH L hL hLt φ hφ P hP hconv
  haveI := hP
  exact P3HI02.p3hi02_main hIN c cminus cplus hcm hc aH haH L hL hLt φ hφ P hconv

end NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft
end
end P3HI02Final


/-! ===== P3 p3-hi0506 additions: 12 extra imports ['NlsGge.InfiniteVolume.Hierarchy.BorelClassEquiv', 'Mathlib.Analysis.Complex.Basic', 'Mathlib.Order.Interval.Set.Pi', 'Mathlib.MeasureTheory.Integral.Lebesgue.Add', 'Mathlib.Data.Fintype.Pi', 'Mathlib.Logic.Function.Basic', 'Mathlib.Analysis.SpecialFunctions.ExpDeriv', 'NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalLocal', 'NlsGge.InfiniteVolume.Analysis.GevreyCutoffs', 'Mathlib.Analysis.SpecialFunctions.Log.Deriv', 'Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus', 'NlsGge.InfiniteVolume.Hierarchy.BorelClassShift']; inlined modules (verbatim, section-wrapped, NO edits): ['NlsGge.InfiniteVolume.Hierarchy.Domain c55a7d57decad563c2e9b595a68372abc7b18550c1392fdba9ed8c6747c74c6c', 'NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniquenessChain c4ff143d70cd00ba83d2cea925d0e3a9f643237b6734f71ab5458b8d5b0216f8', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric d6c2e3f31757739920974a4722c1dcca539d149aeeef923f1105fc35732ddd97', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonA 0165c0fc911b6e6871884057c90a35a18d2ddf8dbc91ea1d84a9d8243c2beeab', 'NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness 3831d7e55935a3be129c4a0adcb57ced2e03294f3f8c4ddf1d03d921838f9961', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessCauchy dd614e45335def98d56869e6c9a623f0fb004f9ad0c7b962fbd241eb7a02402e', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessLimit 2f5ce26cefe5c0c5c52639dedfe5f20dd852ccafee89767c3bc6ae5885f9adae', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessCutoff 72bb8089d1d941dacc6606e4a946b1ebed7108e09c11d5c43924346d3e053e0c', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessYoung b3dfe2c9171462fd83bd89272ccb2859343826d6a68beab255e8dbb076832e94', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessCells 1916f3bd9f7b5e505e2af02ab59801e3a66dd4b4baac0cf72429b2ec33ca6172', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessTransfer 4401c10054f9b24e21f97b30016eb549a4d376ce0a1d02f454edae179d4405e7', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessGronwall bd12d859a882ef115effd458ca2a4e477416c613bae557129d7be8277ba33979', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessComparison c72f65b79861ae3990b22875042eb53c8fbd21ce0336191960e579840e37bc9e', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessExponent 08f1062490264da476f05d91b1a84e52ea2178cd74be7017a03c276adc4126c0', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessWiring 5dddb7f6fb7f003671c5a74a464e7e2b2dd75bf9b858b3805607656d3f94ca97', 'NlsGge.InfiniteVolume.Hierarchy.LocalNorms f0476119963fa15ce0fc64c16f43abc776b2598da924f4efb489e819b642b90e', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessAdaptive 569119181551c6954613bb62e0c4d8c0e5e6969ff127c171a97796350da226ae', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessLowOrder 881c0250655ff4112f207460b343ccb28a063d7f6deed2625f4713c815d27eb4', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessChain 3d5adbc0a64ca4f1fb1802030726c5477f6c9963d14eff0f854db1c0014ee0bd', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonB 4aed2a951f3332f9a67abb1d6e2c120e05a66f5f442a98750277cbfa1210668a', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessMeasurability 6381826be59ad951b3fc99659a1fbd1c510b568d6eac398c4d7ff77397ab5424', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessRegularize fc419b654dd0c94faa1b100909311e8461f36619239c54c923876bd7b1440c38', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessPerTime b25a04a9e1d98eefd96773a09a1110a63a8c17f1ec4f046c8e08b2c7d21989a6', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonB2 74527bf7ed16ea67a3d11b713c4e0ac2424b91d8cc29ff50e6f89a7ad66494ef', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonC c44050ceeed9cdccde51cbcdb6157275a7e4e347d387abe62d56350a96673960', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonD 2a2ba9362fa331dbaeadd0efebf8f2e539d365b413e7e3c077e11560cad0b7bf', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationJointParam 50867be56ec5e311d334e017c4a543302efc50a18bad4f68af9442c8eeb0a372', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationAvgCoef ae056b0922c23bbeab723bf112b2310e6bdff009120db91b20b356a634eb928b', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationModel 4bc493a85839ab639e7c1d01810e137a2bb150ec1f17f9464b6b9c61fd1398f2', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationCommutator a219ccb298410a8e4710306b1d3521bd91f9d68599ae05a291ce41487581e61c', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationModelOps e2b8fab5172f7a6f8d16e79996e1d64ec889ad2e2dd1f1938ea81afb038533dc', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationAvgSym 99ee195e4a4d0dd852ef3940c52a24f745e08645750dc83b60562f91225d7b12', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationDirectional 454f913acd290b8dda1968f0dcf68a79024ab780196de936ce88a77061951f67', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationCommute b459fefc15a78db3914b2608bf86479f9409f4c20dd88f235bc8163dd7240e6d', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationTimeDeriv e74735ed5bcdff2cd2a96d858225c13d1b169632db7d7d7c42f50d761eb277d4', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefTime a29aadf400854f04440599c87b6652e9a528a604b0813544d8efe3cdc09449e1', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationModelTime b0f06c3f7a4961b7dd0e991ca48178f5acd1524ec4c72a4c2b0f775001fd7de7', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationLocal 54e546511395467b279b8980ab440878609c5d15a41fec658c0cb19d534740ec', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationCommMul 015c9494ceb1091e3e4bede3f9613dd03c9c89936cbbde7debd3fdf81ae291d2', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationSplit 835c072d0da02dc05a0efe08e389cc779b12ee77343f60f8a40a987f6e962be5', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationWeight c55a86b967ef59e22467143526fe169b937732b7f3866c99a1b4c617fb0514b3', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly 2648fd28bb4d9dcc51bf4af7407699f54284804cf4e8338ff98c44f84d43f6bc', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationForcing 6586c14ae26f507b902de89ae716721a0eca8005d3d013817099d04aa2713048', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefJoint c88c338dc7f6334ffa58fa440b1a8691977b4b4a0730ab2ee10842ec0625b5d5', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationYPrime 01cfa92c5aaf12c4b7cc13da8f147bef9f04c8d4290d4452b0db724fade24d9b', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationLocalTime 50d3c61255041bea8e3fe0f3f04a289a189cacbbdba75e60cca867305f2022d6', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationEnergyC1 80494598fe796dc1d1f3d34aeb7dc5ec2bd9d7d12dacb342d0ec78123924ffdf', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationPointBounds b6f09ac3d4650cae7d691f4a92f6e789e4541d91c73ec97bea256a222712ecb3', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationKt af93ff7658887ee3fef16abf82da9e31f86be89b5695f6822b96d0f025b348e1', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutId 965ba063b5dd68c42ba5daac2fa45e7e09a8ea4813386d3422180087086d1e21', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationClmApply 4501f04d6c95303826ec1302880a429cb8e88f7d5b7c930bf1eddb132833e82b', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationDBu d79abf1e9c4ff27c03e772a3f3a096e2f676b7676bacb37851b3d436bc2e04eb', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationTailSob 8a422addcc71d9d5d41e8a4ce9c9f24a7ff75ca86262869b2c78d6480ea6d68d', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationOrderJ 428b8df8cb56ea079935235028163fc31e4aee6ddc211db81e49b75436f0219f', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutBound 64a661135162086a24e7bb1750f0f52f71c41ca16f82d9070b627266aab4a562', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutAbs 4e6c554ea03fc239f067d51c70f99a57c9b93eb9cf1c560906600387d96403c4', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFamily a20a05c1c640539155928bb94a3e4cc27a7c85550000a591b498f697886aac4a', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutParts 11c1205dbe56a8b265638cee9d689e8d280b018c3a652a7268b963cd689bc638', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutFinal 252b1c46c8b07ff046e894455bab4e549487b4768cb9e33d13703b607be292e8', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefBounds 946dca667f419a3cfabd52432466d0aa1ac9bdfe3f1e5cb3f9b58f086c8306e7', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationGeneric 18b5d319a613a5dba4eed413ee7f2c4989ec4f1f69c512f2e824c01f92e83d27', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFinalAux dff94dbe5226216fe57ed8fb190f2fbd680e27ad999396b326d12fe4b5dd1124', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFinalNum 0c7841f759e91882d431b97ab28aa5dc03da956be5c0cf8886de01d9a5f4868e', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationInvWeight c1c23c188867701a8d41b58107c786cd42f86c22ea4a246b112e283075ec2a86', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFinId d4e416e7fafd213a3501bc1e396477ada6379308de7917780df59a0caf83fbe6', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFinMult c60b5c724d2a6e3de968604128f8161df02b6c7d93557fb2cc8639c4e815eae3', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationProduct 93e909b12e17a7cb93a4b74f4e2ee42bb461edfe213051e01d97366b7f5447f7', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationSobSum 4dd1b41f9ffea3130361e78805ca377f2e904b54b23bdd593aafbec9adb2b924', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFinTerms d3899e6be492dd3e277deee3b39788de9830e67010d4cd4f1a422a757f55c297', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationFinFinal c3b589ab8e500aef85b9fd1bdb2ff49b05e5f55ae8991b78a925e0eddcb85a68', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationHamiltonian 86caefd1dbb974154ccb5210faaae61f2004160c5f99fc0cb32b916457b9879b', 'NlsGge.InfiniteVolume.Hierarchy.LocalizationHI14Bridge 9916c2904fbedf26f08dc225e27718269c2a188ef3838b2474fb6f2049a05ada', 'NlsGge.InfiniteVolume.Hierarchy.UniquenessHI01 81b48721517de291748a524ea2b5d5cb441ee093305b6fb72acf6466081b6461', 'NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniquenessFinal f074c07f99cfcd7dc9ed1e582e11725c3d91a061d2de82b560a18118f94eb7be', 'NlsGge.InfiniteVolume.Hierarchy.BorelClassInjective 00b9393120f10a5f02ffdb75d0b0ca7be8955fed2c24d1344b95ff6598e82c52', 'NlsGge.InfiniteVolume.Hierarchy.Trajectory 059009b60455a191b05b25a385a9e8c22f318c4ba364071f9558f51f2fe58cc7', 'NlsGge.InfiniteVolume.Hierarchy.Action d02144e9f07956194505de55aff3027a9e5e777bdc3b5bc99814a8309a995440', 'NlsGge.InfiniteVolume.Hierarchy.BorelClass ad1ed7e7d956767f2713bee47dc20c9553e150f99b6e5d9cf8f036b07ffe39d0', 'NlsGge.InfiniteVolume.Hierarchy.DomainInverse fd2f7c95194bbba65db1fa1833643bb426a883ecbd546f7cc2740af2b689bc07', 'NlsGge.InfiniteVolume.Hierarchy.InvarianceDeterministic 9522bcf5a9735614c3af1e1dbaf4d382a318d1be3a88751fb3cff04066d037ae', 'NlsGge.InfiniteVolume.Hierarchy.ActionGroup 8573dae8cc61fd2ad56aaa3fa4977756a05410dc73159f9e97808d372bdee8e6']; skipped (already inlined in base, same source sha): [('NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic', '8d021b88fc3612930ac2e9cee442065d0fe9c078e71eea1f4ab29fe975a72703'), ('NlsGge.InfiniteVolume.Hierarchy.Interpolation', 'f79f227758eb7a0ed4d7f3606fc4f691c06fc91421205a380c616a175a135f48'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationParam', 'a826f643326aa839c2b2281d7930d0aafdd8c169b6cf964db07e1aebb8ef7efe'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationAverage', '835d58ce68143c737794820985ff7551629489be459a9bc13d69d3bf35054fa2'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationJoint', '6d0952bca3ad918f4c4403c06ae10171ed7d8817c2823a5540e1a78f61df98e8'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationBilinear', 'ab9803f0f6c832b6b63abc1b18839783f791650057510e2d06db597bcf82e692'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationBridge', 'cb28f263b8d61d73c65ef0a0c2de68a2a337a90c9674ade9216a53840b511366'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound', '5937f1b440166346b7faa1050d89c278e899ec90fec2a0967562cbb7d8770074'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationBounds', '3bdb7d54b525da607185aa3a33e4baf3eb277e6b91e0c09cc2bb43a828dc7ef4'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationTime2', 'b8720485d7d85f1a4fca0194d4b69ee9262685152fe991c6bfe3d331c9d87582'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationTruncation', '796a9d00346849123046de9986f5d7b78f0bd9f0cfcff1aa6c6aa988a55d66e3'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationTail', 'a04376f65826092714c014c26276895bba8dd518391d1db47dc646bccbb21fb7'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationInterpolation', '9062a5ec6619b944540c3cc3dc4c8ff00c7f95140f4fa5be81e7fec3e9bd5c29'), ('NlsGge.InfiniteVolume.Hierarchy.LocalizationOperator', '2366cdcae877238cfd90ec6d68c52c7200c4ab2ea988d7b12710289d26849a21'), ('NlsGge.Probability.UniqueWeakLimit', 'b2ee75124315c97f85479c94e4c1c95fa91373eb45e81b814be86671b94f96eb')] -/
