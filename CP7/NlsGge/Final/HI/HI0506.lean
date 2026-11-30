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
import NlsGge.InfiniteVolume.Hierarchy.Action
import NlsGge.InfiniteVolume.Hierarchy.ActionGroup
import NlsGge.InfiniteVolume.Hierarchy.BorelClass
import NlsGge.InfiniteVolume.Hierarchy.BorelClassInjective
import NlsGge.InfiniteVolume.Hierarchy.Domain
import NlsGge.InfiniteVolume.Hierarchy.DomainInverse
import NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniqueness
import NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniquenessChain
import NlsGge.InfiniteVolume.Hierarchy.FiniteTimeUniquenessFinal
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsBasic
import NlsGge.InfiniteVolume.Hierarchy.Interpolation
import NlsGge.InfiniteVolume.Hierarchy.InvarianceDeterministic
import NlsGge.InfiniteVolume.Hierarchy.LocalNorms
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAssembly
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAverage
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAvgCoef
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAvgSym
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBilinear
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationBridge
import NlsGge.InfiniteVolume.Hierarchy.LocalizationClmApply
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefJoint
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCoefTime
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCommMul
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCommutator
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCommute
import NlsGge.InfiniteVolume.Hierarchy.LocalizationDBu
import NlsGge.InfiniteVolume.Hierarchy.LocalizationDirectional
import NlsGge.InfiniteVolume.Hierarchy.LocalizationEnergyC1
import NlsGge.InfiniteVolume.Hierarchy.LocalizationEvalBound
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFamily
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinFinal
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinId
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinMult
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinTerms
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinalAux
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinalNum
import NlsGge.InfiniteVolume.Hierarchy.LocalizationForcing
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutAbs
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutBound
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutFinal
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutId
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutParts
import NlsGge.InfiniteVolume.Hierarchy.LocalizationGeneric
import NlsGge.InfiniteVolume.Hierarchy.LocalizationHI14Bridge
import NlsGge.InfiniteVolume.Hierarchy.LocalizationHamiltonian
import NlsGge.InfiniteVolume.Hierarchy.LocalizationInterpolation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationInvWeight
import NlsGge.InfiniteVolume.Hierarchy.LocalizationJoint
import NlsGge.InfiniteVolume.Hierarchy.LocalizationJointParam
import NlsGge.InfiniteVolume.Hierarchy.LocalizationKt
import NlsGge.InfiniteVolume.Hierarchy.LocalizationLocal
import NlsGge.InfiniteVolume.Hierarchy.LocalizationLocalTime
import NlsGge.InfiniteVolume.Hierarchy.LocalizationModel
import NlsGge.InfiniteVolume.Hierarchy.LocalizationModelOps
import NlsGge.InfiniteVolume.Hierarchy.LocalizationModelTime
import NlsGge.InfiniteVolume.Hierarchy.LocalizationOperator
import NlsGge.InfiniteVolume.Hierarchy.LocalizationOrderJ
import NlsGge.InfiniteVolume.Hierarchy.LocalizationParam
import NlsGge.InfiniteVolume.Hierarchy.LocalizationPointBounds
import NlsGge.InfiniteVolume.Hierarchy.LocalizationProduct
import NlsGge.InfiniteVolume.Hierarchy.LocalizationSobSum
import NlsGge.InfiniteVolume.Hierarchy.LocalizationSobolev
import NlsGge.InfiniteVolume.Hierarchy.LocalizationSplit
import NlsGge.InfiniteVolume.Hierarchy.LocalizationStructure
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTail
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTailSob
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTime2
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTimeDeriv
import NlsGge.InfiniteVolume.Hierarchy.LocalizationTruncation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationVariation
import NlsGge.InfiniteVolume.Hierarchy.LocalizationWeight
import NlsGge.InfiniteVolume.Hierarchy.LocalizationYPrime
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
import NlsGge.InfiniteVolume.Hierarchy.Trajectory
import NlsGge.InfiniteVolume.Hierarchy.UniquenessAdaptive
import NlsGge.InfiniteVolume.Hierarchy.UniquenessCauchy
import NlsGge.InfiniteVolume.Hierarchy.UniquenessCells
import NlsGge.InfiniteVolume.Hierarchy.UniquenessChain
import NlsGge.InfiniteVolume.Hierarchy.UniquenessComparison
import NlsGge.InfiniteVolume.Hierarchy.UniquenessCutoff
import NlsGge.InfiniteVolume.Hierarchy.UniquenessExponent
import NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
import NlsGge.InfiniteVolume.Hierarchy.UniquenessGronwall
import NlsGge.InfiniteVolume.Hierarchy.UniquenessHI01
import NlsGge.InfiniteVolume.Hierarchy.UniquenessLimit
import NlsGge.InfiniteVolume.Hierarchy.UniquenessLowOrder
import NlsGge.InfiniteVolume.Hierarchy.UniquenessMeasurability
import NlsGge.InfiniteVolume.Hierarchy.UniquenessPerTime
import NlsGge.InfiniteVolume.Hierarchy.UniquenessRegularize
import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonA
import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonB
import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonB2
import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonC
import NlsGge.InfiniteVolume.Hierarchy.UniquenessSkeletonD
import NlsGge.InfiniteVolume.Hierarchy.UniquenessTransfer
import NlsGge.InfiniteVolume.Hierarchy.UniquenessWiring
import NlsGge.InfiniteVolume.Hierarchy.UniquenessYoung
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
import NlsGge.Final.HI.PathLaw
import NlsGge.Final.HI.HI02HI13

/-! ===== P3 HI-05/HI-06 helpers (author P3, CP7, 2026-11-24).  Source proof:HI-05 (08_action.tex:128-157) and
proof:HI-06 (08_convergence.tex).  Inputs: HI-13 (tightness, marginal, Θ-invariance; p3-hi13), HI-02 (Π(𝓗)=1; p3-hi02),
ST-02 uniqueness of μ_β^∞ (integrated `canonical_smooth_weak_convergence`), HI-03 Borel part
(`borel_domain_and_trajectory_inverse_noMass`, wt/q1 DomainInverse), HI-04 (`measurable_action`, wt/q1 ActionGroup),
HI-05 r79 (`pathLaw_determined_by_zero_marginal`, wt/q1 InvarianceDeterministic), PB-12 / PB-23.
Route deviation (stated): the existence of one canonical subsequential law (used for μ(𝒟_Hᶜ)=0 and for the invariance
clause, "as in the proof of HI-03") is taken along the explicit periods `L_n = n+1`; `𝒯_#ν` is handled through the
two identities `(𝒯_#ν)(𝓗ᶜ) = 0` and `(e₀)_#(𝒯_#ν) = ν|_{𝒟_H}` and the r79 uniqueness lemma. -/

section P3HI0506Helpers
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI05

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

/-- the ST-02 characterization (same body as the approved `IsHierarchyLineLaw`) -/
def p3hi05_LineLaw (c : ℕ → ℝ≥0) (μ : MeasureTheory.ProbabilityMeasure NlsGge.InfiniteVolume.SmoothLocal) : Prop :=
  ∀ ν : (L : {L : ℝ // 0 < L}) → MeasureTheory.ProbabilityMeasure (NlsGge.Signed.Periodic.SmoothPeriodic L.val),
    (∀ L : {L : ℝ // 0 < L}, NlsGge.Signed.Periodic.CP7FP01Probe.IsFourierCanonicalLimit
      (CP7HierarchyPeriodicR97.positiveFactorialFour c) L.val L.property
      (ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val))) →
    ∀ f : BoundedContinuousFunction NlsGge.InfiniteVolume.SmoothLocal ℝ,
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        ∫ u : NlsGge.Signed.Periodic.SmoothPeriodic L.val, f u.val
          ∂(ν L : Measure (NlsGge.Signed.Periodic.SmoothPeriodic L.val)))
        atTop (𝓝 (∫ v : NlsGge.InfiniteVolume.SmoothLocal, f v ∂(μ : Measure NlsGge.InfiniteVolume.SmoothLocal)))

/-- `𝒯_# ν` (same body as the approved `trajectoryLaw`) -/
def p3hi05_TL (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (μ : Measure NlsGge.InfiniteVolume.SmoothLocal) : Measure CompatiblePath :=
  (μ.comap (Subtype.val : canonicalDomain c aH → NlsGge.InfiniteVolume.SmoothLocal)).map
    (trajectory c cminus cplus hcm hc aH haH)

theorem p3hi05_unique (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (μ₁ μ₂ : MeasureTheory.ProbabilityMeasure NlsGge.InfiniteVolume.SmoothLocal)
    (h₁ : p3hi05_LineLaw c μ₁) (h₂ : p3hi05_LineLaw c μ₂) : μ₁ = μ₂ := by
  obtain ⟨μ0, -, hu⟩ := (NlsGge.Thermodynamic.canonical_smooth_weak_convergence 4 1 (by norm_num) one_pos
    (CP7HierarchyPeriodicR97.positiveFactorialFour c)
    (CP7HierarchyPeriodicR97.p2_positiveFactorialFour_admissible c cminus cplus hcm hc)).2
  exact (hu μ₁ h₁).trans (hu μ₂ h₂).symm

theorem p3hi05_marginal_eq (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (μ : MeasureTheory.ProbabilityMeasure NlsGge.InfiniteVolume.SmoothLocal) (hμ : p3hi05_LineLaw c μ)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLt : Tendsto L atTop atTop) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (P : Measure CompatiblePath) [IsProbabilityMeasure P]
    (hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
        atTop (𝓝 (∫ g, F g ∂P))) :
    P.map evaluateZero = (μ : Measure NlsGge.InfiniteVolume.SmoothLocal) := by
  have h := P3HI13.p3hi13_marginal hIN c cminus cplus hcm hc L hL hLt φ hφ P hconv 0
  have e : (fun g : CompatiblePath => evaluateZero (shift 0 0 g)) = evaluateZero := funext fun g => by rw [shift_zero]
  rw [e] at h
  haveI : IsProbabilityMeasure (P.map evaluateZero) :=
    (Measure.isProbabilityMeasure_map_iff continuous_evaluateZero.measurable.aemeasurable).2 inferInstance
  exact congrArg Subtype.val (p3hi05_unique c cminus cplus hcm hc ⟨P.map evaluateZero, inferInstance⟩ μ h hμ)

theorem p3hi05_exists_limit (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) :
    ∃ (φ : ℕ → ℕ) (P : Measure CompatiblePath), StrictMono φ ∧ IsProbabilityMeasure P ∧
      ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
        Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc ((φ k : ℝ) + 1)
          (Nat.cast_add_one_pos (φ k)))) atTop (𝓝 (∫ g, F g ∂P)) := by
  haveI : ∀ n : ℕ, IsProbabilityMeasure (hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc ((n : ℝ) + 1)
      (Nat.cast_add_one_pos n)) := fun n =>
    hierarchyPeriodicPathLaw_isProbability hIN c cminus cplus hcm hc _ _
  have hLt : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ht := P3HI13.p3hi13_tight hIN c cminus cplus hcm hc (fun n : ℕ => (n : ℝ) + 1)
    (fun n => Nat.cast_add_one_pos n) hLt
  have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set CompatiblePath, IsCompact K ∧
      ∀ n : ℕ, 1 - ε ≤ hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc ((n : ℝ) + 1) (Nat.cast_add_one_pos n) K := by
    intro ε hε
    obtain ⟨K, hK, hKb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht ε hε
    exact ⟨K, hK, fun n => (NlsGge.InfiniteVolume.Probability.compl_le_iff_one_sub_le _ hK.isClosed.measurableSet ε).1
      (hKb _ ⟨n, rfl⟩)⟩
  obtain ⟨⟨φ, P, hφ, hP, hconv⟩, -⟩ := NlsGge.InfiniteVolume.Probability.exists_tight_subsequence
    (fun n : ℕ => hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc ((n : ℝ) + 1) (Nat.cast_add_one_pos n)) htight
  exact ⟨φ, P, hφ, hP, hconv⟩

theorem p3hi05_TL_compl (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (ν : Measure NlsGge.InfiniteVolume.SmoothLocal) :
    p3hi05_TL c cminus cplus hcm hc aH haH ν (canonicalPathClass c aH)ᶜ = 0 := by
  have hT := (borel_domain_and_trajectory_inverse_noMass c cminus cplus hcm hc aH haH).2.2.2.1
  rw [p3hi05_TL, Measure.map_apply hT (measurableSet_canonicalPathClass c aH).compl]
  have e : trajectory c cminus cplus hcm hc aH haH ⁻¹' (canonicalPathClass c aH)ᶜ = ∅ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact trajectory_mem c cminus cplus hcm hc aH haH v
  rw [e, measure_empty]

theorem p3hi05_TL_map (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (ν : Measure NlsGge.InfiniteVolume.SmoothLocal) :
    (p3hi05_TL c cminus cplus hcm hc aH haH ν).map evaluateZero = ν.restrict (canonicalDomain c aH) := by
  have hB := borel_domain_and_trajectory_inverse_noMass c cminus cplus hcm hc aH haH
  rw [p3hi05_TL, Measure.map_map continuous_evaluateZero.measurable hB.2.2.2.1]
  have e : evaluateZero ∘ trajectory c cminus cplus hcm hc aH haH =
      (Subtype.val : canonicalDomain c aH → NlsGge.InfiniteVolume.SmoothLocal) :=
    funext fun v => evaluateZero_trajectory c cminus cplus hcm hc aH haH v
  rw [e, map_comap_subtype_coe hB.1]

theorem p3hi05_zero_marginal_domain (c : ℕ → ℝ≥0) (aH : ℝ) (Λ : Measure CompatiblePath)
    (hΛ : Λ (canonicalPathClass c aH)ᶜ = 0) (hD : MeasurableSet (canonicalDomain c aH)) :
    (Λ.map evaluateZero) (canonicalDomain c aH)ᶜ = 0 := by
  rw [Measure.map_apply continuous_evaluateZero.measurable hD.compl]
  refine measure_mono_null ?_ hΛ
  intro f hf hfH
  exact (hf : evaluateZero f ∉ canonicalDomain c aH)
    (show evaluateZero f ∈ evaluateZero '' canonicalPathClass c aH from ⟨f, hfH, rfl⟩)

theorem p3hi05_determination (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (Λ : Measure CompatiblePath) (hΛ : Λ (canonicalPathClass c aH)ᶜ = 0) :
    Λ = p3hi05_TL c cminus cplus hcm hc aH haH (Λ.map evaluateZero) := by
  have hB := borel_domain_and_trajectory_inverse_noMass c cminus cplus hcm hc aH haH
  apply pathLaw_determined_by_zero_marginal c cminus cplus hcm hc aH haH Λ _ hΛ
    (p3hi05_TL_compl c cminus cplus hcm hc aH haH _)
  rw [p3hi05_TL_map]
  have hae : ∀ᵐ v ∂(Λ.map evaluateZero), v ∈ canonicalDomain c aH := by
    rw [ae_iff]
    exact p3hi05_zero_marginal_domain c aH Λ hΛ hB.1
  exact (Measure.restrict_eq_self_of_ae_mem hae).symm

theorem p3hi05_action_val (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) (h : FiniteTimes) :
    (fun v : canonicalDomain c aH => (action c cminus cplus hcm hc aH haH h v : NlsGge.InfiniteVolume.SmoothLocal)) =
      (fun g => evaluateZero (shift h 0 g)) ∘ trajectory c cminus cplus hcm hc aH haH := by
  funext v
  unfold action
  rfl

theorem p3hi05_action_meas (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) (h : FiniteTimes) :
    Measurable (fun v : canonicalDomain c aH =>
      (action c cminus cplus hcm hc aH haH h v : NlsGge.InfiniteVolume.SmoothLocal)) := by
  rw [p3hi05_action_val]
  exact (P3HI13.p3hi13_continuous_evalShift h).measurable.comp
    (borel_domain_and_trajectory_inverse_noMass c cminus cplus hcm hc aH haH).2.2.2.1

theorem p3hi05_invariance (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (μ : Measure NlsGge.InfiniteVolume.SmoothLocal) (h : FiniteTimes) (P0 : Measure CompatiblePath)
    (hP0T : P0 = p3hi05_TL c cminus cplus hcm hc aH haH μ) (hinv : P0.map (shift h 0) = P0)
    (hP0m : P0.map evaluateZero = μ) :
    (μ.comap (Subtype.val : canonicalDomain c aH → NlsGge.InfiniteVolume.SmoothLocal)).map
      (fun v => (action c cminus cplus hcm hc aH haH h v : NlsGge.InfiniteVolume.SmoothLocal)) = μ := by
  rw [p3hi05_action_val, ← Measure.map_map (P3HI13.p3hi13_continuous_evalShift h).measurable
    (borel_domain_and_trajectory_inverse_noMass c cminus cplus hcm hc aH haH).2.2.2.1]
  have e2 : (μ.comap (Subtype.val : canonicalDomain c aH → NlsGge.InfiniteVolume.SmoothLocal)).map
      (trajectory c cminus cplus hcm hc aH haH) = P0 := hP0T.symm
  have e3 : (fun g : CompatiblePath => evaluateZero (shift h 0 g)) = evaluateZero ∘ shift h 0 := rfl
  rw [e2, e3, ← Measure.map_map continuous_evaluateZero.measurable (continuous_shift h 0).measurable, hinv, hP0m]

end NlsGge.InfiniteVolume.Hierarchy.P3HI05
end
end P3HI0506Helpers


/-! ===== P3 HI-05 / HI-06 FINAL (author P3, CP7, 2026-11-24): the approved statements (p2-hi/HI05HI06Statements.lean
5c553352; R41 APPROVED_WITH_NOTES a5061703), text VERBATIM including the file-level opens and the four definitions; only
the two proof lines are supplied. =====-/
section P3HI0506Final
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft

/-- ST-02 characterization of `μ_β^∞`, `β = positiveFactorialFour c`: every FP-01 family of fixed-period laws converges to
`μ` against every bounded continuous test on `C^∞(ℝ;ℂ)` (unique by ST-02). -/
def IsHierarchyLineLaw (c : ℕ → ℝ≥0) (μ : ProbabilityMeasure SmoothLocal) : Prop :=
  ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
    (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (positiveFactorialFour c) L.val L.property
      (ν L : Measure (SmoothPeriodic L.val))) →
    ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
      Tendsto (fun L : {L : ℝ // 0 < L} =>
        ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
        atTop (𝓝 (∫ v : SmoothLocal, f v ∂(μ : Measure SmoothLocal)))

/-- `𝒯_# μ` on 𝒞: `μ` restricted to the domain `𝒟_H` (as a measure on the subtype) pushed forward by `𝒯`. -/
def trajectoryLaw (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) (μ : Measure SmoothLocal) :
    Measure CompatiblePath :=
  (μ.comap (Subtype.val : canonicalDomain c aH → SmoothLocal)).map (trajectory c cminus cplus hcm hc aH haH)

/-- Formal statement. -/
theorem canonical_invariant_and_pathLaw_identified (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
      (aH : ℝ) (haH : 2 < aH) (μ : ProbabilityMeasure SmoothLocal), IsHierarchyLineLaw c μ →
    -- the domain is Borel and carries μ_β^∞; 𝒯 and every Φ_h^H are Borel (asserted before any pushforward)
    MeasurableSet (canonicalDomain c aH) ∧
    (μ : Measure SmoothLocal) (canonicalDomain c aH)ᶜ = 0 ∧
    Measurable (trajectory c cminus cplus hcm hc aH haH) ∧
    (∀ h : FiniteTimes, Measurable (fun v => (action c cminus cplus hcm hc aH haH h v : SmoothLocal))) ∧
    -- (Φ_h^H)_# μ_β^∞ = μ_β^∞ for every finite-support h
    (∀ h : FiniteTimes,
      ((μ : Measure SmoothLocal).comap (Subtype.val : canonicalDomain c aH → SmoothLocal)).map
        (fun v => (action c cminus cplus hcm hc aH haH h v : SmoothLocal)) = μ) ∧
    -- every Borel probability on 𝒞 concentrated on 𝓗 is 𝒯 of its time-zero marginal
    (∀ Λ : Measure CompatiblePath, IsProbabilityMeasure Λ → Λ (canonicalPathClass c aH)ᶜ = 0 →
      Λ = trajectoryLaw c cminus cplus hcm hc aH haH (Λ.map evaluateZero)) ∧
    -- every canonical subsequential hierarchy law is 𝒯_# μ_β^∞
    (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure CompatiblePath,
        (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
          Tendsto (fun k => ∫ f, F f ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
            atTop (𝓝 (∫ f, F f ∂(P : Measure CompatiblePath)))) →
        (P : Measure CompatiblePath) = trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal)) := by
  intro c cminus cplus hcm hc aH haH μ hμ
  have hB := borel_domain_and_trajectory_inverse_noMass c cminus cplus hcm hc aH haH
  obtain ⟨φ, P0, hφ, hP0, hconv0⟩ := P3HI05.p3hi05_exists_limit hIN c cminus cplus hcm hc
  haveI := hP0
  have hLt0 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hP0H : P0 (canonicalPathClass c aH)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_canonicalPathClass c aH)).2
      (P3HI02.p3hi02_main hIN c cminus cplus hcm hc aH haH _ _ hLt0 φ hφ P0 hconv0)
  have hP0m : P0.map evaluateZero = (μ : Measure SmoothLocal) :=
    P3HI05.p3hi05_marginal_eq hIN c cminus cplus hcm hc μ hμ _ _ hLt0 φ hφ P0 hconv0
  have hP0T : P0 = trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal) := by
    have h := P3HI05.p3hi05_determination c cminus cplus hcm hc aH haH P0 hP0H
    rw [hP0m] at h
    exact h
  refine ⟨hB.1, ?_, hB.2.2.2.1, fun h => ?_, fun h => ?_, fun Λ hΛ hΛH => ?_,
    fun L hL hLt φ' hφ' P hconv => ?_⟩
  · rw [← hP0m]
    exact P3HI05.p3hi05_zero_marginal_domain c aH P0 hP0H hB.1
  · exact P3HI05.p3hi05_action_meas c cminus cplus hcm hc aH haH h
  · have hinv : P0.map (shift h 0) = P0 :=
      P3HI13.p3hi13_limit_shift_invariant _ P0 hconv0 h 0
        (fun k => P3HI13.p3hi13_pathLaw_shift hIN c cminus cplus hcm hc _ _ h 0)
    exact P3HI05.p3hi05_invariance c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal) h P0 hP0T hinv hP0m
  · haveI := hΛ
    exact P3HI05.p3hi05_determination c cminus cplus hcm hc aH haH Λ hΛH
  · haveI : IsProbabilityMeasure (P : Measure CompatiblePath) := P.prop
    have hPH : (P : Measure CompatiblePath) (canonicalPathClass c aH)ᶜ = 0 :=
      (prob_compl_eq_zero_iff (measurableSet_canonicalPathClass c aH)).2
        (P3HI02.p3hi02_main hIN c cminus cplus hcm hc aH haH L hL hLt φ' hφ' P hconv)
    have hPm := P3HI05.p3hi05_marginal_eq hIN c cminus cplus hcm hc μ hμ L hL hLt φ' hφ' P hconv
    have h := P3HI05.p3hi05_determination c cminus cplus hcm hc aH haH (P : Measure CompatiblePath) hPH
    rw [hPm] at h
    exact h

end NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft
open CP7HI05Draft

/-- the time mask on level `m`: keep the time coordinates in `J`, set the others to zero, keep space -/
def timeMask (m : ℕ) (J : Finset (Fin (m + 1))) :
    ((Fin (m + 1) → ℝ) × ℝ) →L[ℝ] ((Fin (m + 1) → ℝ) × ℝ) :=
  (ContinuousLinearMap.pi fun i : Fin (m + 1) =>
    if i ∈ J then ContinuousLinearMap.proj i else (0 : (Fin (m + 1) → ℝ) →L[ℝ] ℝ)).prodMap
    (ContinuousLinearMap.id ℝ ℝ)

/-- the restriction of a compatible path to the times `J ⊆ {0,…,m}` (other times set to zero), read on level `m`:
`(t,x) ↦ f_m(t|_J, x)` -/
def restrictTimes (m : ℕ) (J : Finset (Fin (m + 1))) (f : CompatiblePath) : LevelPath m :=
  LevelPath.pullback (timeMask m J) 0 (f.val m)

/-- Formal statement. -/
theorem periodicPathLaw_tendsto (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
      (aH : ℝ) (haH : 2 < aH) (μ : ProbabilityMeasure SmoothLocal), IsHierarchyLineLaw c μ →
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
    -- Π_{L_n} ⇒ 𝒯_# μ_β^∞ on 𝒞 (whole sequence)
    (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun n => ∫ f, F f ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, F f ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal))))) ∧
    -- for every fixed finite J (read on any level m ≥ max J), the J-restricted laws converge weakly in
    -- C^∞_loc(ℝ^J × ℝ; ℂ) ≅ the J-masked level-m paths, to the restriction of the same limit (no J-dependent subsequence)
    (∀ (m : ℕ) (J : Finset (Fin (m + 1))) (G : BoundedContinuousFunction (LevelPath m) ℝ),
      Tendsto (fun n => ∫ f, G (restrictTimes m J f)
          ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, G (restrictTimes m J f)
          ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal))))) := by
  intro c cminus cplus hcm hc aH haH μ hμ L hL hLt
  have h5 := canonical_invariant_and_pathLaw_identified hIN c cminus cplus hcm hc aH haH μ hμ
  haveI : ∀ n, IsProbabilityMeasure (hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n)) := fun n =>
    hierarchyPeriodicPathLaw_isProbability hIN c cminus cplus hcm hc _ _
  obtain ⟨φ, P0, hφ, hP0, hconv0⟩ := P3HI05.p3hi05_exists_limit hIN c cminus cplus hcm hc
  have hLt0 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hP0T : P0 = trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal) :=
    h5.2.2.2.2.2.2 (fun n : ℕ => (n : ℝ) + 1) _ hLt0 φ hφ ⟨P0, hP0⟩ hconv0
  haveI : IsProbabilityMeasure (trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal)) := by
    rw [← hP0T]
    exact hP0
  have ht := P3HI13.p3hi13_tight hIN c cminus cplus hcm hc L hL hLt
  have htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set CompatiblePath, IsCompact K ∧
      ∀ n : ℕ, 1 - ε ≤ hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n) K := by
    intro ε hε
    obtain ⟨K, hK, hKb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht ε hε
    exact ⟨K, hK, fun n => (NlsGge.InfiniteVolume.Probability.compl_le_iff_one_sub_le _ hK.isClosed.measurableSet ε).1
      (hKb _ ⟨n, rfl⟩)⟩
  have hconv : ∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun n => ∫ f, F f ∂(hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, F f ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal)))) :=
    NlsGge.Probability.weak_convergence_of_unique_subsequential_limit
      (fun n => hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc (L n) (hL n)) htight _
      (fun φ' ν hφ' hν hc' => h5.2.2.2.2.2.2 L hL hLt φ' hφ' ⟨ν, hν⟩ hc')
  refine ⟨hconv, fun m J G => ?_⟩
  have hR : Continuous (restrictTimes m J) :=
    (LevelPath.continuous_pullback (timeMask m J)).comp
      (continuous_const.prodMk ((continuous_apply m).comp continuous_subtype_val))
  exact hconv (G.compContinuous ⟨restrictTimes m J, hR⟩)

end NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft
end
end P3HI0506Final
