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
import NlsGge.Final.HI.HI16
import NlsGge.Final.HI.HI02HI13
import NlsGge.Final.HI.HI03
import NlsGge.Final.HI.HI0506
import NlsGge.Final.CanonicalStaticLaw

-- ===== P9 FINAL (author P9, CP7, 2026-11-24): hIN discharged by the frozen IN-BIRKHOFF root =====
/-! `inBirkhoff_holds` : the hierarchy chain's binder Prop, proved by the frozen root
`NlsGge.Signed.Periodic.actual_birkhoff_interface` (definitional equality, R38 35f51faa). Every theorem below is an
unconditional instance of an existing hIN-conditional theorem of the base (P3HI03.lean 5e5dd3c1). -/
section P9INB
set_option autoImplicit false
namespace NlsGge.InfiniteVolume.Hierarchy

theorem inBirkhoff_holds : NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe.INBirkhoffStatement :=
  NlsGge.Signed.Periodic.actual_birkhoff_interface

/-- pin: the binder Prop and the root's type are the same Prop -/
example : NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsRawProbe.INBirkhoffStatement =
    type_of% NlsGge.Signed.Periodic.actual_birkhoff_interface := rfl

end NlsGge.InfiniteVolume.Hierarchy
end P9INB

/-!
(p3-stmt/v2/drafts_v2_part.lean.txt 79186b32) VERBATIM, under the draft's own opens/namespace. -/
section P9HI03
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume

theorem borel_domain_and_trajectory_inverse :
  ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH),
    MeasurableSet (canonicalDomain c aH) ∧
    Measurable evaluateZero ∧
    Set.BijOn evaluateZero (canonicalPathClass c aH) (canonicalDomain c aH) ∧
    Measurable (trajectory c cminus cplus hcm hc aH haH) ∧
    (∀ v : canonicalDomain c aH, trajectory c cminus cplus hcm hc aH haH v ∈ canonicalPathClass c aH ∧
      evaluateZero (trajectory c cminus cplus hcm hc aH haH v) = v.val) ∧
    (∀ (f : CompatiblePath) (hf : f ∈ canonicalPathClass c aH),
      trajectory c cminus cplus hcm hc aH haH ⟨evaluateZero f, f, hf, rfl⟩ = f) ∧
    (∀ y : ℝ, SmoothField.translate y '' canonicalDomain c aH = canonicalDomain c aH) ∧
    (NlsGge.Thermodynamic.canonicalStaticLaw 4 1 (by norm_num) one_pos
        (NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.positiveFactorialFour c)
        (NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.p2_positiveFactorialFour_admissible
          c cminus cplus hcm hc) : Measure SmoothLocal)
      (canonicalDomain c aH) = 1 :=
  borel_domain_and_trajectory_inverse_of_INBirkhoff inBirkhoff_holds

end NlsGge.InfiniteVolume.Hierarchy
end
end P9HI03

/-! IN-HIERARCHY-PERIODIC root, hIN removed (statement text of `periodic_hierarchy_construction`, base, with
`hIN` := `inBirkhoff_holds`), under the root's own opens. -/
section P9INHP
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal

theorem periodic_hierarchy_construction_concrete :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (L : ℝ) (hL : 0 < L), ∃ Ψ : SmoothPeriodic L → CompatiblePath, ∃ hper : ∀ u, Ψ u ∈ periodicPathSet L,
      -- Borel on smooth periodic fields (equivalently levelwise, `measurable_compatiblePath_iff`)
      Measurable Ψ ∧
      -- packaging of the APPROVED raw stage: the slices of `Ψ u` are smooth `L`-periodic representatives of the
      -- raw `L²` path, at every level and every time (this fixes `Ψ` uniquely: `rawOfPeriodicPath_injective`)
      (∀ u : SmoothPeriodic L, rawOfPeriodicPath L ⟨Ψ u, hper u⟩ = fun n t => rawPathL2 L n u t) ∧
      -- one initial sample
      (∀ u : SmoothPeriodic L, evaluateZero (Ψ u) = u.val) ∧
      -- global joint smooth solutions of all normalized component equations
      (∀ u : SmoothPeriodic L, IsComponentSolution (Ψ u)) ∧
      -- joint-time flows (finite compositions agree independently of order)
      (∀ (u : SmoothPeriodic L) (h : FiniteTimes), ∃ w : SmoothPeriodic L,
        w.val = evaluateZero (shift h 0 (Ψ u)) ∧ shift h 0 (Ψ u) = Ψ w) ∧
      -- the law, for the positive factorial-four canonical law characterized by FP-01
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ →
        IsFourierCanonicalLimit (positiveFactorialFour c) L hL μ →
          IsProbabilityMeasure (μ.map Ψ) ∧
          (∀ (h : FiniteTimes) (y : ℝ), (μ.map Ψ).map (shift h y) = μ.map Ψ) ∧
          (∀ h : FiniteTimes, (μ.map Ψ).map (fun f => evaluateZero (shift h 0 f)) = μ.map (fun u => u.val)) ∧
          -- Π_L, read on the periodic paths, has the APPROVED raw joint law as its raw image
          @Measure.map _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L)
              (μ.map (fun u => (⟨Ψ u, hper u⟩ : PeriodicCompatiblePath L))) = rawPathLaw L μ) :=
  periodic_hierarchy_construction inBirkhoff_holds

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
end
end P9INHP

/-! HI-16: form A with hIN instantiated; form B (= approved rev2 body) unconditionally; and the approved
`CP7HI16Draft.periodic_mixedJet_moments` (p1-stmt/v2/parts/hi16_stmt_v2.lean b0ca0b1c, text VERBATIM, under its
own opens), proved by form B. -/
section P9HI16
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
namespace NlsGge.InfiniteVolume.Hierarchy.P3HI16

theorem hi16_formA_concrete :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
      (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    ∀ (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ), 0 < r →
      (∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (t : Fin (n + 1) → ℝ) (x : ℝ),
        AEMeasurable (fun u : SmoothPeriodic L => ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath inBirkhoff_holds L hL u).val n).jet α (t, x)‖ ^ r)) (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
        ∫⁻ u, ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath inBirkhoff_holds L hL u).val n).jet α (t, x)‖ ^ r) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal C) ∧
      (∀ a b : Fin (n + 1) → ℝ, a ≤ b → ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ k : ℤ,
        AEMeasurable (fun u : SmoothPeriodic L => ⨆ t ∈ Icc a b, ⨆ x ∈ Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath inBirkhoff_holds L hL u).val n).jet α (t, x)‖ ^ r)) (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
        ∫⁻ u, (⨆ t ∈ Icc a b, ⨆ x ∈ Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((CP7PeriodicLawsRawProbe.rawCompatiblePath inBirkhoff_holds L hL u).val n).jet α (t, x)‖ ^ r)) ∂(hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ≤ ENNReal.ofReal C) :=
  hi16_formA_holds inBirkhoff_holds

theorem hi16_formB_holds : HI16FormB :=
  hi16_formB_of_formA inBirkhoff_holds hi16_formA_holds

end NlsGge.InfiniteVolume.Hierarchy.P3HI16
end
end P9HI16

section P9HI16Approved
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI16Draft
open MeasureTheory Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97


theorem periodic_mixedJet_moments :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ Ψ : (L : ℝ) → 0 < L → SmoothPeriodic L → CompatiblePath,
      (∀ (L : ℝ) (hL : 0 < L), ∃ hper : ∀ u, Ψ L hL u ∈ periodicPathSet L,
        ∀ u : SmoothPeriodic L, rawOfPeriodicPath L ⟨Ψ L hL u, hper u⟩ = fun n t => rawPathL2 L n u t) →
    ∀ μ : (L : ℝ) → 0 < L → Measure (SmoothPeriodic L),
      (∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL)) →
      (∀ (L : ℝ) (hL : 0 < L), IsFourierCanonicalLimit (positiveFactorialFour c) L hL (μ L hL)) →
    ∀ (n : ℕ) (α : LevelPath.JetIndex n) (r : ℝ), 0 < r →
      (∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (t : Fin (n + 1) → ℝ) (x : ℝ),
        AEMeasurable (fun u : SmoothPeriodic L => ENNReal.ofReal (‖((Ψ L hL u).val n).jet α (t, x)‖ ^ r)) (μ L hL) ∧
        ∫⁻ u, ENNReal.ofReal (‖((Ψ L hL u).val n).jet α (t, x)‖ ^ r) ∂(μ L hL) ≤ ENNReal.ofReal C) ∧
      (∀ a b : Fin (n + 1) → ℝ, a ≤ b → ∃ C : ℝ, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ k : ℤ,
        AEMeasurable (fun u : SmoothPeriodic L => ⨆ t ∈ Icc a b, ⨆ x ∈ Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((Ψ L hL u).val n).jet α (t, x)‖ ^ r)) (μ L hL) ∧
        ∫⁻ u, (⨆ t ∈ Icc a b, ⨆ x ∈ Icc (k : ℝ) (k + 1),
          ENNReal.ofReal (‖((Ψ L hL u).val n).jet α (t, x)‖ ^ r)) ∂(μ L hL) ≤ ENNReal.ofReal C) :=
  NlsGge.InfiniteVolume.Hierarchy.P3HI16.hi16_formB_holds

end NlsGge.InfiniteVolume.Hierarchy.CP7HI16Draft
end
end P9HI16Approved

/-! HI-13, HI-02, HI-05, HI-06: approved statements (verbatim in the base) with hIN removed (`hIN` :=
`inBirkhoff_holds`), under the approved file-level opens. -/
section P9HI13020506
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft

theorem periodic_tightness_and_cluster_properties_concrete :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    -- for every sequence of real periods tending to infinity
    (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      -- the actual laws Π_L are tight on 𝒞
      IsTightMeasureSet (Set.range fun n => hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n)) ∧
      -- every subsequential weak limit Π ...
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : Measure CompatiblePath, IsProbabilityMeasure P →
        (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
          Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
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
          ENNReal.ofReal (C * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4))) :=
  periodic_tightness_and_cluster_properties inBirkhoff_holds

end NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft

theorem ae_mem_common_canonicalPathClass_concrete :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    ∀ (aH : ℝ), 2 < aH →
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : Measure CompatiblePath, IsProbabilityMeasure P →
      (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
        Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
          atTop (𝓝 (∫ g, F g ∂P))) →
      P (canonicalPathClass c aH) = 1 :=
  ae_mem_common_canonicalPathClass inBirkhoff_holds

end NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft

theorem canonical_invariant_and_pathLaw_identified_concrete :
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
          Tendsto (fun k => ∫ f, F f ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
            atTop (𝓝 (∫ f, F f ∂(P : Measure CompatiblePath)))) →
        (P : Measure CompatiblePath) = trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal)) :=
  canonical_invariant_and_pathLaw_identified inBirkhoff_holds

end NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft
open CP7HI05Draft

theorem periodicPathLaw_tendsto_concrete :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
      (aH : ℝ) (haH : 2 < aH) (μ : ProbabilityMeasure SmoothLocal), IsHierarchyLineLaw c μ →
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
    -- Π_{L_n} ⇒ 𝒯_# μ_β^∞ on 𝒞 (whole sequence)
    (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun n => ∫ f, F f ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, F f ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal))))) ∧
    -- for every fixed finite J (read on any level m ≥ max J), the J-restricted laws converge weakly in
    -- C^∞_loc(ℝ^J × ℝ; ℂ) ≅ the J-masked level-m paths, to the restriction of the same limit (no J-dependent subsequence)
    (∀ (m : ℕ) (J : Finset (Fin (m + 1))) (G : BoundedContinuousFunction (LevelPath m) ℝ),
      Tendsto (fun n => ∫ f, G (restrictTimes m J f)
          ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, G (restrictTimes m J f)
          ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal))))) :=
  periodicPathLaw_tendsto inBirkhoff_holds

end NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft
end
end P9HI13020506
