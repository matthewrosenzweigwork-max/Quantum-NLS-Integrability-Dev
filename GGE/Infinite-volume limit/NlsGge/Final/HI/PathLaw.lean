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
import NlsGge.InfiniteVolume.Nls.Interpolation
import NlsGge.InfiniteVolume.Nls.PeriodicLawsFlowConditional
import NlsGge.Final.HI.PeriodicConstruction

-- ===== p4-pathlaw2/HierarchyPathLaw.lean, imports removed =====

/-!
Registry spec/DEFINITION_REGISTRY.md:888-907: "Set Ψ_L = (Ψ_L^n)_{n≥0} and Π_L = (Ψ_L)_# μ_{β,L}"; consumers
IN-HIERARCHY-PERIODIC, HI-13, HI-02, HI-06.  Built from the EXISTING objects of P2INHP_M5 (4d249b55): the path map is
`CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL` (no second object), the initial law is the unique FP-01 law of the
positive factorial-four symbol (Classical.choose of the PROVED ∃!, FP-01 signed `p2_fp01Signed`).
Role of hIN: `rawCompatiblePath` takes `hIN : INBirkhoffStatement` because the smoothness/compatibility PROOFS inside
`CompatiblePath` use it; the path DATA (`pathField`) does not mention hIN (`rawCompatiblePath_apply` is `rfl`).  So Π_L is
a definition with an explicit Prop argument hIN, and it does not depend on which proof is supplied
(`hierarchyPeriodicPathLaw_hIN_indep`, rfl).  INBirkhoffStatement is not proved in the frozen tree (IN-BIRKHOFF input). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy

open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
open scoped NNReal

/-- FP-01 well-definedness at the positive factorial-four symbol (p = 4, b = 1). -/
theorem hierarchyCanonicalLaw_existsUnique (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (L : ℝ) (hL : 0 < L) :
    ∃! μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit (positiveFactorialFour c) L hL μ :=
  (p2_fp01Signed 4 1 (by norm_num) one_pos (positiveFactorialFour c)
    (p2_positiveFactorialFour_admissible c cminus cplus hcm hc) L hL).2.2.1

/-- `μ_{β,L}` for the positive factorial-four physical β (FP-01 law). -/
def hierarchyCanonicalLaw (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (L : ℝ) (hL : 0 < L) : Measure (SmoothPeriodic L) :=
  Classical.choose (hierarchyCanonicalLaw_existsUnique c cminus cplus hcm hc L hL)

theorem hierarchyCanonicalLaw_spec (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (L : ℝ) (hL : 0 < L) :
    IsProbabilityMeasure (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
    IsFourierCanonicalLimit (positiveFactorialFour c) L hL (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) ∧
    ∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ →
      IsFourierCanonicalLimit (positiveFactorialFour c) L hL μ → μ = hierarchyCanonicalLaw c cminus cplus hcm hc L hL :=
  ⟨(Classical.choose_spec (hierarchyCanonicalLaw_existsUnique c cminus cplus hcm hc L hL)).1.1,
    (Classical.choose_spec (hierarchyCanonicalLaw_existsUnique c cminus cplus hcm hc L hL)).1.2,
    fun μ h1 h2 => (Classical.choose_spec (hierarchyCanonicalLaw_existsUnique c cminus cplus hcm hc L hL)).2 μ ⟨h1, h2⟩⟩

/-- `Π_L = (Ψ_L)_# μ_{β,L}` on 𝒞, with `Ψ_L = rawCompatiblePath hIN L hL` (the EXISTING IN-HP object). -/
def hierarchyPeriodicPathLaw (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement) (c : ℕ → ℝ≥0) (cminus cplus : ℝ)
    (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (L : ℝ) (hL : 0 < L) :
    Measure CompatiblePath :=
  (hierarchyCanonicalLaw c cminus cplus hcm hc L hL).map (CP7PeriodicLawsRawProbe.rawCompatiblePath hIN L hL)

theorem hierarchyPeriodicPathLaw_isProbability (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement)
    (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℝ) (hL : 0 < L) : IsProbabilityMeasure (hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL) := by
  haveI := (hierarchyCanonicalLaw_spec c cminus cplus hcm hc L hL).1
  exact (Measure.isProbabilityMeasure_map_iff (measurable_rawCompatiblePath hIN L hL).aemeasurable).mpr this

/-- Π_L is carried by the L-periodic compatible paths: it is the image of the periodic-path law. -/
theorem hierarchyPeriodicPathLaw_eq_periodic (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement)
    (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℝ) (hL : 0 < L) :
    hierarchyPeriodicPathLaw hIN c cminus cplus hcm hc L hL =
      ((hierarchyCanonicalLaw c cminus cplus hcm hc L hL).map (rawPeriodicPath hIN L hL)).map Subtype.val := by
  rw [Measure.map_map measurable_subtype_coe (measurable_rawPeriodicPath hIN L hL)]
  rfl

/-- Characterization against the APPROVED raw stage: read on the periodic paths, Π_L has raw image `rawPathLaw L μ_{β,L}`. -/
theorem hierarchyPeriodicPathLaw_raw (hIN : CP7PeriodicLawsRawProbe.INBirkhoffStatement)
    (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℝ) (hL : 0 < L) :
    @Measure.map _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L)
        ((hierarchyCanonicalLaw c cminus cplus hcm hc L hL).map (rawPeriodicPath hIN L hL)) =
      rawPathLaw L (hierarchyCanonicalLaw c cminus cplus hcm hc L hL) :=
  map_rawOfPeriodicPath_eq hIN L hL _

/-- Π_L does not depend on which proof of the IN-BIRKHOFF statement is supplied. -/
theorem hierarchyPeriodicPathLaw_hIN_indep (h₁ h₂ : CP7PeriodicLawsRawProbe.INBirkhoffStatement)
    (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
    (L : ℝ) (hL : 0 < L) :
    hierarchyPeriodicPathLaw h₁ c cminus cplus hcm hc L hL = hierarchyPeriodicPathLaw h₂ c cminus cplus hcm hc L hL :=
  rfl

end NlsGge.InfiniteVolume.Hierarchy

end
