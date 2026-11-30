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
import NlsGge.Signed.ScalarLikelihoodFP09Root
import NlsGge.Signed.ScalarLikelihoodFP09LaneBridges
import NlsGge.Probability.TotalVariationDefinitions
import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.InfiniteVolume.Fields.SmoothTopology
import NlsGge.InfiniteVolume.Specification.RelativePotentialLocalIncrement
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftObserved
import NlsGge.InfiniteVolume.Specification.CommonGaussianCollarKernels
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import NlsGge.Signed.GaussianSupport
import NlsGge.Probability.FourierCameronMartin
import NlsGge.InfiniteVolume.Fields.SmoothMetric
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs
import NlsGge.InfiniteVolume.Fields.SupportedCMRealization
import NlsGge.InfiniteVolume.Fields.SupportedCameronMartin
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesFourierHelpers
import NlsGge.Signed.FinitePerturbation
import NlsGge.Measure.ActualCountableGaussianFiniteRestriction
import NlsGge.Signed.ScalarRemainderTails
import NlsGge.Signed.ScalarLikelihoodFP09Limits
import NlsGge.Signed.IdentificationNormalizers
import NlsGge.Signed.IdentificationFP05Clauses
import NlsGge.Signed.FourierPartitionBoundPlane
import NlsGge.Signed.FourierPartitionBoundSchurFinal
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.Positive.TopGrades
import NlsGge.Birkhoff.F07MassMoment38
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
import NlsGge.InfiniteVolume.Pressure.ChargeDensity
import NlsGge.InfiniteVolume.Pressure.Definitions
import NlsGge.InfiniteVolume.Pressure.MassAnchor
import NlsGge.InfiniteVolume.Pressure.MassAnchorFP13Conditional
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasures
import NlsGge.InfiniteVolume.Probability.LocalPositiveMeasuresAux
import NlsGge.InfiniteVolume.Probability.RieszRepresentation
import NlsGge.InfiniteVolume.Probability.TightSubsequence
import NlsGge.InfiniteVolume.Specification.OpenExterior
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
import NlsGge.Probability.ConditionalDensity
import NlsGge.Probability.ConditionalExpectation
import NlsGge.Probability.ForwardMartingale
import NlsGge.Probability.LocalPositiveMeasures
import NlsGge.Probability.MeasureConvergence
import NlsGge.Probability.MeasureUniqueness
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.ReverseMartingale
import NlsGge.Probability.ReverseMartingaleCore
import NlsGge.Probability.ReverseMartingaleLevy
import NlsGge.Probability.TailConditionalTotalVariation
import NlsGge.Probability.TailConditionalTotalVariationAux
import NlsGge.Probability.TailConditionalTotalVariationBridge
import NlsGge.Probability.TailConditionalTotalVariationCentral
import NlsGge.Probability.TailConditionalTotalVariationConv
import NlsGge.Probability.TailConditionalTotalVariationDisint
import NlsGge.Probability.TailConditionalTotalVariationGood
import NlsGge.Probability.TailConditionalTotalVariationKernel
import NlsGge.Probability.TailConditionalTotalVariationTV
import NlsGge.Probability.TailConditionalTotalVariationTower
import NlsGge.Probability.TotalVariation
import NlsGge.Probability.UniformAbsoluteContinuity
import NlsGge.Probability.UniqueWeakLimit
import NlsGge.Signed.PeriodicInvarianceFiniteGap
import NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness
import NlsGge.Probability.TVKernelContraction
import NlsGge.Final.Moments.MO01Export
import NlsGge.Final.Spatial.MX03
import NlsGge.Final.PR.PR07
import NlsGge.Final.PR.PR09

noncomputable section
-- ===== P15: PR-01 delta of P13PR01Final.lean (0fbfaad5) =====
section P15P13Delta
-- ===== P15 INCLUSION C1: P13PR01Final.lean (0fbfaad5) lines 17994-18512 verbatim =====
-- ===== P10 EDIT E1: PR-04(a) statement block replaced by P3PR04v2.lean (sha256 f9a1a26f976d1f3523e2ea6e939598d04d163fff08b991a42bc75e96e6910e18) ABSTRACT..ROOT, verbatim =====
-- ##### P3PR04 BEGIN ABSTRACT #####
section
-- ===== P3 PR-04: abstract exponential-family smoothness (author P3) =====
section P3PR04Abstract
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace NlsGge.Pressure.P3PR04

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- `θ ↦ ∑ i, x i * θ i` as a continuous linear functional. -/
def lin (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, x i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

theorem lin_apply (x θ : Fin d → ℝ) : lin x θ = ∑ i, x i * θ i := by
  simp [lin, ContinuousLinearMap.sum_apply]

theorem lin_sub_const (x θ : Fin d → ℝ) (c : ℝ) :
    lin x (θ - fun _ => c) = lin x θ - c * ∑ i, x i := by
  rw [lin_apply, lin_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem norm_lin_le (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) : ‖lin x‖ ≤ ∑ i, x i := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => hx i) fun θ => ?_
  rw [lin_apply, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hx i)]
  have h := norm_le_pi_norm θ i
  rw [Real.norm_eq_abs] at h
  exact mul_le_mul_of_nonneg_left h (hx i)

theorem continuous_lin : Continuous (fun x : Fin d → ℝ => lin x) := by
  unfold lin
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

theorem measurable_lin_apply {X : Ω → Fin d → ℝ} (hX : Measurable X) (θ : Fin d → ℝ) :
    Measurable (fun w => lin (X w) θ) := by
  simp_rw [lin_apply]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hX).mul_const _

theorem measurable_exp_lin {X : Ω → Fin d → ℝ} (hX : Measurable X) (θ : Fin d → ℝ) :
    Measurable (fun w => Real.exp (-(lin (X w) θ))) :=
  Real.measurable_exp.comp (measurable_lin_apply hX θ).neg

/-- Exponential-moment domination of a weight `g`: every exponential tilt of `‖g‖` is integrable. -/
def Dom (ν : Measure Ω) (X : Ω → Fin d → ℝ) {E : Type} [NormedAddCommGroup E] (g : Ω → E) : Prop :=
  AEStronglyMeasurable g ν ∧
    ∀ θ : Fin d → ℝ, Integrable (fun w => ‖g w‖ * Real.exp (-(lin (X w) θ))) ν

theorem exp_bound (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) (θ : Fin d → ℝ) :
    (∑ i, x i) * Real.exp (-(lin x θ)) ≤ Real.exp (-(lin x (θ - fun _ => 1))) := by
  have hS : (∑ i, x i) ≤ Real.exp (∑ i, x i) := by linarith [Real.add_one_le_exp (∑ i, x i)]
  calc (∑ i, x i) * Real.exp (-(lin x θ)) ≤ Real.exp (∑ i, x i) * Real.exp (-(lin x θ)) :=
        mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le
    _ = Real.exp (-(lin x (θ - fun _ => 1))) := by
        rw [← Real.exp_add, lin_sub_const]
        congr 1
        ring

theorem Dom.of_le {ν : Measure Ω} {X : Ω → Fin d → ℝ} (hX : Measurable X) (hX0 : ∀ w i, 0 ≤ X w i)
    {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {g : Ω → E} (hg : Dom ν X g)
    {h : Ω → F} (hh : AEStronglyMeasurable h ν) (C : ℝ) (hC : 0 ≤ C)
    (hle : ∀ w, ‖h w‖ ≤ C * ((∑ i, X w i) * ‖g w‖)) : Dom ν X h := by
  refine ⟨hh, fun θ => ?_⟩
  refine ((hg.2 (θ - fun _ => 1)).const_mul C).mono'
    (hh.norm.mul (measurable_exp_lin hX θ).aestronglyMeasurable) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  have hb := exp_bound (X w) (hX0 w) θ
  calc ‖h w‖ * Real.exp (-(lin (X w) θ))
      ≤ C * ((∑ i, X w i) * ‖g w‖) * Real.exp (-(lin (X w) θ)) :=
        mul_le_mul_of_nonneg_right (hle w) (Real.exp_pos _).le
    _ = C * ‖g w‖ * ((∑ i, X w i) * Real.exp (-(lin (X w) θ))) := by ring
    _ ≤ C * ‖g w‖ * Real.exp (-(lin (X w) (θ - fun _ => 1))) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hC (norm_nonneg _))
    _ = C * (‖g w‖ * Real.exp (-(lin (X w) (θ - fun _ => 1)))) := by ring

theorem integrable_of_dom {ν : Measure Ω} {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Ω → E} (hg : Dom ν X g)
    (θ : Fin d → ℝ) : Integrable (fun w => Real.exp (-(lin (X w) θ)) • g w) ν := by
  refine (hg.2 θ).mono' ((measurable_exp_lin hX θ).aestronglyMeasurable.smul hg.1)
    (ae_of_all _ fun w => ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact le_of_eq (mul_comm _ _)

theorem aesm_smulRight {ν : Measure Ω} {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Ω → E} (hg : AEStronglyMeasurable g ν) :
    AEStronglyMeasurable (fun w => (-(lin (X w))).smulRight (g w)) ν := by
  have hc : Continuous (fun p : (Fin d → ℝ) × E => (-(lin p.1)).smulRight p.2) := by
    refine ((ContinuousLinearMap.smulRightL ℝ (Fin d → ℝ) E).continuous₂.comp
      ((continuous_lin.comp continuous_fst).neg.prodMk continuous_snd)).congr fun p => ?_
    refine ContinuousLinearMap.ext fun x => ?_
    simp
  have h2 : AEStronglyMeasurable ((fun p : (Fin d → ℝ) × E => (-(lin p.1)).smulRight p.2) ∘
      fun w => (X w, g w)) ν :=
    hc.comp_aestronglyMeasurable (hX.aestronglyMeasurable.prodMk hg)
  exact h2

theorem dom_smulRight {ν : Measure Ω} {X : Ω → Fin d → ℝ} (hX : Measurable X) (hX0 : ∀ w i, 0 ≤ X w i)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Ω → E} (hg : Dom ν X g) :
    Dom ν X (fun w => (-(lin (X w))).smulRight (g w)) :=
  Dom.of_le hX hX0 hg (aesm_smulRight hX hg.1) 1 zero_le_one fun w => by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_neg, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_lin_le (X w) (hX0 w)) (norm_nonneg _)

/-- Pointwise domination of the differentiated integrand on the unit ball around `θ₀`. -/
theorem step_bound {X : Ω → Fin d → ℝ} (hX0 : ∀ w i, 0 ≤ X w i)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Ω → E) (θ₀ θ : Fin d → ℝ)
    (hθ : θ ∈ ball θ₀ 1) (w : Ω) :
    ‖Real.exp (-(lin (X w) θ)) • (-(lin (X w))).smulRight (g w)‖ ≤
      ‖g w‖ * Real.exp (-(lin (X w) (θ₀ - fun _ => 2))) := by
  have hSn := norm_lin_le (X w) (hX0 w)
  have hS0 : 0 ≤ ∑ i, X w i := Finset.sum_nonneg fun i _ => hX0 w i
  have hθ' : ‖θ - θ₀‖ < 1 := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hθ
  have hlin : -(lin (X w) θ) ≤ -(lin (X w) θ₀) + ∑ i, X w i := by
    have h := (lin (X w)).le_opNorm (θ - θ₀)
    rw [map_sub, Real.norm_eq_abs] at h
    have h2 : ‖lin (X w)‖ * ‖θ - θ₀‖ ≤ ∑ i, X w i := by
      calc ‖lin (X w)‖ * ‖θ - θ₀‖ ≤ (∑ i, X w i) * 1 :=
            mul_le_mul hSn hθ'.le (norm_nonneg _) hS0
        _ = ∑ i, X w i := mul_one _
    linarith [neg_abs_le (lin (X w) θ - lin (X w) θ₀)]
  have hS : (∑ i, X w i) ≤ Real.exp (∑ i, X w i) := by
    linarith [Real.add_one_le_exp (∑ i, X w i)]
  have e : Real.exp (-(lin (X w) θ₀ - 2 * ∑ i, X w i)) =
      Real.exp (-(lin (X w) θ₀) + ∑ i, X w i) * Real.exp (∑ i, X w i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ContinuousLinearMap.norm_smulRight_apply, norm_neg, lin_sub_const, e]
  calc Real.exp (-(lin (X w) θ)) * (‖lin (X w)‖ * ‖g w‖)
      ≤ Real.exp (-(lin (X w) θ₀) + ∑ i, X w i) * ((∑ i, X w i) * ‖g w‖) :=
        mul_le_mul (Real.exp_le_exp.mpr hlin) (mul_le_mul_of_nonneg_right hSn (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    _ ≤ Real.exp (-(lin (X w) θ₀) + ∑ i, X w i) * (Real.exp (∑ i, X w i) * ‖g w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS (norm_nonneg _))
          (Real.exp_pos _).le
    _ = ‖g w‖ * (Real.exp (-(lin (X w) θ₀) + ∑ i, X w i) * Real.exp (∑ i, X w i)) := by ring

/-- Pointwise derivative of the integrand. -/
theorem step_pointwise_deriv (x : Fin d → ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (θ : Fin d → ℝ) :
    HasFDerivAt (fun θ => Real.exp (-(lin x θ)) • c)
      (Real.exp (-(lin x θ)) • (-(lin x)).smulRight c) θ := by
  have h1 : HasFDerivAt (fun θ => -(lin x θ)) (-(lin x)) θ := (lin x).hasFDerivAt.neg
  refine (h1.exp.smul_const c).congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul, smul_eq_mul]

/-- Measurability of the integrand family near `θ₀`. -/
theorem step_meas {ν : Measure Ω} {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Ω → E} (hg : Dom ν X g) (θ₀ : Fin d → ℝ) :
    ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun w => Real.exp (-(lin (X w) θ)) • g w) ν :=
  Filter.Eventually.of_forall fun θ => (measurable_exp_lin hX θ).aestronglyMeasurable.smul hg.1

/-- Measurability of the differentiated integrand at `θ₀`. -/
theorem step_meas' {ν : Measure Ω} {X : Ω → Fin d → ℝ} (hX : Measurable X)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Ω → E} (hg : Dom ν X g) (θ₀ : Fin d → ℝ) :
    AEStronglyMeasurable (fun w => Real.exp (-(lin (X w) θ₀)) • (-(lin (X w))).smulRight (g w)) ν :=
  (measurable_exp_lin hX θ₀).aestronglyMeasurable.smul (aesm_smulRight hX hg.1)

theorem hasFDerivAt_step (ν : Measure Ω) (X : Ω → Fin d → ℝ) (hX : Measurable X)
    (hX0 : ∀ w i, 0 ≤ X w i) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Ω → E} (hg : Dom ν X g) (θ₀ : Fin d → ℝ) :
    HasFDerivAt (fun θ => ∫ w, Real.exp (-(lin (X w) θ)) • g w ∂ν)
      (∫ w, Real.exp (-(lin (X w) θ₀)) • (-(lin (X w))).smulRight (g w) ∂ν) θ₀ :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball θ₀ 1)
    (F := fun θ w => Real.exp (-(lin (X w) θ)) • g w)
    (F' := fun θ w => Real.exp (-(lin (X w) θ)) • (-(lin (X w))).smulRight (g w))
    (bound := fun w => ‖g w‖ * Real.exp (-(lin (X w) (θ₀ - fun _ => 2))))
    (ball_mem_nhds θ₀ one_pos) (step_meas hX hg θ₀) (integrable_of_dom hX hg θ₀)
    (step_meas' hX hg θ₀) (ae_of_all _ fun w θ hθ => step_bound hX0 g θ₀ θ hθ w) (hg.2 _)
    (ae_of_all _ fun w θ _ => step_pointwise_deriv (X w) (g w) θ)

theorem contDiff_aux (ν : Measure Ω) (X : Ω → Fin d → ℝ) (hX : Measurable X)
    (hX0 : ∀ w i, 0 ≤ X w i) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : Ω → E),
      Dom ν X g → ContDiff ℝ n (fun θ => ∫ w, Real.exp (-(lin (X w) θ)) • g w ∂ν) := by
  induction n with
  | zero =>
    intro E _ _ _ g hg
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun θ =>
      (hasFDerivAt_step ν X hX hX0 hg θ).continuousAt)
  | succ n ih =>
    intro E _ _ _ g hg
    have h : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (fun θ => ∫ w, Real.exp (-(lin (X w) θ)) • g w ∂ν) :=
      contDiff_succ_iff_hasFDerivAt.mpr ⟨_, ih _ (dom_smulRight hX hX0 hg),
        fun θ => hasFDerivAt_step ν X hX hX0 hg θ⟩
    exact_mod_cast h

/-- The exponential-family partition function is `C^∞` once every exponential moment is finite. -/
theorem contDiff_integral_exp (ν : Measure Ω) (X : Ω → Fin d → ℝ) (hX : Measurable X)
    (hX0 : ∀ w i, 0 ≤ X w i)
    (hint : ∀ θ, Integrable (fun w => Real.exp (-(lin (X w) θ))) ν) :
    ContDiff ℝ ∞ (fun θ => ∫ w, Real.exp (-(lin (X w) θ)) * 1 ∂ν) := by
  have hdom : Dom ν X (fun _ : Ω => (1 : ℝ)) :=
    ⟨aestronglyMeasurable_const, fun θ => by simpa using hint θ⟩
  exact contDiff_infty.mpr fun n => contDiff_aux ν X hX hX0 n (fun _ => (1 : ℝ)) hdom

/-- Directional derivative of a scalar weighted integral along a line. -/
theorem hasDerivAt_line (ν : Measure Ω) (X : Ω → Fin d → ℝ) (hX : Measurable X)
    (hX0 : ∀ w i, 0 ≤ X w i) {g : Ω → ℝ} (hg : Dom ν X g) (θ v : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ w, Real.exp (-(lin (X w) (θ + s • v))) * g w ∂ν)
      (-(∫ w, Real.exp (-(lin (X w) (θ + s • v))) * (lin (X w) v * g w) ∂ν)) s := by
  have hF := hasFDerivAt_step ν X hX hX0 hg (θ + s • v)
  have hline : HasDerivAt (fun s : ℝ => θ + s • v) v s := by
    have := ((hasDerivAt_id s).smul_const v).const_add θ
    simpa using this
  have h := hF.comp_hasDerivAt s hline
  have hI := integrable_of_dom hX (dom_smulRight hX hX0 hg) (θ + s • v)
  rw [ContinuousLinearMap.integral_apply hI v] at h
  have hfun : ((fun θ => ∫ w, Real.exp (-(lin (X w) θ)) • g w ∂ν) ∘ fun s : ℝ => θ + s • v) =
      fun s : ℝ => ∫ w, Real.exp (-(lin (X w) (θ + s • v))) * g w ∂ν := by
    funext s'
    simp only [Function.comp, smul_eq_mul]
  rw [hfun] at h
  convert h using 1
  rw [← integral_neg]
  congr 1
  funext w
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.neg_apply, smul_eq_mul]
  ring

end NlsGge.Pressure.P3PR04
end
end P3PR04Abstract
end
-- ##### P3PR04 END ABSTRACT #####
-- ##### P3PR04 BEGIN HELPERS #####
section
-- ===== P3 PR-04: the fixed-reference finite-tilt family as an exponential family (author P3) =====
section P3PR04Helpers
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal ContDiff
open NlsGge.Pressure.Internal

namespace NlsGge.Pressure.P3PR04

/-- The vector of the finitely many charges `(Q_{2j_ℓ,L}(u))_ℓ`. -/
def chargeVec (t : FiniteTiltParameters) (L : ℝ) (u : SmoothPeriodic L) : Fin t.d → ℝ :=
  fun ℓ => periodCharge (t.indices ℓ) L u.val.toFun

/-- `e^{-V_{W|S,L}}`, the θ-independent part of the density. -/
def baseDensity (t : FiniteTiltParameters) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  Real.exp (-(NlsGge.Specification.SonnetBR3.relativeScalarTotal t.physicalCoefficients t.a₀ t.a₂ L
    u.val.toFun))

/-- `ν = e^{-V_{W|S,L}} γ_{S,L}`. -/
def nu (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) : Measure (SmoothPeriodic L) :=
  (referenceGaussian t L hL).withDensity (fun u => ENNReal.ofReal (baseDensity t L u))

theorem measurable_chargeVec (t : FiniteTiltParameters) (L : ℝ) : Measurable (chargeVec t L) :=
  measurable_pi_iff.mpr fun ℓ =>
    (NlsGge.Specification.measurable_periodCharge L (t.indices ℓ)).comp measurable_subtype_coe

theorem chargeVec_nonneg (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∀ (u : SmoothPeriodic L) (ℓ : Fin t.d), 0 ≤ chargeVec t L u ℓ :=
  fun u ℓ => NlsGge.Hierarchy.Positive.periodCharge_nonneg (t.indices ℓ) L hL.le u.val.toFun

theorem measurable_baseDensity (t : FiniteTiltParameters) (L : ℝ) : Measurable (baseDensity t L) :=
  Real.measurable_exp.comp ((NlsGge.Specification.SonnetBR3.measurable_relativeScalarTotal
    t.physicalCoefficients t.a₀ t.a₂ L).comp measurable_subtype_coe).neg

theorem potential_eq (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (u : SmoothPeriodic L) :
    finiteTiltPotential t θ L u =
      NlsGge.Specification.SonnetBR3.relativeScalarTotal t.physicalCoefficients t.a₀ t.a₂ L u.val.toFun +
        lin (chargeVec t L u) θ := by
  unfold finiteTiltPotential finiteTiltCharge
  rw [lin_apply]
  congr 1
  exact Finset.sum_congr rfl fun ℓ _ => mul_comm _ _

theorem density_split (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (u : SmoothPeriodic L) :
    ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u)) =
      ENNReal.ofReal (baseDensity t L u) * ENNReal.ofReal (Real.exp (-(lin (chargeVec t L u) θ))) := by
  rw [baseDensity, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, potential_eq]
  congr 2
  ring

theorem partition_eq (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    fixedReferencePartition t θ L hL =
      ∫⁻ u, ENNReal.ofReal (Real.exp (-(lin (chargeVec t L u) θ))) ∂(nu t L hL) := by
  unfold fixedReferencePartition nu
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_baseDensity t L).ennreal_ofReal
    (measurable_exp_lin (measurable_chargeVec t L) θ).ennreal_ofReal]
  exact lintegral_congr fun u => density_split t θ L u

theorem integrable_exp (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (θ : Fin t.d → ℝ) :
    Integrable (fun u => Real.exp (-(lin (chargeVec t L u) θ))) (nu t L hL) := by
  refine ⟨(measurable_exp_lin (measurable_chargeVec t L) θ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => (Real.exp_pos _).le), ← partition_eq]
  exact fixedReferencePartition_lt_top t θ L hL

theorem toReal_partition (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    (fixedReferencePartition t θ L hL).toReal =
      ∫ u, Real.exp (-(lin (chargeVec t L u) θ)) * 1 ∂(nu t L hL) := by
  simp only [mul_one]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => (Real.exp_pos _).le)
    (measurable_exp_lin (measurable_chargeVec t L) θ).aestronglyMeasurable, partition_eq]

theorem Zt_pos (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (θ : Fin t.d → ℝ) :
    0 < ∫ u, Real.exp (-(lin (chargeVec t L u) θ)) * 1 ∂(nu t L hL) := by
  rw [← toReal_partition]
  exact ENNReal.toReal_pos (fixedReferencePartition_pos t θ L hL).ne'
    (fixedReferencePartition_lt_top t θ L hL).ne

theorem pressure_eq (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (θ : Fin t.d → ℝ) :
    finitePeriodPressure' t θ L hL =
      L⁻¹ * Real.log (∫ u, Real.exp (-(lin (chargeVec t L u) θ)) * 1 ∂(nu t L hL)) := by
  unfold finitePeriodPressure' finitePeriodPressure
  rw [toReal_partition]

theorem law_eq (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (θ : Fin t.d → ℝ) :
    finiteTiltLaw' t θ L hL =
      (ENNReal.ofReal (∫ u, Real.exp (-(lin (chargeVec t L u) θ)) * 1 ∂(nu t L hL)))⁻¹ •
        (nu t L hL).withDensity (fun u => ENNReal.ofReal (Real.exp (-(lin (chargeVec t L u) θ)))) := by
  rw [← toReal_partition, ENNReal.ofReal_toReal (fixedReferencePartition_lt_top t θ L hL).ne]
  unfold finiteTiltLaw' finiteTiltLaw nu
  rw [← withDensity_mul _ (measurable_baseDensity t L).ennreal_ofReal
    (measurable_exp_lin (measurable_chargeVec t L) θ).ennreal_ofReal]
  congr 1
  congr 1
  funext u
  exact density_split t θ L u

theorem integral_law (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (θ : Fin t.d → ℝ)
    (h : SmoothPeriodic L → ℝ) :
    ∫ u, h u ∂(finiteTiltLaw' t θ L hL) =
      (∫ u, Real.exp (-(lin (chargeVec t L u) θ)) * 1 ∂(nu t L hL))⁻¹ *
        ∫ u, Real.exp (-(lin (chargeVec t L u) θ)) * h u ∂(nu t L hL) := by
  rw [law_eq, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (measurable_exp_lin (measurable_chargeVec t L) θ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (Zt_pos t L hL θ).le, smul_eq_mul]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

theorem integrable_law (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (θ : Fin t.d → ℝ)
    {h : SmoothPeriodic L → ℝ}
    (hh : Integrable (fun u => Real.exp (-(lin (chargeVec t L u) θ)) • h u) (nu t L hL)) :
    Integrable h (finiteTiltLaw' t θ L hL) := by
  rw [law_eq]
  refine Integrable.smul_measure ?_
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Zt_pos t L hL θ)).ne')
  rw [integrable_withDensity_iff_integrable_smul'
    (measurable_exp_lin (measurable_chargeVec t L) θ).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  exact hh

theorem dom_one (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    Dom (nu t L hL) (chargeVec t L) (fun _ : SmoothPeriodic L => (1 : ℝ)) :=
  ⟨aestronglyMeasurable_const, fun θ => by simpa using integrable_exp t L hL θ⟩

theorem dom_mul_lin {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {ν : Measure Ω} {X : Ω → Fin d → ℝ}
    (hX : Measurable X) (hX0 : ∀ w i, 0 ≤ X w i) {g : Ω → ℝ} (hg : Dom ν X g) (v : Fin d → ℝ) :
    Dom ν X (fun w => lin (X w) v * g w) :=
  Dom.of_le hX hX0 hg ((measurable_lin_apply hX v).aestronglyMeasurable.mul hg.1) ‖v‖ (norm_nonneg _)
    fun w => by
      rw [norm_mul]
      have h1 := (lin (X w)).le_opNorm v
      have h2 := norm_lin_le (X w) (hX0 w)
      calc ‖lin (X w) v‖ * ‖g w‖ ≤ (‖lin (X w)‖ * ‖v‖) * ‖g w‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ ((∑ i, X w i) * ‖v‖) * ‖g w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _)
        _ = ‖v‖ * ((∑ i, X w i) * ‖g w‖) := by ring

theorem lin_single {d : ℕ} (x : Fin d → ℝ) (ℓ : Fin d) : lin x (Pi.single ℓ 1) = x ℓ := by
  rw [lin_apply]
  simp [Pi.single_apply]

end NlsGge.Pressure.P3PR04
end
end P3PR04Helpers
end
-- ##### P3PR04 END HELPERS #####
-- ##### P3PR04 BEGIN ROOT #####
section
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal ContDiff

theorem finite_period_pressure_derivatives (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ContDiff ℝ ∞ (fun θ : Fin t.d → ℝ => finitePeriodPressure' t θ L hL) ∧
    ∀ θ : Fin t.d → ℝ,
      (∀ ℓ : Fin t.d, Integrable (fun u : SmoothPeriodic L => periodCharge (t.indices ℓ) L u.val.toFun)
        (finiteTiltLaw' t θ L hL)) ∧
      (∀ v : Fin t.d → ℝ, MemLp (fun u : SmoothPeriodic L =>
        ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) 2 (finiteTiltLaw' t θ L hL)) ∧
      (∀ ℓ : Fin t.d, HasDerivAt (fun s : ℝ => finitePeriodPressure' t (θ + s • Pi.single ℓ 1) L hL)
        (-(L⁻¹ * ∫ u, periodCharge (t.indices ℓ) L u.val.toFun ∂(finiteTiltLaw' t θ L hL))) 0) ∧
      (∀ v : Fin t.d → ℝ, iteratedDeriv 2 (fun s : ℝ => finitePeriodPressure' t (θ + s • v) L hL) 0 =
        L⁻¹ * ProbabilityTheory.variance (fun u : SmoothPeriodic L =>
          ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) (finiteTiltLaw' t θ L hL)) := by
  have hX := P3PR04.measurable_chargeVec t L
  have hX0 := P3PR04.chargeVec_nonneg t L hL
  have hdom1 := P3PR04.dom_one t L hL
  refine ⟨?_, fun θ => ⟨fun ℓ => ?_, fun v => ?_, fun ℓ => ?_, fun v => ?_⟩⟩
  · -- smoothness (all exponential moments are finite: `integrable_exp`, from (A))
    rw [show (fun θ : Fin t.d → ℝ => finitePeriodPressure' t θ L hL) = fun θ =>
        L⁻¹ * Real.log (∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) θ)) * 1
          ∂(P3PR04.nu t L hL)) from funext fun θ => P3PR04.pressure_eq t L hL θ]
    exact contDiff_const.mul ((P3PR04.contDiff_integral_exp _ _ hX hX0
      (P3PR04.integrable_exp t L hL)).log fun θ => (P3PR04.Zt_pos t L hL θ).ne')
  · -- every charge is integrable under the tilted law
    apply P3PR04.integrable_law t L hL θ
    refine (P3PR04.integrable_of_dom hX (P3PR04.dom_mul_lin hX hX0 hdom1 (Pi.single ℓ 1)) θ).congr
      (ae_of_all _ fun u => ?_)
    simp only [smul_eq_mul, mul_one, P3PR04.lin_single, P3PR04.chargeVec]
  · -- the linear combination is in L² (exponential moments, before any variance is formed)
    rw [show (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) =
        fun u => P3PR04.lin (P3PR04.chargeVec t L u) v from funext fun u => by
          rw [P3PR04.lin_apply]
          exact Finset.sum_congr rfl fun ℓ _ => mul_comm _ _]
    rw [memLp_two_iff_integrable_sq (P3PR04.measurable_lin_apply hX v).aestronglyMeasurable]
    apply P3PR04.integrable_law t L hL θ
    refine (P3PR04.integrable_of_dom hX
      (P3PR04.dom_mul_lin hX hX0 (P3PR04.dom_mul_lin hX hX0 hdom1 v) v) θ).congr (ae_of_all _ fun u => ?_)
    simp only [smul_eq_mul, mul_one]
    ring
  · -- first derivative: minus the charge mean
    have hline := P3PR04.hasDerivAt_line (P3PR04.nu t L hL) (P3PR04.chargeVec t L) hX hX0 hdom1 θ
      (Pi.single ℓ 1) 0
    have hZ0 : (∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + (0 : ℝ) • Pi.single ℓ 1))) *
        (fun _ : SmoothPeriodic L => (1 : ℝ)) u ∂(P3PR04.nu t L hL)) ≠ 0 := by
      rw [zero_smul, add_zero]
      exact (P3PR04.Zt_pos t L hL θ).ne'
    have h := (hline.log hZ0).const_mul L⁻¹
    rw [show (fun s : ℝ => finitePeriodPressure' t (θ + s • Pi.single ℓ 1) L hL) = fun s =>
        L⁻¹ * Real.log (∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • Pi.single ℓ 1))) *
          (fun _ : SmoothPeriodic L => (1 : ℝ)) u ∂(P3PR04.nu t L hL))
      from funext fun s => P3PR04.pressure_eq t L hL _]
    convert h using 1
    rw [P3PR04.integral_law t L hL θ]
    simp only [zero_smul, add_zero, mul_one, P3PR04.lin_single, P3PR04.chargeVec]
    ring
  · -- second derivative: the variance of the linear combination
    have hdY := P3PR04.dom_mul_lin hX hX0 hdom1 v
    have hF : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ => ∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • v))) *
          (fun _ : SmoothPeriodic L => (1 : ℝ)) u ∂(P3PR04.nu t L hL))
        (-(∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • v))) *
          (P3PR04.lin (P3PR04.chargeVec t L u) v * (fun _ : SmoothPeriodic L => (1 : ℝ)) u)
            ∂(P3PR04.nu t L hL))) s :=
      fun s => P3PR04.hasDerivAt_line _ _ hX hX0 hdom1 θ v s
    have hG : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ => ∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • v))) *
          (P3PR04.lin (P3PR04.chargeVec t L u) v * (fun _ : SmoothPeriodic L => (1 : ℝ)) u)
            ∂(P3PR04.nu t L hL))
        (-(∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • v))) *
          (P3PR04.lin (P3PR04.chargeVec t L u) v *
            (P3PR04.lin (P3PR04.chargeVec t L u) v * (fun _ : SmoothPeriodic L => (1 : ℝ)) u))
              ∂(P3PR04.nu t L hL))) s :=
      fun s => P3PR04.hasDerivAt_line _ _ hX hX0 hdY θ v s
    have hFne : ∀ s : ℝ, (∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • v))) *
        (fun _ : SmoothPeriodic L => (1 : ℝ)) u ∂(P3PR04.nu t L hL)) ≠ 0 :=
      fun s => (P3PR04.Zt_pos t L hL (θ + s • v)).ne'
    have hpf : (fun s : ℝ => finitePeriodPressure' t (θ + s • v) L hL) = fun s =>
        L⁻¹ * Real.log (∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • v))) *
          (fun _ : SmoothPeriodic L => (1 : ℝ)) u ∂(P3PR04.nu t L hL)) :=
      funext fun s => P3PR04.pressure_eq t L hL _
    have hderiv : deriv (fun s : ℝ => finitePeriodPressure' t (θ + s • v) L hL) = fun s =>
        L⁻¹ * ((-(∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • v))) *
          (P3PR04.lin (P3PR04.chargeVec t L u) v * (fun _ : SmoothPeriodic L => (1 : ℝ)) u)
            ∂(P3PR04.nu t L hL))) /
          (∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) (θ + s • v))) *
            (fun _ : SmoothPeriodic L => (1 : ℝ)) u ∂(P3PR04.nu t L hL))) := by
      funext s
      rw [hpf]
      exact (((hF s).log (hFne s)).const_mul L⁻¹).deriv
    have hd2 := (((hG 0).neg.fun_div (hF 0) (hFne 0)).const_mul L⁻¹).deriv
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    refine hd2.trans ?_
    rw [show (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) =
        fun u => P3PR04.lin (P3PR04.chargeVec t L u) v from funext fun u => by
          rw [P3PR04.lin_apply]
          exact Finset.sum_congr rfl fun ℓ _ => mul_comm _ _]
    haveI := finiteTiltLaw'_isProbability t θ L hL
    have hmem : MemLp (fun u => P3PR04.lin (P3PR04.chargeVec t L u) v) 2 (finiteTiltLaw' t θ L hL) := by
      rw [memLp_two_iff_integrable_sq (P3PR04.measurable_lin_apply hX v).aestronglyMeasurable]
      apply P3PR04.integrable_law t L hL θ
      refine (P3PR04.integrable_of_dom hX
        (P3PR04.dom_mul_lin hX hX0 (P3PR04.dom_mul_lin hX hX0 hdom1 v) v) θ).congr
        (ae_of_all _ fun u => ?_)
      simp only [smul_eq_mul, mul_one]
      ring
    rw [ProbabilityTheory.variance_eq_sub hmem, P3PR04.integral_law t L hL θ,
      P3PR04.integral_law t L hL θ]
    have hZ := P3PR04.Zt_pos t L hL θ
    simp only [zero_smul, add_zero, mul_one, Pi.pow_apply, Pi.neg_apply] at hZ ⊢
    have hA : (∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) θ)) *
          (P3PR04.lin (P3PR04.chargeVec t L u) v * P3PR04.lin (P3PR04.chargeVec t L u) v)
            ∂(P3PR04.nu t L hL)) =
        ∫ u, Real.exp (-(P3PR04.lin (P3PR04.chargeVec t L u) θ)) *
          P3PR04.lin (P3PR04.chargeVec t L u) v ^ 2 ∂(P3PR04.nu t L hL) :=
      integral_congr_ae (ae_of_all _ fun u => by ring)
    rw [hA]
    have hZne := hZ.ne'
    field_simp
    try ring

end NlsGge.Pressure
end
end
-- ##### P3PR04 END ROOT #####
-- ===== P15 W2: P13PR01Final.lean lines 18551-18552 verbatim (top-level opens of the dropped LocalPoly block, in scope for all later P13 lines) =====
open scoped ContDiff
open NlsGge.InfiniteVolume
-- ===== P15 INCLUSION C2: P13PR01Final.lean (0fbfaad5) lines 18758-18787 verbatim =====
-- ===== P2 p2-pr2: DEF-CHARGE-DENSITY generic stage (wt/q2 ChargeDensity.lean a11c140e, verbatim body; its open `noncomputable section` closed by the wrapper) =====
section P2ChargeDensity

end P2ChargeDensity
-- ===== P15 INCLUSION C3: P13PR01Final.lean (0fbfaad5) lines 18923-21167 verbatim =====
-- ===== BEGIN MassAnchorFP13Conditional.lean (sha256 73fd3ca1e79d46c22ee384fb1c14a11f5a8c3cda8ee5e246de14b96c1015ddd3, verbatim) =====
section P2MAFC

end P2MAFC
-- ===== BEGIN statement.lean (sha256 274768c56974fafa7e567e5880d667cdd5c5a6b502e2685df8698eecb80340aa, verbatim) =====
section P2DefMassAnchor

end P2DefMassAnchor
-- ===== PR01Defs.lean sha256 5e3d5ed704c963f92c3194cc393754c3ca1e4a610666a8d446a686e77a5e4522 =====
/-!

06_pressure.tex:55-71).  Environment: p2-pr2/P2PR2Probe.lean (f106d784: P4's DEF-FINITE-TILT draft + TiltB, approved

274768c5, `massShiftGaussianPressure`) with its one non-frozen import wt/q1 MassAnchorFP13Conditional (both verbatim).
Literal source formulas; every totalized sum/integral carries its summability/integrability lemma; no branch. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-! ### (1) DEF-FINITE-TILT bracket notation `𝔭_L^S[W̃]`, `W̃ = S + P` (06_pressure.tex:33-37) -/

/-- `𝒱_{S|S,L} + Σ_j P_j Q_{2j,L}` for the finite real even polynomial `P(r) = Σ_j P_j r^{2j}` (a finitely supported
coefficient sequence). `𝒱_{S|S,L}` is the DEF-LOCAL-KERNEL scalar with `W := S` (no compensation: `a₀ = a₂ = 0`). -/
def bracketPotential (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun +
    P.sum (fun j c => c * periodCharge j L u.val.toFun)

/-- `Z^S_L[W̃] = ∫ e^{-𝒱_{S|S,L} - Σ P_j Q_{2j,L}} dγ_{S,L}` (extended nonnegative until finiteness is proved). -/
def bracketPartition (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (-bracketPotential t P L u)) ∂(referenceGaussian t L hL)

namespace Internal
/-- `𝔭_L^S[W̃] = L⁻¹ log Z^S_L[W̃]`, formed only with `0 < Z < ∞` recorded. -/
def bracketPressure (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L)
    (_hpos : 0 < bracketPartition t P L hL) (_hfin : bracketPartition t P L hL < ⊤) : ℝ :=
  L⁻¹ * Real.log (bracketPartition t P L hL).toReal
end Internal
open NlsGge.Pressure.Internal

/-- the polynomial `W_θ - S = Σ_ℓ θ_ℓ r^{2j_ℓ} - a₀ - a₂ r²` -/
def tiltShift (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) : ℕ →₀ ℝ :=
  (∑ ℓ : Fin t.d, Finsupp.single (t.indices ℓ) (θ ℓ)) - Finsupp.single 0 t.a₀ - Finsupp.single 1 t.a₂

/-- `𝔭_L^S(θ) = 𝔭_L^S[W_θ]` at the level of potentials (06_pressure.tex:37). -/
theorem bracketPotential_tiltShift (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (u : SmoothPeriodic L) :
    bracketPotential t (tiltShift t θ) L u = finiteTiltPotential t θ L u := by
  have hS : physicalCorrection t.referenceCoefficients 0 0 = physicalCorrection t.physicalCoefficients t.a₀ t.a₂ := by
    funext j; simp [physicalCorrection, FiniteTiltParameters.referenceCoefficients]
  unfold bracketPotential finiteTiltPotential finiteTiltCharge NlsGge.Specification.SonnetBR3.relativeScalarTotal tiltShift
  rw [hS]
  have hadd : ∀ (j : ℕ) (c₁ c₂ : ℝ), (c₁ - c₂) * periodCharge j L u.val.toFun =
      c₁ * periodCharge j L u.val.toFun - c₂ * periodCharge j L u.val.toFun := fun _ _ _ => by ring
  rw [Finsupp.sum_sub_index hadd, Finsupp.sum_sub_index hadd,
    ← Finsupp.sum_finset_sum_index (fun _ => by simp) (fun _ _ _ => by ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [Finsupp.sum_single_index, zero_mul]
  ring

/-! ### (2) DEF-MASS-ANCHOR extensions (06_pressure.tex:55-71) -/

/-- `c_L(s) = L⁻¹ Σ_{n∈ℤ} (S(2πn/L) + s)⁻¹` (all modes, including zero); a genuine sum for `s ≥ 0`
(`summable_gaussianMassDensityFinite`). -/
def gaussianMassDensityFinite (t : FiniteTiltParameters) (L s : ℝ) : ℝ :=
  L⁻¹ * ∑' n : ℤ, (evenSeries t.referenceCoefficients (2 * Real.pi * n / L) + s)⁻¹

/-- `c(s) = (2π)⁻¹ ∫_ℝ (S(r) + s)⁻¹ dr`; a genuine integral for `s ≥ 0` (`integrable_gaussianMassDensityLine`). -/
def gaussianMassDensityLine (t : FiniteTiltParameters) (s : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ r : ℝ, (evenSeries t.referenceCoefficients r + s)⁻¹

/-- coefficients of `S + s` written as `W + (a₀ + s) + a₂ r²` -/
theorem massShift_coefficients_admissible (t : FiniteTiltParameters) (s : ℝ) :
    IsAdmissible t.p t.b (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) := by
  have h := NlsGge.Signed.P4Tilt.isAdmissible_add_finsupp t.p_gt_two t.b_pos t.physical_admissible
    (Finsupp.single 0 (t.a₀ + s) + Finsupp.single 1 t.a₂)
  convert h using 1
  funext j
  rcases j with _ | _ | j <;> simp [physicalCorrection, Finsupp.single_apply]

/-- `μ_{S+s}^∞`: the canonical line law of `S + s` (ST-02 constant; admissibility is the TERM above). -/
def massShiftLineLaw (t : FiniteTiltParameters) (s : ℝ) : ProbabilityMeasure SmoothLocal :=
  NlsGge.Thermodynamic.canonicalStaticLaw t.p t.b t.p_gt_two t.b_pos
    (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) (massShift_coefficients_admissible t s)

/-- `m(s) = ∫ |u(0)|² dμ_{S+s}^∞` (a genuine integral under the integrability that PR-01 asserts first; equal to the
approved DEF-CHARGE-DENSITY mean at grade 0, `physicalMassDensity_eq_chargeDensityMean`). -/
def physicalMassDensity (t : FiniteTiltParameters) (s : ℝ) : ℝ :=
  ∫ u : SmoothLocal, ‖u.toFun 0‖ ^ 2 ∂(massShiftLineLaw t s : Measure SmoothLocal)

theorem physicalMassDensity_eq_chargeDensityMean (t : FiniteTiltParameters) (s : ℝ)
    (hI : Integrable (fun u : SmoothLocal => density 0 u.toFun 0) (massShiftLineLaw t s : Measure SmoothLocal)) :
    physicalMassDensity t s = chargeDensityMean (massShiftLineLaw t s : Measure SmoothLocal) 0 hI := by
  unfold physicalMassDensity chargeDensityMean
  simp only [density_zero]

/-- `(S(x) + s)⁻¹ ≤ K₂ · stretchQ(|x|)` for `s ≥ 0` (convex reference decay). -/
theorem inv_shift_le (t : FiniteTiltParameters) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ (s : ℝ), 0 ≤ s → ∀ x : ℝ,
      0 < evenSeries t.referenceCoefficients x + s ∧
      (evenSeries t.referenceCoefficients x + s)⁻¹ ≤
        K₂ * NlsGge.Signed.CovarianceAux.stretchQ t.p t.b |x| := by
  obtain ⟨K₁, K₂, -, hK₂, hK⟩ := NlsGge.Signed.WeightedAux.convex_inv_bounds t.p_gt_two t.b_pos t.reference_convex
  refine ⟨K₂, hK₂, fun s hs x => ?_⟩
  have hSx : 0 < evenSeries t.referenceCoefficients x :=
    IsConvexReference.evenSeries_pos (by linarith [t.p_gt_two]) t.reference_convex x
  refine ⟨by linarith, ?_⟩
  exact (inv_anti₀ hSx (by linarith)).trans (hK x).2

/-- summability characterization of `c_L(s)`, `s ≥ 0` -/
theorem summable_gaussianMassDensityFinite (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    Summable (fun n : ℤ => (evenSeries t.referenceCoefficients (2 * Real.pi * n / L) + s)⁻¹) := by
  obtain ⟨K₂, hK₂, hK⟩ := inv_shift_le t
  have hp := t.p_gt_two
  have hp0 : 0 < t.p := by linarith
  have hb' : 0 < t.b / L := div_pos t.b_pos hL
  have hρ : 0 < 2 / t.p := by positivity
  have hpi := Real.pi_pos
  have hκ : 0 < t.p * (2 * Real.pi * (t.b / L)) ^ (2 / t.p) := by positivity
  refine Summable.of_nonneg_of_le (fun n => (inv_pos.2 (hK s hs _).1).le) (fun n => ?_)
    ((NlsGge.Signed.WeightedAux.summable_jbr_exp 1 hκ hρ).mul_left (K₂ * (1 + 2 * Real.pi * (t.b / L))))
  refine (hK s hs _).2.trans ?_
  have habs : t.b * |2 * Real.pi * (n : ℝ) / L| = (t.b / L) * |2 * Real.pi * (n : ℝ)| := by
    rw [abs_div, abs_of_pos hL]; ring
  have hst : NlsGge.Signed.CovarianceAux.stretchQ t.p t.b |2 * Real.pi * (n : ℝ) / L| =
      (1 + t.b / L * |2 * Real.pi * (n : ℝ)|) ^ ((t.p - 1) / t.p) *
        Real.exp (-(t.p * (t.b / L * |2 * Real.pi * (n : ℝ)|) ^ (2 / t.p))) := by
    unfold NlsGge.Signed.CovarianceAux.stretchQ; rw [habs]
  have h3 := NlsGge.Signed.WeightedAux.profile_le (b := t.b / L) (α := (t.p - 1) / t.p) (κ := t.p) (ρ := 2 / t.p) hb'
    (by rw [div_le_one hp0]; linarith) n
  rw [hst]
  calc K₂ * ((1 + t.b / L * |2 * Real.pi * (n : ℝ)|) ^ ((t.p - 1) / t.p) *
        Real.exp (-(t.p * (t.b / L * |2 * Real.pi * (n : ℝ)|) ^ (2 / t.p))))
      ≤ K₂ * ((1 + 2 * Real.pi * (t.b / L)) * NlsGge.Composition.jbr (n : ℝ) *
        Real.exp (-(t.p * ((2 * Real.pi * (t.b / L)) ^ (2 / t.p) * |(n : ℝ)| ^ (2 / t.p))))) :=
        mul_le_mul_of_nonneg_left h3 hK₂.le
    _ = K₂ * (1 + 2 * Real.pi * (t.b / L)) * (NlsGge.Composition.jbr (n : ℝ) ^ (1 : ℝ) *
        Real.exp (-(t.p * (2 * Real.pi * (t.b / L)) ^ (2 / t.p) * |(n : ℝ)| ^ (2 / t.p)))) := by
        rw [Real.rpow_one]; ring

/-- integrability characterization of `c(s)`, `s ≥ 0` -/
theorem integrable_gaussianMassDensityLine (t : FiniteTiltParameters) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun r : ℝ => (evenSeries t.referenceCoefficients r + s)⁻¹) := by
  obtain ⟨K₂, hK₂, hK⟩ := inv_shift_le t
  have hp := t.p_gt_two
  have hp0 : 0 < t.p := by linarith
  have hb := t.b_pos
  set g : ℝ → ℝ := NlsGge.Signed.CovarianceAux.gStar (2 / t.p) ((t.p - 1) / t.p) t.p with hg
  have hgI : IntegrableOn (fun r => g (t.b * r)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ 0 hb, mul_zero]
    exact NlsGge.Signed.CovarianceAux.integrableOn_gStar (by positivity)
      (div_nonneg (by linarith) hp0.le) (by rw [div_le_one hp0]; linarith) hp0
  have hgI' : IntegrableOn (fun r => g (t.b * r)) (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).2 hgI
  have hG1 : Integrable ((Ici (0 : ℝ)).indicator (fun r => g (t.b * r))) :=
    (integrable_indicator_iff measurableSet_Ici).2 hgI'
  have hG2 : Integrable (fun r : ℝ => (Ici (0 : ℝ)).indicator (fun r => g (t.b * r)) (-1 * r)) :=
    (integrable_comp_mul_left_iff _ (by norm_num : (-1 : ℝ) ≠ 0)).2 hG1
  have hcont : Continuous (fun r : ℝ => (evenSeries t.referenceCoefficients r + s)⁻¹) :=
    ((NlsGge.Signed.Periodic.continuous_evenSeries_convex hp0 t.reference_convex).add continuous_const).inv₀
      (fun r => ((hK s hs r).1).ne')
  refine Integrable.mono' ((hG1.add hG2).const_mul K₂) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => ?_)
  have hpos := (hK s hs r).1
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  refine (hK s hs r).2.trans ?_
  have hgnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g (t.b * x) := fun x hx => by
    have h1 : 0 ≤ 1 + t.b * x := by nlinarith
    rw [hg]; unfold NlsGge.Signed.CovarianceAux.gStar
    exact mul_nonneg (Real.rpow_nonneg h1 _) (Real.exp_pos _).le
  have hstretch : NlsGge.Signed.CovarianceAux.stretchQ t.p t.b |r| = g (t.b * |r|) := by
    rw [hg]; rfl
  rw [hstretch]
  refine mul_le_mul_of_nonneg_left ?_ hK₂.le
  rcases le_or_gt 0 r with hr | hr
  · have h1 : (Ici (0 : ℝ)).indicator (fun r => g (t.b * r)) r = g (t.b * |r|) := by
      rw [Set.indicator_of_mem (Set.mem_Ici.2 hr), abs_of_nonneg hr]
    have h2 : 0 ≤ (Ici (0 : ℝ)).indicator (fun r => g (t.b * r)) (-1 * r) :=
      Set.indicator_nonneg (fun x hx => hgnn x (Set.mem_Ici.1 hx)) _
    simp only [Pi.add_apply]; linarith
  · have h1 : (Ici (0 : ℝ)).indicator (fun r => g (t.b * r)) (-1 * r) = g (t.b * |r|) := by
      rw [Set.indicator_of_mem (Set.mem_Ici.2 (by linarith)), abs_of_neg hr]; ring_nf
    have h2 : 0 ≤ (Ici (0 : ℝ)).indicator (fun r => g (t.b * r)) r :=
      Set.indicator_nonneg (fun x hx => hgnn x (Set.mem_Ici.1 hx)) _
    simp only [Pi.add_apply]; linarith

/-- the coefficients of `S + P` (a finite real even polynomial perturbation of `S`) and their admissibility -/
theorem perturbed_coefficients_admissible (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) :
    IsAdmissible t.p t.b (fun j => t.referenceCoefficients j + P j) := by
  have h := NlsGge.Signed.P4Tilt.isAdmissible_add_finsupp t.p_gt_two t.b_pos t.physical_admissible
    (Finsupp.single 0 t.a₀ + Finsupp.single 1 t.a₂ + P)
  convert h using 1
  funext j
  rcases j with _ | _ | j <;>
    simp [FiniteTiltParameters.referenceCoefficients, physicalCorrection] <;> ring

/-- `μ_{S+P}^∞`, the canonical line law of the perturbed symbol `S + P` -/
def perturbedLineLaw (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) : ProbabilityMeasure SmoothLocal :=
  NlsGge.Thermodynamic.canonicalStaticLaw t.p t.b t.p_gt_two t.b_pos (fun j => t.referenceCoefficients j + P j)
    (perturbed_coefficients_admissible t P)

end NlsGge.Pressure


-- ===== P13 FINAL: PR01Statement 9f94d36d block MOVED to the end of the file (sorry-swap) =====
-- ===== m2/M2Bridge.lean sha256 f236f9b7e1b77940eabec408ea562c6f2778bfb8aa8993c24f9d00b57c2ae5ad =====
/-!
Route: the approved DEF-MASS-ANCHOR characterization `massShiftGaussianPressure_characterization`, instantiated with the
PROVED frozen FP-13 (`NlsGge.Signed.Periodic.fourier_partition_upper_bound`, the same term the definition itself uses),
at `t = 0`.  `physicalCorrection σ 0 0 = σ` identifies the mass-shift Gaussian with `referenceGaussian`; the literal
`relativeScalarTotal σ 0 0` is the same full remainder series `Σ_j σ_j R_{j,L}`.  Integrability, positivity and
finiteness of the normalizer are proved BEFORE `toReal`/`log` are used.  No new hypotheses. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal
open NlsGge.Pressure.Internal

/-- `S + 0·1 + 0·r² = S` at the coefficient level. -/
theorem P10_physicalCorrection_zero_zero (σ : ℕ → ℝ) : physicalCorrection σ 0 0 = σ := by
  funext j
  simp [physicalCorrection]

/-- `physicalGaussianLaw` depends on the coefficient sequence only (the convexity proof is irrelevant). -/
theorem P10_physicalGaussianLaw_congr {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {τ σ : ℕ → ℝ} (h : τ = σ)
    (hτ : IsConvexReference p b τ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    physicalGaussianLaw p b hp hb τ hτ L hL = physicalGaussianLaw p b hp hb σ hσ L hL := by
  subst h
  rfl

/-- `𝒱_{S|S,L} + Σ_j 0·Q_{2j,L}` is the full remainder series `Σ_j s_j R_{j,L}` of `S`. -/
theorem P10_bracketPotential_zero_eq (t : FiniteTiltParameters) (L : ℝ) (u : SmoothPeriodic L) :
    bracketPotential t 0 L u =
      ∑' j, t.referenceCoefficients j * NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun := by
  have h0 : (0 : ℕ →₀ ℝ).sum (fun j c => c * NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) = 0 :=
    Finsupp.sum_zero_index
  unfold bracketPotential NlsGge.Specification.SonnetBR3.relativeScalarTotal
  rw [h0, P10_physicalCorrection_zero_zero]
  simp only [zero_mul, sub_zero, add_zero]
  exact tsum_congr fun j => rfl

/-- The `t = 0` normalizer: integrability and positivity of `E = exp(-Σ_j s_j R_{j,L})` under `γ_{S,L}`, the
identification `Z^S_L[S] = ofReal ∫ E`, and `𝔞_L(0) = L⁻¹ log ∫ E`. -/
theorem P10_massAnchor_zero_normalizer (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    Integrable (fun u : SmoothPeriodic L => Real.exp (-(∑' j, t.referenceCoefficients j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun))) (referenceGaussian t L hL) ∧
    0 < ∫ u, Real.exp (-(∑' j, t.referenceCoefficients j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun)) ∂(referenceGaussian t L hL) ∧
    bracketPartition t 0 L hL = ENNReal.ofReal (∫ u, Real.exp (-(∑' j, t.referenceCoefficients j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun)) ∂(referenceGaussian t L hL)) ∧
    massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL 0 le_rfl =
      L⁻¹ * Real.log (∫ u, Real.exp (-(∑' j, t.referenceCoefficients j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun)) ∂(referenceGaussian t L hL)) := by
  have H := massShiftGaussianPressure_characterization fourier_partition_upper_bound
    t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL 0 le_rfl
  have hγ : physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients 0 0)
      (mass_shift_convex (lt_trans two_pos t.p_gt_two) t.b_pos t.referenceCoefficients t.reference_convex 0 le_rfl)
      L hL = referenceGaussian t L hL :=
    P10_physicalGaussianLaw_congr _ _ (P10_physicalCorrection_zero_zero _) _ _ _ _
  dsimp only at H
  rw [hγ] at H
  obtain ⟨-, hint, hpos, -, hreal, hpress⟩ := H
  refine ⟨hint, hpos, ?_, hpress⟩
  rw [← hreal]
  unfold bracketPartition
  exact lintegral_congr fun u => by rw [P10_bracketPotential_zero_eq]

theorem P10_bracketPartition_zero_pos (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    0 < bracketPartition t 0 L hL := by
  obtain ⟨-, hpos, hZ, -⟩ := P10_massAnchor_zero_normalizer t L hL
  rw [hZ]
  exact ENNReal.ofReal_pos.2 hpos

theorem P10_bracketPartition_zero_lt_top (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    bracketPartition t 0 L hL < ⊤ := by
  obtain ⟨-, -, hZ, -⟩ := P10_massAnchor_zero_normalizer t L hL
  rw [hZ]
  exact ENNReal.ofReal_lt_top

/-- **M2.** `𝔞_L(0) = 𝔭_L^S[S]` for every positive period, for ANY positivity/finiteness witnesses. -/
theorem massShiftGaussianPressure_zero_eq_bracketPressure (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L)
    (hpos : 0 < bracketPartition t 0 L hL) (hfin : bracketPartition t 0 L hL < ⊤) :
    massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL 0 le_rfl =
      bracketPressure t 0 L hL hpos hfin := by
  obtain ⟨-, hpos', hZ, hpress⟩ := P10_massAnchor_zero_normalizer t L hL
  rw [hpress]
  unfold bracketPressure
  rw [hZ, ENNReal.toReal_ofReal hpos'.le]

/-- **M2 (witness form).** The witnesses exist, and `𝔞_L(0)` is the bracket pressure at `P = 0`. -/
theorem massShiftGaussianPressure_zero_eq_bracketPressure' (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∃ (hpos : 0 < bracketPartition t 0 L hL) (hfin : bracketPartition t 0 L hL < ⊤),
      massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL 0 le_rfl =
        bracketPressure t 0 L hL hpos hfin :=
  ⟨P10_bracketPartition_zero_pos t L hL, P10_bracketPartition_zero_lt_top t L hL,
    massShiftGaussianPressure_zero_eq_bracketPressure t L hL _ _⟩

end NlsGge.Pressure


-- ===== draft/PR04bDraft.lean sha256 4cb05b3af46d1845c372b69c80fefe35be340e591437ace9922d095430fcc4bf prefix + D1 (statement verbatim) =====
/-! P10: PR04bDraft.lean prefix (draft header dropped; declarations verbatim) + D1 proved (s1-d1). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal

/-- `𝒱_{S|S,L}` (DEF-LOCAL-KERNEL scalar, W := S, no compensation) is the full remainder series of `S`. -/
theorem P10_relativeScalarTotal_ref_eq (t : FiniteTiltParameters) (L : ℝ) (u : SmoothPeriodic L) :
    NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun =
      ∑' j, t.referenceCoefficients j * NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun := by
  unfold NlsGge.Specification.SonnetBR3.relativeScalarTotal
  rw [P10_physicalCorrection_zero_zero]
  simp only [zero_mul, sub_zero]
  exact tsum_congr fun j => rfl

/-- `γ_{S+s,L}`: the physical periodic Gaussian of precision `S + s` (`s ≥ 0`; the same law as in `𝔞_L(s)`). -/
def massShiftGaussian (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    Measure (SmoothPeriodic L) :=
  physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients s 0)
    (mass_shift_convex (lt_trans two_pos t.p_gt_two) t.b_pos t.referenceCoefficients t.reference_convex s hs) L hL

/-- `Z^{S+s}_{S+s,L} = ∫ e^{-𝒱_{S|S,L}} dγ_{S+s,L}` (06_pressure.tex:57-59), extended nonnegative. -/
def massShiftPartition (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp
    (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
    ∂(massShiftGaussian t L hL s hs)

/-- PROVED: integrability/positivity of the normalizer, `Z = ofReal ∫ e^{-𝒱}`, and `𝔞_L(s) = L⁻¹ log ∫ e^{-𝒱}`. -/
theorem P10_massShift_normalizer (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun u : SmoothPeriodic L => Real.exp (-(∑' j, t.referenceCoefficients j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun))) (massShiftGaussian t L hL s hs) ∧
    0 < ∫ u, Real.exp (-(∑' j, t.referenceCoefficients j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun)) ∂(massShiftGaussian t L hL s hs) ∧
    massShiftPartition t L hL s hs = ENNReal.ofReal (∫ u, Real.exp (-(∑' j, t.referenceCoefficients j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun)) ∂(massShiftGaussian t L hL s hs)) ∧
    massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs =
      L⁻¹ * Real.log (∫ u, Real.exp (-(∑' j, t.referenceCoefficients j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun)) ∂(massShiftGaussian t L hL s hs)) := by
  have H := massShiftGaussianPressure_characterization fourier_partition_upper_bound
    t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs
  dsimp only at H
  obtain ⟨-, hint, hpos, -, hreal, hpress⟩ := H
  unfold massShiftPartition massShiftGaussian
  refine ⟨hint, hpos, ?_, hpress⟩
  rw [← hreal]
  exact lintegral_congr fun u => by rw [P10_relativeScalarTotal_ref_eq]

theorem massShiftPartition_pos (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    0 < massShiftPartition t L hL s hs := by
  obtain ⟨-, hpos, hZ, -⟩ := P10_massShift_normalizer t L hL s hs
  rw [hZ]
  exact ENNReal.ofReal_pos.2 hpos

theorem massShiftPartition_lt_top (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    massShiftPartition t L hL s hs < ⊤ := by
  obtain ⟨-, -, hZ, -⟩ := P10_massShift_normalizer t L hL s hs
  rw [hZ]
  exact ENNReal.ofReal_lt_top

/-- PROVED normalization match: `𝔞_L(s) = L⁻¹ log Z^{S+s}_{S+s,L}` with the literal partition above. -/
theorem massShiftGaussianPressure_eq_log_partition (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ)
    (hs : 0 ≤ s) :
    massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs =
      L⁻¹ * Real.log (massShiftPartition t L hL s hs).toReal := by
  obtain ⟨-, hpos, hZ, hpress⟩ := P10_massShift_normalizer t L hL s hs
  rw [hpress, hZ, ENNReal.toReal_ofReal hpos.le]

/-- `μ_{S+s,L} = (Z^{S+s}_{S+s,L})⁻¹ e^{-𝒱_{S|S,L}} γ_{S+s,L}`: the literal normalized finite-period mass-ray law
(the measure behind `𝔞_L(s)`; `0 < Z < ⊤` is PROVED above, so no witness binder is needed). -/
def massShiftFiniteLaw (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    Measure (SmoothPeriodic L) :=
  (massShiftPartition t L hL s hs)⁻¹ •
    (massShiftGaussian t L hL s hs).withDensity (fun u => ENNReal.ofReal (Real.exp
      (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun)))

theorem massShiftFiniteLaw_isProbability (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    IsProbabilityMeasure (massShiftFiniteLaw t L hL s hs) := by
  constructor
  rw [massShiftFiniteLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (massShiftPartition_pos t L hL s hs).ne' (massShiftPartition_lt_top t L hL s hs).ne

/-- `R_{0,L} = Q_{0,L} - ∫₀ᴸ |u|² = 0` (`periodCharge_zero`). -/
theorem P10_scalarRemainder_zero (L : ℝ) (u : ℝ → ℂ) :
    NlsGge.Hierarchy.Positive.periodCharge 0 L u - ∫ x in (0 : ℝ)..L, ‖iteratedDeriv 0 u x‖ ^ 2 = 0 := by
  rw [NlsGge.Hierarchy.Positive.periodCharge_zero]
  simp only [iteratedDeriv_zero, sub_self]

/-- `𝒱_{S+s|S+s,L} = 𝒱_{S|S,L}`: the extra mass coefficient multiplies `R_{0,L} = 0` (06_pressure.tex:61-62,
"the nonlinear scalar potential stays fixed"). -/
theorem P10_relativeScalarTotal_massShift (t : FiniteTiltParameters) (s L : ℝ) (u : ℝ → ℂ) :
    NlsGge.Specification.SonnetBR3.relativeScalarTotal
        (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) 0 0 L u =
      NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u := by
  unfold NlsGge.Specification.SonnetBR3.relativeScalarTotal
  congr 2
  refine tsum_congr fun j => ?_
  unfold NlsGge.Specification.relativeNonlinearTerm
  rcases j with _ | _ | j
  · have h0 := P10_scalarRemainder_zero L u
    rw [h0]
    simp
  · simp [physicalCorrection, FiniteTiltParameters.referenceCoefficients]
  · simp [physicalCorrection, FiniteTiltParameters.referenceCoefficients]

/--
(the same coefficient vector as `massShiftLineLaw`), so ST-02 and MO-02 apply to it. -/
theorem massShiftFiniteLaw_isFourierCanonicalLimit (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ)
    (hs : 0 ≤ s) :
    CP7FP01Probe.IsFourierCanonicalLimit (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) L hL
      (massShiftFiniteLaw t L hL s hs) := by
  have hβ : IsAdmissible t.p t.b (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) :=
    massShift_coefficients_admissible t s
  have hcoef : physicalCorrection (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) 0 0 =
      physicalCorrection t.referenceCoefficients s 0 := by
    funext j
    simp only [physicalCorrection, FiniteTiltParameters.referenceCoefficients]
    split_ifs <;> ring
  have hσ : IsConvexReference t.p t.b
      (physicalCorrection (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) 0 0) := by
    rw [hcoef]
    exact mass_shift_convex (lt_trans two_pos t.p_gt_two) t.b_pos _ t.reference_convex s hs
  obtain ⟨μ, ⟨hμp, hcan⟩, -⟩ := (NlsGge.Specification.SP05Grand.fp01_signed_holds t.p t.b t.p_gt_two t.b_pos
    _ hβ L hL).2.2.1
  have h12 : 1 / 2 < 1 - 1 / t.p := by
    have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) t.p_gt_two
    linarith
  obtain ⟨f, hfm, hfpos, hfint, hfZ, hfae, hμeq⟩ :=
    NlsGge.Signed.Periodic.fp09_density_form NlsGge.Specification.SP05Grand.fp01_signed_holds
      t.p t.b t.p_gt_two t.b_pos _ hβ L hL 0 0 le_rfl le_rfl hσ ((1 / 2 + (1 - 1 / t.p)) / 2)
      (by linarith) (by linarith) μ hμp hcan
  have hγ : physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos
      (physicalCorrection (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) 0 0) hσ L hL =
      massShiftGaussian t L hL s hs :=
    P10_physicalGaussianLaw_congr _ _ hcoef _ _ _ _
  rw [hγ] at hfint hfZ hfae hμeq
  have hfae' : (fun u => ENNReal.ofReal (f u)) =ᵐ[massShiftGaussian t L hL s hs] (fun u => ENNReal.ofReal (Real.exp
      (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))) := by
    filter_upwards [hfae] with u hu
    obtain ⟨h, hfu⟩ := hu
    rw [hfu, ← P10_relativeScalarTotal_massShift t s L u.val.toFun]
    rfl
  have hZ : massShiftPartition t L hL s hs = ENNReal.ofReal (∫ u, f u ∂(massShiftGaussian t L hL s hs)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall fun u => (hfpos u).le)]
    unfold massShiftPartition
    exact (lintegral_congr_ae hfae').symm
  have hlaw : massShiftFiniteLaw t L hL s hs = μ := by
    rw [hμeq]
    unfold massShiftFiniteLaw
    rw [hZ, withDensity_congr_ae hfae']
  rw [hlaw]
  exact hcan

end NlsGge.Pressure

--
section P10F07

end P10F07

-- ===== s2-tilt/S2Tilt.lean sha256 ee5508c852e171ddc59d4836671e7962244a6e14504b248b83c763a6d2dbc65a =====
/-!
(06_pressure_finite_anchor.tex:87-104) on smooth periodic fields: for `0 ≤ r ≤ r'`,
`γ_{S+r,L} = d · exp((r' − r) Q_{0,L}) · γ_{S+r',L}` with `d = ∏_n (S_n + r)/(S_n + r') ∈ (0,∞)`.
Route: the coordinate identity is the included predecessor `NlsGge.Birkhoff.countableGaussian_tilt38` (F07, REVIEW_F07);
it is transported to `SmoothPeriodic L` through `physicalGaussianLaw_characterization`/`_unique` and Parseval
(`smoothFourierCoefficients_parseval`, `periodCharge_zero`).  Summability of the deficits is `summable_gaussianMassDensityFinite`. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal

/-- `S ≥ η > 0` for the convex reference. -/
theorem P10_ref_lower (t : FiniteTiltParameters) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : ℝ, η ≤ evenSeries t.referenceCoefficients x := by
  obtain ⟨B, η, h⟩ := t.reference_convex
  have hp0 : 0 < t.p := by linarith [t.p_gt_two]
  refine ⟨η, h.2.1, fun x => ?_⟩
  have h1 := NlsGge.Signed.factorialSymbol_one_le (b := t.b) hp0 x
  have h2 := h.le_evenSeries hp0 x
  have hη := h.2.1
  show η ≤ evenSeries (physicalCorrection t.physicalCoefficients t.a₀ t.a₂) x
  nlinarith [mul_le_mul_of_nonneg_left h1 hη.le]

/-- pushforward of a density measure (same statement and proof as frozen-tree F07MassMoment38b `map_withDensity_ae38`,
which is not part of the included predecessor file). -/
theorem P10_map_withDensity_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {gr : X → Y} (hgr : Measurable gr) {F : X → ℝ≥0∞} {G : Y → ℝ≥0∞}
    (hG : Measurable G) (hFG : F =ᵐ[μ] G ∘ gr) :
    (μ.withDensity F).map gr = (μ.map gr).withDensity G := by
  ext A hA
  rw [Measure.map_apply hgr hA, withDensity_apply _ (hgr hA), withDensity_apply _ hA,
    setLIntegral_map hA hG hgr]
  exact lintegral_congr_ae (ae_restrict_of_ae hFG)

/-- the precision of `γ_{S+r,L}` at mode `n` is `S(2πn/L) + r` -/
theorem P10_massShift_rate (t : FiniteTiltParameters) (r L : ℝ) (n : ℤ) :
    evenSeries (physicalCorrection t.referenceCoefficients r 0) (physicalFrequency L n) =
      evenSeries t.referenceCoefficients (physicalFrequency L n) + r :=
  mass_shift_symbol (lt_trans two_pos t.p_gt_two) t.referenceCoefficients t.reference_convex r _

theorem P10_massShiftGaussian_map (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (r : ℝ) (hr : 0 ≤ r) :
    (massShiftGaussian t L hL r hr).map (smoothFourierCoefficients L) =
      NlsGge.Measure.countableComplexGaussian
        (fun n => evenSeries t.referenceCoefficients (physicalFrequency L n) + r) := by
  have h := (physicalGaussianLaw_characterization t.p t.b t.p_gt_two t.b_pos
    (physicalCorrection t.referenceCoefficients r 0)
    (mass_shift_convex (lt_trans two_pos t.p_gt_two) t.b_pos t.referenceCoefficients t.reference_convex r hr)
    L hL).2.1
  unfold massShiftGaussian
  rw [h]
  unfold fourierCoordinateLaw
  congr 1
  funext n
  exact P10_massShift_rate t r L n

/-- Parseval for the mass charge: `Σ_n |û_n|² = Q_{0,L}(u)`. -/
theorem P10_hasSum_coeff_sq (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    HasSum (fun n : ℤ => ‖smoothFourierCoefficients L u n‖ ^ 2)
      (NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun) := by
  rw [NlsGge.Hierarchy.Positive.periodCharge_zero]
  exact smoothFourierCoefficients_parseval L hL u

/-- **Gaussian precision change** on smooth periodic fields (source eq. pressure-mass-gaussian-ratio). -/
theorem P10_massShiftGaussian_tilt (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (r r' : ℝ) (hr : 0 ≤ r)
    (hrr : r ≤ r') :
    ∃ d : ℝ, 0 < d ∧
      HasProd (fun n : ℤ => (evenSeries t.referenceCoefficients (physicalFrequency L n) + r) /
        (evenSeries t.referenceCoefficients (physicalFrequency L n) + r')) d ∧
      massShiftGaussian t L hL r hr = (massShiftGaussian t L hL r' (hr.trans hrr)).withDensity
        (fun u => ENNReal.ofReal d *
          ENNReal.ofReal (Real.exp ((r' - r) * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) := by
  obtain ⟨η, hη, hS⟩ := P10_ref_lower t
  set q : ℤ → ℝ := fun n => evenSeries t.referenceCoefficients (physicalFrequency L n) + r' with hqdef
  set q' : ℤ → ℝ := fun n => evenSeries t.referenceCoefficients (physicalFrequency L n) + r with hq'def
  have hq' : ∀ n, 0 < q' n := fun n => by
    simp only [hq'def]; linarith [hS (physicalFrequency L n)]
  have hle : ∀ n, q' n ≤ q n := fun n => by simp only [hqdef, hq'def]; linarith
  have hsum : Summable (fun n : ℤ => (q n - q' n) / q n) := by
    have hs := (summable_gaussianMassDensityFinite t L hL r' (hr.trans hrr)).mul_left (r' - r)
    refine hs.congr fun n => ?_
    simp only [hqdef, hq'def, physicalFrequency]
    rw [div_eq_mul_inv]
    ring
  have hε : 0 < η / (η + (r' - r)) := div_pos hη (by linarith)
  have hmar : ∀ n, η / (η + (r' - r)) * q n ≤ q' n := fun n => by
    have hSn := hS (physicalFrequency L n)
    simp only [hqdef, hq'def]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 hrr)
      (show 0 ≤ evenSeries t.referenceCoefficients (physicalFrequency L n) + r - η by linarith)]
  obtain ⟨d, hd0, hd⟩ := NlsGge.Birkhoff.hasProd_ratio38 q q' hq' hle _ hε hmar hsum
  have hcoord := NlsGge.Birkhoff.countableGaussian_tilt38 q q' hq' hle hsum d hd0 hd
  refine ⟨d, hd0, hd, ?_⟩
  -- the density, read on fields
  have hG : Measurable (NlsGge.Birkhoff.gaussTiltDensity38 (fun n => q n - q' n) d) :=
    NlsGge.Birkhoff.measurable_gaussTiltDensity38 _ d
  have hFG : (fun u : SmoothPeriodic L => ENNReal.ofReal d *
      ENNReal.ofReal (Real.exp ((r' - r) * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) =
      (NlsGge.Birkhoff.gaussTiltDensity38 (fun n => q n - q' n) d) ∘ smoothFourierCoefficients L := by
    funext u
    have hc : ∀ n, 0 ≤ q n - q' n := fun n => sub_nonneg.2 (hle n)
    have hP := (P10_hasSum_coeff_sq L hL u).mul_left (r' - r)
    have hsu : Summable (fun n : ℤ => (q n - q' n) * ‖smoothFourierCoefficients L u n‖ ^ 2) :=
      hP.summable.congr fun n => by simp only [hqdef, hq'def]; ring
    simp only [Function.comp_apply]
    rw [NlsGge.Birkhoff.gaussTiltDensity_eq38 _ hc d _ hsu]
    congr 3
    rw [← hP.tsum_eq]
    exact tsum_congr fun n => by simp only [hqdef, hq'def]; ring
  set ν := (massShiftGaussian t L hL r' (hr.trans hrr)).withDensity
    (fun u => ENNReal.ofReal d *
      ENNReal.ofReal (Real.exp ((r' - r) * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) with hν
  have hmap : ν.map (smoothFourierCoefficients L) =
      fourierCoordinateLaw (evenSeries (physicalCorrection t.referenceCoefficients r 0)) L := by
    rw [hν, P10_map_withDensity_ae (measurable_smoothFourierCoefficients L) hG
      (Filter.Eventually.of_forall fun u => congrFun hFG u), P10_massShiftGaussian_map t L hL r' _, ← hcoord]
    unfold fourierCoordinateLaw
    congr 1
    funext n
    exact (P10_massShift_rate t r L n).symm
  exact (physicalGaussianLaw_unique t.p t.b t.p_gt_two t.b_pos _ _ L hL ν hmap).symm
end NlsGge.Pressure


-- ===== s3-ratio/S3Ratio.lean sha256 9c356f7d8646905467d6e8d2b6da3dc86e82bb5abc02e5efd1cb8fe0a698de83 =====
/-!
(06_pressure_finite_anchor.tex:100-110), written with base point `t = 0`: the mass ray is the fixed-reference finite
tilt of `S` by the single charge `Q_{0,L}` ("the normalized physical probabilities on this ray differ only by the mass
tilt", :111-113).  Auxiliary tilt parameters `massRayParams t`: physical symbol `S` itself (a₀ = a₂ = 0), one tilt
index `j = 0`.  Proved: `Z^S_{θ_s,L} = d_s · Z^{S+s}_{S+s,L}`, `μ_{θ_s,L} = μ_{S+s,L}`,
`𝔞_L(s) = 𝔭^S_L(θ_s) + L⁻¹ Σ_n log(1 + s/S_n)` (Gaussian log-product; summability proved before the `tsum`). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal
open NlsGge.Pressure.Internal

/-- auxiliary finite-tilt parameters of the mass ray: reference `S`, physical symbol `S`, one tilt index `0` -/
def massRayParams (t : FiniteTiltParameters) : FiniteTiltParameters where
  p := t.p
  b := t.b
  p_gt_two := t.p_gt_two
  b_pos := t.b_pos
  physicalCoefficients := t.referenceCoefficients
  physical_admissible := referenceCoefficients_admissible t
  a₀ := 0
  a₂ := 0
  reference_convex := by rw [P10_physicalCorrection_zero_zero]; exact t.reference_convex
  d := 1
  d_pos := one_pos
  indices := fun _ => 0
  indices_injective := fun a b _ => Subsingleton.elim a b

/-- the single tilt index of `massRayParams t` -/
def massRayIndex (t : FiniteTiltParameters) : Fin (massRayParams t).d := ⟨0, (massRayParams t).d_pos⟩

theorem P10_massRayIndex_eq (t : FiniteTiltParameters) (i : Fin (massRayParams t).d) : i = massRayIndex t :=
  Fin.ext (by
    have h := i.isLt
    change i.val < 1 at h
    change i.val = 0
    omega)

theorem P10_massRay_potential (t : FiniteTiltParameters) (s L : ℝ) (u : SmoothPeriodic L) :
    finiteTiltPotential (massRayParams t) (fun _ => s) L u =
      NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun +
        s * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun := by
  show NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun +
      ∑ ℓ : Fin 1, s * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun = _
  rw [Fin.sum_univ_one]

theorem P10_massRay_referenceGaussian (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    referenceGaussian (massRayParams t) L hL = massShiftGaussian t L hL 0 le_rfl := rfl

theorem P10_measurable_V (t : FiniteTiltParameters) (L : ℝ) :
    Measurable (fun u : SmoothPeriodic L =>
      NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun) :=
  (NlsGge.Specification.SonnetBR3.measurable_relativeScalarTotal t.referenceCoefficients 0 0 L).comp
    measurable_subtype_coe

theorem P10_measurable_Q0 (L : ℝ) :
    Measurable (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun) :=
  (NlsGge.Specification.measurable_periodCharge L 0).comp measurable_subtype_coe

/-- `S_n ≥ η`, so `Σ_n log(1 + s/S_n)` is a genuine convergent sum for `s ≥ 0` -/
theorem P10_summable_logMass (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    Summable (fun n : ℤ => Real.log (1 + s / evenSeries t.referenceCoefficients (physicalFrequency L n))) := by
  obtain ⟨η, hη, hS⟩ := P10_ref_lower t
  have h0 := (summable_gaussianMassDensityFinite t L hL 0 le_rfl).mul_left s
  refine Summable.of_nonneg_of_le (fun n => Real.log_nonneg ?_) (fun n => ?_) h0
  · have := div_nonneg hs (hη.le.trans (hS (physicalFrequency L n)))
    linarith
  · have hSn : 0 < evenSeries t.referenceCoefficients (physicalFrequency L n) := hη.trans_le (hS _)
    have hx : 0 ≤ s / evenSeries t.referenceCoefficients (physicalFrequency L n) := div_nonneg hs hSn.le
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans (le_of_eq ?_)
    simp only [physicalFrequency, add_zero]
    rw [div_eq_mul_inv]
    ring

/-- **Partition ratio** at base point 0: `Z^S_{θ_s,L} = d_s · Z^{S+s}_{S+s,L}`, `log d_s = −Σ_n log(1 + s/S_n)`. -/
theorem P10_massRay_partition (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    ∃ d : ℝ, 0 < d ∧
      Real.log d = -∑' n : ℤ, Real.log (1 + s / evenSeries t.referenceCoefficients (physicalFrequency L n)) ∧
      fixedReferencePartition (massRayParams t) (fun _ => s) L hL =
        ENNReal.ofReal d * massShiftPartition t L hL s hs ∧
      massShiftGaussian t L hL 0 le_rfl = (massShiftGaussian t L hL s hs).withDensity
        (fun u => ENNReal.ofReal d *
          ENNReal.ofReal (Real.exp (s * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) := by
  obtain ⟨d, hd0, hd, htilt⟩ := P10_massShiftGaussian_tilt t L hL 0 s le_rfl hs
  simp only [sub_zero, add_zero] at hd htilt
  refine ⟨d, hd0, ?_, ?_, htilt⟩
  · -- identify `d` through the logarithms
    obtain ⟨η, hη, hS⟩ := P10_ref_lower t
    have hSn : ∀ n : ℤ, 0 < evenSeries t.referenceCoefficients (physicalFrequency L n) :=
      fun n => hη.trans_le (hS _)
    have hpos : ∀ n : ℤ, 0 < evenSeries t.referenceCoefficients (physicalFrequency L n) /
        (evenSeries t.referenceCoefficients (physicalFrequency L n) + s) :=
      fun n => div_pos (hSn n) (by linarith [hSn n])
    have hlog : HasSum (fun n : ℤ => Real.log (evenSeries t.referenceCoefficients (physicalFrequency L n) /
        (evenSeries t.referenceCoefficients (physicalFrequency L n) + s)))
        (-∑' n : ℤ, Real.log (1 + s / evenSeries t.referenceCoefficients (physicalFrequency L n))) := by
      refine ((P10_summable_logMass t L hL s hs).hasSum.neg).congr_fun fun n => ?_
      have h1 : 1 + s / evenSeries t.referenceCoefficients (physicalFrequency L n) =
          (evenSeries t.referenceCoefficients (physicalFrequency L n) /
            (evenSeries t.referenceCoefficients (physicalFrequency L n) + s))⁻¹ := by
        field_simp [(hSn n).ne']
      simp only [h1, Real.log_inv, neg_neg]
    have hprod := Real.hasProd_of_hasSum_log hpos hlog
    rw [hd.unique hprod, Real.log_exp]
  · -- the partition ratio
    have hm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal d *
        ENNReal.ofReal (Real.exp (s * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) :=
      measurable_const.mul ((Real.measurable_exp.comp ((P10_measurable_Q0 L).const_mul s)).ennreal_ofReal)
    have hg : Measurable (fun u : SmoothPeriodic L =>
        ENNReal.ofReal (Real.exp (-finiteTiltPotential (massRayParams t) (fun _ => s) L u))) :=
      (Real.measurable_exp.comp (measurable_finiteTiltPotential _ _ L).neg).ennreal_ofReal
    unfold fixedReferencePartition
    rw [P10_massRay_referenceGaussian, htilt, lintegral_withDensity_eq_lintegral_mul _ hm hg]
    unfold massShiftPartition
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    simp only [Pi.mul_apply]
    rw [P10_massRay_potential, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring

/-- **Pressure identity** on the mass ray: `𝔞_L(s) = 𝔭^S_L(θ_s) + L⁻¹ Σ_n log(1 + s/S_n)` -/
theorem P10_massRay_pressure (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs =
      finitePeriodPressure' (massRayParams t) (fun _ => s) L hL +
        L⁻¹ * ∑' n : ℤ, Real.log (1 + s / evenSeries t.referenceCoefficients (physicalFrequency L n)) := by
  obtain ⟨d, hd0, hlogd, hZ, -⟩ := P10_massRay_partition t L hL s hs
  have hZs := massShiftPartition_pos t L hL s hs
  have hZf := massShiftPartition_lt_top t L hL s hs
  have hpos : 0 < (massShiftPartition t L hL s hs).toReal := ENNReal.toReal_pos hZs.ne' hZf.ne
  rw [massShiftGaussianPressure_eq_log_partition]
  unfold finitePeriodPressure' finitePeriodPressure
  rw [hZ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd0.le, Real.log_mul hd0.ne' hpos.ne', hlogd]
  ring

/-- **The mass ray is the fixed-reference tilt by `Q_{0,L}`**: `μ_{θ_s,L} = μ_{S+s,L}`. -/
theorem P10_massRay_law (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    finiteTiltLaw' (massRayParams t) (fun _ => s) L hL = massShiftFiniteLaw t L hL s hs := by
  obtain ⟨d, hd0, -, hZ, htilt⟩ := P10_massRay_partition t L hL s hs
  have hm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal d *
      ENNReal.ofReal (Real.exp (s * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) :=
    measurable_const.mul ((Real.measurable_exp.comp ((P10_measurable_Q0 L).const_mul s)).ennreal_ofReal)
  have hg : Measurable (fun u : SmoothPeriodic L =>
      ENNReal.ofReal (Real.exp (-finiteTiltPotential (massRayParams t) (fun _ => s) L u))) :=
    (Real.measurable_exp.comp (measurable_finiteTiltPotential _ _ L).neg).ennreal_ofReal
  have hd' : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.2 hd0).ne'
  have hZs := (massShiftPartition_pos t L hL s hs).ne'
  have hZf := (massShiftPartition_lt_top t L hL s hs).ne
  unfold finiteTiltLaw' finiteTiltLaw massShiftFiniteLaw
  rw [P10_massRay_referenceGaussian, htilt, ← withDensity_mul _ hm hg, hZ]
  have hfun : ((fun u : SmoothPeriodic L => ENNReal.ofReal d *
      ENNReal.ofReal (Real.exp (s * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) *
      fun u => ENNReal.ofReal (Real.exp (-finiteTiltPotential (massRayParams t) (fun _ => s) L u))) =
      fun u => ENNReal.ofReal d * ENNReal.ofReal (Real.exp
        (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun)) := by
    funext u
    simp only [Pi.mul_apply]
    rw [P10_massRay_potential, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have hsm : (fun u : SmoothPeriodic L => ENNReal.ofReal d * ENNReal.ofReal (Real.exp
      (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))) =
      ENNReal.ofReal d • fun u : SmoothPeriodic L => ENNReal.ofReal (Real.exp
        (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun)) := rfl
  rw [hfun, hsm, withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul, ENNReal.mul_inv (Or.inl hd') (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
    mul_comm (massShiftPartition t L hL s hs)⁻¹ (ENNReal.ofReal d), ← mul_assoc,
    ENNReal.inv_mul_cancel hd' ENNReal.ofReal_ne_top, one_mul]
end NlsGge.Pressure


-- ===== s4-d2/S4D2.lean sha256 ddbb4570a07328896d938c8893f3b349f58d847224c3f7b88821566f26954d2c =====
/-!
.tex:19-24, proof :82-110).  Route = source: by the partition ratio (s3), `𝔞_L(s) = 𝔭^S_L(θ_s) + L⁻¹ Σ_n log(1+s/S_n)`;
the charge part differentiates by PR-04(a) (`finite_period_pressure_derivatives`, "the same exponential-moment argument
already proved", :105-106) and the Gaussian log-series termwise (derivative terms bounded by `2/S_n`, :104-105) via
`hasDerivAt_tsum_of_isPreconnected`.  Integrability of `Q_{0,L}` is PR-04(a)'s integrability clause, proved first.
Note on E Q₀ (coordinator preference MO-01 j=0): MO-01 is stated for `L ≥ 1` only, while PR-04(b) is for every `L > 0`;
PR-04(a)'s integrability / L² clauses (for every `L > 0`) are used instead (no convex-margin lemma needed). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal

theorem P10_aL_congr (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) {r r' : ℝ} (h : r = r') (hr : 0 ≤ r)
    (hr' : 0 ≤ r') :
    massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL r hr =
      massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL r' hr' := by
  subst h
  rfl

theorem P10_law_congr (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) {r r' : ℝ} (h : r = r') (hr : 0 ≤ r)
    (hr' : 0 ≤ r') : massShiftFiniteLaw t L hL r hr = massShiftFiniteLaw t L hL r' hr' := by
  subst h
  rfl

/-- the Gaussian log-series `Σ_n log(1 + r/S_n)` has derivative `Σ_n (S_n + s)⁻¹` at every `s ≥ 0` -/
theorem P10_hasDerivAt_logMass (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun r : ℝ => ∑' n : ℤ, Real.log (1 + r / evenSeries t.referenceCoefficients (physicalFrequency L n)))
      (∑' n : ℤ, (evenSeries t.referenceCoefficients (physicalFrequency L n) + s)⁻¹) s := by
  obtain ⟨η, hη, hS⟩ := P10_ref_lower t
  have hSn : ∀ n : ℤ, η ≤ evenSeries t.referenceCoefficients (physicalFrequency L n) := fun n => hS _
  have hu : Summable (fun n : ℤ => 2 * (evenSeries t.referenceCoefficients (physicalFrequency L n))⁻¹) := by
    refine ((summable_gaussianMassDensityFinite t L hL 0 le_rfl).mul_left 2).congr fun n => ?_
    simp only [physicalFrequency, add_zero]
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (-(η / 2))) (y₀ := 0)
    (g := fun n r => Real.log (1 + r / evenSeries t.referenceCoefficients (physicalFrequency L n)))
    (g' := fun n r => (evenSeries t.referenceCoefficients (physicalFrequency L n) + r)⁻¹)
    hu isOpen_Ioi isPreconnected_Ioi (fun n y hy => ?_) (fun n y hy => ?_) ?_ ?_ ?_
  · have hy' : -(η / 2) < y := hy
    set Sn := evenSeries t.referenceCoefficients (physicalFrequency L n) with hSn'
    have hpos : 0 < Sn := hη.trans_le (hSn n)
    have hSy : 0 < Sn + y := by linarith [hSn n]
    have h1 : 1 + y / Sn = (Sn + y) / Sn := by field_simp
    have hd := ((hasDerivAt_id' y).div_const Sn).const_add 1
    have hl := hd.log (by show 1 + y / Sn ≠ 0; rw [h1]; exact (div_pos hSy hpos).ne')
    convert hl using 1
    rw [h1]
    field_simp
  · have hy' : -(η / 2) < y := hy
    have hpos : 0 < evenSeries t.referenceCoefficients (physicalFrequency L n) := hη.trans_le (hSn n)
    have hq : evenSeries t.referenceCoefficients (physicalFrequency L n) / 2 ≤
        evenSeries t.referenceCoefficients (physicalFrequency L n) + y := by linarith [hSn n]
    have hq0 : 0 < evenSeries t.referenceCoefficients (physicalFrequency L n) / 2 := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hq0.trans_le hq))]
    calc (evenSeries t.referenceCoefficients (physicalFrequency L n) + y)⁻¹
        ≤ (evenSeries t.referenceCoefficients (physicalFrequency L n) / 2)⁻¹ := inv_anti₀ hq0 hq
      _ = 2 * (evenSeries t.referenceCoefficients (physicalFrequency L n))⁻¹ := by
        rw [inv_div, div_eq_mul_inv]
  · show -(η / 2) < 0
    linarith
  · simp
  · show -(η / 2) < s
    linarith

/-- the fixed-reference pressure of the mass-ray tilt differentiates at every point (PR-04(a), translated) -/
theorem P10_hasDerivAt_massRayPressure (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (r : ℝ) :
    HasDerivAt (fun x : ℝ => finitePeriodPressure' (massRayParams t) (fun _ => x) L hL)
      (-(L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
        ∂(finiteTiltLaw' (massRayParams t) (fun _ => r) L hL))) r := by
  have h4 := ((finite_period_pressure_derivatives (massRayParams t) L hL).2 (fun _ => r)).2.2.1 (massRayIndex t)
  have hpath : (fun u : ℝ => finitePeriodPressure' (massRayParams t) ((fun _ => r) + u • Pi.single (massRayIndex t) 1) L hL) =
      fun u => (fun x : ℝ => finitePeriodPressure' (massRayParams t) (fun _ => x) L hL) (r + u) := by
    funext u
    congr 1
    funext i
    rw [P10_massRayIndex_eq t i]
    simp
  rw [hpath] at h4
  have h4' : HasDerivAt (fun u : ℝ => (fun x : ℝ => finitePeriodPressure' (massRayParams t) (fun _ => x) L hL) (r + u))
      (-(L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
        ∂(finiteTiltLaw' (massRayParams t) (fun _ => r) L hL))) (r - r) := by
    rw [sub_self]
    exact h4
  refine (h4'.comp_sub_const r r).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  show finitePeriodPressure' (massRayParams t) (fun _ => x) L hL =
    finitePeriodPressure' (massRayParams t) (fun _ => r + (x - r)) L hL
  rw [add_sub_cancel]

/--
`𝔞_L'(s) = c_L(s) − L⁻¹ ∫ Q_{0,L} dμ_{S+s,L}` on the mass ray `s ≥ 0` (one-sided at `s = 0`), with
the charge integrability asserted first. `𝔞_L` is read on `[0,∞)` through `max r 0`. -/
theorem mass_ray_pressure_derivative (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∀ (s : ℝ) (hs : 0 ≤ s),
      Integrable (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun)
        (massShiftFiniteLaw t L hL s hs) ∧
      HasDerivWithinAt
        (fun r : ℝ => massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
          t.reference_convex L hL (max r 0) (le_max_right r 0))
        (gaussianMassDensityFinite t L s -
          L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun ∂(massShiftFiniteLaw t L hL s hs))
        (Set.Ici 0) s := by
  intro s hs
  have hlaw := P10_massRay_law t L hL s hs
  refine ⟨?_, ?_⟩
  · have h := ((finite_period_pressure_derivatives (massRayParams t) L hL).2 (fun _ => s)).1 (massRayIndex t)
    rw [hlaw] at h
    exact h
  · have hsum := ((P10_hasDerivAt_massRayPressure t L hL s).add
      ((P10_hasDerivAt_logMass t L hL s hs).const_mul L⁻¹)).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
    have key := hsum.congr (f₁ := fun r : ℝ => massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos
        t.referenceCoefficients t.reference_convex L hL (max r 0) (le_max_right r 0))
      (fun r hr => by
        try beta_reduce
        rw [P10_aL_congr t L hL (max_eq_left (Set.mem_Ici.1 hr)) _ (Set.mem_Ici.1 hr),
          P10_massRay_pressure t L hL r (Set.mem_Ici.1 hr)]
        rfl)
      (by
        try beta_reduce
        rw [P10_aL_congr t L hL (max_eq_left hs) _ hs, P10_massRay_pressure t L hL s hs]
        rfl)
    convert key using 1
    rw [hlaw]
    unfold gaussianMassDensityFinite physicalFrequency
    ring

end NlsGge.Pressure


-- ===== s5-d3/S5D3.lean sha256 9d7078161331b7f057d3e4ec3f7e73d5effe27e45feb6d7f8cd91a7b52fdc55f =====
/-!
(06_pressure_finite_anchor.tex:111-115) as `mass_ray_charge_mean_derivative`.  Route = source: on the mass ray the
normalized probabilities are the fixed-reference tilts `μ_{θ_s,L}` (s3 `P10_massRay_law`), so
`L⁻¹ E_{μ_{S+s,L}} Q_{0,L} = −(d/ds) 𝔭^S_L(θ_s)` and its derivative is `−L⁻¹ Var(Q_{0,L})` by PR-04(a) (smoothness,
first-derivative and variance clauses).  `Q_{0,L} ∈ L²` is PR-04(a)'s L² clause, proved first (every `L > 0`; MO-01
needs `L ≥ 1`, so it is not used). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal ContDiff

/--
PR-01 (:312-318): `d/ds (L⁻¹ E_{μ_{S+s,L}} Q_{0,L}) = −L⁻¹ Var_{μ_{S+s,L}}(Q_{0,L}) ≤ 0`, with `Q_{0,L} ∈ L²` first. -/
theorem mass_ray_charge_mean_derivative (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∀ (s : ℝ) (hs : 0 ≤ s),
      MemLp (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun) 2
        (massShiftFiniteLaw t L hL s hs) ∧
      HasDerivWithinAt
        (fun r : ℝ => L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
          ∂(massShiftFiniteLaw t L hL (max r 0) (le_max_right r 0)))
        (-(L⁻¹ * ProbabilityTheory.variance
          (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun)
          (massShiftFiniteLaw t L hL s hs)))
        (Set.Ici 0) s := by
  intro s hs
  have hPR := finite_period_pressure_derivatives (massRayParams t) L hL
  have hlaw := P10_massRay_law t L hL s hs
  have hQfun : (fun u : SmoothPeriodic L => ∑ ℓ : Fin (massRayParams t).d, (fun _ => (1 : ℝ)) ℓ *
      NlsGge.Hierarchy.Positive.periodCharge ((massRayParams t).indices ℓ) L u.val.toFun) =
      fun u => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun := by
    funext u
    show ∑ ℓ : Fin 1, (1 : ℝ) * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun = _
    rw [Fin.sum_univ_one, one_mul]
  refine ⟨?_, ?_⟩
  · have h := (hPR.2 (fun _ => s)).2.1 (fun _ => 1)
    rw [hQfun, hlaw] at h
    exact h
  · set F : ℝ → ℝ := fun x => finitePeriodPressure' (massRayParams t) (fun _ => x) L hL with hFdef
    have hdF : ∀ r : ℝ, HasDerivAt F (-(L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
        ∂(finiteTiltLaw' (massRayParams t) (fun _ => r) L hL))) r :=
      fun r => P10_hasDerivAt_massRayPressure t L hL r
    have hCinf : ContDiff ℝ ∞ F := hPR.1.comp (contDiff_pi.2 fun _ => contDiff_id)
    have hdiff : Differentiable ℝ (deriv F) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hCinf).2).1
    have h2 : deriv (deriv F) s = L⁻¹ * ProbabilityTheory.variance
        (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun)
        (finiteTiltLaw' (massRayParams t) (fun _ => s) L hL) := by
      have h5 := (hPR.2 (fun _ => s)).2.2.2 (fun _ => 1)
      have hpath : (fun u : ℝ => finitePeriodPressure' (massRayParams t) ((fun _ => s) + u • fun _ => (1 : ℝ)) L hL) =
          fun u => F (s + u) := by
        funext u
        simp only [hFdef]
        congr 1
        funext i
        simp
      rw [hpath, hQfun, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h5
      have hd1 : deriv (fun u => F (s + u)) = fun u => deriv F (s + u) := funext fun u => deriv_comp_const_add F s u
      rw [hd1, deriv_comp_const_add, add_zero] at h5
      exact h5
    have hk : HasDerivAt (fun r : ℝ => L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
        ∂(finiteTiltLaw' (massRayParams t) (fun _ => r) L hL)) (-(deriv (deriv F) s)) s :=
      (hdiff s).hasDerivAt.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => by
        show _ = -(deriv F r)
        rw [(hdF r).deriv, neg_neg])
    have key := hk.hasDerivWithinAt (s := Set.Ici (0 : ℝ)) |>.congr
      (f₁ := fun r : ℝ => L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
        ∂(massShiftFiniteLaw t L hL (max r 0) (le_max_right r 0)))
      (fun r hr => by
        try beta_reduce
        rw [P10_law_congr t L hL (max_eq_left (Set.mem_Ici.1 hr)) _ (Set.mem_Ici.1 hr),
          ← P10_massRay_law t L hL r (Set.mem_Ici.1 hr)])
      (by
        try beta_reduce
        rw [P10_law_congr t L hL (max_eq_left hs) _ hs, ← hlaw])
    convert key using 1
    rw [h2, hlaw]

end NlsGge.Pressure


-- ===== h1-riemann/H1Riemann.lean sha256 579ad031b5a37dce4c70a00891ffe2606d6029a0c00608792738b09b2441022f =====
/-!
explicit rate `|c_L(s) − c(s)| ≤ L⁻¹ (S(0)+s)⁻¹` for every `L > 0`, `s ≥ 0`.
Route (equivalent to the source's Riemann-sum + uniformly small tails argument, recorded here): `x ↦ (S(x)+s)⁻¹` is
even, integrable and nonincreasing on `[0,∞)` (convex even reference), so the Mathlib integral test
(`AntitoneOn.integral_le_tsum`, `AntitoneOn.tsum_le_integral`) at mesh `h = 2π/L` brackets the lattice sum by the
integral up to one boundary term.  Summability/integrability are proved before every `tsum`/integral identity.
The monotonicity lemma repeats the frozen proof of `IsConvexReferenceWith.le_evenSeries` (Weighted.lean:53-107)
up to its monotone step and adds the monotonicity of `F_{p,b}`. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed

/-- a convex reference is nondecreasing on `[0, ∞)` -/
theorem P10_evenSeries_monotoneOn {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ}
    {B_S η : ℝ} (h : IsConvexReferenceWith p b sc B_S η) : MonotoneOn (evenSeries sc) (Set.Ici 0) := by
  obtain ⟨hB, hη, hbd, h0, hconv⟩ := h
  have hsumS := summable_abs_mul_pow_of_bound hp sc hbd
  have hsumF : ∀ ρ : ℝ, Summable (fun j => |factorialWeight p b j| * |ρ| ^ (2 * j)) := by
    intro ρ
    have := summable_abs_mul_pow_of_bound (B := 1) hp (factorialWeight p b)
      (fun j => by rw [one_mul, abs_of_nonneg (factorialWeight_nonneg p b j)]) ρ
    exact this
  have hS : ContDiff ℝ ∞ (evenSeries sc) := contDiff_evenSeries sc hsumS
  have hF : ContDiff ℝ ∞ (evenSeries (factorialWeight p b)) := contDiff_evenSeries _ hsumF
  have hFs : factorialSymbol p b = evenSeries (factorialWeight p b) := rfl
  set g : ℝ → ℝ := fun x => evenSeries sc x - η * evenSeries (factorialWeight p b) x with hg
  have hgC : ContDiff ℝ ∞ g := hS.sub (contDiff_const.mul hF)
  have hg2 : ∀ x, 0 ≤ iteratedDeriv 2 g x := by
    intro x
    have e : iteratedDeriv 2 g x = iteratedDeriv 2 (evenSeries sc) x
        - η * iteratedDeriv 2 (evenSeries (factorialWeight p b)) x := by
      have h1 := iteratedDeriv_sub (n := 2) (x := x)
        (f := evenSeries sc) (g := fun x => η * evenSeries (factorialWeight p b) x)
        (hS.contDiffAt.of_le (by norm_cast))
        ((contDiff_const.mul hF).contDiffAt.of_le (by norm_cast))
      have h2 := iteratedDeriv_const_mul (n := 2) (x := x) η
        (f := evenSeries (factorialWeight p b)) (hF.contDiffAt.of_le (by norm_cast))
      simp only [hg]
      rw [show (fun x => evenSeries sc x - η * evenSeries (factorialWeight p b) x)
        = (evenSeries sc - fun x => η * evenSeries (factorialWeight p b) x) from rfl, h1, h2]
    rw [e]
    have := hconv x
    rw [hFs] at this
    linarith
  have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hgC).2
  have hdd : ∀ x, deriv (deriv g) x = iteratedDeriv 2 g x := by
    intro x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hmono : Monotone (deriv g) := by
    refine monotone_of_deriv_nonneg (hgd.differentiable (by simp)) (fun x => ?_)
    rw [hdd]; exact hg2 x
  have heven : ∀ x, g (-x) = g x := by
    intro x; simp only [hg, evenSeries_even]
  have hd0 : deriv g 0 = 0 := by
    have h1 : deriv (fun x => g (-x)) 0 = - deriv g (-0) := by
      simpa using deriv_comp_neg g 0
    have h2 : (fun x => g (-x)) = g := funext heven
    rw [h2] at h1
    simp at h1; linarith
  have hgm : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hgC.continuous.continuousOn
      (hgC.differentiable (by simp)).differentiableOn (fun x hx => ?_)
    rw [interior_Ici] at hx
    have := hmono (le_of_lt (show (0:ℝ) < x from hx))
    rw [hd0] at this; exact this
  have hFm : MonotoneOn (evenSeries (factorialWeight p b)) (Set.Ici 0) := by
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) ≤ x := hx
    have hsx : ∀ ρ : ℝ, Summable (fun j => factorialWeight p b j * ρ ^ (2 * j)) := fun ρ =>
      Summable.of_norm_bounded (hsumF ρ) (fun j => le_of_eq (by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]))
    unfold evenSeries
    first
      | exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy _)
          (factorialWeight_nonneg p b j)) (hsx x) (hsx y)
      | exact tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxy _)
          (factorialWeight_nonneg p b j)) (hsx x) (hsx y)
  intro x hx y hy hxy
  have h1 := hgm hx hy hxy
  have h2 := hFm hx hy hxy
  simp only [hg] at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hη.le]

end NlsGge.Signed

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic Filter Topology Set

/-- `x ↦ (S(x)+s)⁻¹` is nonincreasing on `[0,∞)` -/
theorem P10_invShift_antitoneOn (t : FiniteTiltParameters) (s : ℝ) (hs : 0 ≤ s) :
    AntitoneOn (fun x => (evenSeries t.referenceCoefficients x + s)⁻¹) (Ici 0) := by
  obtain ⟨B_S, η, h⟩ := t.reference_convex
  have hp : 0 < t.p := by linarith [t.p_gt_two]
  have hm : MonotoneOn (evenSeries t.referenceCoefficients) (Ici 0) :=
    NlsGge.Signed.P10_evenSeries_monotoneOn hp h
  obtain ⟨η', hη', hS⟩ := P10_ref_lower t
  intro x hx y hy hxy
  exact inv_anti₀ (by linarith [hS x]) (by linarith [hm hx hy hxy])

/-- **H1** (explicit rate): `|c_L(s) − c(s)| ≤ L⁻¹ (S(0)+s)⁻¹`. -/
theorem P10_gaussianMassDensity_rate (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    |gaussianMassDensityFinite t L s - gaussianMassDensityLine t s| ≤
      L⁻¹ * (evenSeries t.referenceCoefficients 0 + s)⁻¹ := by
  obtain ⟨η, hη, hS⟩ := P10_ref_lower t
  set f : ℝ → ℝ := fun x => (evenSeries t.referenceCoefficients x + s)⁻¹ with hfdef
  have hfpos : ∀ x, 0 < f x := fun x => inv_pos.2 (by linarith [hS x])
  have hfeven : ∀ x, f (-x) = f x := fun x => by simp only [hfdef, evenSeries_even]
  have hfI : Integrable f := integrable_gaussianMassDensityLine t s hs
  set h : ℝ := 2 * Real.pi / L with hhdef
  have hh : 0 < h := div_pos (by positivity) hL
  set g : ℝ → ℝ := fun x => f (h * x) with hgdef
  have hanti : AntitoneOn g (Ici 0) := by
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) ≤ x := hx
    have hy0 : (0 : ℝ) ≤ y := hy
    exact P10_invShift_antitoneOn t s hs (show (0 : ℝ) ≤ h * x by positivity)
      (show (0 : ℝ) ≤ h * y by positivity) (mul_le_mul_of_nonneg_left hxy hh.le)
  have hgI : IntegrableOn g (Ioi 0) := (hfI.comp_mul_left' hh.ne').integrableOn
  have hgnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x := fun x _ => (hfpos _).le
  have hsumN : Summable (fun n : ℕ => g n) := hanti.summable_of_integrableOn_Ioi_zero hgI hgnn
  have hlow := hanti.integral_le_tsum hsumN hgnn
  have hup := hanti.tsum_le_integral hgI hgnn
  have hIg : ∫ x in Ioi (0 : ℝ), g x = h⁻¹ * ∫ x in Ioi (0 : ℝ), f x := by
    simp only [hgdef]
    rw [integral_comp_mul_left_Ioi f 0 hh, mul_zero, smul_eq_mul]
  -- the ℤ-sum
  have hsumNeg : Summable (fun n : ℕ => g (-(n + 1 : ℤ) : ℤ)) := by
    have := (summable_nat_add_iff 1).2 hsumN
    refine this.congr fun n => ?_
    simp only [hgdef]
    push_cast
    rw [show h * -((n : ℝ) + 1) = -(h * ((n : ℝ) + 1)) by ring, hfeven]
  have hZ : ∑' n : ℤ, g n = 2 * ∑' n : ℕ, g n - g 0 := by
    rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => g n) (by simpa using hsumN) hsumNeg]
    try beta_reduce
    have h1 : ∑' n : ℕ, g (-(n + 1 : ℤ) : ℤ) = ∑' n : ℕ, g (n + 1 : ℕ) := by
      refine tsum_congr fun n => ?_
      simp only [hgdef]
      push_cast
      rw [show h * -((n : ℝ) + 1) = -(h * ((n : ℝ) + 1)) by ring, hfeven]
    have h2 := hsumN.tsum_eq_zero_add
    simp only [Nat.cast_zero] at h2
    simp only [Int.cast_natCast]
    rw [h1]
    linarith
  have hcL : gaussianMassDensityFinite t L s = L⁻¹ * ∑' n : ℤ, g n := by
    unfold gaussianMassDensityFinite
    refine congrArg (fun z => L⁻¹ * z) (tsum_congr fun n => ?_)
    simp only [hgdef, hfdef]
    rw [show 2 * Real.pi * (n : ℝ) / L = h * n by rw [hhdef]; ring]
  have hc : gaussianMassDensityLine t s = 2 * L⁻¹ * ∫ x in Ioi (0 : ℝ), g x := by
    unfold gaussianMassDensityLine
    have heven : ∫ r : ℝ, f r = ∫ r : ℝ, f |r| := by
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      show f r = f |r|
      rcases abs_cases r with ⟨hr, -⟩ | ⟨hr, -⟩
      · rw [hr]
      · rw [hr, hfeven]
    have h3 : ∫ r : ℝ, (evenSeries t.referenceCoefficients r + s)⁻¹ = ∫ r : ℝ, f r := rfl
    rw [h3, heven, integral_comp_abs, hIg, hhdef]
    field_simp <;> ring
  rw [hcL, hc, hZ]
  have hg0 : g 0 = (evenSeries t.referenceCoefficients 0 + s)⁻¹ := by simp only [hgdef, hfdef, mul_zero]
  rw [← hg0]
  have hL' : 0 < L⁻¹ := inv_pos.2 hL
  have hg0p : 0 < g 0 := hfpos _
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hlow hL'.le, mul_le_mul_of_nonneg_left hup hL'.le]

/-- **H1**: `c_L(s) → c(s)` along positive real periods, for every `s ≥ 0`. -/
theorem P10_gaussianMassDensity_tendsto (t : FiniteTiltParameters) (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun L : {L : ℝ // 0 < L} => gaussianMassDensityFinite t L.val s) atTop
      (𝓝 (gaussianMassDensityLine t s)) := by
  have hL : Tendsto (fun L : {L : ℝ // 0 < L} => L.val) atTop atTop := tendsto_atTop_atTop_of_monotone
    (fun a b hab => hab) (fun x => ⟨⟨max x 1, lt_max_of_lt_right one_pos⟩, le_max_left _ _⟩)
  have hinv : Tendsto (fun L : {L : ℝ // 0 < L} => L.val⁻¹ * (evenSeries t.referenceCoefficients 0 + s)⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hL).mul_const (evenSeries t.referenceCoefficients 0 + s)⁻¹
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) hinv)
  rw [Real.norm_eq_abs]
  exact P10_gaussianMassDensity_rate t L.val L.property s hs

end NlsGge.Pressure


-- ===== P15 INCLUSION C4: P13PR01Final.lean (0fbfaad5) lines 22655-25761 verbatim =====
-- ===== p10-pr01/h2-bridge/H2Bridge.lean sha256 e0e6d8d03e2cc8b3e76c6be6ba4815d315f1ff6704bcf788b90c8bba319b0977 =====
/-!
review required.  Source 06_pressure_finite_anchor.tex:309-311 and :321-326 (m_L(t) → m(t) by ST-02 + MO-02).
* `massObservable`: the fixed DEF-LOCAL-POLYNOMIAL-TEST term `u(0)·conj u(0)` (one point term, coefficient 1, two
  order-0 jet factors, the second conjugated); `massObservable_eval`: its value is `‖u(0)‖²` (as a complex number).
* `integral_periodCharge_zero` (via `lintegral_sq_translate`, `ofReal_periodCharge_zero`,
  `lintegral_periodCharge_zero`): FP-08 translation invariance (`Invariance.canonical_translate_invariant`) + Tonelli over
  one period: `∫ Q_{0,L} dμ = L · ∫ ‖u(0)‖² dμ` for every FP-01 canonical probability law (no integrability needed: both
  sides are computed through the nonnegative extended-real integrals).
* `P12_massMean_seq`: along every sequence of periods `L_k ≥ 1`, `L_k → ∞`: ST-02 (`canonicalStaticLaw_spec`) gives
  the weak convergence of `μ_{S+s,L_k}` (extended periodically) to `μ^∞_{S+s} = massShiftLineLaw t s`; MO-02 clause (3)
  (`local_polynomial_moments`) at `massObservable` gives integrability under the line law and the convergence of the
  expectations.
* `P12_massMean_tendsto` (H2): integrability of `‖u(0)‖²` under `μ^∞_{S+s}` and
  `L⁻¹ ∫ Q_{0,L} dμ_{S+s,L} → m(s) = physicalMassDensity t s` along `atTop` on `{L // 0 < L}` (sequential
  characterization, by contradiction with a sequence `L_k ≥ k + 1`). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P12H2

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-- the fixed local test `u ↦ u(0) · conj u(0)` -/
def massObservable : LocalPolynomialObservable :=
  [⟨1, [⟨0, false⟩, ⟨0, true⟩], TestKind.point 0⟩]

theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem massObservable_eval (u : SmoothLocal) :
    LocalPolynomialObservable.eval massObservable u = ((‖u.toFun 0‖ ^ 2 : ℝ) : ℂ) := by
  have h : LocalPolynomialObservable.eval massObservable u =
      1 * (iteratedDeriv 0 u.toFun 0 * (star (iteratedDeriv 0 u.toFun 0) * 1)) + 0 := rfl
  rw [h, iteratedDeriv_zero, mul_one, one_mul, add_zero, mul_star_eq_norm_sq]

theorem continuous_massSq : Continuous (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) := by
  have h := continuous_jetEval 0 0
  simp only [iteratedDeriv_zero] at h
  exact (continuous_norm.comp h).pow 2

theorem integral_massObservable (m : Measure SmoothLocal) :
    (∫ u, LocalPolynomialObservable.eval massObservable u ∂m) = ((∫ u, ‖u.toFun 0‖ ^ 2 ∂m : ℝ) : ℂ) := by
  simp_rw [massObservable_eval]
  exact integral_ofReal

/-- joint continuity of `(u, y) ↦ ‖u(y)‖²` on smooth periodic fields -/
theorem continuous_sqEval (L : ℝ) : Continuous (fun q : SmoothPeriodic L × ℝ => ‖q.1.val.toFun q.2‖ ^ 2) := by
  have h := NlsGge.InfiniteVolume.Moments.P1MO14.continuous_deriv_eval L 0
  simp only [iteratedDeriv_zero] at h
  exact (continuous_norm.comp h).pow 2

/-- FP-08 translation invariance: `E ‖u(y)‖²` does not depend on `y` -/
theorem lintegral_sq_translate {β : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure μ] (hcan : CP7FP08Probe.IsFourierCanonicalLimit β L hL μ) (y : ℝ) :
    ∫⁻ u, ENNReal.ofReal (‖u.val.toFun y‖ ^ 2) ∂μ = ∫⁻ u, ENNReal.ofReal (‖u.val.toFun 0‖ ^ 2) ∂μ := by
  have hgm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (‖u.val.toFun 0‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_sqEval L).comp (Continuous.prodMk continuous_id continuous_const)).measurable
  obtain ⟨hTm, hT⟩ := Invariance.canonical_translate_invariant β L hL μ hcan y
  conv_rhs => rw [← hT]
  rw [lintegral_map hgm hTm]
  refine lintegral_congr fun u => ?_
  have h1 : (fun z => u.val.toFun (z + y)) 0 = u.val.toFun y := by
    show u.val.toFun (0 + y) = u.val.toFun y
    rw [zero_add]
  show ENNReal.ofReal (‖u.val.toFun y‖ ^ 2) = ENNReal.ofReal (‖(fun z => u.val.toFun (z + y)) 0‖ ^ 2)
  rw [h1]

/-- one period: `ofReal Q_{0,L}(u) = ∫⁻_{(0,L]} ofReal ‖u(y)‖²` -/
theorem ofReal_periodCharge_zero {L : ℝ} (hL : 0 < L) (u : SmoothPeriodic L) :
    ENNReal.ofReal (periodCharge 0 L u.val.toFun) =
      ∫⁻ y in Set.Ioc 0 L, ENNReal.ofReal (‖u.val.toFun y‖ ^ 2) := by
  have hcu : Continuous (fun y : ℝ => ‖u.val.toFun y‖ ^ 2) :=
    (continuous_sqEval L).comp (Continuous.prodMk continuous_const continuous_id)
  have hint : IntegrableOn (fun y : ℝ => ‖u.val.toFun y‖ ^ 2) (Set.Ioc 0 L) :=
    (hcu.integrableOn_Icc (a := 0) (b := L)).mono_set Set.Ioc_subset_Icc_self
  rw [NlsGge.Hierarchy.Positive.periodCharge_zero, intervalIntegral.integral_of_le hL.le,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => by positivity)]

/-- Tonelli over one period + translation invariance, in `ℝ≥0∞` -/
theorem lintegral_periodCharge_zero {β : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure μ] (hcan : CP7FP08Probe.IsFourierCanonicalLimit β L hL μ) :
    ∫⁻ u, ENNReal.ofReal (periodCharge 0 L u.val.toFun) ∂μ =
      ENNReal.ofReal L * ∫⁻ u, ENNReal.ofReal (‖u.val.toFun 0‖ ^ 2) ∂μ := by
  have hjoint : Measurable (Function.uncurry fun (u : SmoothPeriodic L) (y : ℝ) =>
      ENNReal.ofReal (‖u.val.toFun y‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (continuous_sqEval L).measurable
  have h1 : ∫⁻ u, ENNReal.ofReal (periodCharge 0 L u.val.toFun) ∂μ =
      ∫⁻ u, (∫⁻ y in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (‖u.val.toFun y‖ ^ 2)) ∂μ :=
    lintegral_congr fun u => ofReal_periodCharge_zero hL u
  have h2 := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc (0 : ℝ) L))
    (f := fun (u : SmoothPeriodic L) (y : ℝ) => ENNReal.ofReal (‖u.val.toFun y‖ ^ 2)) hjoint.aemeasurable
  have h3 : ∫⁻ y in Set.Ioc (0 : ℝ) L, ∫⁻ u, ENNReal.ofReal (‖u.val.toFun y‖ ^ 2) ∂μ =
      ∫⁻ y in Set.Ioc (0 : ℝ) L, ∫⁻ u, ENNReal.ofReal (‖u.val.toFun 0‖ ^ 2) ∂μ :=
    lintegral_congr fun y => lintegral_sq_translate hL μ hcan y
  rw [h1, h2, h3, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- FP-08 translation invariance + Tonelli: `∫ Q_{0,L} dμ = L ∫ ‖u(0)‖² dμ` -/
theorem integral_periodCharge_zero (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure μ] (hcan : CP7FP01Probe.IsFourierCanonicalLimit β L hL μ) :
    ∫ u, periodCharge 0 L u.val.toFun ∂μ = L * ∫ u, ‖u.val.toFun 0‖ ^ 2 ∂μ := by
  have hkey := lintegral_periodCharge_zero (β := β) hL μ hcan
  have hQm : Measurable (fun u : SmoothPeriodic L => periodCharge 0 L u.val.toFun) :=
    (NlsGge.Signed.Periodic.FiniteGap.measurable_periodCharge_smoothLocal L 0).comp measurable_subtype_coe
  have hfm : Measurable (fun u : SmoothPeriodic L => ‖u.val.toFun 0‖ ^ 2) :=
    ((continuous_sqEval L).comp (Continuous.prodMk continuous_id continuous_const)).measurable
  have e1 : ∫ u, periodCharge 0 L u.val.toFun ∂μ =
      (∫⁻ u, ENNReal.ofReal (periodCharge 0 L u.val.toFun) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u =>
      NlsGge.Hierarchy.Positive.periodCharge_nonneg 0 L hL.le u.val.toFun) hQm.aestronglyMeasurable
  have e2 : ∫ u, ‖u.val.toFun 0‖ ^ 2 ∂μ = (∫⁻ u, ENNReal.ofReal (‖u.val.toFun 0‖ ^ 2) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => by positivity) hfm.aestronglyMeasurable
  rw [e1, e2, hkey, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]

/-- the finite-period mass-ray law as a probability measure -/
def massShiftFiniteProb (t : FiniteTiltParameters) (s : ℝ) (hs : 0 ≤ s) (L : {L : ℝ // 0 < L}) :
    ProbabilityMeasure (SmoothPeriodic L.val) :=
  ⟨massShiftFiniteLaw t L.val L.property s hs, massShiftFiniteLaw_isProbability t L.val L.property s hs⟩

/-- MO-02 clause (3) + ST-02 along one sequence of periods -/
theorem P12_massMean_seq (t : FiniteTiltParameters) (s : ℝ) (hs : 0 ≤ s) (Ls : ℕ → ℝ) (hL1 : ∀ k, 1 ≤ Ls k)
    (hLt : Tendsto Ls atTop atTop) :
    Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal) ∧
    Tendsto (fun k => ∫ u, ‖u.val.toFun 0‖ ^ 2
        ∂(massShiftFiniteLaw t (Ls k) (lt_of_lt_of_le one_pos (hL1 k)) s hs)) atTop
      (𝓝 (physicalMassDensity t s)) := by
  set β : ℕ → ℝ := physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂ with hβdef
  have hβ : IsAdmissible t.p t.b β := massShift_coefficients_admissible t s
  let μ : ∀ k, Measure (SmoothPeriodic (Ls k)) := fun k =>
    massShiftFiniteLaw t (Ls k) (lt_of_lt_of_le one_pos (hL1 k)) s hs
  have hμc : ∀ k, CP7FP01Probe.IsFourierCanonicalLimit β (Ls k) (lt_of_lt_of_le one_pos (hL1 k)) (μ k) := fun k =>
    massShiftFiniteLaw_isFourierCanonicalLimit t (Ls k) _ s hs
  let νk : ℕ → ProbabilityMeasure SmoothLocal := fun k =>
    ⟨(μ k).map (fun u : SmoothPeriodic (Ls k) => u.val), by
      haveI := massShiftFiniteLaw_isProbability t (Ls k) (lt_of_lt_of_le one_pos (hL1 k)) s hs
      exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance⟩
  -- ST-02: weak convergence of the periodically extended finite-period laws
  have hsub : Tendsto (fun k : ℕ => (⟨Ls k, lt_of_lt_of_le one_pos (hL1 k)⟩ : {L : ℝ // 0 < L})) atTop atTop :=
    tendsto_atTop.2 fun B => (tendsto_atTop.1 hLt B.val).mono fun k hk => hk
  have hlim : Tendsto νk atTop (𝓝 (massShiftLineLaw t s)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h1 := ((NlsGge.Thermodynamic.canonicalStaticLaw_spec t.p t.b t.p_gt_two t.b_pos β hβ).1
      (massShiftFiniteProb t s hs)
      (fun L => massShiftFiniteLaw_isFourierCanonicalLimit t L.val L.property s hs) f).comp hsub
    refine h1.congr fun k => ?_
    show ∫ u : SmoothPeriodic (Ls k), f u.val ∂(μ k) = ∫ x, f x ∂((μ k).map (fun u : SmoothPeriodic (Ls k) => u.val))
    rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  -- MO-02 clause (3) at the mass test
  obtain ⟨hIν, -, hT⟩ := (NlsGge.InfiniteVolume.Moments.local_polynomial_moments.1 t.p t.b t.p_gt_two t.b_pos β
    hβ).2.2 massObservable Ls hL1 hLt μ hμc νk (fun k => rfl) (massShiftLineLaw t s) hlim
  refine ⟨(hIν.re).congr (Eventually.of_forall fun u => by
    simp only [massObservable_eval, RCLike.re_to_complex, Complex.ofReal_re]), ?_⟩
  simp_rw [integral_massObservable] at hT
  have hre := (Complex.continuous_re.tendsto _).comp hT
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  refine hre.congr fun k => ?_
  show ∫ x, ‖x.toFun 0‖ ^ 2 ∂((μ k).map (fun u : SmoothPeriodic (Ls k) => u.val)) =
    ∫ u, ‖u.val.toFun 0‖ ^ 2 ∂(μ k)
  rw [integral_map measurable_subtype_coe.aemeasurable continuous_massSq.aestronglyMeasurable]

/-- **H2**: `m_L(s) = L⁻¹ E_{μ_{S+s,L}} Q_{0,L} → m(s)` along positive real periods, with `‖u(0)‖²` integrable under
`μ^∞_{S+s}` (source 06_pressure_finite_anchor.tex:309-311, :321-326). -/
theorem P12_massMean_tendsto (t : FiniteTiltParameters) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal) ∧
    Tendsto (fun L : {L : ℝ // 0 < L} => L.val⁻¹ * ∫ u, periodCharge 0 L.val u.val.toFun
        ∂(massShiftFiniteLaw t L.val L.property s hs)) atTop (𝓝 (physicalMassDensity t s)) := by
  have hseq := P12_massMean_seq t s hs (fun k : ℕ => (k : ℝ) + 1)
    (fun k => by have := k.cast_nonneg (α := ℝ); linarith)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ⟨hseq.1, ?_⟩
  -- m_L = E ‖u(0)‖² (translation invariance)
  have hFG : ∀ L : {L : ℝ // 0 < L}, ∫ u, ‖u.val.toFun 0‖ ^ 2 ∂(massShiftFiniteLaw t L.val L.property s hs) =
      L.val⁻¹ * ∫ u, periodCharge 0 L.val u.val.toFun ∂(massShiftFiniteLaw t L.val L.property s hs) := by
    intro L
    haveI := massShiftFiniteLaw_isProbability t L.val L.property s hs
    rw [integral_periodCharge_zero (physicalCorrection t.physicalCoefficients (t.a₀ + s) t.a₂) L.val L.property _
      (massShiftFiniteLaw_isFourierCanonicalLimit t L.val L.property s hs), ← mul_assoc,
      inv_mul_cancel₀ L.property.ne', one_mul]
  refine Tendsto.congr hFG ?_
  -- sequential characterization of `atTop` on positive periods
  haveI : Nonempty {L : ℝ // 0 < L} := ⟨⟨1, one_pos⟩⟩
  rw [Metric.tendsto_atTop]
  by_contra hcon
  push_neg at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  choose Lk hLk hdist using fun k : ℕ => hbad ⟨(k : ℝ) + 1, by positivity⟩
  have hLk' : ∀ k : ℕ, (k : ℝ) + 1 ≤ (Lk k).val := fun k => hLk k
  have hL1 : ∀ k, 1 ≤ (Lk k).val := fun k => le_trans (by have := k.cast_nonneg (α := ℝ); linarith) (hLk' k)
  have hLt : Tendsto (fun k => (Lk k).val) atTop atTop :=
    tendsto_atTop_mono hLk' (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨-, hT⟩ := P12_massMean_seq t s hs (fun k => (Lk k).val) hL1 hLt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hT ε hε
  exact absurd (hN N le_rfl) (not_lt.2 (hdist N))

end P12H2

end NlsGge.Pressure

end


--
section P13PR05Wrap
-- ===== p2-pr05 S3 file da0dc1c6 body, verbatim =====
-- ===== wt/q1 MassAnchorFP13Conditional.lean 73fd3ca1 body, verbatim =====

/-! Conditional DEF-MASS-ANCHOR supporting results. FP13Statement is exactly
FP-13's approved type; certification of its compiled witness remains gated on
IN-BIRKHOFF and IN-SCHUR-BOUNDS. No root imports this module. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP09Probe
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
open scoped ENNReal
-- ===== P13 DEDUPE D1: PR-05 lines 33-412 removed (== base MassAnchorFP13Conditional block, blank lines aside) =====

-- ===== p2-pr05 S2 file aaf0f0d4 body, verbatim =====

/-!
STAGE0_ROUTE d65c410f).  AUTHOR artifact; independent review required.  Imports frozen modules only.
Source: 06_pressure_finite_anchor.tex, proof of thm:PR-05 (`ν_{t,L,N}`, eqs. pressure-bounded-frequency-mass,
pressure-uniform-covariance-tail, pressure-sector-vanishing).

**ROUTE NOTE O1 (D-30 candidate; the independent S1 reviewer rules).**  The uniform covariance tail
`lim_R sup_{L≥1} ∫_{(R,∞)} x^D ν_{0,L,∞}(dx) = 0` is proved here from the uniform even covariance moments
(MO-16, exported by FP-18 `gaussian_nonlinear_expectation_summable`) by the Markov bound
`x^D 1_{x>R} ≤ x^{2D+2}/R^{D+2}` (`R ≥ 1`), instead of the source's symbol-envelope/lattice-comparison argument
through IN-SYMBOL-ESTIMATES.  Same conclusion, elementary argument.  The tail of the CONVOLUTION power uses the
FP-16 measure inequality `b_{L,N}^{*r} ≤ C₀^{r-1} b_L` exactly as the source does.

Objects.  `covarianceMeasure (S + t) L N = L⁻¹ ∑_{|n|≤N} (S(ξ_n)+t)⁻¹ δ_{ξ_n}` is the source's signed-frequency
covariance measure of `γ_{S+t,L,N}`; `sectorIntegral S t L N D r = ∫ (∑ᵢ|ξᵢ|)^D d cov_{S+t,L,N}^{⊗r}` (extended
nonnegative) is the source's `J_{D,r}(t,L,N)` written on signed frequencies (`|ξ|` pushes it to `ν`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Pressure.PR05Support
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume

/-! ### Finite atomic products -/

theorem pi_finite_atomic {ι α : Type*} [Fintype ι] [DecidableEq ι] (U : Finset α) (a : α → ℝ)
    (w : ι → α → ℝ≥0∞) (hw : ∀ i j, w i j ≠ ⊤) :
    Measure.pi (fun i => ∑ j ∈ U, w i j • Measure.dirac (a j)) =
      ∑ f ∈ Fintype.piFinset (fun _ : ι => U), (∏ i, w i (f i)) • Measure.dirac (fun i => a (f i)) := by
  classical
  haveI : ∀ i, IsFiniteMeasure (∑ j ∈ U, w i j • Measure.dirac (a j)) := fun i => by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun j _ => by simpa using (hw i j).lt_top)
  refine Measure.pi_eq (μ := fun i => ∑ j ∈ U, w i j • Measure.dirac (a j)) fun s hs => ?_
  rw [Measure.finsetSum_apply]
  simp_rw [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Finset.prod_mul_distrib]
  congr 1
  simp_rw [Measure.dirac_apply' _ (hs _)]
  symm
  by_cases h : ∀ i, a (f i) ∈ s i
  · rw [Set.indicator_of_mem (show (fun i => a (f i)) ∈ Set.pi Set.univ s from fun i _ => h i)]
    exact Finset.prod_eq_one fun i _ => by rw [Set.indicator_of_mem (h i)]; rfl
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    rw [Set.indicator_of_notMem (show (fun i => a (f i)) ∉ Set.pi Set.univ s from
      fun hm => hi (hm i (Set.mem_univ i)))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Set.indicator_of_notMem hi])

theorem lintegral_pi_finite_atomic {ι α : Type*} [Fintype ι] [DecidableEq ι] (U : Finset α) (a : α → ℝ)
    (w : ι → α → ℝ≥0∞) (hw : ∀ i j, w i j ≠ ⊤) (F : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ x, F x ∂(Measure.pi (fun i => ∑ j ∈ U, w i j • Measure.dirac (a j))) =
      ∑ f ∈ Fintype.piFinset (fun _ : ι => U), (∏ i, w i (f i)) * F (fun i => a (f i)) := by
  rw [pi_finite_atomic U a w hw, lintegral_finset_sum_measure]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-! ### The shifted covariance measure and the sector integrals -/

/-- The atom weight `L⁻¹ (S(ξ_n)+t)⁻¹` of `cov_{S+t,L,N}`. -/
def covWeight (S : ℝ → ℝ) (t L : ℝ) (n : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (L * (S (physicalFrequency L n) + t)))

/-- `∫ G d cov_{S+t,L,N}^{⊗r}` for a nonnegative test `G`. -/
def sectorIntegralWith (S : ℝ → ℝ) (t L : ℝ) (N r : ℕ) (G : (Fin r → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, G x ∂(Measure.pi (fun _ : Fin r => covarianceMeasure (fun ξ => S ξ + t) L N))

/-- `J_{D,r}(t,L,N) = ∫ (∑ᵢ|ξᵢ|)^D d cov_{S+t,L,N}^{⊗r}`. -/
def sectorIntegral (S : ℝ → ℝ) (t L : ℝ) (N D r : ℕ) : ℝ≥0∞ :=
  sectorIntegralWith S t L N r (fun x => ENNReal.ofReal ((∑ i, |x i|) ^ D))

theorem sectorIntegralWith_eq (S : ℝ → ℝ) (t L : ℝ) (N r : ℕ) (G : (Fin r → ℝ) → ℝ≥0∞) :
    sectorIntegralWith S t L N r G =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => NlsGge.Pilot.symmetricModes N),
        (∏ i, covWeight S t L (f i)) * G (fun i => physicalFrequency L (f i)) := by
  unfold sectorIntegralWith covarianceMeasure
  exact lintegral_pi_finite_atomic _ _ (fun _ n => covWeight S t L n) (fun _ _ => ENNReal.ofReal_ne_top) G

theorem covWeight_anti {S : ℝ → ℝ} (hS : ∀ ξ, 0 < S ξ) {L : ℝ} (hL : 0 < L) {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (n : ℤ) : covWeight S t' L n ≤ covWeight S t L n := by
  unfold covWeight
  refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le ?_ ?_)
  · exact mul_pos hL (by linarith [hS (physicalFrequency L n)])
  · exact mul_le_mul_of_nonneg_left (by linarith) hL.le

/-- The sector integrals decrease in the mass shift. -/
theorem sectorIntegralWith_anti {S : ℝ → ℝ} (hS : ∀ ξ, 0 < S ξ) {L : ℝ} (hL : 0 < L) {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') (N r : ℕ) (G : (Fin r → ℝ) → ℝ≥0∞) :
    sectorIntegralWith S t' L N r G ≤ sectorIntegralWith S t L N r G := by
  rw [sectorIntegralWith_eq, sectorIntegralWith_eq]
  refine Finset.sum_le_sum fun f _ => mul_le_mul' ?_ le_rfl
  exact Finset.prod_le_prod' fun i _ => covWeight_anti hS hL ht htt (f i)

theorem sectorIntegral_anti {S : ℝ → ℝ} (hS : ∀ ξ, 0 < S ξ) {L : ℝ} (hL : 0 < L) {t t' : ℝ}
    (ht : 0 ≤ t) (htt : t ≤ t') (N D r : ℕ) :
    sectorIntegral S t' L N D r ≤ sectorIntegral S t L N D r :=
  sectorIntegralWith_anti hS hL ht htt N r _

/-! ### Bounded-frequency mass (eq. pressure-bounded-frequency-mass) -/

theorem card_filter_freq_le {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (N : ℕ) :
    ((NlsGge.Pilot.symmetricModes N).filter (fun n : ℤ => |physicalFrequency L n| ≤ R)).card ≤
      R * L / Real.pi + 1 := by
  set m : ℤ := ⌊R * L / (2 * Real.pi)⌋ with hm
  have hm0 : 0 ≤ m := Int.floor_nonneg.2 (by positivity)
  have hsub : (NlsGge.Pilot.symmetricModes N).filter (fun n : ℤ => |physicalFrequency L n| ≤ R) ⊆
      Finset.Icc (-m) m := by
    intro n hn
    have hn' := (Finset.mem_filter.1 hn).2
    have hpi : 0 < Real.pi := Real.pi_pos
    have habs : |(n : ℝ)| ≤ R * L / (2 * Real.pi) := by
      unfold physicalFrequency at hn'
      rw [abs_div, abs_of_pos hL, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        div_le_iff₀ hL] at hn'
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h1 : (n : ℝ) ≤ R * L / (2 * Real.pi) := (le_abs_self _).trans habs
    have h2 : -(n : ℝ) ≤ R * L / (2 * Real.pi) := (neg_le_abs _).trans habs
    have h1' : n ≤ m := Int.le_floor.2 h1
    have h2' : -n ≤ m := Int.le_floor.2 (by push_cast; exact h2)
    exact Finset.mem_Icc.2 ⟨by omega, h1'⟩
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Icc] at hcard
  have hc : ((Finset.Icc (-m) m).card : ℝ) = 2 * (m : ℝ) + 1 := by
    rw [Int.card_Icc]
    have h1 : (m + 1 - -m).toNat = (2 * m + 1).toNat := by congr 1; ring
    have h2 : (((2 * m + 1).toNat : ℕ) : ℤ) = 2 * m + 1 := Int.toNat_of_nonneg (by omega)
    have h3 : ((((2 * m + 1).toNat : ℕ) : ℤ) : ℝ) = ((2 * m + 1 : ℤ) : ℝ) := by rw [h2]
    rw [h1]
    have h4 : (((2 * m + 1).toNat : ℕ) : ℝ) = ((((2 * m + 1).toNat : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h4, h3]
    push_cast; ring
  have hmle : (m : ℝ) ≤ R * L / (2 * Real.pi) := Int.floor_le _
  have hcard' : ((((NlsGge.Pilot.symmetricModes N).filter
      (fun n : ℤ => |physicalFrequency L n| ≤ R)).card : ℕ) : ℝ) ≤ ((Finset.Icc (-m) m).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  calc _ ≤ ((Finset.Icc (-m) m).card : ℝ) := hcard'
    _ = 2 * (m : ℝ) + 1 := hc
    _ ≤ 2 * (R * L / (2 * Real.pi)) + 1 := by linarith
    _ = R * L / Real.pi + 1 := by field_simp

/-- `cov_{S+t,L,N}{|ξ| ≤ R} ≤ (1 + R/π)/(η+t)` for `L ≥ 1`, `S ≥ η`. -/
theorem mass_below_le {S : ℝ → ℝ} {η : ℝ} (hη : 0 < η) (hSη : ∀ ξ, η ≤ S ξ) {L R t : ℝ} (hL : 1 ≤ L)
    (hR : 0 ≤ R) (ht : 0 ≤ t) (N : ℕ) :
    ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        (if |physicalFrequency L n| ≤ R then covWeight S t L n else 0) ≤
      ENNReal.ofReal ((1 + R / Real.pi) / (η + t)) := by
  have hL0 : 0 < L := by linarith
  rw [← Finset.sum_filter]
  unfold covWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ =>
    div_nonneg zero_le_one (mul_nonneg hL0.le (by linarith [hSη (physicalFrequency L n)])))]
  refine ENNReal.ofReal_le_ofReal ?_
  set F := (NlsGge.Pilot.symmetricModes N).filter (fun n : ℤ => |physicalFrequency L n| ≤ R)
  have hterm : ∀ n ∈ F, 1 / (L * (S (physicalFrequency L n) + t)) ≤ 1 / (L * (η + t)) := fun n _ =>
    one_div_le_one_div_of_le (mul_pos hL0 (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith [hSη (physicalFrequency L n)]) hL0.le)
  calc ∑ n ∈ F, 1 / (L * (S (physicalFrequency L n) + t)) ≤ ∑ _n ∈ F, 1 / (L * (η + t)) :=
        Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * (1 / (L * (η + t))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R * L / Real.pi + 1) * (1 / (L * (η + t))) :=
        mul_le_mul_of_nonneg_right (card_filter_freq_le hL0 hR N)
          (div_nonneg zero_le_one (mul_nonneg hL0.le (by linarith)))
    _ = (R / Real.pi + 1 / L) / (η + t) := by
        have h1 : L ≠ 0 := hL0.ne'
        have h2 : η + t ≠ 0 := by linarith
        have h3 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
    _ ≤ (1 + R / Real.pi) / (η + t) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL
        linarith

/-! ### Near/far splitting -/

/-- Near part: `∫_{∑|ξ|≤R} (∑|ξ|)^D ≤ R^D · cov{|ξ|≤R}^r`. -/
theorem sector_near_le (S : ℝ → ℝ) (t L : ℝ) (N D r : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    sectorIntegralWith S t L N r (fun x => if ∑ i, |x i| ≤ R then ENNReal.ofReal ((∑ i, |x i|) ^ D) else 0) ≤
      ENNReal.ofReal (R ^ D) * (∑ n ∈ NlsGge.Pilot.symmetricModes N,
        (if |physicalFrequency L n| ≤ R then covWeight S t L n else 0)) ^ r := by
  classical
  rw [sectorIntegralWith_eq]
  have hprod : (∑ n ∈ NlsGge.Pilot.symmetricModes N,
      (if |physicalFrequency L n| ≤ R then covWeight S t L n else 0)) ^ r =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => NlsGge.Pilot.symmetricModes N),
        ∏ i, (if |physicalFrequency L (f i)| ≤ R then covWeight S t L (f i) else 0) := by
    rw [← Fin.prod_const, Finset.prod_univ_sum]
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases h : ∑ i, |physicalFrequency L (f i)| ≤ R
  · rw [if_pos h]
    have hall : ∀ i, |physicalFrequency L (f i)| ≤ R := fun i =>
      (Finset.single_le_sum (f := fun j => |physicalFrequency L (f j)|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)).trans h
    rw [Finset.prod_congr rfl (fun i _ => if_pos (hall i)), mul_comm (ENNReal.ofReal (R ^ D))]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) h D))
  · rw [if_neg h, mul_zero]
    exact zero_le'

/-! ### Uniform constants (FP-16, MO-16) and the uniform far tail -/

theorem covariance_constants {p b B η : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReferenceWith p b σ B η) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      (∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, ∀ r : ℕ, 1 ≤ r →
        (Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries σ) L N)).map
            (fun x : Fin r → ℝ => ∑ i, x i) ≤
          ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries σ) L) ∧
      (∀ L : ℝ, 1 ≤ L → ∀ j : ℕ,
        covarianceMoment (evenSeries σ) L (2 * j) ≤
          ENNReal.ofReal (C₁ * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1)))) := by
  have hlow : ∀ r, η * factorialSymbol p b r ≤ evenSeries σ r := hσ.le_evenSeries (by linarith)
  obtain ⟨hB, hη, hbd, -, -⟩ := hσ
  obtain ⟨C₀, hC₀, hFP16, -⟩ := gaussian_word_bound p b B η hp hb hB hη
  obtain ⟨C, C₀', C₁, -, -, hC₁, -, hall⟩ := gaussian_nonlinear_expectation_summable p b B η hp hb hB hη
  refine ⟨C₀, C₁, hC₀, hC₁, fun L hL N r hr => ((hFP16 σ hbd hlow L hL N).2.2 r hr).1, fun L hL j => ?_⟩
  obtain ⟨hfin, hle⟩ := (hall σ hbd hlow L hL 0).1 j
  rw [← ENNReal.ofReal_toReal hfin.ne]
  exact ENNReal.ofReal_le_ofReal hle

/-- Far part at the reference mass: the FP-16 measure inequality and the Markov tail. -/
theorem sector_far_zero_le {p b B η : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReferenceWith p b σ B η) {C₀ C₁ : ℝ}
    (hmap : ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ, ∀ r : ℕ, 1 ≤ r →
        (Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries σ) L N)).map
            (fun x : Fin r → ℝ => ∑ i, x i) ≤
          ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries σ) L)
    (hmom : ∀ L : ℝ, 1 ≤ L → ∀ j : ℕ,
        covarianceMoment (evenSeries σ) L (2 * j) ≤
          ENNReal.ofReal (C₁ * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))))
    {L : ℝ} (hL : 1 ≤ L) (N D r : ℕ) (hr : 1 ≤ r) {R : ℝ} (hR : 1 ≤ R) :
    sectorIntegralWith (evenSeries σ) 0 L N r
        (fun x => if R < ∑ i, |x i| then ENNReal.ofReal ((∑ i, |x i|) ^ D) else 0) ≤
      ENNReal.ofReal (C₀ ^ (r - 1)) * (ENNReal.ofReal ((R ^ (D + 2))⁻¹) *
        ENNReal.ofReal (C₁ * (b ^ (2 * (D + 1)))⁻¹ * (((D + 1).factorial : ℝ) ^ p) *
          ((((D + 1 : ℕ) : ℝ) + 1) ^ (p / 2 - 1)))) := by
  have hL0 : 0 < L := by linarith
  have hcov : covarianceMeasure (fun ξ => evenSeries σ ξ + 0) L N = covarianceMeasure (evenSeries σ) L N := by
    congr 1; funext ξ; ring
  set h : ℝ → ℝ≥0∞ := fun y => if R < y then ENNReal.ofReal (y ^ D) else 0 with hh
  have hhm : Measurable h := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp (measurable_id.pow_const D)
  have habs : Measurable (fun x : Fin r → ℝ => fun i => |x i|) := by fun_prop
  have hsum : Measurable (fun x : Fin r → ℝ => ∑ i, x i) := by fun_prop
  -- transport to the absolute measures and to the sum
  have e1 : sectorIntegralWith (evenSeries σ) 0 L N r
        (fun x => if R < ∑ i, |x i| then ENNReal.ofReal ((∑ i, |x i|) ^ D) else 0) =
      ∫⁻ y, h y ∂((Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries σ) L N)).map
        (fun x : Fin r → ℝ => ∑ i, x i)) := by
    unfold sectorIntegralWith
    rw [hcov, lintegral_map hhm hsum]
    unfold absoluteCovarianceMeasure
    rw [← pi_map_absolute, lintegral_map (f := fun a : Fin r → ℝ => h (∑ i, a i)) (hhm.comp hsum) habs]
  -- Markov: h y ≤ y^{2(D+1)}/R^{D+2}
  have hmark : ∀ y, h y ≤ ENNReal.ofReal ((R ^ (D + 2))⁻¹) * ENNReal.ofReal (y ^ (2 * (D + 1))) := by
    intro y
    simp only [hh]
    split_ifs with hy
    · rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hy0 : 0 < y := by linarith
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1 : R ^ (D + 2) ≤ y ^ (D + 2) := pow_le_pow_left₀ (by linarith) hy.le _
      calc y ^ D * R ^ (D + 2) ≤ y ^ D * y ^ (D + 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = y ^ (2 * (D + 1)) := by rw [← pow_add]; congr 1; ring
    · exact zero_le'
  rw [e1]
  calc ∫⁻ y, h y ∂((Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries σ) L N)).map
        (fun x : Fin r → ℝ => ∑ i, x i))
      ≤ ∫⁻ y, ENNReal.ofReal ((R ^ (D + 2))⁻¹) * ENNReal.ofReal (y ^ (2 * (D + 1)))
          ∂(ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries σ) L) :=
        lintegral_mono' (hmap L hL N r hr) hmark
    _ = ENNReal.ofReal (C₀ ^ (r - 1)) * (ENNReal.ofReal ((R ^ (D + 2))⁻¹) *
          covarianceMoment (evenSeries σ) L (2 * (D + 1))) := by
        rw [lintegral_smul_measure, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          covarianceMoment_eq_lintegral hL0, smul_eq_mul]
    _ ≤ _ := by gcongr; exact hmom L hL (D + 1)

/-! ### Sector vanishing (eq. pressure-sector-vanishing) -/

/-- `sup_{L≥1,N} J_{D,r}(t,L,N) → 0` as `t → ∞`: first choose `R`, then `t`. -/
theorem sectorIntegral_vanishing {p b B η : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReferenceWith p b σ B η) (D r : ℕ) (hr : 1 ≤ r) :
    ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
      sectorIntegral (evenSeries σ) t L N D r ≤ ENNReal.ofReal δ := by
  intro δ hδ
  obtain ⟨C₀, C₁, hC₀, hC₁, hmap, hmom⟩ := covariance_constants hp hb hσ
  have hη : 0 < η := hσ.2.1
  have hSpos : ∀ ξ, 0 < evenSeries σ ξ := IsConvexReference.evenSeries_pos (by linarith) ⟨B, η, hσ⟩
  have hSη : ∀ ξ, η ≤ evenSeries σ ξ := fun ξ => by
    have h1 := hσ.le_evenSeries (by linarith) ξ
    have h2 := factorialSymbol_one_le (b := b) (by linarith : (0 : ℝ) < p) ξ
    nlinarith
  set M : ℝ := C₁ * (b ^ (2 * (D + 1)))⁻¹ * (((D + 1).factorial : ℝ) ^ p) *
    ((((D + 1 : ℕ) : ℝ) + 1) ^ (p / 2 - 1)) with hM
  have hM0 : 0 ≤ M := by positivity
  set K : ℝ := C₀ ^ (r - 1) * M with hK
  have hK0 : 0 ≤ K := by positivity
  set R : ℝ := max 1 (2 * K / δ + 1) with hRdef
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hfar : K * (R ^ (D + 2))⁻¹ ≤ δ / 2 := by
    have hRD : R ≤ R ^ (D + 2) := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ (D + 2) := pow_le_pow_right₀ hR1 (by omega)
    have hR2 : 2 * K / δ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hKR : K ≤ δ / 2 * R := by
      rw [div_lt_iff₀ hδ] at hR2; nlinarith
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  set A : ℝ := 1 + R / Real.pi with hA
  have hA0 : 0 < A := by positivity
  set q : ℝ := min 1 (δ / (2 * (R ^ D + 1))) with hq
  have hq0 : 0 < q := lt_min one_pos (by positivity)
  have hq1 : q ≤ 1 := min_le_left _ _
  have hqR : R ^ D * q ≤ δ / 2 := by
    have h1 : q ≤ δ / (2 * (R ^ D + 1)) := min_le_right _ _
    have hRD0 : 0 ≤ R ^ D := by positivity
    calc R ^ D * q ≤ (R ^ D + 1) * (δ / (2 * (R ^ D + 1))) :=
          mul_le_mul (by linarith) h1 hq0.le (by positivity)
      _ = δ / 2 := by field_simp
  refine ⟨A / q, by positivity, fun t ht L hL N => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hL0 : 0 < L := by linarith
  -- split the integrand
  have hsplit : sectorIntegral (evenSeries σ) t L N D r ≤
      sectorIntegralWith (evenSeries σ) t L N r
          (fun x => if ∑ i, |x i| ≤ R then ENNReal.ofReal ((∑ i, |x i|) ^ D) else 0) +
        sectorIntegralWith (evenSeries σ) t L N r
          (fun x => if R < ∑ i, |x i| then ENNReal.ofReal ((∑ i, |x i|) ^ D) else 0) := by
    unfold sectorIntegral
    rw [sectorIntegralWith_eq, sectorIntegralWith_eq, sectorIntegralWith_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun f _ => ?_
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    by_cases h : ∑ i, |physicalFrequency L (f i)| ≤ R
    · rw [if_pos h, if_neg (not_lt.2 h), add_zero]
    · rw [if_neg h, if_pos (not_le.1 h), zero_add]
  -- near part
  have hnear := sector_near_le (evenSeries σ) t L N D r hR0.le
  have hmass := mass_below_le hη hSη hL hR0.le ht0 N
  have hratio : A / (η + t) ≤ q := by
    rw [div_le_iff₀ (by linarith)]
    have : A ≤ q * t := by
      have := (div_le_iff₀ hq0).1 ht
      linarith
    nlinarith
  have hnear' : sectorIntegralWith (evenSeries σ) t L N r
      (fun x => if ∑ i, |x i| ≤ R then ENNReal.ofReal ((∑ i, |x i|) ^ D) else 0) ≤ ENNReal.ofReal (δ / 2) := by
    refine hnear.trans ?_
    calc ENNReal.ofReal (R ^ D) * (∑ n ∈ NlsGge.Pilot.symmetricModes N,
          (if |physicalFrequency L n| ≤ R then covWeight (evenSeries σ) t L n else 0)) ^ r
        ≤ ENNReal.ofReal (R ^ D) * (ENNReal.ofReal (A / (η + t))) ^ r := by gcongr
      _ = ENNReal.ofReal (R ^ D * (A / (η + t)) ^ r) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (δ / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hx0 : 0 ≤ A / (η + t) := by positivity
          have hx1 : A / (η + t) ≤ 1 := hratio.trans hq1
          have hpow : (A / (η + t)) ^ r ≤ A / (η + t) := by
            calc (A / (η + t)) ^ r ≤ (A / (η + t)) ^ 1 := pow_le_pow_of_le_one hx0 hx1 hr
              _ = A / (η + t) := pow_one _
          calc R ^ D * (A / (η + t)) ^ r ≤ R ^ D * q :=
                mul_le_mul_of_nonneg_left (hpow.trans hratio) (by positivity)
            _ ≤ δ / 2 := hqR
  -- far part
  have hfar' : sectorIntegralWith (evenSeries σ) t L N r
      (fun x => if R < ∑ i, |x i| then ENNReal.ofReal ((∑ i, |x i|) ^ D) else 0) ≤ ENNReal.ofReal (δ / 2) := by
    refine (sectorIntegralWith_anti hSpos hL0 le_rfl ht0 N r _).trans ?_
    refine (sector_far_zero_le hp hb hσ hmap hmom hL N D r hr hR1).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc C₀ ^ (r - 1) * ((R ^ (D + 2))⁻¹ * M) = K * (R ^ (D + 2))⁻¹ := by rw [hK]; ring
      _ ≤ δ / 2 := hfar
  calc sectorIntegral (evenSeries σ) t L N D r ≤ _ := hsplit
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hnear' hfar'
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

/-- Uniform bound at the reference mass, for even powers: the FP-16 integral bound and MO-16. -/
theorem sectorIntegral_zero_le {p b B η : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReferenceWith p b σ B η) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ ∀ L : ℝ, 1 ≤ L → ∀ N j r : ℕ, 1 ≤ r →
      sectorIntegral (evenSeries σ) 0 L N (2 * j) r ≤
        ENNReal.ofReal (C₀ ^ (r - 1) *
          (C₁ * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1)))) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hmap, hmom⟩ := covariance_constants hp hb hσ
  refine ⟨C₀, C₁, hC₀, hC₁, fun L hL N j r hr => ?_⟩
  have hL0 : 0 < L := by linarith
  have hcov : covarianceMeasure (fun ξ => evenSeries σ ξ + 0) L N = covarianceMeasure (evenSeries σ) L N := by
    congr 1; funext ξ; ring
  have hsum : Measurable (fun x : Fin r → ℝ => ∑ i, x i) := by fun_prop
  have habs : Measurable (fun x : Fin r → ℝ => fun i => |x i|) := by fun_prop
  have hpow : Measurable (fun y : ℝ => ENNReal.ofReal (y ^ (2 * j))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  have e1 : sectorIntegral (evenSeries σ) 0 L N (2 * j) r =
      ∫⁻ y, ENNReal.ofReal (y ^ (2 * j)) ∂((Measure.pi (fun _ : Fin r =>
        absoluteCovarianceMeasure (evenSeries σ) L N)).map (fun x : Fin r → ℝ => ∑ i, x i)) := by
    unfold sectorIntegral sectorIntegralWith
    rw [hcov, lintegral_map hpow hsum]
    unfold absoluteCovarianceMeasure
    rw [← pi_map_absolute, lintegral_map (f := fun a : Fin r → ℝ => ENNReal.ofReal ((∑ i, a i) ^ (2 * j)))
      (hpow.comp hsum) habs]
  rw [e1]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (y ^ (2 * j))
          ∂(ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries σ) L) :=
        lintegral_mono' (hmap L hL N r hr) le_rfl
    _ = ENNReal.ofReal (C₀ ^ (r - 1)) * covarianceMoment (evenSeries σ) L (2 * j) := by
        rw [lintegral_smul_measure, covarianceMoment_eq_lintegral hL0, smul_eq_mul]
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        gcongr
        exact hmom L hL j

end NlsGge.Pressure.PR05Support


/-!
independent review required.  Appended by tools/build_s2.py to the byte-identical stage-S1 file (f341bd6b).
Source (proof of thm:PR-05): `B_{j,k}(t) = sup_{L≥1,N≥0} |s_{j+k}| · (positive word-and-pairing majorant)`,
`ε(t) = Σ_{j≥0,k≥1} B_{j,k}(t)`, finite, nonnegative, nonincreasing, `ε(t) → 0` (finite-set argument).
The positive majorant of the sector `(n,k)`, `n = j+k`, is `4^k (k+1)! · 8^k C(n,k) · J_{2j,k+1}` (the FP-17 path,
pairing and placement counts of `candidate_absoluteContributions_bound` before its convolution bound), so
`B_{j,k}(t) = |σ_{j+k}| · sectorCoeff j k · sup_{L≥1,N} J_{2j,k+1}(t,L,N)`.  The index `k ≥ 1` is written `k+1`. ===== -/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

namespace NlsGge.Pressure.PR05Support
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume

/-- `sup_{L≥1,N} J_{D,r}(t,L,N)` (extended nonnegative). -/
def sectorSup (S : ℝ → ℝ) (t : ℝ) (D r : ℕ) : ℝ≥0∞ :=
  ⨆ (L : ℝ) (_ : 1 ≤ L) (N : ℕ), sectorIntegral S t L N D r

/-- Path, pairing and placement count `4^k (k+1)! · 8^k C(j+k,k)`. -/
def sectorCoeff (j k : ℕ) : ℝ :=
  (4 : ℝ) ^ k * ((k + 1).factorial : ℝ) * ((8 : ℝ) ^ k * ((j + k).choose k : ℝ))

theorem sectorCoeff_nonneg (j k : ℕ) : 0 ≤ sectorCoeff j k := by unfold sectorCoeff; positivity

/-- `B_{j,k+1}(t)`. -/
def anchorTerm (σ : ℕ → ℝ) (t : ℝ) (jk : ℕ × ℕ) : ℝ :=
  |σ (jk.1 + (jk.2 + 1))| * sectorCoeff jk.1 (jk.2 + 1) *
    (sectorSup (evenSeries σ) t (2 * jk.1) (jk.2 + 2)).toReal

/-- `ε(t) = Σ_{j≥0,k≥1} B_{j,k}(t)`. -/
def anchorEps (σ : ℕ → ℝ) (t : ℝ) : ℝ := ∑' jk : ℕ × ℕ, anchorTerm σ t jk

theorem sectorIntegral_le_sectorSup (S : ℝ → ℝ) (t : ℝ) {L : ℝ} (hL : 1 ≤ L) (N D r : ℕ) :
    sectorIntegral S t L N D r ≤ sectorSup S t D r :=
  le_iSup₂_of_le L hL (le_iSup (fun N => sectorIntegral S t L N D r) N)

theorem anchorTerm_nonneg (σ : ℕ → ℝ) (t : ℝ) (jk : ℕ × ℕ) : 0 ≤ anchorTerm σ t jk := by
  unfold anchorTerm
  exact mul_nonneg (mul_nonneg (abs_nonneg _) (sectorCoeff_nonneg _ _)) ENNReal.toReal_nonneg

/-- The anchor-error package: finite sectors, summable majorant, antitone, vanishing. -/
theorem anchorEps_properties {p b B η : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReferenceWith p b σ B η) :
    (∀ t, 0 ≤ t → ∀ jk : ℕ × ℕ, sectorSup (evenSeries σ) t (2 * jk.1) (jk.2 + 2) < ⊤) ∧
    (∀ t, 0 ≤ t → Summable (anchorTerm σ t)) ∧
    (∀ t, 0 ≤ t → 0 ≤ anchorEps σ t) ∧
    AntitoneOn (anchorEps σ) (Set.Ici 0) ∧
    Tendsto (anchorEps σ) atTop (𝓝 0) := by
  obtain ⟨C₀, C₁, hC₀, hC₁, hzero⟩ := sectorIntegral_zero_le hp hb hσ
  have hB : 0 < B := hσ.1
  have hSpos : ∀ ξ, 0 < evenSeries σ ξ := IsConvexReference.evenSeries_pos (by linarith) ⟨B, η, hσ⟩
  have hbd : ∀ j, |σ j| ≤ B * factorialWeight p b j := hσ.2.2.1
  set Mb : ℕ → ℝ := fun j => C₁ * (b ^ (2 * j))⁻¹ * ((j.factorial : ℝ) ^ p) * (((j : ℝ) + 1) ^ (p / 2 - 1))
    with hMb
  have hMb0 : ∀ j, 0 ≤ Mb j := fun j => by simp only [hMb]; positivity
  -- uniform bound of the sector supremum at t ≥ 0 by its value at 0
  have hsup_le : ∀ t, 0 ≤ t → ∀ j r : ℕ, 1 ≤ r →
      sectorSup (evenSeries σ) t (2 * j) r ≤ ENNReal.ofReal (C₀ ^ (r - 1) * Mb j) := by
    intro t ht j r hr
    refine iSup₂_le fun L hL => iSup_le fun N => ?_
    exact (sectorIntegral_anti hSpos (by linarith) le_rfl ht N (2 * j) r).trans (hzero L hL N j r hr)
  have hfin : ∀ t, 0 ≤ t → ∀ jk : ℕ × ℕ, sectorSup (evenSeries σ) t (2 * jk.1) (jk.2 + 2) < ⊤ :=
    fun t ht jk => (hsup_le t ht jk.1 (jk.2 + 2) (by omega)).trans_lt ENNReal.ofReal_lt_top
  -- antitone sector suprema
  have hsup_anti : ∀ t t', 0 ≤ t → t ≤ t' → ∀ D r, sectorSup (evenSeries σ) t' D r ≤ sectorSup (evenSeries σ) t D r :=
    fun t t' ht htt D r => iSup₂_le fun L hL => iSup_le fun N =>
      (sectorIntegral_anti hSpos (by linarith) ht htt N D r).trans (sectorIntegral_le_sectorSup _ _ hL N D r)
  have hterm_anti : ∀ t t', 0 ≤ t → t ≤ t' → ∀ jk, anchorTerm σ t' jk ≤ anchorTerm σ t jk := by
    intro t t' ht htt jk
    unfold anchorTerm
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (sectorCoeff_nonneg _ _))
    exact ENNReal.toReal_mono (hfin t ht jk).ne (hsup_anti t t' ht htt _ _)
  -- the FP-18 majorant at t = 0
  set a : ℝ := 32 * C₀ * b ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  set maj : ℕ × ℕ → ℝ := fun jk => B * C₁ * a ^ (jk.2 + 1) * (((jk.2 + 1 : ℕ) : ℝ) + 1) *
    (((jk.1 : ℝ) + 1) ^ (p / 2 - 1)) * ((jk.1.factorial : ℝ) / ((jk.1 + (jk.2 + 1)).factorial : ℝ)) ^ (p - 1)
    with hmaj
  have hterm_maj : ∀ jk, anchorTerm σ 0 jk ≤ maj jk := by
    intro jk
    obtain ⟨j, k⟩ := jk
    have hK := hsup_le 0 le_rfl j (k + 2) (by omega)
    have hK' : (sectorSup (evenSeries σ) 0 (2 * j) (k + 2)).toReal ≤ C₀ ^ (k + 1) * Mb j := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK
      rwa [ENNReal.toReal_ofReal (by have := hMb0 j; positivity)] at this
    set T : ℝ := sectorCoeff j (k + 1) * (sectorSup (evenSeries σ) 0 (2 * j) (k + 2)).toReal with hT
    have hT0 : 0 ≤ T := mul_nonneg (sectorCoeff_nonneg _ _) ENNReal.toReal_nonneg
    have hTle : |T| ≤ (32 * C₀) ^ (k + 1) * (((k + 1 + 1).factorial : ℕ) : ℝ) *
        (((j + (k + 1)).choose (k + 1) : ℕ) : ℝ) * Mb j := by
      rw [abs_of_nonneg hT0, ← gaussian_word_constants C₀ (Mb j) (j + (k + 1)) (k + 1)]
      simp only [hT, sectorCoeff]
      have hc : 0 ≤ (4 : ℝ) ^ (k + 1) * ((k + 1 + 1).factorial : ℝ) * (8 : ℝ) ^ (k + 1) *
          ((j + (k + 1)).choose (k + 1) : ℝ) := by positivity
      calc (4 : ℝ) ^ (k + 1) * ((k + 1 + 1).factorial : ℝ) * ((8 : ℝ) ^ (k + 1) * ((j + (k + 1)).choose (k + 1) : ℝ)) *
            (sectorSup (evenSeries σ) 0 (2 * j) (k + 2)).toReal
          ≤ (4 : ℝ) ^ (k + 1) * ((k + 1 + 1).factorial : ℝ) * ((8 : ℝ) ^ (k + 1) * ((j + (k + 1)).choose (k + 1) : ℝ)) *
            (C₀ ^ (k + 1) * Mb j) := mul_le_mul_of_nonneg_left hK' (by positivity)
        _ = _ := by ring
    have halg := NlsGge.Signed.NonlinearSummableAux.sector_majorant_algebra hp hb hB.le hC₀.le hC₁.le j (k + 1)
      (by omega) (σ (j + (k + 1))) T (Mb j) (hbd (j + (k + 1))) hTle (hMb0 j) le_rfl
    rw [abs_of_nonneg hT0] at halg
    calc anchorTerm σ 0 (j, k) = |σ (j + (k + 1))| * T := by simp only [anchorTerm, hT]; ring
      _ ≤ _ := halg
  -- summability of the majorant (FP-18's U·V domination, for this C₀, C₁)
  have hp1 : 0 < p - 1 := by linarith
  set U : ℕ → ℝ := fun j => (((j : ℝ) + 1) ^ (p / 2))⁻¹ with hU
  set V : ℕ → ℝ := fun k => a ^ k * ((k : ℝ) + 1) / ((k.factorial : ℝ) ^ (p - 1)) with hV
  have hU0 : ∀ j, 0 ≤ U j := fun j => by simp only [hU]; positivity
  have hV0 : ∀ k, 0 ≤ V k := fun k => by simp only [hV]; positivity
  have hUs : Summable U := NlsGge.Signed.NonlinearSummableAux.summable_shift_rpow_inv (s := p / 2) (by linarith)
  have hVs : Summable V := by
    have := NlsGge.Signed.NonlinearSummableAux.summable_geom_succ_div_factorial_rpow a (p - 1) hp1
    simpa [abs_of_nonneg ha0] using this
  have hUV : ∀ j k : ℕ, 1 ≤ k →
      B * C₁ * a ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
          ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1) ≤ B * C₁ * (V k * U j) := by
    intro j k hk
    have h1 := NlsGge.Signed.NonlinearSummableAux.factorial_ratio_rpow_le j k hk hp1
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hexp : ((j : ℝ) + 1) ^ (p / 2 - 1) * ((((j : ℝ) + 1) ^ (p - 1))⁻¹) = U j := by
      simp only [hU]
      rw [← Real.rpow_neg hj1.le, ← Real.rpow_add hj1, ← Real.rpow_neg hj1.le]
      congr 1; ring
    calc B * C₁ * a ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
          ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) ^ (p - 1)
        ≤ B * C₁ * a ^ k * ((k : ℝ) + 1) * (((j : ℝ) + 1) ^ (p / 2 - 1)) *
          (((k.factorial : ℝ) ^ (p - 1))⁻¹ * ((((j : ℝ) + 1) ^ (p - 1))⁻¹)) := by gcongr
      _ = B * C₁ * (V k * U j) := by
        rw [← hexp]; simp only [hV]; field_simp
  have hmaj_s : Summable maj := by
    have hVs1 : Summable (fun k : ℕ => V (k + 1)) := (summable_nat_add_iff 1).2 hVs
    have hprod : Summable (fun jk : ℕ × ℕ => U jk.1 * V (jk.2 + 1)) :=
      Summable.mul_of_nonneg hUs hVs1 (fun j => hU0 j) (fun k => hV0 _)
    refine Summable.of_nonneg_of_le (fun jk => ?_) (fun jk => ?_) (hprod.mul_left (B * C₁))
    · simp only [hmaj]; positivity
    · have := hUV jk.1 (jk.2 + 1) (by omega)
      calc maj jk ≤ B * C₁ * (V (jk.2 + 1) * U jk.1) := by simpa [hmaj] using this
        _ = B * C₁ * (U jk.1 * V (jk.2 + 1)) := by ring
  have hterm_bound : ∀ t, 0 ≤ t → ∀ jk, anchorTerm σ t jk ≤ maj jk := fun t ht jk =>
    (hterm_anti 0 t le_rfl ht jk).trans (hterm_maj jk)
  have hsum : ∀ t, 0 ≤ t → Summable (anchorTerm σ t) := fun t ht =>
    Summable.of_nonneg_of_le (anchorTerm_nonneg σ t) (hterm_bound t ht) hmaj_s
  refine ⟨hfin, hsum, fun t ht => tsum_nonneg (anchorTerm_nonneg σ t), ?_, ?_⟩
  · intro t ht t' ht' htt
    exact Summable.tsum_le_tsum (fun jk => hterm_anti t t' ht htt jk) (hsum t' (le_trans ht htt)) (hsum t ht)
  · -- dominated convergence for series
    have hlim : ∀ jk : ℕ × ℕ, Tendsto (fun t => anchorTerm σ t jk) atTop (𝓝 0) := by
      intro jk
      have hK : Tendsto (fun t => (sectorSup (evenSeries σ) t (2 * jk.1) (jk.2 + 2)).toReal) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨T, hT0, hT⟩ := sectorIntegral_vanishing hp hb hσ (2 * jk.1) (jk.2 + 2) (by omega)
          (δ / 2) (by positivity)
        refine ⟨T, fun t ht => ?_⟩
        have hle : sectorSup (evenSeries σ) t (2 * jk.1) (jk.2 + 2) ≤ ENNReal.ofReal (δ / 2) :=
          iSup₂_le fun L hL => iSup_le fun N => hT t ht L hL N
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rw [ENNReal.toReal_ofReal (by positivity)] at h1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
        linarith
      have := hK.const_mul (|σ (jk.1 + (jk.2 + 1))| * sectorCoeff jk.1 (jk.2 + 1))
      rw [mul_zero] at this
      exact this
    have h := tendsto_tsum_of_dominated_convergence (f := fun t jk => anchorTerm σ t jk)
      (g := fun _ => (0 : ℝ)) (bound := maj) hmaj_s hlim
      (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht jk
        rw [Real.norm_eq_abs, abs_of_nonneg (anchorTerm_nonneg σ t jk)]
        exact hterm_bound t ht jk)
    simp only [tsum_zero] at h
    exact h

end NlsGge.Pressure.PR05Support


/-!
2026-11-24).  AUTHOR artifact; independent review required.  Built by tools/build_s3.py.
* (N1, R40 S2 review) `abs_wordSector_le_sectorIntegral`: `|T_{n,k}| ≤ sectorCoeff (n−k) k · J_{2(n−k),k+1}` for the
  Gaussian of ANY positive symbol, from the FP-17 contribution bounds (`abs_wordSectorCoefficient_le`,
  `sum_abs_contribution_le_finite_moment`, path count `binary_path_family_card_le` ≤ 4^k, pairing count
  `labelled_proper_pairing_card` = (k+1)!), i.e. EXACTLY the counts of S2's `sectorCoeff`.
* Bridge: the PR-05 cutoff Gaussian on `CP7FP08Probe.FourierCoordinates N` is the image of the countable coordinate
  law under restriction (`countableComplexGaussian_map_finiteRestriction`); `fourierSynthesis ∘ restrict =
  fourierPartial`; Parseval (`fourierPartial_parseval_iteratedDeriv`) turns `R_j` into `Q_j − D_j`.
* The potential coefficients `σ` and the Gaussian reference `τ = S+t` (`physicalCorrection σ t 0`) give the same
  remainder series termwise (`R_0 = 0`).  Integrability and the signed interchange are the frozen MO-13 lemmas
  (`gaussian_full_nonlinear_remainder_bound` applied at `τ`, `gaussian_nonlinear_charge_expectation`).
* `cutoff_potential_bound`: for `t ≥ 0`, `L ≥ 1`, every `N`: pointwise summability, integrability and
  `L⁻¹ |E 𝒱| ≤ anchorEps σ t`.  Summable/Integrable conjuncts are proved before the expectation bound. ===== -/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

namespace NlsGge.Pressure.PR05Support
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive
open NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-! ### N1: the sector bound with the counts of `sectorCoeff` -/

theorem integral_sum_abs_pow_eq_toReal {ι : Type*} [Fintype ι] (μ : Measure ℝ) [IsFiniteMeasure μ] (d : ℕ) :
    (∫ x : ι → ℝ, (∑ i, |x i|) ^ d ∂Measure.pi (fun _ => μ)) =
      (∫⁻ x : ι → ℝ, ENNReal.ofReal ((∑ i, |x i|) ^ d) ∂Measure.pi (fun _ => μ)).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (Continuous.aestronglyMeasurable (by fun_prop))]

theorem abs_wordSector_le_sectorIntegral (S : ℝ → ℝ) (hS : ∀ ξ, 0 < S ξ) (L : ℝ) (hL : 0 < L) (N n k : ℕ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    |wordSectorCoefficient S L N n k| ≤ sectorCoeff (n - k) k *
      (∫⁻ x : Fin (k + 1) → ℝ, ENNReal.ofReal ((∑ i, |x i|) ^ (2 * (n - k)))
        ∂Measure.pi (fun _ => covarianceMeasure S L N)).toReal := by
  classical
  have hS' : ∀ j ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L j) := fun j _ => hS _
  refine (GaussianWordDraft.abs_wordSectorCoefficient_le S L hL N hS' n k).trans ?_
  set Jr : ℝ := (∫⁻ x : Fin (k + 1) → ℝ, ENNReal.ofReal ((∑ i, |x i|) ^ (2 * (n - k)))
        ∂Measure.pi (fun _ => covarianceMeasure S L N)).toReal with hJr
  have hJ0 : 0 ≤ Jr := ENNReal.toReal_nonneg
  have hd : 2 * n - 2 * k = 2 * (n - k) := by omega
  let B : ℝ := (8 : ℝ) ^ k * (n.choose k : ℝ) * Jr
  have hB : 0 ≤ B := by positivity
  have hmoment (path : Fin (2 * k) → Bool) (e : GaussianWordDraft.Unbarred path ≃ GaussianWordDraft.Barred path) :
      (∫ ξ : GaussianWordDraft.Unbarred path → ℝ, (∑ i, |ξ i|) ^ (2 * n - 2 * k)
        ∂Measure.pi (fun _ : GaussianWordDraft.Unbarred path => covarianceMeasure S L N)) = Jr := by
    let ei : GaussianWordDraft.Unbarred path ≃ Fin (k + 1) :=
      Fintype.equivFinOfCardEq (GaussianWordDraft.unbarred_card_of_pairing path e)
    rw [hd, integral_sum_abs_pow_pi (fun _ => covarianceMeasure S L N) (2 * (n - k)),
      integral_sum_pow_pi_reindex ei _ (2 * (n - k)),
      ← integral_sum_abs_pow_pi (fun _ : Fin (k + 1) => covarianceMeasure S L N) (2 * (n - k)),
      integral_sum_abs_pow_eq_toReal]
  have hpair (path : Fin (2 * k) → Bool) (hp : path ∈ GaussianWordDraft.paths k)
      (e : GaussianWordDraft.Unbarred path ≃ GaussianWordDraft.Barred path) :
      (∑ v ∈ NlsGge.Hierarchy.Positive.DerivativePlacement.words n k,
        |GaussianWordDraft.contribution S L N n k path e v|) ≤ B := by
    have hraw := GaussianWordDraft.sum_abs_contribution_le_finite_moment S L N n k hk hkn path e
      (GaussianWordDraft.grade_start path) (GaussianWordDraft.grade_end_of_mem_paths path hp)
      (GaussianWordDraft.grade_step_of_mem_paths path hp)
    rw [hmoment path e] at hraw
    exact hraw
  have hcount (path : Fin (2 * k) → Bool) :
      Fintype.card (GaussianWordDraft.Unbarred path ≃ GaussianWordDraft.Barred path) ≤ (k + 1).factorial := by
    cases isEmpty_or_nonempty (GaussianWordDraft.Unbarred path ≃ GaussianWordDraft.Barred path) with
    | inl h => let _ := h; simp
    | inr h =>
      obtain ⟨e⟩ := h
      rw [labelled_proper_pairing_card e, GaussianWordDraft.unbarred_card_of_pairing path e]
  have hpath (path : Fin (2 * k) → Bool) (hp : path ∈ GaussianWordDraft.paths k) :
      (∑ v ∈ NlsGge.Hierarchy.Positive.DerivativePlacement.words n k,
        ∑ e : GaussianWordDraft.Unbarred path ≃ GaussianWordDraft.Barred path,
          |GaussianWordDraft.contribution S L N n k path e v|) ≤ ((k + 1).factorial : ℝ) * B := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _e : GaussianWordDraft.Unbarred path ≃ GaussianWordDraft.Barred path, B :=
        Finset.sum_le_sum (fun e _ => hpair path hp e)
      _ = (Fintype.card (GaussianWordDraft.Unbarred path ≃ GaussianWordDraft.Barred path) : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount path) hB
  calc GaussianWordDraft.absoluteContributions S L N n k
      ≤ (GaussianWordDraft.paths k).card * (((k + 1).factorial : ℝ) * B) := by
        unfold GaussianWordDraft.absoluteContributions
        exact (Finset.sum_le_sum (fun path hp => hpath path hp)).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (4 : ℝ) ^ k * (((k + 1).factorial : ℝ) * B) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast binary_path_family_card_le k _) (by positivity)
    _ = sectorCoeff (n - k) k * Jr := by
        rw [sectorCoeff, Nat.sub_add_cancel hkn]
        ring

/-! ### The cutoff Gaussian bridge -/

/-- Restriction of a full coordinate sequence to the cutoff modes. -/
def cutoffRestrict (N : ℕ) (x : ℤ → ℂ) : CP7FP08Probe.FourierCoordinates N := fun n => x n.1

theorem measurable_cutoffRestrict (N : ℕ) : Measurable (cutoffRestrict N) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply n.1

theorem cutoff_map_restrict (q : ℤ → ℝ) (N : ℕ) :
    (NlsGge.Measure.countableComplexGaussian q).map (cutoffRestrict N) =
      NlsGge.Measure.finiteComplexGaussian (fun n : {n : ℤ // n ∈ CP7FP08Probe.fourierModes N} => q n) :=
  NlsGge.Measure.countableComplexGaussian_map_finiteRestriction q (CP7FP08Probe.fourierModes N)

theorem fourierSynthesis_cutoffRestrict (L : ℝ) (N : ℕ) (x : ℤ → ℂ) :
    CP7FP08Probe.fourierSynthesis L N (cutoffRestrict N x) = fourierPartial L N x := by
  funext y
  have hmodes : CP7FP08Probe.fourierModes N = NlsGge.Pilot.symmetricModes N := rfl
  unfold CP7FP08Probe.fourierSynthesis fourierPartial cutoffRestrict fourierTerm
  rw [Finset.mul_sum, ← hmodes, ← Finset.sum_coe_sort (CP7FP08Probe.fourierModes N)]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold freq physicalFrequency
  push_cast
  ring_nf

/-- Extension by zero of cutoff coordinates. -/
def cutoffExtend (N : ℕ) (z : CP7FP08Probe.FourierCoordinates N) : ℤ → ℂ := fun n =>
  if h : n ∈ CP7FP08Probe.fourierModes N then z ⟨n, h⟩ else 0

theorem cutoffRestrict_extend (N : ℕ) (z : CP7FP08Probe.FourierCoordinates N) :
    cutoffRestrict N (cutoffExtend N z) = z := by
  funext n
  simp [cutoffRestrict, cutoffExtend, n.2]

theorem scalarRemainder_fourierPartial (L : ℝ) (hL : 0 < L) (N j : ℕ) (x : ℤ → ℂ) :
    CP7FP09Probe.scalarRemainder j L (fourierPartial L N x) =
      periodCharge j L (fourierPartial L N x) -
        ∑ n ∈ NlsGge.Pilot.symmetricModes N, physicalFrequency L n ^ (2 * j) * ‖x n‖ ^ 2 := by
  unfold CP7FP09Probe.scalarRemainder
  rw [fourierPartial_parseval_iteratedDeriv L hL N j x]

theorem scalarRemainder_zero (L : ℝ) (u : ℝ → ℂ) : CP7FP09Probe.scalarRemainder 0 L u = 0 := by
  simp only [CP7FP09Probe.scalarRemainder, NlsGge.Hierarchy.Positive.periodCharge_zero, iteratedDeriv_zero,
    sub_self]

/-- The σ-potential equals the τ-potential termwise (`R_0 = 0`). -/
theorem mass_shift_term (σ : ℕ → ℝ) (t L : ℝ) (u : ℝ → ℂ) (j : ℕ) :
    σ j * CP7FP09Probe.scalarRemainder j L u = physicalCorrection σ t 0 j * CP7FP09Probe.scalarRemainder j L u := by
  by_cases hj : j = 0
  · subst hj; rw [scalarRemainder_zero, mul_zero, mul_zero]
  · simp only [physicalCorrection, hj, if_false, add_zero]
    split_ifs <;> simp

theorem mass_shift_evenSeries {p b : ℝ} (hp : 2 < p) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (t : ℝ) :
    evenSeries (physicalCorrection σ t 0) = fun ξ => evenSeries σ ξ + t :=
  funext fun ξ => NlsGge.Pressure.MassAnchorConditional.mass_shift_symbol (lt_trans two_pos hp) σ hσ t ξ

/-! ### The first PR-05 clause -/

theorem cutoff_potential_bound (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (t : ℝ) (ht : 0 ≤ t) (L : ℝ) (hL : 1 ≤ L) (N : ℕ) :
    (∀ z : CP7FP08Probe.FourierCoordinates N, Summable fun j : ℕ =>
        σ j * CP7FP09Probe.scalarRemainder j L (CP7FP08Probe.fourierSynthesis L N z)) ∧
      Integrable (fun z : CP7FP08Probe.FourierCoordinates N =>
          ∑' j : ℕ, σ j * CP7FP09Probe.scalarRemainder j L (CP7FP08Probe.fourierSynthesis L N z))
        (NlsGge.Measure.finiteComplexGaussian (fun n : {n : ℤ // n ∈ CP7FP08Probe.fourierModes N} =>
          evenSeries (physicalCorrection σ t 0) (physicalFrequency L n))) ∧
      L⁻¹ * |∫ z, (∑' j : ℕ, σ j * CP7FP09Probe.scalarRemainder j L (CP7FP08Probe.fourierSynthesis L N z))
          ∂(NlsGge.Measure.finiteComplexGaussian (fun n : {n : ℤ // n ∈ CP7FP08Probe.fourierModes N} =>
            evenSeries (physicalCorrection σ t 0) (physicalFrequency L n)))| ≤ anchorEps σ t := by
  classical
  have hL0 : 0 < L := by linarith
  set τ := physicalCorrection σ t 0 with hτdef
  have hτ : IsConvexReference p b τ :=
    NlsGge.Pressure.MassAnchorConditional.mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
  obtain ⟨B', η', hτW⟩ := hτ
  have hc : ∀ j, |τ j| ≤ B' * factorialWeight p b j := hτW.2.2.1
  have hSτ : ∀ r, η' * factorialSymbol p b r ≤ evenSeries τ r := hτW.le_evenSeries (by linarith)
  have hτpos : ∀ r, 0 < evenSeries τ r := IsConvexReference.evenSeries_pos (by linarith) ⟨B', η', hτW⟩
  obtain ⟨B, η, hσW⟩ := hσ
  obtain ⟨hfinS, hsumE, -, -, -⟩ := anchorEps_properties hp hb hσW
  set Q : ℕ → (ℤ → ℂ) → ℝ := fun j x => periodCharge j L (fourierPartial L N x) with hQ
  set D : ℕ → (ℤ → ℂ) → ℝ := fun j x => ∑ n ∈ NlsGge.Pilot.symmetricModes N,
    physicalFrequency L n ^ (2 * j) * ‖x n‖ ^ 2 with hD
  set Vτ : (ℤ → ℂ) → ℝ := fun x => ∑' j : ℕ, τ j * (Q j x - D j x) with hVτ
  set V : CP7FP08Probe.FourierCoordinates N → ℝ := fun z =>
    ∑' j : ℕ, σ j * CP7FP09Probe.scalarRemainder j L (CP7FP08Probe.fourierSynthesis L N z) with hV
  set γF : Measure (ℤ → ℂ) := fourierCoordinateLaw (evenSeries τ) L with hγF
  set γN := NlsGge.Measure.finiteComplexGaussian (fun n : {n : ℤ // n ∈ CP7FP08Probe.fourierModes N} =>
    evenSeries τ (physicalFrequency L n)) with hγN
  have hmap : γF.map (cutoffRestrict N) = γN := cutoff_map_restrict _ N
  have hcomp : ∀ x, V (cutoffRestrict N x) = Vτ x := by
    intro x
    simp only [hV, hVτ, fourierSynthesis_cutoffRestrict]
    refine tsum_congr fun j => ?_
    rw [mass_shift_term σ t L _ j, scalarRemainder_fourierPartial L hL0 N j x]
  -- MO-13 integrability and interchange at the reference τ
  obtain ⟨C, -, hMO⟩ := gaussian_full_nonlinear_remainder_bound p b B' η' hp hb hτW.1 hτW.2.1
  obtain ⟨-, hIntVτ, hHasSum, -⟩ := hMO τ hc hSτ L hL N
  -- (a) pointwise summability
  have hsum : ∀ z : CP7FP08Probe.FourierCoordinates N, Summable fun j : ℕ =>
      σ j * CP7FP09Probe.scalarRemainder j L (CP7FP08Probe.fourierSynthesis L N z) := by
    intro z
    have hz : CP7FP08Probe.fourierSynthesis L N z = fourierPartial L N (cutoffExtend N z) := by
      rw [← fourierSynthesis_cutoffRestrict, cutoffRestrict_extend]
    have hQs : Summable (fun j => τ j * Q j (cutoffExtend N z)) := by
      have h := fourier_energy_summable hp hb τ ⟨B', η', hτW⟩ 0 L hL0 N z
      rw [← Invariance.fourierSmooth_eq_chart L hL0 N z] at h
      have hfs : (CP7FP08Probe.fourierSmooth L hL0.ne' N z).val.toFun = CP7FP08Probe.fourierSynthesis L N z := rfl
      simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero] at h
      rw [hfs, hz] at h
      exact h
    have hDs := (gaussian_quadratic_hierarchy_hasSum (lt_trans two_pos hp) τ hc L N (cutoffExtend N z)).summable
    refine ((hQs.sub hDs).congr fun j => ?_)
    rw [mass_shift_term σ t L _ j, hz, scalarRemainder_fourierPartial L hL0 N j, mul_sub]
  -- measurability of V
  have hVm : Measurable V := by
    have hm : ∀ j : ℕ, Measurable (fun z : CP7FP08Probe.FourierCoordinates N =>
        σ j * CP7FP09Probe.scalarRemainder j L (CP7FP08Probe.fourierSynthesis L N z)) := by
      intro j
      have h := (NlsGge.Specification.measurable_relativeNonlinearTerm σ L j).comp
        (measurable_subtype_coe.comp (Invariance.measurable_fourierSmooth L hL0 N))
      convert h using 1
      funext z
      have hfs : (CP7FP08Probe.fourierSmooth L hL0.ne' N z).val.toFun = CP7FP08Probe.fourierSynthesis L N z := rfl
      simp only [Function.comp_apply, NlsGge.Specification.relativeNonlinearTerm, CP7FP09Probe.scalarRemainder]
      rw [hfs]
    show Measurable (fun z : CP7FP08Probe.FourierCoordinates N =>
      ∑' j : ℕ, σ j * CP7FP09Probe.scalarRemainder j L (CP7FP08Probe.fourierSynthesis L N z))
    exact Measurable.tsum hm
  -- (b) integrability
  have hint : Integrable V γN := by
    rw [← hmap]
    refine (integrable_map_measure hVm.aestronglyMeasurable (measurable_cutoffRestrict N).aemeasurable).2 ?_
    have he : V ∘ cutoffRestrict N = Vτ := funext hcomp
    rw [he]
    exact hIntVτ
  refine ⟨hsum, hint, ?_⟩
  -- (c) the expectation bound
  have hEV : ∫ z, V z ∂γN = ∫ x, Vτ x ∂γF := by
    rw [← hmap, integral_map (measurable_cutoffRestrict N).aemeasurable hVm.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hcomp)
  rw [hEV]
  set T := wordSectorCoefficient (evenSeries τ) L N with hT
  have hterm (j : ℕ) : (∫ x, τ j * (Q j x - D j x) ∂γF) = L * (τ j * ∑ k ∈ Finset.Icc 1 j, T j k) := by
    rw [integral_const_mul, gaussian_nonlinear_charge_expectation _ L hL0 (fun n => hτpos _) N j]
    ring
  -- sector bound against ε
  have hcov : covarianceMeasure (evenSeries τ) L N = covarianceMeasure (fun ξ => evenSeries σ ξ + t) L N := by
    rw [mass_shift_evenSeries hp σ ⟨B, η, hσW⟩ t]
  have hsector : ∀ j k : ℕ, k ∈ Finset.Icc 1 j →
      |τ j| * |T j k| ≤ anchorTerm σ t (j - k, k - 1) := by
    intro j k hk
    obtain ⟨hk1, hkj⟩ := Finset.mem_Icc.1 hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + (k' + 1) := ⟨j - (k' + 1), by omega⟩
    have hj0 : j' + (k' + 1) ≠ 0 := by omega
    have hτj : τ (j' + (k' + 1)) = σ (j' + (k' + 1)) := by
      simp only [hτdef, physicalCorrection, hj0, if_false, add_zero]
      split_ifs <;> simp
    have hsec := abs_wordSector_le_sectorIntegral (evenSeries τ) hτpos L hL0 N (j' + (k' + 1)) (k' + 1)
      (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hsec
    rw [hcov] at hsec
    have hJ : (∫⁻ x : Fin (k' + 1 + 1) → ℝ, ENNReal.ofReal ((∑ i, |x i|) ^ (2 * j'))
        ∂Measure.pi (fun _ => covarianceMeasure (fun ξ => evenSeries σ ξ + t) L N)).toReal ≤
        (sectorSup (evenSeries σ) t (2 * j') (k' + 2)).toReal :=
      ENNReal.toReal_mono (hfinS t ht (j', k')).ne (sectorIntegral_le_sectorSup (evenSeries σ) t hL N (2 * j') (k' + 2))
    have hsub : (j' + (k' + 1) - (k' + 1), k' + 1 - 1) = (j', k') := by
      ext <;> simp
    rw [hsub, hτj]
    unfold anchorTerm
    calc |σ (j' + (k' + 1))| * |T (j' + (k' + 1)) (k' + 1)|
        ≤ |σ (j' + (k' + 1))| * (sectorCoeff j' (k' + 1) *
          (sectorSup (evenSeries σ) t (2 * j') (k' + 2)).toReal) :=
          mul_le_mul_of_nonneg_left (hsec.trans (mul_le_mul_of_nonneg_left hJ (sectorCoeff_nonneg _ _)))
            (abs_nonneg _)
      _ = _ := by ring
  have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Icc 1 j, anchorTerm σ t (j - k, k - 1) ≤
      anchorEps σ t := by
    intro M
    rw [Finset.sum_sigma']
    rw [← Finset.sum_image (f := anchorTerm σ t) (g := fun x : (Σ _ : ℕ, ℕ) => (x.1 - x.2, x.2 - 1))]
    · exact (hsumE t ht).sum_le_tsum _ (fun i _ => anchorTerm_nonneg σ t i)
    · intro x hx y hy hxy
      obtain ⟨j, k⟩ := x
      obtain ⟨j', k'⟩ := y
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hx hy
      simp only [Prod.mk.injEq] at hxy
      simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨by omega, by omega⟩
  have hbpart : ∀ M : ℕ, |∑ j ∈ Finset.range M, ∫ x, τ j * (Q j x - D j x) ∂γF| ≤ L * anchorEps σ t := by
    intro M
    simp_rw [hterm]
    rw [← Finset.mul_sum, abs_mul, abs_of_pos hL0]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    calc |∑ j ∈ Finset.range M, τ j * ∑ k ∈ Finset.Icc 1 j, T j k|
        ≤ ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Icc 1 j, |τ j| * |T j k| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          calc |τ j| * |∑ k ∈ Finset.Icc 1 j, T j k| ≤ |τ j| * ∑ k ∈ Finset.Icc 1 j, |T j k| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
            _ = ∑ k ∈ Finset.Icc 1 j, |τ j| * |T j k| := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ Finset.range M, ∑ k ∈ Finset.Icc 1 j, anchorTerm σ t (j - k, k - 1) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k hk => hsector j k hk
      _ ≤ anchorEps σ t := hpart M
  have hlim := le_of_tendsto (hHasSum.tendsto_sum_nat.abs) (Eventually.of_forall hbpart)
  rw [inv_mul_le_iff₀ hL0]
  exact hlim

end NlsGge.Pressure.PR05Support


--

-- ===== P13 DEDUPE D2: PR-05 lines 1335-1678 removed (verbatim in base statement.lean 274768c5 block); file-scope lines 1343-1347, 1492-1495 kept =====
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP09Probe
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Pressure.MassAnchorConditional

/-!
AUTHOR artifact; independent review required.  Built by tools/build_s4.py.

**ROUTE NOTE O2-refined (D-30 candidate; the independent S4 reviewer rules).**  The upper bound `𝔞_L(t) ≤ 0` is
obtained as follows: FP-05 (`fp05_holds`, polynomial `P = 0`, reference `τ = S+t`) gives the Fourier normalizers
`ZSF_N → ZS` and, along the exhaustion `Λ_k = [−k,k]`, the finite-gap normalizers `ZSG(Λ_k) → ZS`; the MO-13 lemma
`finiteGap_relative_partition_pos_le_one` (nonnegative finite-gap remainder — the FP-04 mechanism) gives
`ZSG ≤ 1`, hence `ZS ≤ 1`.  The source cites FP-04 (continuum normalizer `≤ 1` from the nonnegative spectral
remainder) and FP-06 (cutoff removal); FP-06 is not used.
**Lower bound** (coordinator-approved route): `pr05_fp09_density_form_L1` is a COPY of the frozen
`NlsGge.Signed.Periodic.fp09_density_form` (SP01FullAssembly.lean, from `theorem fp09_density_form` to its end)
whose conclusion additionally exports FP-01's L¹ convergence of the lifted Fourier densities (diff in
diffs/fp09_density_form.diff); with it `∫ e^{-𝒱} dγ_{S+t,L} = lim_N ∫ lifted_N = lim_N ZSF_N = ZS`, and Jensen at each
cutoff (`extensive_lower_of_integrable_remainder`, with S3's `L⁻¹|E 𝒱| ≤ ε(t)`) gives `ZSF_N ≥ e^{−Lε(t)}`. ===== -/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

namespace NlsGge.Pressure.PR05Support
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive
open NlsGge.InfiniteVolume.Moments.ReferenceReserves

theorem gauss_congr {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {s s' : ℕ → ℝ} (h : s = s')
    (h1 : IsConvexReference p b s) (h2 : IsConvexReference p b s') (L : ℝ) (hL : 0 < L) :
    physicalGaussianLaw p b hp hb s h1 L hL = physicalGaussianLaw p b hp hb s' h2 L hL := by
  subst h; rfl

theorem fourierPartial_extZero_restrict (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    fourierPartial L N (FiniteGap.extZeroFun (CP7FP05Probe.modes N) (fun n => z n)) = fourierPartial L N z := by
  funext x
  unfold fourierPartial
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ∈ CP7FP05Probe.modes N := hn
  simp [FiniteGap.extZeroFun, hn']

/-- The FP-05 likelihood at the reference `τ` is `e^{-𝒱_τ}` on the countable coordinates. -/
theorem likelihood_eq_exp {p b B : ℝ} (hp : 2 < p) {τ : ℕ → ℝ} (hc : ∀ j, |τ j| ≤ B * factorialWeight p b j)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (hE : CP7FP05Probe.FourierEnergySummable τ L hL N) (z : ℤ → ℂ) :
    CP7FP05Probe.likelihood τ τ L hL N hE z = Real.exp (-(∑' j : ℕ, τ j *
      (periodCharge j L (fourierPartial L N z) - ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        physicalFrequency L n ^ (2 * j) * ‖z n‖ ^ 2))) := by
  have hchart : (CP7FP05Probe.fourierChart L hL N (fun n => z n)).val.toFun = fourierPartial L N z := by
    unfold CP7FP05Probe.fourierChart
    exact fourierPartial_extZero_restrict L N z
  have hQ : Summable (fun j => τ j * periodCharge j L (fourierPartial L N z)) := by
    have h := hE (fun n => z n)
    rw [hchart] at h
    exact h
  have hD := gaussian_quadratic_hierarchy_hasSum (lt_trans two_pos hp) τ hc L N z
  unfold CP7FP05Probe.likelihood CP7FP05Probe.fourierEnergy
  rw [hchart]
  congr 1
  have hm : CP7FP05Probe.modes N = NlsGge.Pilot.symmetricModes N := rfl
  rw [hm, ← hD.tsum_eq]
  simp_rw [mul_sub]
  rw [hQ.tsum_sub hD.summable]
  ring

end NlsGge.Pressure.PR05Support

section PR05FP09Copy
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

namespace NlsGge.Pressure.PR05Support
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP09Probe NlsGge.Signed.Periodic.ScalarLikelihood

theorem pr05_fp09_density_form_L1 (hFP01 : FP01SignedStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L) (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (μ : Measure (SmoothPeriodic L)) (hμ : IsProbabilityMeasure μ)
    (hcan : CP7FP01Probe.IsFourierCanonicalLimit β L hL μ) :
    ∃ f : SmoothPeriodic L → ℝ, Measurable f ∧ (∀ u, 0 < f u) ∧
      Integrable f (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
      0 < ∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) ∧
      (∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL),
        ∃ h : NlsGge.Specification.HasRelativeScalar (physicalCorrection β a₀ a₂) L
            ((u : SmoothPeriodic L).val.toFun),
          f u = Real.exp (-NlsGge.Specification.relativeScalarOnDomain β a₀ a₂ L
            ((u : SmoothPeriodic L).val.toFun) h)) ∧
      μ = (ENNReal.ofReal (∫ u, f u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)))⁻¹ •
        (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL).withDensity
          (fun u => ENNReal.ofReal (f u)) ∧
      ∃ hE₁ : ∀ N : ℕ, CP7FP01Probe.FourierEnergySummable β L N,
        (∀ N : ℕ, Integrable (fun u : SmoothPeriodic L =>
          CP7FP01Probe.liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE₁ N) u.val)
          (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)) ∧
        Tendsto (fun N : ℕ => ∫ u, |CP7FP01Probe.liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE₁ N) u.val - f u|
          ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)) atTop (𝓝 0) := by
  obtain ⟨hV, hint, hcont, hE, hpoint⟩ :=
    ae_likelihood_projection_limit hp hb β hβ a₀ a₂ hσ L hL s hs₁ hs₂
  obtain ⟨_, _, _, hrepresent⟩ := hFP01 p b hp hb β hβ L hL
  obtain ⟨f, hE₁, hfm, hfp, hfi, hZpos, hF₁, hL₁, hμeq⟩ :=
    (hrepresent μ hμ hcan).2.2 a₀ a₂ ha₀ ha₂ hσ
  have hseq (N : ℕ) : liftedFourierDensity β (physicalCorrection β a₀ a₂) L hL N (hE N) =
      fun u : SmoothPeriodic L => CP7FP07Probe.liftedFourierDensity β
        (physicalCorrection β a₀ a₂) L N (hE₁ N) u.val :=
    funext fun u => liftedFourierDensity_eq_fp01 β _ L hL N (hE N) (hE₁ N) u
  have hF (N : ℕ) : Integrable
      (liftedFourierDensity β (physicalCorrection β a₀ a₂) L hL N (hE N))
      (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) := by
    rw [hseq N]
    exact hF₁ N
  have hLf : Tendsto (fun N : ℕ => ∫ u,
      |liftedFourierDensity β (physicalCorrection β a₀ a₂) L hL N (hE N) u - f u|
      ∂physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL)
      atTop (𝓝 0) := by
    have hL₁' : Tendsto (fun N : ℕ => ∫ u : SmoothPeriodic L,
        |CP7FP07Probe.liftedFourierDensity β (physicalCorrection β a₀ a₂) L N (hE₁ N) u.val - f u|
        ∂physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL) atTop (𝓝 0) := hL₁
    simpa only [hseq] using hL₁'
  let realize := smoothFromCoefficients (lt_trans two_pos hp) hb hσ s hL
  let scalar := fun c => Real.exp (-scalarOnDomain
    (convexSobolevWeight (lt_trans two_pos hp) hσ s) L (physicalCorrection β a₀ a₂) hV c +
    a₀ * periodCharge 0 L (realize c).val.toFun + a₂ * periodCharge 1 L (realize c).val.toFun)
  have hD : ∀ᵐ u ∂physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hσ L hL,
      ∃ c, realize c = u ∧ Tendsto
        (fun N => liftedFourierDensity β (physicalCorrection β a₀ a₂) L hL N (hE N) u)
        atTop (𝓝 (scalar c)) := by
    filter_upwards [hpoint] with u hu
    obtain ⟨c, hc, hlim⟩ := hu
    change realize c = u at hc
    exact ⟨c, hc, by simpa only [scalar, hc] using hlim⟩
  have hid := ae_exists_eq_of_tendstoInMeasure realize scalar
    (tendstoInMeasure_of_integral_abs_sub_tendsto hF hfi hLf) hD
  refine ⟨f, hfm, hfp, hfi, hZpos, ?_, hμeq, hE₁, hF₁, hL₁⟩
  filter_upwards [hid] with u hu
  obtain ⟨c, hc, heq⟩ := hu
  exact density_relScalar_pointwise hp hb β hL a₀ a₂ hσ s hV f u ⟨c, hc, by simpa only [scalar, hc] using heq⟩

end NlsGge.Pressure.PR05Support
end
end PR05FP09Copy

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section

namespace NlsGge.Pressure.PR05Support
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive
open NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- **The anchor bounds** `−ε(t) ≤ 𝔞_L(t) ≤ 0` for `t ≥ 0`, `L ≥ 1`. -/
theorem anchor_bounds (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
    (t : ℝ) (ht : 0 ≤ t) (L : ℝ) (hL : 1 ≤ L) :
    -anchorEps σ t ≤ NlsGge.Pressure.massShiftGaussianPressure p b hp hb σ hσ L (lt_of_lt_of_le one_pos hL) t ht ∧
      NlsGge.Pressure.massShiftGaussianPressure p b hp hb σ hσ L (lt_of_lt_of_le one_pos hL) t ht ≤ 0 := by
  classical
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  set τ := physicalCorrection σ t 0 with hτdef
  have hτ : IsConvexReference p b τ :=
    NlsGge.Pressure.MassAnchorConditional.mass_shift_convex (lt_trans two_pos hp) hb σ hσ t ht
  have hchar := NlsGge.Pressure.massShiftGaussianPressure_characterization
    fourier_partition_upper_bound p b hp hb σ hσ L hL0 t ht
  dsimp only at hchar
  obtain ⟨-, -, hposE, -, -, hchar⟩ := hchar
  set γ := physicalGaussianLaw p b hp hb τ hτ L hL0 with hγ
  set E : SmoothPeriodic L → ℝ := fun u =>
    Real.exp (-(∑' j, σ j * CP7FP09Probe.scalarRemainder j L u.val.toFun)) with hEdef
  have hτc := hτ
  obtain ⟨B', η', hτW⟩ := hτc
  have hc : ∀ j, |τ j| ≤ B' * factorialWeight p b j := hτW.2.2.1
  have hSτ : ∀ r, η' * factorialSymbol p b r ≤ evenSeries τ r := hτW.le_evenSeries (by linarith)
  have hτpos : ∀ r, 0 < evenSeries τ r := IsConvexReference.evenSeries_pos (by linarith) hτ
  set γF : Measure (ℤ → ℂ) := fourierCoordinateLaw (evenSeries τ) L with hγF
  have hchγ := physicalGaussianLaw_characterization p b hp hb τ hτ L hL0
  haveI : IsProbabilityMeasure γ := hchγ.1
  haveI : IsProbabilityMeasure γF := by
    rw [hγF, ← hchγ.2.1]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_smoothFourierCoefficients L).aemeasurable).2 inferInstance
  -- FP-05 at the reference τ, P = 0
  have hFP05 := NlsGge.Specification.SP05Grand.fp05_holds p b hp hb τ hτ L hL0 0
  dsimp only at hFP05
  obtain ⟨hES, hPS, hFS, hEP, hPP, hFP, hGS, hGPS, hGFS, hGP, hGPP, hGFP, μS, μP, fS, fP, x1, x2, x3, x4, x5,
    x6, x7, hfSi, x9, hZSpos, y1, y2, y3, y4, y5, y6, y7, hlikI, y9, y10, hZSF, y12, hZSG, y14⟩ := hFP05
  -- (upper) ZS ≤ 1 from the finite-gap normalizers
  have hZSle : ∫ x, fS x ∂γF ≤ 1 := by
    have hmono : Monotone (fun k : ℕ => Finset.Icc (-(k : ℤ)) (k : ℤ)) := fun a b hab =>
      Finset.Icc_subset_Icc (by omega) (by omega)
    have hcov : ∀ n : ℤ, ∃ k : ℕ, n ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := fun n =>
      ⟨n.toNat + (-n).toNat, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    refine le_of_tendsto (hZSG _ hmono hcov).1 (Eventually.of_forall fun k => ?_)
    have h1 := (finiteGap_relative_partition_pos_le_one hp hb hτ L hL0
      (Finset.Icc (-(k : ℤ)) (k : ℤ)) (hGS _)).2
    simpa [finiteGapRelNorm, CP7FP05Probe.freePartition, physicalFrequency] using h1
  -- the Fourier normalizers as Gaussian expectations of the likelihood
  have hZ : ∀ N : ℕ, (CP7FP05Probe.fourierPartition τ L hL0 N (hES N)).toReal /
      CP7FP05Probe.freePartition (evenSeries τ) hτpos L hL0 (CP7FP05Probe.modes N) =
      ∫ x, CP7FP05Probe.likelihood τ τ L hL0 N (hES N) x ∂γF := by
    intro N
    have hlint := FP05Root.lintegral_likelihood τ hτpos τ L hL0 N (hES N) (hFS N)
    have hnn : 0 ≤ (CP7FP05Probe.fourierPartition τ L hL0 N (hES N)).toReal /
        CP7FP05Probe.freePartition (evenSeries τ) hτpos L hL0 (CP7FP05Probe.modes N) := by
      unfold CP7FP05Probe.freePartition
      exact div_nonneg ENNReal.toReal_nonneg
        (Finset.prod_nonneg fun n _ => div_nonneg Real.pi_pos.le (hτpos _).le)
    rw [integral_eq_lintegral_of_nonneg_ae (f := CP7FP05Probe.likelihood τ τ L hL0 N (hES N))
      (Eventually.of_forall fun x => by unfold CP7FP05Probe.likelihood; exact (Real.exp_pos _).le)
      (hlikI N).1.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal hnn]
  -- (lower, cutoff) Jensen at each cutoff
  have hJ : ∀ N : ℕ, Real.exp (-(anchorEps σ t * L)) ≤
      (CP7FP05Probe.fourierPartition τ L hL0 N (hES N)).toReal /
        CP7FP05Probe.freePartition (evenSeries τ) hτpos L hL0 (CP7FP05Probe.modes N) := by
    intro N
    set Vτ : (ℤ → ℂ) → ℝ := fun x => ∑' j : ℕ, τ j * (periodCharge j L (fourierPartial L N x) -
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, physicalFrequency L n ^ (2 * j) * ‖x n‖ ^ 2) with hVτ
    obtain ⟨C, -, hMO⟩ := gaussian_full_nonlinear_remainder_bound p b B' η' hp hb hτW.1 hτW.2.1
    obtain ⟨-, hIntVτ, -, -⟩ := hMO τ hc hSτ L hL N
    have hlik : ∀ x, CP7FP05Probe.likelihood τ τ L hL0 N (hES N) x = Real.exp (-Vτ x) :=
      fun x => likelihood_eq_exp hp hc L hL0 N (hES N) x
    have hIexp : Integrable (fun x => Real.exp (-Vτ x)) γF :=
      ((hlikI N).1).congr (Eventually.of_forall hlik)
    obtain ⟨-, hVint, hVbd⟩ := cutoff_potential_bound p b hp hb σ hσ t ht L hL N
    have hmap := cutoff_map_restrict (fun n => evenSeries τ (physicalFrequency L n)) N
    have hcomp : ∀ x, (∑' j : ℕ, σ j * CP7FP09Probe.scalarRemainder j L
        (CP7FP08Probe.fourierSynthesis L N (cutoffRestrict N x))) = Vτ x := by
      intro x
      simp only [hVτ, fourierSynthesis_cutoffRestrict]
      refine tsum_congr fun j => ?_
      rw [mass_shift_term σ t L _ j, scalarRemainder_fourierPartial L hL0 N j x]
    have hEV : (∫ z, (∑' j : ℕ, σ j * CP7FP09Probe.scalarRemainder j L (CP7FP08Probe.fourierSynthesis L N z))
        ∂(NlsGge.Measure.finiteComplexGaussian (fun n : {n : ℤ // n ∈ CP7FP08Probe.fourierModes N} =>
          evenSeries τ (physicalFrequency L n)))) = ∫ x, Vτ x ∂γF := by
      rw [← hmap] at hVint ⊢
      rw [integral_map (measurable_cutoffRestrict N).aemeasurable hVint.aestronglyMeasurable]
      exact integral_congr_ae (Eventually.of_forall hcomp)
    rw [hEV, inv_mul_le_iff₀ hL0] at hVbd
    have hb' : |∫ x, Vτ x ∂γF| ≤ anchorEps σ t * L := by linarith
    have hJen := extensive_lower_of_integrable_remainder γF Vτ hIntVτ hIexp (anchorEps σ t) L hb'
    rw [hZ N, integral_congr_ae (Eventually.of_forall hlik)]
    exact hJen
  -- (identification) the continuum normalizer is the limit of the Fourier normalizers
  have hFP01 := NlsGge.Specification.SP05Grand.fp01_signed_holds
  have hβ : IsAdmissible p b τ := NlsGge.Pressure.MassAnchorConditional.convex_admissible (lt_trans two_pos hp) hτ
  have hpc : physicalCorrection τ 0 0 = τ := by funext j; simp [physicalCorrection]
  have hσ' : IsConvexReference p b (physicalCorrection τ 0 0) := by rw [hpc]; exact hτ
  obtain ⟨μ, ⟨hμ, hcan⟩, -⟩ := (hFP01 p b hp hb τ hβ L hL0).2.2.1
  have hs : 1 / 2 < (1 / 2 + (1 - 1 / p)) / 2 ∧ (1 / 2 + (1 - 1 / p)) / 2 < 1 - 1 / p := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt two_pos hp
    constructor <;> linarith
  obtain ⟨f, -, -, hfi, -, hae, -, hE₁, hF₁, hL₁⟩ := pr05_fp09_density_form_L1 hFP01 p b hp hb τ hβ L hL0 0 0
    le_rfl le_rfl hσ' _ hs.1 hs.2 μ hμ hcan
  have hγ' : physicalGaussianLaw p b hp hb (physicalCorrection τ 0 0) hσ' L hL0 = γ :=
    gauss_congr hp hb hpc hσ' hτ L hL0
  rw [hγ'] at hfi hae hF₁ hL₁
  have hfE : f =ᵐ[γ] E := by
    filter_upwards [hae] with u hu
    obtain ⟨h, hfu⟩ := hu
    rw [hfu]
    show Real.exp (-_) = Real.exp (-_)
    congr 2
    unfold NlsGge.Specification.relativeScalarOnDomain
    simp only [zero_mul, sub_zero]
    refine tsum_congr fun j => ?_
    unfold NlsGge.Specification.relativeNonlinearTerm
    rw [hpc, mass_shift_term σ t L _ j]
    rfl
  have hlifted : ∀ N : ℕ, ∫ u, CP7FP01Probe.liftedFourierDensity τ (physicalCorrection τ 0 0) L N (hE₁ N) u.val ∂γ =
      (CP7FP05Probe.fourierPartition τ L hL0 N (hES N)).toReal /
        CP7FP05Probe.freePartition (evenSeries τ) hτpos L hL0 (CP7FP05Probe.modes N) := by
    intro N
    have hl : ∀ u : SmoothPeriodic L, CP7FP01Probe.liftedFourierDensity τ (physicalCorrection τ 0 0) L N (hE₁ N) u.val =
        CP7FP05Probe.likelihood τ τ L hL0 N (hES N) (smoothFourierCoefficients L u) := by
      intro u
      rw [CP7FP01Probe.lifted_eq_likelihood τ (physicalCorrection τ 0 0) L hL0 N (hE₁ N) (hES N) u, hpc]
    simp_rw [hl]
    rw [hZ N, ← integral_map (measurable_smoothFourierCoefficients L).aemeasurable
      (CP7FP01Probe.measurable_likelihood τ τ L hL0 N (hES N)).aestronglyMeasurable, hchγ.2.1]
  have hconv : Tendsto (fun N : ℕ => ∫ u, CP7FP01Probe.liftedFourierDensity τ (physicalCorrection τ 0 0) L N
      (hE₁ N) u.val ∂γ) atTop (𝓝 (∫ u, f u ∂γ)) := by
    have h0 : Tendsto (fun N : ℕ => ∫ u, CP7FP01Probe.liftedFourierDensity τ (physicalCorrection τ 0 0) L N
        (hE₁ N) u.val ∂γ - ∫ u, f u ∂γ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => ?_) hL₁
      rw [Real.norm_eq_abs, ← integral_sub (hF₁ N) hfi]
      exact abs_integral_le_integral_abs
    simpa using h0.add_const (∫ u, f u ∂γ)
  have hZSeq : ∫ u, E u ∂γ = ∫ x, fS x ∂γF := by
    have h1 := hconv
    simp_rw [hlifted] at h1
    rw [← integral_congr_ae hfE]
    exact tendsto_nhds_unique h1 hZSF
  have hlow : Real.exp (-(anchorEps σ t * L)) ≤ ∫ u, E u ∂γ := by
    rw [hZSeq]; exact ge_of_tendsto hZSF (Eventually.of_forall hJ)
  have hup : ∫ u, E u ∂γ ≤ 1 := by rw [hZSeq]; exact hZSle
  rw [hchar]
  show -anchorEps σ t ≤ L⁻¹ * Real.log (∫ u, E u ∂γ) ∧ L⁻¹ * Real.log (∫ u, E u ∂γ) ≤ 0
  have h1 : -(anchorEps σ t * L) ≤ Real.log (∫ u, E u ∂γ) := by
    have := Real.log_le_log (Real.exp_pos _) hlow
    rwa [Real.log_exp] at this
  have h2 : L⁻¹ * (-(anchorEps σ t * L)) = -anchorEps σ t := by
    have := hL0.ne'
    field_simp
  have hlog0 : Real.log (∫ u, E u ∂γ) ≤ 0 :=
    Real.log_nonpos (integral_nonneg fun u => (Real.exp_pos _).le) hup
  have hLi : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
  refine ⟨?_, ?_⟩
  · rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hLi
  · nlinarith

end NlsGge.Pressure.PR05Support


-- ===== p1-stmt/parts/pr05_stmt.lean e7b26d25, `sorry` replaced by the proof =====

/-!

`𝒱_{S∣S,L}` from DEF-LOCAL-KERNEL (04_specification_uniqueness.tex:322-336, second sum zero for W = S).  See DRAFTS.md. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Pressure.CP7PR05Draft
open MeasureTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe

/-- `𝒱_{S∣S,L,N}` on the Fourier-cutoff plane: the full scalar potential `∑_j s_j (Q_{2j,L} − ∫₀ᴸ|u^{(j)}|²)` of the
reference `S = evenSeries σ`, evaluated on the Fourier polynomial `∑_{|n|≤N} z_n e_n` (no projection inside the
hierarchy; totalized `tsum`, its summability is a conclusion of the theorem). -/
def cutoffPotential (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (z : FourierCoordinates N) : ℝ :=
  ∑' j : ℕ, σ j * NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L (fourierSynthesis L N z)

/-- `γ_{S+t,L,N}`: the finite Fourier-cutoff complex Gaussian on the modes `|n| ≤ N` with precision
`(S+t)(2πn/L)` (`S + t = evenSeries (physicalCorrection σ t 0)`; all modes, the zero mode included). -/
def cutoffGaussian (σ : ℕ → ℝ) (t L : ℝ) (N : ℕ) : Measure (FourierCoordinates N) :=
  NlsGge.Measure.finiteComplexGaussian
    (fun n : {n : ℤ // n ∈ fourierModes N} => evenSeries (physicalCorrection σ t 0) (physicalFrequency L n))

/-- `thm:PR-05` (vanishing large-mass anchor). -/
theorem large_mass_anchor (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) :
    ∃ ε : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ ε t) ∧ AntitoneOn ε (Set.Ici 0) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (t : ℝ) (ht : 0 ≤ t),
        (∀ (L : ℝ), 1 ≤ L → ∀ N : ℕ,
          (∀ z : FourierCoordinates N, Summable fun j : ℕ =>
            σ j * NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L (fourierSynthesis L N z)) ∧
          Integrable (cutoffPotential σ L N) (cutoffGaussian σ t L N) ∧
          L⁻¹ * |∫ z, cutoffPotential σ L N z ∂(cutoffGaussian σ t L N)| ≤ ε t) ∧
        (∀ (L : ℝ) (hL : 1 ≤ L),
          -ε t ≤ NlsGge.Pressure.massShiftGaussianPressure p b hp hb σ hσ L (lt_of_lt_of_le one_pos hL) t ht ∧
          NlsGge.Pressure.massShiftGaussianPressure p b hp hb σ hσ L (lt_of_lt_of_le one_pos hL) t ht ≤ 0) := by
  have hσc := hσ
  obtain ⟨B, η, hσW⟩ := hσc
  have hprops := PR05Support.anchorEps_properties hp hb hσW
  refine ⟨PR05Support.anchorEps σ, fun t ht => hprops.2.2.1 t ht, hprops.2.2.2.1, hprops.2.2.2.2,
    fun t ht => ⟨fun L hL N => ?_, fun L hL => PR05Support.anchor_bounds p b hp hb σ hσ t ht L hL⟩⟩
  exact PR05Support.cutoff_potential_bound p b hp hb σ hσ t ht L hL N

end NlsGge.Pressure.CP7PR05Draft
end
end
end
end
end
end
end
end
end
end P13PR05Wrap

-- ===== P13 PREDECESSOR INCLUSION p4-mo-roots/MO01RootExport.lean sha256 98e56f092fc78a90fb88213eb7ff88baac26ceaac9da3eba77193d186e7bfff6 (import line dropped) =====
section P13MO01Wrap


end P13MO01Wrap

-- ===== p13-pr01/S1Spart.lean sha256 7128bdbc5c2a1e6d615344f2566e4fef9ad4a41b04ac736f928c671588f9852c =====
/-!
Source 06_pressure_finite_anchor.tex:307-373 (proof of thm:PR-01, physical-symbol part).
* `P13_ftc` / `P13_identity` (S-a): FTC on `[0,T]` with the D2 right derivative (one-sided at `s = 0`, owner §8):
  `𝔞_L(0) = 𝔞_L(T) + A_L(T)`, `A_L(T) = ∫₀ᵀ (m_L − c_L)` (eq. pressure-integrated-mass, first half).
* S-b: `0 ≤ m_L(s) ≤ m_L(0)` (D3 antitonicity), `0 ≤ c_L(s) ≤ c_L(0)` (termwise), `c_L(0) ≤ c(0) + (S(0))⁻¹`
  for `L ≥ 1` (H1 rate) and `m_L(0) < m(0) + 1` eventually (H2 at `s = 0`); this eventual domination replaces the
  source's MO-01/MO-16 constant `C` (eq. pressure-mass-ray-domination) -- recorded route deviation, see PLAN.md.
* `P13_L1` (S-c): `∫₀ᵀ |(m_L − c_L) − (m − c)| → 0` by dominated convergence (H2 + H1 pointwise).  This L¹ statement
  is exactly what the source's uniform-convergence estimate (:362-367) uses; no Dini argument is needed.
* `P13_abstract_limit` (S-d, S-e): the Cauchy / ε(T) / uniform-convergence real analysis of :337-373.
* `P13_Spart`: conjuncts 2-7 of `fixed_reference_pressure_exists`, CONDITIONAL here on the H2 interface and the
  PR-05 ε-bound as explicit hypotheses (both discharged by inlined predecessors at assembly). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P13PR01

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume
  NlsGge.Signed.Periodic
open scoped ENNReal Interval
open NlsGge.Pressure.Internal

/-- positive real periods are nonempty -/
theorem P13_nonemptyPos : Nonempty {L : ℝ // 0 < L} := ⟨⟨1, one_pos⟩⟩

/-- `atTop` on positive real periods is countably generated (basis `[n + 1, ∞)`, `n : ℕ`) -/
theorem P13_posAtTop_cg : (atTop : Filter {L : ℝ // 0 < L}).IsCountablyGenerated := by
  have := P13_nonemptyPos
  have hb : (atTop : Filter {L : ℝ // 0 < L}).HasBasis (fun _ : ℕ => True)
      (fun n => Ici (⟨(n : ℝ) + 1, by positivity⟩ : {L : ℝ // 0 < L})) :=
    atTop_basis.to_hasBasis
      (fun x _ => by
        obtain ⟨n, hn⟩ := exists_nat_ge x.val
        exact ⟨n, trivial, Ici_subset_Ici.2 (show x.val ≤ (n : ℝ) + 1 by linarith)⟩)
      (fun n _ => ⟨_, trivial, Subset.rfl⟩)
  exact hb.isCountablyGenerated

/-- dependent congruence in the mass-ray parameter `(s, hs : 0 ≤ s)` -/
theorem dep_congr {β : Sort*} (F : ∀ s : ℝ, 0 ≤ s → β) {s s' : ℝ} (h : s = s') (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    F s hs = F s' hs' := by
  subst h; rfl

/-- `𝔞_L` read on `[0,∞)` through `max r 0` (the function of D2) -/
def aR (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (r : ℝ) : ℝ :=
  massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL
    (max r 0) (le_max_right r 0)

/-- `m_L = L⁻¹ E_{μ_{S+s,L}} Q_{0,L}` read on `[0,∞)` through `max r 0` (the function of D3) -/
def mR (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (r : ℝ) : ℝ :=
  L⁻¹ * ∫ u, periodCharge 0 L u.val.toFun ∂(massShiftFiniteLaw t L hL (max r 0) (le_max_right r 0))

theorem aR_eq (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    aR t L hL s = massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
      t.reference_convex L hL s hs :=
  dep_congr (fun s hs => massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
    t.reference_convex L hL s hs) (max_eq_left hs) _ _

theorem mR_eq (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    mR t L hL s = L⁻¹ * ∫ u, periodCharge 0 L u.val.toFun ∂(massShiftFiniteLaw t L hL s hs) :=
  dep_congr (fun s hs => L⁻¹ * ∫ u, periodCharge 0 L u.val.toFun ∂(massShiftFiniteLaw t L hL s hs))
    (max_eq_left hs) _ _

/-- D2 in the `aR`/`mR` notation -/
theorem P13_D2 (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (aR t L hL) (gaussianMassDensityFinite t L s - mR t L hL s) (Ici 0) s := by
  rw [mR_eq t L hL s hs]
  exact (mass_ray_pressure_derivative t L hL s hs).2

/-- D3 in the `mR` notation -/
theorem P13_D3 (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivWithinAt (mR t L hL)
      (-(L⁻¹ * ProbabilityTheory.variance (fun u : SmoothPeriodic L => periodCharge 0 L u.val.toFun)
        (massShiftFiniteLaw t L hL (max s 0) (le_max_right s 0)))) (Ici 0) s := by
  have e : massShiftFiniteLaw t L hL (max s 0) (le_max_right s 0) = massShiftFiniteLaw t L hL s hs :=
    dep_congr (fun s hs => massShiftFiniteLaw t L hL s hs) (max_eq_left hs) _ _
  rw [e]
  exact (mass_ray_charge_mean_derivative t L hL s hs).2

theorem mR_contOn (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) : ContinuousOn (mR t L hL) (Ici 0) :=
  fun s hs => (P13_D3 t L hL s hs).continuousWithinAt

/-- S-b: `m_L` is nonincreasing on the mass ray (eq. pressure-mass-monotone) -/
theorem mR_anti (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) : AntitoneOn (mR t L hL) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (mR_contOn t L hL)
    (f' := fun s => -(L⁻¹ * ProbabilityTheory.variance (fun u : SmoothPeriodic L => periodCharge 0 L u.val.toFun)
        (massShiftFiniteLaw t L hL (max s 0) (le_max_right s 0)))) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx ⊢
    exact (P13_D3 t L hL x (mem_Ioi.1 hx).le).mono Ioi_subset_Ici_self
  · intro x _
    exact neg_nonpos.2 (mul_nonneg (inv_nonneg.2 hL.le) (ProbabilityTheory.variance_nonneg _ _))

theorem mR_nonneg (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) : 0 ≤ mR t L hL s := by
  unfold mR
  refine mul_nonneg (inv_nonneg.2 hL.le) (integral_nonneg fun u => ?_)
  show 0 ≤ periodCharge 0 L u.val.toFun
  unfold NlsGge.Hierarchy.Positive.periodCharge
  refine intervalIntegral.integral_nonneg hL.le fun x _ => ?_
  unfold NlsGge.Hierarchy.Positive.density
  exact Finset.sum_nonneg fun m _ => sq_nonneg _

theorem cL_nonneg (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ gaussianMassDensityFinite t L s := by
  obtain ⟨K₂, -, hK⟩ := inv_shift_le t
  unfold gaussianMassDensityFinite
  exact mul_nonneg (inv_nonneg.2 hL.le) (tsum_nonneg fun n => (inv_pos.2 (hK s hs _).1).le)

theorem cL_anti (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    AntitoneOn (gaussianMassDensityFinite t L) (Ici 0) := by
  obtain ⟨K₂, -, hK⟩ := inv_shift_le t
  intro s hs s' hs' hss'
  have hs0 : 0 ≤ s := hs
  have hs0' : 0 ≤ s' := hs'
  unfold gaussianMassDensityFinite
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hL.le)
  exact Summable.tsum_le_tsum (fun n => inv_anti₀ (hK s hs0 _).1 (by linarith))
    (summable_gaussianMassDensityFinite t L hL s' hs0') (summable_gaussianMassDensityFinite t L hL s hs0)

theorem cL_ii (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (gaussianMassDensityFinite t L) volume 0 T :=
  AntitoneOn.intervalIntegrable ((cL_anti t L hL).mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self))

theorem mR_ii (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (mR t L hL) volume 0 T :=
  ContinuousOn.intervalIntegrable ((mR_contOn t L hL).mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self))

/-- S-a: FTC on `[0,T]` with the D2 right derivative -/
theorem P13_ftc (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (T : ℝ) (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, (gaussianMassDensityFinite t L s - mR t L hL s) = aR t L hL T - aR t L hL 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT ?_ ?_ ?_
  · intro x hx
    exact (P13_D2 t L hL x hx.1).continuousWithinAt.mono Icc_subset_Ici_self
  · intro x hx
    exact (P13_D2 t L hL x hx.1.le).mono (Ioi_subset_Ici hx.1.le)
  · exact (cL_ii t L hL T hT).sub (mR_ii t L hL T hT)

/-- eq. (pressure-integrated-mass), first half: `𝔞_L(0) = 𝔞_L(T) + A_L(T)` -/
theorem P13_identity (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (T : ℝ) (hT : 0 ≤ T) :
    aR t L hL 0 = aR t L hL T + ∫ s in (0 : ℝ)..T, (mR t L hL s - gaussianMassDensityFinite t L s) := by
  have h := P13_ftc t L hL T hT
  have e : (∫ s in (0 : ℝ)..T, (mR t L hL s - gaussianMassDensityFinite t L s)) =
      -∫ s in (0 : ℝ)..T, (gaussianMassDensityFinite t L s - mR t L hL s) := by
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext s
    ring
  rw [e, h]
  ring

/-- the pure real-analysis part of :337-373 (Cauchy criterion, `|a_* − A(T)| ≤ ε(T)`, uniform convergence) -/
theorem P13_abstract_limit {ι : Type*} [SemilatticeSup ι] [Nonempty ι]
    (aL AL : ι → ℝ → ℝ) (A ε : ℝ → ℝ)
    (hid : ∀ i T, 0 ≤ T → aL i 0 = aL i T + AL i T)
    (hunif : ∀ T, 0 ≤ T → ∀ δ, 0 < δ → ∀ᶠ i in atTop, ∀ s, 0 ≤ s → s ≤ T → |AL i s - A s| < δ)
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hεb : ∀ᶠ i in atTop, ∀ s, 0 ≤ s → -ε s ≤ aL i s ∧ aL i s ≤ 0) :
    ∃ pS : ℝ, Tendsto (fun i => aL i 0) atTop (𝓝 pS) ∧
      (∀ ε' : ℝ → ℝ, (∀ᶠ i in atTop, ∀ s, 0 ≤ s → -ε' s ≤ aL i s ∧ aL i s ≤ 0) →
        ∀ T, 0 ≤ T → -ε' T ≤ pS - A T ∧ pS - A T ≤ 0) ∧
      Tendsto A atTop (𝓝 pS) ∧
      ∀ δ, 0 < δ → ∀ᶠ i in atTop, ∀ s, 0 ≤ s → |aL i s - (pS - A s)| < δ := by
  have hsmall : ∀ e, 0 < e → ∃ T, 0 ≤ T ∧ ∀ s, T ≤ s → ε s < e := by
    intro e he
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hε0.eventually (gt_mem_nhds he))
    exact ⟨max T0 0, le_max_right _ _, fun s hs => hT0 s (le_trans (le_max_left _ _) hs)⟩
  have hALt : ∀ T, 0 ≤ T → Tendsto (fun i => AL i T) atTop (𝓝 (A T)) := by
    intro T hT
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hunif T hT δ hδ] with i hi
    rw [Real.dist_eq]
    exact hi T hT le_rfl
  have hcau : CauchySeq (fun i => aL i 0) := by
    rw [Metric.cauchySeq_iff']
    intro e he
    obtain ⟨T, hT, hTe⟩ := hsmall (e / 3) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hunif T hT (e / 3) (by positivity)).and hεb)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1n, h2n⟩ := hN n hn
    obtain ⟨h1N, h2N⟩ := hN N le_rfl
    have e1 := h1n T hT le_rfl
    have e2 := h1N T hT le_rfl
    have b1 := h2n T hT
    have b2 := h2N T hT
    have hTe' := hTe T le_rfl
    rw [Real.dist_eq, hid n T hT, hid N T hT]
    rw [abs_lt] at e1 e2 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, e1.1, e1.2, e2.1, e2.2]
  obtain ⟨pS, hpS⟩ := cauchySeq_tendsto_of_complete hcau
  have hclause : ∀ ε' : ℝ → ℝ, (∀ᶠ i in atTop, ∀ s, 0 ≤ s → -ε' s ≤ aL i s ∧ aL i s ≤ 0) →
      ∀ T, 0 ≤ T → -ε' T ≤ pS - A T ∧ pS - A T ≤ 0 := by
    intro ε' hε' T hT
    have hlim : Tendsto (fun i => aL i T) atTop (𝓝 (pS - A T)) := by
      refine (hpS.sub (hALt T hT)).congr fun i => ?_
      rw [hid i T hT]
      ring
    exact ⟨ge_of_tendsto hlim (hε'.mono fun i hi => (hi T hT).1),
      le_of_tendsto hlim (hε'.mono fun i hi => (hi T hT).2)⟩
  refine ⟨pS, hpS, hclause, ?_, ?_⟩
  · have hb := hclause ε hεb
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hε0
    filter_upwards [eventually_ge_atTop 0] with T hT
    have h := hb T hT
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]
  · intro δ hδ
    obtain ⟨T, hT, hTe⟩ := hsmall δ hδ
    have hb := hclause ε hεb
    filter_upwards [hunif T hT (δ / 2) (by positivity), hεb,
      (Metric.tendsto_nhds.1 hpS) (δ / 2) (by positivity)] with i h1 h2 h3
    intro s hs
    rw [Real.dist_eq] at h3
    rcases le_or_gt s T with hsT | hsT
    · have e1 := h1 s hs hsT
      rw [hid i s hs] at h3
      rw [abs_lt] at e1 h3 ⊢
      constructor <;> linarith [e1.1, e1.2, h3.1, h3.2]
    · have b1 := h2 s hs
      have b2 := hb s hs
      have e := hTe s hsT.le
      rw [abs_lt]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

section Limits

variable (t : FiniteTiltParameters)
  (hmR : ∀ s : ℝ, 0 ≤ s → Tendsto (fun i : {L : ℝ // 0 < L} => mR t i.val i.property s) atTop
    (𝓝 (physicalMassDensity t s)))
include hmR

theorem m_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ physicalMassDensity t s := by
  have := P13_nonemptyPos
  exact ge_of_tendsto' (hmR s hs) fun i => mR_nonneg t i.val i.property s

theorem m_anti : AntitoneOn (physicalMassDensity t) (Ici 0) := by
  have := P13_nonemptyPos
  intro s hs s' hs' hss'
  exact le_of_tendsto_of_tendsto' (hmR s' hs') (hmR s hs) fun i => mR_anti t i.val i.property hs hs' hss'

theorem m_ii (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable (physicalMassDensity t) volume 0 T :=
  AntitoneOn.intervalIntegrable ((m_anti t hmR).mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self))

end Limits

theorem c_nonneg (t : FiniteTiltParameters) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ gaussianMassDensityLine t s := by
  have := P13_nonemptyPos
  exact ge_of_tendsto' (P10_gaussianMassDensity_tendsto t s hs) fun i => cL_nonneg t i.val i.property s hs

theorem c_anti (t : FiniteTiltParameters) : AntitoneOn (gaussianMassDensityLine t) (Ici 0) := by
  have := P13_nonemptyPos
  intro s hs s' hs' hss'
  exact le_of_tendsto_of_tendsto' (P10_gaussianMassDensity_tendsto t s' hs')
    (P10_gaussianMassDensity_tendsto t s hs) fun i => cL_anti t i.val i.property hs hs' hss'

theorem c_ii (t : FiniteTiltParameters) (T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (gaussianMassDensityLine t) volume 0 T :=
  AntitoneOn.intervalIntegrable ((c_anti t).mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self))

/-- S-c: `∫₀ᵀ |(m_L − c_L) − (m − c)| → 0` (dominated convergence; eventual domination from S-b) -/
theorem P13_L1 (t : FiniteTiltParameters)
    (hmR : ∀ s : ℝ, 0 ≤ s → Tendsto (fun i : {L : ℝ // 0 < L} => mR t i.val i.property s) atTop
      (𝓝 (physicalMassDensity t s)))
    (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun i : {L : ℝ // 0 < L} => ∫ s in (0 : ℝ)..T,
      |(mR t i.val i.property s - gaussianMassDensityFinite t i.val s) -
        (physicalMassDensity t s - gaussianMassDensityLine t s)|) atTop (𝓝 0) := by
  have := P13_nonemptyPos
  have := P13_posAtTop_cg
  set B : ℝ := (physicalMassDensity t 0 + 1) +
    (gaussianMassDensityLine t 0 + (evenSeries t.referenceCoefficients 0 + 0)⁻¹) +
    physicalMassDensity t 0 + gaussianMassDensityLine t 0 with hB
  obtain ⟨η, hη, hS⟩ := P10_ref_lower t
  have hS0 : 0 ≤ (evenSeries t.referenceCoefficients 0 + 0)⁻¹ := inv_nonneg.2 (by linarith [hS 0])
  have hmeas : ∀ᶠ i : {L : ℝ // 0 < L} in atTop, AEStronglyMeasurable
      (fun s => |(mR t i.val i.property s - gaussianMassDensityFinite t i.val s) -
        (physicalMassDensity t s - gaussianMassDensityLine t s)|) (volume.restrict (Ι (0 : ℝ) T)) :=
    Eventually.of_forall fun i => (intervalIntegrable_iff.1
      ((((mR_ii t i.val i.property T hT).sub (cL_ii t i.val i.property T hT)).sub
        ((m_ii t hmR T hT).sub (c_ii t T hT))).abs)).aestronglyMeasurable
  have hbound : ∀ᶠ i : {L : ℝ // 0 < L} in atTop, ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) T →
      ‖|(mR t i.val i.property x - gaussianMassDensityFinite t i.val x) -
        (physicalMassDensity t x - gaussianMassDensityLine t x)|‖ ≤ B := by
    filter_upwards [eventually_ge_atTop (⟨1, one_pos⟩ : {L : ℝ // 0 < L}),
      (hmR 0 le_rfl).eventually (gt_mem_nhds (lt_add_one (physicalMassDensity t 0)))] with i hi1 him
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hT] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hL1 : (1 : ℝ) ≤ i.val := hi1
    have him' : mR t i.val i.property 0 < physicalMassDensity t 0 + 1 := him
    have m0 := m_nonneg t hmR 0 le_rfl
    have c0 := c_nonneg t 0 le_rfl
    have a1 := mR_nonneg t i.val i.property x
    have a2 : mR t i.val i.property x ≤ mR t i.val i.property 0 :=
      mR_anti t i.val i.property (mem_Ici.2 le_rfl) (mem_Ici.2 hx0) hx0
    have b1 := cL_nonneg t i.val i.property x hx0
    have b2 : gaussianMassDensityFinite t i.val x ≤ gaussianMassDensityFinite t i.val 0 :=
      cL_anti t i.val i.property (mem_Ici.2 le_rfl) (mem_Ici.2 hx0) hx0
    have b3 := P10_gaussianMassDensity_rate t i.val i.property 0 le_rfl
    have b4 : i.val⁻¹ * (evenSeries t.referenceCoefficients 0 + 0)⁻¹ ≤
        (evenSeries t.referenceCoefficients 0 + 0)⁻¹ :=
      mul_le_of_le_one_left hS0 (inv_le_one_of_one_le₀ hL1)
    rw [abs_le] at b3
    have c1 := m_nonneg t hmR x hx0
    have c2 : physicalMassDensity t x ≤ physicalMassDensity t 0 :=
      m_anti t hmR (mem_Ici.2 le_rfl) (mem_Ici.2 hx0) hx0
    have d1 := c_nonneg t x hx0
    have d2 : gaussianMassDensityLine t x ≤ gaussianMassDensityLine t 0 :=
      c_anti t (mem_Ici.2 le_rfl) (mem_Ici.2 hx0) hx0
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [b3.1, b3.2, hB]
  have hlim : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) T → Tendsto (fun i : {L : ℝ // 0 < L} =>
      |(mR t i.val i.property x - gaussianMassDensityFinite t i.val x) -
        (physicalMassDensity t x - gaussianMassDensityLine t x)|) atTop (𝓝 0) := by
    refine Eventually.of_forall fun x hx => ?_
    rw [uIoc_of_le hT] at hx
    have h := (((hmR x hx.1.le).sub (P10_gaussianMassDensity_tendsto t x hx.1.le)).sub
      (tendsto_const_nhds : Tendsto (fun _ : {L : ℝ // 0 < L} =>
        physicalMassDensity t x - gaussianMassDensityLine t x) atTop _)).abs
    have e : |physicalMassDensity t x - gaussianMassDensityLine t x -
        (physicalMassDensity t x - gaussianMassDensityLine t x)| = 0 := by
      rw [sub_self, abs_zero]
    rw [e] at h
    exact h
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := 0) (b := T)
    (f := fun _ : ℝ => (0 : ℝ)) (fun _ => B) hmeas hbound intervalIntegrable_const hlim
  simpa only [intervalIntegral.integral_zero] using key

/-- S-c → uniform control of `A_L − A` on `[0,T]` -/
theorem P13_unif (t : FiniteTiltParameters)
    (hmR : ∀ s : ℝ, 0 ≤ s → Tendsto (fun i : {L : ℝ // 0 < L} => mR t i.val i.property s) atTop
      (𝓝 (physicalMassDensity t s)))
    (T : ℝ) (hT : 0 ≤ T) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i : {L : ℝ // 0 < L} in atTop, ∀ s, 0 ≤ s → s ≤ T →
      |(∫ x in (0 : ℝ)..s, (mR t i.val i.property x - gaussianMassDensityFinite t i.val x)) -
        ∫ x in (0 : ℝ)..s, (physicalMassDensity t x - gaussianMassDensityLine t x)| < δ := by
  filter_upwards [(P13_L1 t hmR T hT).eventually (gt_mem_nhds hδ)] with i hi
  intro s hs hsT
  have hF : IntervalIntegrable (fun x => mR t i.val i.property x - gaussianMassDensityFinite t i.val x) volume 0 s :=
    (mR_ii t i.val i.property s hs).sub (cL_ii t i.val i.property s hs)
  have hf : IntervalIntegrable (fun x => physicalMassDensity t x - gaussianMassDensityLine t x) volume 0 s :=
    (m_ii t hmR s hs).sub (c_ii t s hs)
  have hG : IntervalIntegrable (fun x => |(mR t i.val i.property x - gaussianMassDensityFinite t i.val x) -
      (physicalMassDensity t x - gaussianMassDensityLine t x)|) volume 0 T :=
    (((mR_ii t i.val i.property T hT).sub (cL_ii t i.val i.property T hT)).sub
      ((m_ii t hmR T hT).sub (c_ii t T hT))).abs
  rw [← intervalIntegral.integral_sub hF hf]
  refine lt_of_le_of_lt ((intervalIntegral.abs_integral_le_integral_abs hs).trans ?_) hi
  exact intervalIntegral.integral_mono_interval le_rfl hs hsT
    (Eventually.of_forall fun x => abs_nonneg _) hG

/-- conjuncts 2-7 of `thm:PR-01` (physical symbol), conditional on the H2 interface and the PR-05 ε-bound -/
theorem P13_Spart (t : FiniteTiltParameters)
    (hH2 : ∀ (s : ℝ) (hs : 0 ≤ s),
      Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal) ∧
      Tendsto (fun L : {L : ℝ // 0 < L} => L.val⁻¹ * ∫ u, periodCharge 0 L.val u.val.toFun
        ∂(massShiftFiniteLaw t L.val L.property s hs)) atTop (𝓝 (physicalMassDensity t s)))
    (hPR05 : ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
        -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
            L hL s hs ∧
        massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
          L hL s hs ≤ 0) :
    ∃ (hpos₀ : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t 0 L hL)
      (hfin₀ : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t 0 L hL < ⊤) (pS : ℝ),
      Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t 0 L.val L.property (hpos₀ _ _) (hfin₀ _ _)) atTop
        (𝓝 pS) ∧
      (∀ s : ℝ, 0 ≤ s → Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal)) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun s => physicalMassDensity t s - gaussianMassDensityLine t s) volume 0 T) ∧
      Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)) atTop (𝓝 pS) ∧
      (∀ ε : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ ε s) → Tendsto ε atTop (𝓝 0) →
        (∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
          -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
              L hL s hs ∧
          massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs ≤ 0) →
        ∀ T : ℝ, 0 ≤ T →
          |pS - ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)| ≤ ε T) ∧
      (∃ a : ℝ → ℝ, ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ (s : ℝ) (hs : 0 ≤ s),
        |massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs -
          a s| < δ) := by
  have := P13_nonemptyPos
  have hmR : ∀ s : ℝ, 0 ≤ s → Tendsto (fun i : {L : ℝ // 0 < L} => mR t i.val i.property s) atTop
      (𝓝 (physicalMassDensity t s)) := fun s hs =>
    (hH2 s hs).2.congr fun i => (mR_eq t i.val i.property s hs).symm
  obtain ⟨ε₀, hε₀, hε₀b⟩ := hPR05
  -- the ε-hypothesis of the statement, transported to an `atTop`-eventual bound on `aR`
  have hev : ∀ ε' : ℝ → ℝ, (∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
      -ε' s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
          L hL s hs ∧
      massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
        L hL s hs ≤ 0) →
      ∀ᶠ i : {L : ℝ // 0 < L} in atTop, ∀ s, 0 ≤ s → -ε' s ≤ aR t i.val i.property s ∧ aR t i.val i.property s ≤ 0 := by
    intro ε' hε'
    filter_upwards [eventually_ge_atTop (⟨1, one_pos⟩ : {L : ℝ // 0 < L})] with i hi s hs
    rw [aR_eq t i.val i.property s hs]
    exact hε' s hs i.val i.property hi
  obtain ⟨pS, hpS, hclause, hA, hunif⟩ := P13_abstract_limit
    (fun i : {L : ℝ // 0 < L} => aR t i.val i.property)
    (fun i : {L : ℝ // 0 < L} => fun T =>
      ∫ x in (0 : ℝ)..T, (mR t i.val i.property x - gaussianMassDensityFinite t i.val x))
    (fun T => ∫ x in (0 : ℝ)..T, (physicalMassDensity t x - gaussianMassDensityLine t x)) ε₀
    (fun i T hT => P13_identity t i.val i.property T hT)
    (fun T hT δ hδ => P13_unif t hmR T hT δ hδ) hε₀ (hev ε₀ hε₀b)
  refine ⟨P10_bracketPartition_zero_pos t, P10_bracketPartition_zero_lt_top t, pS, ?_, fun s hs => (hH2 s hs).1,
    fun T hT => (m_ii t hmR T hT).sub (c_ii t T hT), hA, ?_, ?_⟩
  · refine hpS.congr fun i => ?_
    show aR t i.val i.property 0 = _
    rw [aR_eq t i.val i.property 0 le_rfl]
    exact massShiftGaussianPressure_zero_eq_bracketPressure t i.val i.property _ _
  · intro ε hεnn _ hεb T hT
    have h := hclause ε (hev ε hεb) T hT
    rw [abs_le]
    exact ⟨h.1, by linarith [h.2, hεnn T hT]⟩
  · refine ⟨fun s => pS - ∫ x in (0 : ℝ)..s, (physicalMassDensity t x - gaussianMassDensityLine t x), fun δ hδ => ?_⟩
    obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hunif δ hδ)
    refine ⟨i₀.val, fun L hL hL₀ s hs => ?_⟩
    have h : |aR t L hL s - (pS - ∫ x in (0 : ℝ)..s, (physicalMassDensity t x - gaussianMassDensityLine t x))| < δ :=
      hi₀ ⟨L, hL⟩ hL₀ s hs
    rwa [aR_eq t L hL s hs] at h

end P13PR01

end NlsGge.Pressure


-- ===== p13-pr01/S2Pseg.lean sha256 924234e5326c7d7e5a95e64f500e045b5be8d104f1ec6a8b8893252fee062955 =====
/-!
review required.  Source 06_pressure_finite_anchor.tex:375-401.
* M4 bridge: for a finite real even polynomial `Q` with `supp Q ⊆ supp P`, the auxiliary `FiniteTiltParameters`
  `auxParams t P` (same `W, a₀, a₂`, hence the same reference `S` and Gaussian `γ_{S,L}`; indices enumerate
  `supp P ∪ {0,1}`) and tilt `auxTheta t P Q` (`θ_ℓ = (a₀ + a₂ r² + Q)_{j_ℓ}`) satisfy
  `tiltShift = Q`, `bracketPotential t Q = finiteTiltPotential`, `bracketPartition t Q = fixedReferencePartition`,
  `bracketPressure t Q = finitePeriodPressure'`, and the tilted coefficients are `S + Q`.
* `P13_segment_bracket`: PR-04(a) (`finite_period_pressure_derivatives`, chain rule along `θ_0 + s v`) and FTC on
  `[0,1]`: `𝔭_L^S[S+P] = 𝔭_L^S[S] − ∫₀¹ Σ_j P_j L⁻¹ E_{μ_{S+sP,L}} Q_{2j,L} ds` (source :391-401). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P13PR01

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume
  NlsGge.Signed.Periodic
open scoped ENNReal
open NlsGge.Pressure.Internal

/-- the index set `supp P ∪ {0, 1}` -/
def auxIdx (P : ℕ →₀ ℝ) : Finset ℕ := P.support ∪ {0, 1}

theorem auxIdx_card_pos (P : ℕ →₀ ℝ) : 0 < (auxIdx P).card :=
  Finset.card_pos.2 ⟨0, Finset.mem_union_right _ (by simp)⟩

/-- auxiliary tilt parameters: the same physical data (so the same `S` and `γ_{S,L}`), indices `supp P ∪ {0,1}` -/
def auxParams (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) : FiniteTiltParameters :=
  { p := t.p, b := t.b, p_gt_two := t.p_gt_two, b_pos := t.b_pos,
    physicalCoefficients := t.physicalCoefficients, physical_admissible := t.physical_admissible,
    a₀ := t.a₀, a₂ := t.a₂, reference_convex := t.reference_convex,
    d := (auxIdx P).card, d_pos := auxIdx_card_pos P,
    indices := fun ℓ => ((auxIdx P).equivFin.symm ℓ).val,
    indices_injective := fun a b h => (auxIdx P).equivFin.symm.injective (Subtype.ext h) }

/-- `a₀ + a₂ r²` as a finitely supported coefficient vector -/
def baseR (t : FiniteTiltParameters) : ℕ →₀ ℝ := Finsupp.single 0 t.a₀ + Finsupp.single 1 t.a₂

/-- the tilt vector of `S + Q` in the auxiliary parameters -/
def auxTheta (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) : Fin (auxParams t P).d → ℝ :=
  fun ℓ => (baseR t + Q) ((auxParams t P).indices ℓ)

theorem aux_sum {M : Type*} [AddCommMonoid M] (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (f : ℕ → M) :
    ∑ ℓ : Fin (auxParams t P).d, f ((auxParams t P).indices ℓ) = ∑ j ∈ auxIdx P, f j := by
  show ∑ ℓ : Fin (auxIdx P).card, f ((auxIdx P).equivFin.symm ℓ).val = _
  rw [Equiv.sum_comp (auxIdx P).equivFin.symm (fun x : auxIdx P => f x.val)]
  exact Finset.sum_coe_sort (auxIdx P) f

theorem aux_support (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) (hQ : Q.support ⊆ P.support) :
    (baseR t + Q).support ⊆ auxIdx P := by
  intro j hj
  by_contra hn
  simp only [auxIdx, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨hP, h0, h1⟩ := hn
  have hQj : Q j = 0 := Finsupp.notMem_support_iff.1 (fun h => hP (hQ h))
  rw [Finsupp.mem_support_iff] at hj
  apply hj
  simp [baseR, Finsupp.single_apply, hQj, Ne.symm h0, Ne.symm h1]

theorem aux_sum_single (t : FiniteTiltParameters) (P R : ℕ →₀ ℝ) (hR : R.support ⊆ auxIdx P) :
    ∑ ℓ : Fin (auxParams t P).d, Finsupp.single ((auxParams t P).indices ℓ) (R ((auxParams t P).indices ℓ)) = R := by
  have h : ∑ ℓ : Fin (auxParams t P).d,
      Finsupp.single ((auxParams t P).indices ℓ) (R ((auxParams t P).indices ℓ)) =
      ∑ j ∈ auxIdx P, Finsupp.single j (R j) := aux_sum t P (fun j => Finsupp.single j (R j))
  rw [h, ← Finsupp.sum_of_support_subset R hR Finsupp.single (fun _ _ => Finsupp.single_zero _),
    Finsupp.sum_single]

theorem aux_tiltShift (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) (hQ : Q.support ⊆ P.support) :
    tiltShift (auxParams t P) (auxTheta t P Q) = Q := by
  have h := aux_sum_single t P (baseR t + Q) (aux_support t P Q hQ)
  show (∑ ℓ : Fin (auxParams t P).d, Finsupp.single ((auxParams t P).indices ℓ)
      ((baseR t + Q) ((auxParams t P).indices ℓ))) - Finsupp.single 0 t.a₀ - Finsupp.single 1 t.a₂ = Q
  rw [h]
  unfold baseR
  abel

theorem aux_potential (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) (hQ : Q.support ⊆ P.support) (L : ℝ)
    (u : SmoothPeriodic L) :
    bracketPotential t Q L u = finiteTiltPotential (auxParams t P) (auxTheta t P Q) L u := by
  have h := bracketPotential_tiltShift (auxParams t P) (auxTheta t P Q) L u
  rw [aux_tiltShift t P Q hQ] at h
  exact h

theorem aux_partition (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) (hQ : Q.support ⊆ P.support) (L : ℝ)
    (hL : 0 < L) :
    bracketPartition t Q L hL = fixedReferencePartition (auxParams t P) (auxTheta t P Q) L hL := by
  unfold bracketPartition fixedReferencePartition
  exact lintegral_congr fun u => by rw [aux_potential t P Q hQ L u]

theorem aux_pos (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) (hQ : Q.support ⊆ P.support) (L : ℝ) (hL : 0 < L) :
    0 < bracketPartition t Q L hL := by
  rw [aux_partition t P Q hQ L hL]
  exact fixedReferencePartition_pos _ _ L hL

theorem aux_lt_top (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) (hQ : Q.support ⊆ P.support) (L : ℝ)
    (hL : 0 < L) : bracketPartition t Q L hL < ⊤ := by
  rw [aux_partition t P Q hQ L hL]
  exact fixedReferencePartition_lt_top _ _ L hL

theorem aux_pressure (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) (hQ : Q.support ⊆ P.support) (L : ℝ)
    (hL : 0 < L) (hpos : 0 < bracketPartition t Q L hL) (hfin : bracketPartition t Q L hL < ⊤) :
    bracketPressure t Q L hL hpos hfin = finitePeriodPressure' (auxParams t P) (auxTheta t P Q) L hL := by
  unfold bracketPressure finitePeriodPressure' finitePeriodPressure
  rw [aux_partition t P Q hQ L hL]

theorem aux_coeff_sum (t : FiniteTiltParameters) (P R : ℕ →₀ ℝ) (hR : R.support ⊆ auxIdx P) (j : ℕ) :
    ∑ ℓ : Fin (auxParams t P).d,
      (if (auxParams t P).indices ℓ = j then R ((auxParams t P).indices ℓ) else 0) = R j := by
  have h : ∑ ℓ : Fin (auxParams t P).d,
      (if (auxParams t P).indices ℓ = j then R ((auxParams t P).indices ℓ) else 0) =
      ∑ j' ∈ auxIdx P, (if j' = j then R j' else 0) := aux_sum t P (fun j' => if j' = j then R j' else 0)
  rw [h, Finset.sum_ite_eq' (auxIdx P) j R]
  split_ifs with hj
  · rfl
  · exact (Finsupp.notMem_support_iff.1 (fun h' => hj (hR h'))).symm

/-- the tilted coefficients of the auxiliary tilt are those of `S + Q` -/
theorem aux_coeff (t : FiniteTiltParameters) (P Q : ℕ →₀ ℝ) (hQ : Q.support ⊆ P.support) :
    finiteTiltCoefficients (auxParams t P) (auxTheta t P Q) = fun j => t.referenceCoefficients j + Q j := by
  funext j
  show t.physicalCoefficients j + ∑ ℓ : Fin (auxParams t P).d,
      (if (auxParams t P).indices ℓ = j then (baseR t + Q) ((auxParams t P).indices ℓ) else 0) =
    t.referenceCoefficients j + Q j
  rw [aux_coeff_sum t P (baseR t + Q) (aux_support t P Q hQ) j]
  rcases j with _ | _ | j <;>
    simp [baseR, FiniteTiltParameters.referenceCoefficients, physicalCorrection, Finsupp.single_apply] <;> ring

/-- `θ ↦ p^S_L(θ)` for the auxiliary parameters -/
def auxF (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) : (Fin (auxParams t P).d → ℝ) → ℝ :=
  fun θ => finitePeriodPressure' (auxParams t P) θ L hL

/-- the direction `v_ℓ = P_{j_ℓ}` of the segment -/
def auxV (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) : Fin (auxParams t P).d → ℝ :=
  fun ℓ => P ((auxParams t P).indices ℓ)

theorem aux_theta_segment (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (s : ℝ) :
    auxTheta t P (s • P) = auxTheta t P 0 + s • auxV t P := by
  funext ℓ
  simp [auxTheta, auxV, Finsupp.add_apply, Finsupp.smul_apply]

/-- PR-04(a) + chain rule + FTC on `[0,1]` along the segment `θ_0 + s v` of the auxiliary tilt -/
theorem P13_segment (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) :
    finitePeriodPressure' (auxParams t P) (auxTheta t P P) L hL =
      finitePeriodPressure' (auxParams t P) (auxTheta t P 0) L hL -
      ∫ s in (0 : ℝ)..1, ∑ ℓ : Fin (auxParams t P).d, P ((auxParams t P).indices ℓ) *
        (L⁻¹ * ∫ u, periodCharge ((auxParams t P).indices ℓ) L u.val.toFun
          ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL)) := by
  obtain ⟨hC, hpart⟩ := finite_period_pressure_derivatives (auxParams t P) L hL
  have hdiff : Differentiable ℝ (auxF t P L hL) := hC.differentiable (by simp)
  have hpd : ∀ (θ : Fin (auxParams t P).d → ℝ) (ℓ : Fin (auxParams t P).d),
      fderiv ℝ (auxF t P L hL) θ (Pi.single ℓ 1) =
      -(L⁻¹ * ∫ u, periodCharge ((auxParams t P).indices ℓ) L u.val.toFun
        ∂(finiteTiltLaw' (auxParams t P) θ L hL)) := by
    intro θ ℓ
    have hp : HasDerivAt (fun s : ℝ => θ + s • (Pi.single ℓ 1 : Fin (auxParams t P).d → ℝ)) (Pi.single ℓ 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single ℓ 1 : Fin (auxParams t P).d → ℝ)).const_add θ
    have hF0 : HasFDerivAt (auxF t P L hL) (fderiv ℝ (auxF t P L hL) θ)
        (θ + (0 : ℝ) • (Pi.single ℓ 1 : Fin (auxParams t P).d → ℝ)) := by
      rw [zero_smul, add_zero]
      exact (hdiff θ).hasFDerivAt
    have h2 := hF0.comp_hasDerivAt (0 : ℝ) hp
    exact h2.unique ((hpart θ).2.2.1 ℓ)
  have hvsum : auxV t P = ∑ ℓ, auxV t P ℓ • (Pi.single ℓ (1 : ℝ) : Fin (auxParams t P).d → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ A : (Fin (auxParams t P).d → ℝ) →L[ℝ] ℝ,
      A (auxV t P) = ∑ ℓ, auxV t P ℓ * A (Pi.single ℓ 1) := by
    intro A
    conv_lhs => rw [hvsum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => auxF t P L hL (auxTheta t P 0 + s • auxV t P))
      (fderiv ℝ (auxF t P L hL) (auxTheta t P 0 + s • auxV t P) (auxV t P)) s := by
    intro s _
    have hp : HasDerivAt (fun s : ℝ => auxTheta t P 0 + s • auxV t P) (auxV t P) s := by
      simpa using ((hasDerivAt_id s).smul_const (auxV t P)).const_add (auxTheta t P 0)
    exact (hdiff _).hasFDerivAt.comp_hasDerivAt s hp
  have hcf : Continuous (fderiv ℝ (auxF t P L hL)) := hC.continuous_fderiv (by simp)
  have hcont : Continuous (fun s : ℝ =>
      fderiv ℝ (auxF t P L hL) (auxTheta t P 0 + s • auxV t P) (auxV t P)) :=
    (hcf.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  have hg' : ∀ s : ℝ, fderiv ℝ (auxF t P L hL) (auxTheta t P 0 + s • auxV t P) (auxV t P) =
      -∑ ℓ : Fin (auxParams t P).d, P ((auxParams t P).indices ℓ) *
        (L⁻¹ * ∫ u, periodCharge ((auxParams t P).indices ℓ) L u.val.toFun
          ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL)) := by
    intro s
    rw [hlin, aux_theta_segment t P s]
    simp only [hpd, mul_neg, Finset.sum_neg_distrib, auxV]
  simp only [hg'] at hftc
  rw [intervalIntegral.integral_neg] at hftc
  have h1 : auxF t P L hL (auxTheta t P 0 + (1 : ℝ) • auxV t P) =
      finitePeriodPressure' (auxParams t P) (auxTheta t P P) L hL := by
    unfold auxF
    rw [← aux_theta_segment t P 1, one_smul]
  have h0 : auxF t P L hL (auxTheta t P 0 + (0 : ℝ) • auxV t P) =
      finitePeriodPressure' (auxParams t P) (auxTheta t P 0) L hL := by
    unfold auxF
    rw [zero_smul, add_zero]
  rw [h1, h0] at hftc
  linarith

/-- the finite-period segment formula for bracket pressures (source :391-401) -/
theorem P13_segment_bracket (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L)
    (hpos : 0 < bracketPartition t P L hL) (hfin : bracketPartition t P L hL < ⊤)
    (hpos₀ : 0 < bracketPartition t 0 L hL) (hfin₀ : bracketPartition t 0 L hL < ⊤) :
    bracketPressure t P L hL hpos hfin = bracketPressure t 0 L hL hpos₀ hfin₀ -
      ∫ s in (0 : ℝ)..1, P.sum (fun j c => c * (L⁻¹ * ∫ u, periodCharge j L u.val.toFun
          ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL))) := by
  rw [aux_pressure t P P subset_rfl L hL, aux_pressure t P 0 (by simp) L hL, P13_segment t P L hL]
  congr 2
  funext s
  rw [Finsupp.sum_of_support_subset P (show P.support ⊆ auxIdx P from Finset.subset_union_left)
    (fun j c => c * (L⁻¹ * ∫ u, periodCharge j L u.val.toFun
      ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL))) (fun _ _ => zero_mul _)]
  exact aux_sum t P (fun j => P j * (L⁻¹ * ∫ u, periodCharge j L u.val.toFun
    ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL)))

/-- the finite-period law on the segment is the FP-01 canonical law of `S + sP` -/
theorem aux_law_canonical (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (s : ℝ) (L : ℝ) (hL : 0 < L) :
    CP7FP01Probe.IsFourierCanonicalLimit (fun j => t.referenceCoefficients j + (s • P) j) L hL
      (finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL) := by
  rw [← aux_coeff t P (s • P) Finsupp.support_smul]
  exact finiteTiltLaw'_isFourierCanonicalLimit _ _ L hL

end P13PR01

end NlsGge.Pressure


-- ===== p13-pr01/S3H2.lean sha256 d2f907ad19788d3036e2bae79875ef961a9de4c04e4e36d5d02a259439252925 =====
/-!
`P13_Spart` with its `hH2` hypothesis discharged by P12's proved `P12H2.P12_massMean_tendsto` (H2Bridge e0e6d8d0).
Remaining hypothesis: the PR-05 ε-bound (discharged by inlined `large_mass_anchor` at final assembly). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P13PR01

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume
  NlsGge.Signed.Periodic
open scoped ENNReal
open NlsGge.Pressure.Internal

theorem P13_Spart_H2 (t : FiniteTiltParameters)
    (hPR05 : ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
        -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
            L hL s hs ∧
        massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
          L hL s hs ≤ 0) :
    ∃ (hpos₀ : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t 0 L hL)
      (hfin₀ : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t 0 L hL < ⊤) (pS : ℝ),
      Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t 0 L.val L.property (hpos₀ _ _) (hfin₀ _ _)) atTop
        (𝓝 pS) ∧
      (∀ s : ℝ, 0 ≤ s → Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal)) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun s => physicalMassDensity t s - gaussianMassDensityLine t s) volume 0 T) ∧
      Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)) atTop (𝓝 pS) ∧
      (∀ ε : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ ε s) → Tendsto ε atTop (𝓝 0) →
        (∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
          -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
              L hL s hs ∧
          massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs ≤ 0) →
        ∀ T : ℝ, 0 ≤ T →
          |pS - ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)| ≤ ε T) ∧
      (∃ a : ℝ → ℝ, ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ (s : ℝ) (hs : 0 ≤ s),
        |massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs -
          a s| < δ) :=
  P13_Spart t (fun s hs => P12H2.P12_massMean_tendsto t s hs) hPR05

end P13PR01

end NlsGge.Pressure


-- ===== p13-pr01/S4Full.lean sha256 144338cb17894b46c8fe724059609f684b4ab206bc8329e306e68f984fe88c9b =====
/-!
`P13_Spart_H2` with its PR-05 hypothesis discharged by the inlined, proved `CP7PR05Draft.large_mass_anchor`
(p2-pr05/s5 3102c95f) at `σ = S`. ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P13PR01

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume
  NlsGge.Signed.Periodic
open scoped ENNReal
open NlsGge.Pressure.Internal

/-- the PR-05 ε-bound in the form used by `P13_Spart` -/
theorem P13_PR05 (t : FiniteTiltParameters) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
        -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
            L hL s hs ∧
        massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
          L hL s hs ≤ 0 := by
  obtain ⟨ε, -, -, hε0, hb⟩ := NlsGge.Pressure.CP7PR05Draft.large_mass_anchor t.p t.b t.p_gt_two t.b_pos
    t.referenceCoefficients t.reference_convex
  exact ⟨ε, hε0, fun s hs L _ hL1 => (hb s hs).2 L hL1⟩

/-- conjuncts 2-7 of `thm:PR-01`, no hypotheses -/
theorem P13_Spart_full (t : FiniteTiltParameters) :
    ∃ (hpos₀ : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t 0 L hL)
      (hfin₀ : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t 0 L hL < ⊤) (pS : ℝ),
      Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t 0 L.val L.property (hpos₀ _ _) (hfin₀ _ _)) atTop
        (𝓝 pS) ∧
      (∀ s : ℝ, 0 ≤ s → Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal)) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun s => physicalMassDensity t s - gaussianMassDensityLine t s) volume 0 T) ∧
      Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)) atTop (𝓝 pS) ∧
      (∀ ε : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ ε s) → Tendsto ε atTop (𝓝 0) →
        (∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
          -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
              L hL s hs ∧
          massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs ≤ 0) →
        ∀ T : ℝ, 0 ≤ T →
          |pS - ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)| ≤ ε T) ∧
      (∃ a : ℝ → ℝ, ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ (s : ℝ) (hs : 0 ≤ s),
        |massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs -
          a s| < δ) :=
  P13_Spart_H2 t (P13_PR05 t)

end P13PR01

end NlsGge.Pressure


-- ===== p13-pr01/S5H3c.lean sha256 a4061d47d3a45fec548394c51d9db03fc7bf5c43e5e4c431a8c3364fc9db0b24 =====
/-!
Source 06_pressure_finite_anchor.tex:378-386: every `S + sP`, `s ∈ [0,1]`, is `correctedCoefficients S m (s·P|_{≤m})`
with `m = max supp P`; the vectors `s·P|_{≤m}` form the compact image of `[0,1]`; MO-01 clause (2)
(`factorial_charge_means`, inlined MO01RootExport 98e56f09) gives one constant for the whole segment.  Finiteness of the
charge mean (MO-01) and the integrability of `Q_{2j,L}` (PR-04(a), `j ∈ supp P ⊆` auxiliary indices) are used before the
real integral is identified with the extended one. ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P13PR01

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume
  NlsGge.Signed.Periodic
open scoped ENNReal

theorem periodCharge_nonneg' (j : ℕ) (L : ℝ) (hL : 0 ≤ L) (u : ℝ → ℂ) : 0 ≤ periodCharge j L u := by
  unfold NlsGge.Hierarchy.Positive.periodCharge
  refine intervalIntegral.integral_nonneg hL fun x _ => ?_
  unfold NlsGge.Hierarchy.Positive.density
  exact Finset.sum_nonneg fun m _ => sq_nonneg _

/-- an auxiliary index carrying a given `j ∈ supp P` -/
theorem aux_index_of_mem (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (j : ℕ) (hj : j ∈ P.support) :
    ∃ ℓ : Fin (auxParams t P).d, (auxParams t P).indices ℓ = j := by
  refine ⟨(auxIdx P).equivFin ⟨j, Finset.mem_union_left _ hj⟩, ?_⟩
  show ((auxIdx P).equivFin.symm ((auxIdx P).equivFin ⟨j, Finset.mem_union_left _ hj⟩)).val = j
  rw [Equiv.symm_apply_apply]

/-- **H3(c)**: `0 ≤ L⁻¹ E_{μ_{S+sP,L}} Q_{2j,L} ≤ C_j` for all `L ≥ 1`, `s ∈ [0,1]`, `j ∈ supp P` -/
theorem P13_H3c (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) :
    ∃ C : ℕ → ℝ, ∀ j ∈ P.support, ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      0 ≤ L⁻¹ * ∫ u, periodCharge j L u.val.toFun
        ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL) ∧
      L⁻¹ * ∫ u, periodCharge j L u.val.toFun
        ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL) ≤ C j := by
  obtain ⟨BS, η, hW⟩ := t.reference_convex
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = P.support.sup id := ⟨_, rfl⟩
  have hK : IsCompact ((fun s : ℝ => fun i : Fin (m + 1) => s * P i.val) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (continuous_pi fun i => continuous_id.mul continuous_const)
  obtain ⟨C, -, hC⟩ := NlsGge.InfiniteVolume.Moments.factorial_charge_means.2 t.p t.b t.p_gt_two t.b_pos
    t.referenceCoefficients BS η hW m _ hK
  refine ⟨fun j => C * ((j : ℝ) + 1) ^ (t.p / 2 - 1) / factorialWeight t.p t.b j, ?_⟩
  intro j hj s hs0 hs1 L hL hL1
  have hcoef : NlsGge.Signed.Periodic.CP7MO01Probe.correctedCoefficients t.referenceCoefficients m
      (fun i : Fin (m + 1) => s * P i.val) = fun k => t.referenceCoefficients k + (s • P) k := by
    funext k
    simp only [NlsGge.Signed.Periodic.CP7MO01Probe.correctedCoefficients, Finsupp.smul_apply, smul_eq_mul]
    split_ifs with hk
    · rfl
    · have hPk : P k = 0 := by
        by_contra hne
        have h2 : k ≤ P.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
        omega
      rw [hPk, mul_zero]
  have hcan : CP7FP01Probe.IsFourierCanonicalLimit
      (NlsGge.Signed.Periodic.CP7MO01Probe.correctedCoefficients t.referenceCoefficients m
        (fun i : Fin (m + 1) => s * P i.val)) L (lt_of_lt_of_le one_pos hL1)
      (finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL) := by
    rw [hcoef]
    exact aux_law_canonical t P s L hL
  have hmemK : (fun i : Fin (m + 1) => s * P i.val) ∈
      (fun s : ℝ => fun i : Fin (m + 1) => s * P i.val) '' Icc (0 : ℝ) 1 := ⟨s, ⟨hs0, hs1⟩, rfl⟩
  obtain ⟨-, hbd⟩ := hC (fun i : Fin (m + 1) => s * P i.val) hmemK j L hL1
    (finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL) hcan
  -- integrability of `Q_{2j,L}` (PR-04(a) at the auxiliary index of `j`) before the identification
  obtain ⟨ℓ, hℓ⟩ := aux_index_of_mem t P j hj
  have hint := ((finite_period_pressure_derivatives (auxParams t P) L hL).2 (auxTheta t P (s • P))).1 ℓ
  have hmeas : AEStronglyMeasurable (fun u : SmoothPeriodic L => periodCharge j L u.val.toFun)
      (finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL) := by
    rw [← hℓ]
    exact hint.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL]
      (fun u : SmoothPeriodic L => periodCharge j L u.val.toFun) :=
    Eventually.of_forall fun u => periodCharge_nonneg' j L hL.le u.val.toFun
  have hX : ∫ u, periodCharge j L u.val.toFun ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL) =
      (NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt j L
        (finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    rfl
  have hw : 0 < factorialWeight t.p t.b j := factorialWeight_pos t.b_pos j
  rw [hX]
  refine ⟨mul_nonneg (inv_nonneg.2 hL.le) ENNReal.toReal_nonneg, ?_⟩
  rw [le_div_iff₀ hw]
  calc L⁻¹ * (NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt j L
          (finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL)).toReal * factorialWeight t.p t.b j
      = factorialWeight t.p t.b j / L * (NlsGge.Signed.Periodic.CP7MO01Probe.chargeMeanExt j L
          (finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL)).toReal := by ring
    _ ≤ _ := hbd

end P13PR01

end NlsGge.Pressure


-- ===== p13-pr01/S6Ppart.lean sha256 0e606ed791d92341f29a10beff3204c285ce6a4583a9c044f9aa57c115625420 =====
/-!
Source 06_pressure_finite_anchor.tex:387-406.  STAGING: `P13_Ppart` and `P13_main_of_H3` take the H3(a)/(b)
interface (owned by P12, p10-pr01/h3-density) as the explicit hypothesis `hH3`; the final theorem discharges it.
* `P13_G_cont`: the finite-period segment integrand is continuous in `s` (it is `−∂_v p_L^S` along the segment).
* `P13_Ppart`: dominated convergence on `[0,1]` in `P13_segment_bracket` (bound from H3(c), pointwise limit from
  H3(b)) ⇒ conjunct 8 for one `P`, with `pS = lim 𝔭_L^S[S]`.
* `P13_conj1`: conjunct 1 from conjunct 8 at `P = tiltShift t θ` (`bracketPotential_tiltShift`). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P13PR01

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume
  NlsGge.Signed.Periodic
open scoped ENNReal Interval
open NlsGge.Pressure.Internal

/-- the finite-period segment integrand `s ↦ Σ_j P_j L⁻¹ E_{μ_{S+sP,L}} Q_{2j,L}` -/
def segG (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) (s : ℝ) : ℝ :=
  P.sum (fun j c => c * (L⁻¹ * ∫ u, periodCharge j L u.val.toFun
    ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL)))

/-- its line limit `s ↦ Σ_j P_j ∫ ρ_{2j}(u;0) dμ^∞_{S+sP}` -/
def segg (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (s : ℝ) : ℝ :=
  P.sum (fun j c => c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal))

theorem P13_G_cont (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) : Continuous (segG t P L hL) := by
  obtain ⟨hC, hpart⟩ := finite_period_pressure_derivatives (auxParams t P) L hL
  have hdiff : Differentiable ℝ (auxF t P L hL) := hC.differentiable (by simp)
  have hpd : ∀ (θ : Fin (auxParams t P).d → ℝ) (ℓ : Fin (auxParams t P).d),
      fderiv ℝ (auxF t P L hL) θ (Pi.single ℓ 1) =
      -(L⁻¹ * ∫ u, periodCharge ((auxParams t P).indices ℓ) L u.val.toFun
        ∂(finiteTiltLaw' (auxParams t P) θ L hL)) := by
    intro θ ℓ
    have hp : HasDerivAt (fun s : ℝ => θ + s • (Pi.single ℓ 1 : Fin (auxParams t P).d → ℝ)) (Pi.single ℓ 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single ℓ 1 : Fin (auxParams t P).d → ℝ)).const_add θ
    have hF0 : HasFDerivAt (auxF t P L hL) (fderiv ℝ (auxF t P L hL) θ)
        (θ + (0 : ℝ) • (Pi.single ℓ 1 : Fin (auxParams t P).d → ℝ)) := by
      rw [zero_smul, add_zero]
      exact (hdiff θ).hasFDerivAt
    have h2 := hF0.comp_hasDerivAt (0 : ℝ) hp
    exact h2.unique ((hpart θ).2.2.1 ℓ)
  have hvsum : auxV t P = ∑ ℓ, auxV t P ℓ • (Pi.single ℓ (1 : ℝ) : Fin (auxParams t P).d → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ A : (Fin (auxParams t P).d → ℝ) →L[ℝ] ℝ,
      A (auxV t P) = ∑ ℓ, auxV t P ℓ * A (Pi.single ℓ 1) := by
    intro A
    conv_lhs => rw [hvsum]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have hcf : Continuous (fderiv ℝ (auxF t P L hL)) := hC.continuous_fderiv (by simp)
  have hcont : Continuous (fun s : ℝ =>
      fderiv ℝ (auxF t P L hL) (auxTheta t P 0 + s • auxV t P) (auxV t P)) :=
    (hcf.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have heq : segG t P L hL = fun s : ℝ => -fderiv ℝ (auxF t P L hL) (auxTheta t P 0 + s • auxV t P) (auxV t P) := by
    funext s
    rw [hlin, ← aux_theta_segment t P s]
    simp only [hpd, mul_neg, Finset.sum_neg_distrib, neg_neg, auxV]
    unfold segG
    rw [Finsupp.sum_of_support_subset P (show P.support ⊆ auxIdx P from Finset.subset_union_left)
      (fun j c => c * (L⁻¹ * ∫ u, periodCharge j L u.val.toFun
        ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL))) (fun _ _ => zero_mul _)]
    exact (aux_sum t P (fun j => P j * (L⁻¹ * ∫ u, periodCharge j L u.val.toFun
      ∂(finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L hL)))).symm
  rw [heq]
  exact hcont.neg

/-- conjunct 8 for one `P` (dominated convergence on `[0,1]`), given the H3(a)/(b) interface -/
theorem P13_Ppart (t : FiniteTiltParameters) (pS : ℝ)
    (h0 : Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t 0 L.val L.property
      (P10_bracketPartition_zero_pos t _ _) (P10_bracketPartition_zero_lt_top t _ _)) atTop (𝓝 pS))
    (hH3 : ∀ (Q : ℕ →₀ ℝ) (j : ℕ),
      Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t Q : Measure SmoothLocal) ∧
      ∀ ν : (L : {L : ℝ // 0 < L}) → Measure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, CP7FP01Probe.IsFourierCanonicalLimit (fun k => t.referenceCoefficients k + Q k)
          L.val L.property (ν L)) →
        Tendsto (fun L : {L : ℝ // 0 < L} => L.val⁻¹ * ∫ u, periodCharge j L.val u.val.toFun ∂(ν L)) atTop
          (𝓝 (∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t Q : Measure SmoothLocal))))
    (P : ℕ →₀ ℝ) :
    ∃ (hpos : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t P L hL)
      (hfin : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t P L hL < ⊤) (pP : ℝ),
      Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t P L.val L.property (hpos _ _) (hfin _ _)) atTop
        (𝓝 pP) ∧
      (∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ j ∈ P.support,
        Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t (s • P) : Measure SmoothLocal)) ∧
      IntervalIntegrable (fun s : ℝ => P.sum (fun j c =>
        c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal)))
        volume 0 1 ∧
      pP = pS - ∫ s in (0 : ℝ)..1, P.sum (fun j c =>
        c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal)) := by
  have := P13_nonemptyPos
  have := P13_posAtTop_cg
  obtain ⟨Cb, hCb⟩ := P13_H3c t P
  set B : ℝ := ∑ j ∈ P.support, |P j| * Cb j with hB
  have hGlim : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      Tendsto (fun L : {L : ℝ // 0 < L} => segG t P L.val L.property s) atTop (𝓝 (segg t P s)) := by
    intro s _ _
    unfold segG segg Finsupp.sum
    exact tendsto_finsetSum _ fun j _ =>
      ((hH3 (s • P) j).2 (fun L => finiteTiltLaw' (auxParams t P) (auxTheta t P (s • P)) L.val L.property)
        (fun L => aux_law_canonical t P s L.val L.property)).const_mul (P j)
  have hGbd : ∀ L : {L : ℝ // 0 < L}, 1 ≤ L.val → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |segG t P L.val L.property s| ≤ B := by
    intro L hL1 s hs0 hs1
    unfold segG Finsupp.sum
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have h := hCb j hj s hs0 hs1 L.val L.property hL1
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_of_nonneg h.1).trans_le h.2) (abs_nonneg _)
  have hgbd : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |segg t P s| ≤ B := fun s hs0 hs1 =>
    le_of_tendsto (hGlim s hs0 hs1).abs (by
      filter_upwards [eventually_ge_atTop (⟨1, one_pos⟩ : {L : ℝ // 0 < L})] with L hL
      exact hGbd L hL s hs0 hs1)
  have hmem : ∀ x ∈ Ι (0 : ℝ) 1, 0 ≤ x ∧ x ≤ 1 := fun x hx => by
    rw [uIoc_of_le zero_le_one] at hx
    exact ⟨hx.1.le, hx.2⟩
  have hDCT : Tendsto (fun L : {L : ℝ // 0 < L} => ∫ s in (0 : ℝ)..1, segG t P L.val L.property s) atTop
      (𝓝 (∫ s in (0 : ℝ)..1, segg t P s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun L => (P13_G_cont t P L.val L.property).aestronglyMeasurable) ?_
      intervalIntegrable_const (Eventually.of_forall fun x hx => hGlim x (hmem x hx).1 (hmem x hx).2)
    filter_upwards [eventually_ge_atTop (⟨1, one_pos⟩ : {L : ℝ // 0 < L})] with L hL
    exact Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]
      exact hGbd L hL x (hmem x hx).1 (hmem x hx).2
  have hgmeas : AEStronglyMeasurable (segg t P) (volume.restrict (Ι (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun L : {L : ℝ // 0 < L} => (P13_G_cont t P L.val L.property).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_uIoc).2
        (Eventually.of_forall fun x hx => hGlim x (hmem x hx).1 (hmem x hx).2))
  have hgii : IntervalIntegrable (segg t P) volume 0 1 :=
    intervalIntegrable_iff.2 (Integrable.mono' (intervalIntegrable_iff.1 (intervalIntegrable_const (c := B)))
      hgmeas ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]
        exact hgbd x (hmem x hx).1 (hmem x hx).2)))
  refine ⟨fun L hL => aux_pos t P P subset_rfl L hL, fun L hL => aux_lt_top t P P subset_rfl L hL,
    pS - ∫ s in (0 : ℝ)..1, segg t P s, ?_, fun s _ _ j _ => (hH3 (s • P) j).1, hgii, rfl⟩
  refine (h0.sub hDCT).congr fun L => ?_
  exact (P13_segment_bracket t P L.val L.property _ _ _ _).symm

/-- conjunct 1 from conjunct 8 at `P = tiltShift t θ` -/
theorem P13_conj1 (t : FiniteTiltParameters)
    (hP : ∀ P : ℕ →₀ ℝ, ∃ pP : ℝ, Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t P L.val L.property
      (aux_pos t P P subset_rfl _ _) (aux_lt_top t P P subset_rfl _ _)) atTop (𝓝 pP)) :
    ∀ θ : Fin t.d → ℝ, ∃ pθ : ℝ,
      Tendsto (fun L : {L : ℝ // 0 < L} => finitePeriodPressure' t θ L.val L.property) atTop (𝓝 pθ) := by
  intro θ
  obtain ⟨pθ, h⟩ := hP (tiltShift t θ)
  refine ⟨pθ, h.congr fun L => ?_⟩
  have hZ : bracketPartition t (tiltShift t θ) L.val L.property = fixedReferencePartition t θ L.val L.property := by
    unfold bracketPartition fixedReferencePartition
    exact lintegral_congr fun u => by rw [bracketPotential_tiltShift]
  unfold bracketPressure finitePeriodPressure' finitePeriodPressure
  rw [hZ]

end P13PR01

end NlsGge.Pressure


-- ===== p13-pr01/S7MainH3.lean sha256 fc6d1b9370c01006e026c1bdb0b3321cbf693df80ba0987887aba9b39b495f4d =====
/-!
(text extracted from PR01Statement 9f94d36d by the generator) under the H3(a)/(b) hypothesis `hH3` (P12, h3-density).
The final file proves `fixed_reference_pressure_exists` by the same proof with `hH3` discharged. ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P13PR01

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
open NlsGge.Pressure.Internal

theorem P13_main_of_H3 (t : FiniteTiltParameters)
    (hH3 : ∀ (Q : ℕ →₀ ℝ) (j : ℕ),
      Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t Q : Measure SmoothLocal) ∧
      ∀ ν : (L : {L : ℝ // 0 < L}) → Measure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, CP7FP01Probe.IsFourierCanonicalLimit (fun k => t.referenceCoefficients k + Q k)
          L.val L.property (ν L)) →
        Tendsto (fun L : {L : ℝ // 0 < L} => L.val⁻¹ * ∫ u, periodCharge j L.val u.val.toFun ∂(ν L)) atTop
          (𝓝 (∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t Q : Measure SmoothLocal)))) :
    -- 𝔭^S(θ) = lim_{L→∞} 𝔭_L^S(θ) exists and is finite for every θ ∈ ℝ^d (positive real periods)
    (∀ θ : Fin t.d → ℝ, ∃ pθ : ℝ,
      Tendsto (fun L : {L : ℝ // 0 < L} => finitePeriodPressure' t θ L.val L.property) atTop (𝓝 pθ)) ∧
    -- the physical symbol S (P = 0) and the mass formula
    ∃ (hpos₀ : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t 0 L hL)
      (hfin₀ : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t 0 L hL < ⊤) (pS : ℝ),
      Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t 0 L.val L.property (hpos₀ _ _) (hfin₀ _ _)) atTop
        (𝓝 pS) ∧
      (∀ s : ℝ, 0 ≤ s → Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal)) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun s => physicalMassDensity t s - gaussianMassDensityLine t s) volume 0 T) ∧
      Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)) atTop (𝓝 pS) ∧
      (∀ ε : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ ε s) → Tendsto ε atTop (𝓝 0) →
        (∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
          -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
              L hL s hs ∧
          massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs ≤ 0) →
        ∀ T : ℝ, 0 ≤ T →
          |pS - ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)| ≤ ε T) ∧
      -- 𝔞_L(t) converge uniformly for t ∈ [0, ∞) to their thermodynamic limits
      (∃ a : ℝ → ℝ, ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ (s : ℝ) (hs : 0 ≤ s),
        |massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs -
          a s| < δ) ∧
      -- every finite real perturbation W̃ = S + P: finite limit, and the polynomial formula
      ∀ P : ℕ →₀ ℝ,
        ∃ (hpos : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t P L hL)
          (hfin : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t P L hL < ⊤) (pP : ℝ),
          Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t P L.val L.property (hpos _ _) (hfin _ _)) atTop
            (𝓝 pP) ∧
          (∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ j ∈ P.support,
            Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t (s • P) : Measure SmoothLocal)) ∧
          IntervalIntegrable (fun s : ℝ => P.sum (fun j c =>
            c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal)))
            volume 0 1 ∧
          pP = pS - ∫ s in (0 : ℝ)..1, P.sum (fun j c =>
            c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal)) := by
  obtain ⟨hpos₀, hfin₀, pS, h2, h3, h4, h5, h6, h7⟩ := P13_Spart_full t
  have hP := P13_Ppart t pS h2 hH3
  refine ⟨P13_conj1 t fun P => ?_, hpos₀, hfin₀, pS, h2, h3, h4, h5, h6, h7, hP⟩
  obtain ⟨_, _, pP, hT, _⟩ := hP P
  exact ⟨pP, hT⟩

end P13PR01

end NlsGge.Pressure


-- ===== P13 PREDECESSOR INCLUSION p10-pr01/h3-density/H3Density.lean sha256 dd6247ab035bdd4eb80bd4ad82673d0663f6354cf7580dcd66a603afd68932bc (P12 H3; job 224446 rc=0) =====
section P13H3Wrap
/-!
required.  Source 06_pressure_finite_anchor.tex:384-389 (ST-02 + MO-02 limits of `L⁻¹ E Q_{2j}` along the segment), with
06_pressure_convexity.tex:33-41 / IN-POSITIVE-DENSITIES (`F_{j,m}` is a jet polynomial).
* The frozen IN-POSITIVE-DENSITIES proof already gives `F_{j,m}(u;x) = cjEval u x (fPoly j m)` for smooth `u`
  (`NlsGge.Hierarchy.Positive.gradedVector_eq_fPoly`, Densities.lean).  NO new definition of the density is introduced.
* `obsOf Q`: the DEF-LOCAL-POLYNOMIAL-TEST term list of a complex jet polynomial `Q` (one point-0 term per monomial of
  `Q`, coefficient `Q.coeff s`, the jet factor `(b, n)` repeated `s (b, n)` times); `obsOf_eval`: its value is
  `cjEval u 0 Q`.
* `conjPoly`: coefficient conjugation + symbol swap `u^{(n)} ↔ ū^{(n)}`; `cjEval_conjPoly`: it evaluates to the conjugate.
* `densityJet j = Σ_{m=1}^{j+1} fPoly j m · conjPoly (fPoly j m)`; `cjEval_densityJet`: it evaluates to `ρ_{2j}(u;x)`.
* `densityObs j := obsOf (densityJet j)`; `densityObs_eval`: `O_j.eval u = ρ_{2j}(u;0)` (as a complex number), hence
  `density j u 0 = Re (O_j.eval u)` (`density_eq_re_densityObs`).
* (b) `integral_periodCharge`: `∫ Q_{2j,L} dμ = L ∫ ρ_{2j}(u;0) dμ` for every FP-01 canonical probability law
  (FP-08 translation invariance `Invariance.canonical_translate_invariant` + frozen `Invariance.density_translate`,
  Tonelli; joint measurability from frozen `measurable_rhohat`/`rhohat_eq`).
* (a)+(b) `P12_densityMean_seq` / `P12_densityMean_tendsto`: along the segment laws
  `μ_{s,L} = finiteTiltLaw' (auxParams t P) (auxTheta t P (s•P)) L` (FP-01 canonical for `S + sP`, P13's
  `aux_law_canonical`): integrability of `ρ_{2j}(·;0)` under `perturbedLineLaw t (s•P)` and
  `L⁻¹ ∫ Q_{2j,L} dμ_{s,L} → ∫ ρ_{2j}(u;0) d perturbedLineLaw t (s•P)` along `atTop` on `{L // 0 < L}`
  (ST-02 `canonicalStaticLaw_spec` + MO-02 clause (3) at `densityObs j`; sequential characterization as in H2). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P12H3

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal ContDiff

/-! ### A complex jet polynomial as a DEF-LOCAL-POLYNOMIAL-TEST term list -/

/-- the jet factors of a monomial exponent `s`: the symbol `(b, n)` (`u^{(n)}`, conjugated iff `b`) `s (b, n)` times -/
def factorsOf (s : (Bool × ℕ) →₀ ℕ) : List JetFactor :=
  s.support.toList.flatMap fun v => List.replicate (s v) (⟨v.2, v.1⟩ : JetFactor)

/-- the term list of a complex jet polynomial, every monomial evaluated at the point `0` -/
def obsOf (Q : CJet) : LocalPolynomialObservable :=
  Q.support.toList.map fun s => (⟨Q.coeff s, factorsOf s, TestKind.point 0⟩ : LocalPolynomialTerm)

theorem jetFactor_eval (v : Bool × ℕ) (u : SmoothLocal) (x : ℝ) :
    JetFactor.eval ⟨v.2, v.1⟩ u x = cjVal u.toFun x v := by
  rcases v with ⟨b, n⟩
  cases b <;> simp [JetFactor.eval, cjVal]

theorem monomialEval_append (a b : List JetFactor) (u : SmoothLocal) (x : ℝ) :
    monomialEval (a ++ b) u x = monomialEval a u x * monomialEval b u x := by
  simp only [monomialEval, List.map_append, List.prod_append]

theorem monomialEval_replicate (n : ℕ) (f : JetFactor) (u : SmoothLocal) (x : ℝ) :
    monomialEval (List.replicate n f) u x = f.eval u x ^ n := by
  simp only [monomialEval, List.map_replicate, List.prod_replicate]

theorem monomialEval_flatMap (l : List (Bool × ℕ)) (g : Bool × ℕ → List JetFactor) (u : SmoothLocal) (x : ℝ) :
    monomialEval (l.flatMap g) u x = (l.map fun v => monomialEval (g v) u x).prod := by
  induction l with
  | nil => simp [monomialEval]
  | cons v l ih => rw [List.flatMap_cons, monomialEval_append, ih, List.map_cons, List.prod_cons]

theorem monomialEval_factorsOf (s : (Bool × ℕ) →₀ ℕ) (u : SmoothLocal) (x : ℝ) :
    monomialEval (factorsOf s) u x = ∏ v ∈ s.support, cjVal u.toFun x v ^ s v := by
  rw [factorsOf, monomialEval_flatMap]
  simp only [monomialEval_replicate, jetFactor_eval]
  exact Finset.prod_map_toList _ _

theorem obsOf_eval (Q : CJet) (u : SmoothLocal) :
    LocalPolynomialObservable.eval (obsOf Q) u = cjEval u.toFun 0 Q := by
  show (List.map (fun t : LocalPolynomialTerm => t.eval u)
      (Q.support.toList.map fun s => (⟨Q.coeff s, factorsOf s, TestKind.point 0⟩ : LocalPolynomialTerm))).sum =
    cjEval u.toFun 0 Q
  rw [List.map_map, Finset.sum_map_toList, cjEval, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  show Q.coeff s * monomialEval (factorsOf s) u 0 = _
  rw [monomialEval_factorsOf]

/-! ### Conjugate polynomial and the density polynomial -/

/-- coefficient conjugation and the symbol swap `u^{(n)} ↔ ū^{(n)}` -/
def conjPoly (Q : CJet) : CJet :=
  MvPolynomial.rename (fun v : Bool × ℕ => (!v.1, v.2)) (MvPolynomial.map (starRingEnd ℂ) Q)

theorem cjEval_conjPoly (u : ℝ → ℂ) (x : ℝ) (Q : CJet) :
    cjEval u x (conjPoly Q) = starRingEnd ℂ (cjEval u x Q) := by
  have hf : (cjVal u x ∘ fun v : Bool × ℕ => (!v.1, v.2)) = (starRingEnd ℂ) ∘ cjVal u x := by
    funext v
    rcases v with ⟨b, n⟩
    cases b <;> simp [cjVal]
  show MvPolynomial.eval (cjVal u x) (conjPoly Q) = starRingEnd ℂ (MvPolynomial.eval (cjVal u x) Q)
  rw [conjPoly, MvPolynomial.eval_rename, MvPolynomial.eval_map, hf]
  show _ = starRingEnd ℂ (MvPolynomial.eval₂ (RingHom.id ℂ) (cjVal u x) Q)
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

/-- `ρ_{2j} = Σ_{m=1}^{j+1} F_{j,m} · conj F_{j,m}` as a complex jet polynomial -/
def densityJet (j : ℕ) : CJet :=
  ∑ m ∈ Finset.Icc 1 (j + 1), fPoly j m * conjPoly (fPoly j m)

theorem cjEval_densityJet {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (x : ℝ) :
    cjEval u x (densityJet j) = ((density j u x : ℝ) : ℂ) := by
  rw [densityJet, map_sum, density, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, cjEval_conjPoly, Complex.mul_conj, Complex.normSq_eq_norm_sq, gradedComponent,
    gradedVector_eq_fPoly hu j m]

/-- the fixed DEF-LOCAL-POLYNOMIAL-TEST term `O_j` of `ρ_{2j}(·;0)` -/
def densityObs (j : ℕ) : LocalPolynomialObservable := obsOf (densityJet j)

theorem densityObs_eval (j : ℕ) (u : SmoothLocal) :
    LocalPolynomialObservable.eval (densityObs j) u = ((density j u.toFun 0 : ℝ) : ℂ) := by
  rw [densityObs, obsOf_eval, cjEval_densityJet (PositiveEnergy.smoothLocal_contDiff u)]

/-- `ρ_{2j}(u;0) = Re (O_j.eval u)` -/
theorem density_eq_re_densityObs (j : ℕ) (u : SmoothLocal) :
    density j u.toFun 0 = (LocalPolynomialObservable.eval (densityObs j) u).re := by
  rw [densityObs_eval, Complex.ofReal_re]

theorem integral_densityObs (j : ℕ) (m : Measure SmoothLocal) :
    (∫ u, LocalPolynomialObservable.eval (densityObs j) u ∂m) = ((∫ u, density j u.toFun 0 ∂m : ℝ) : ℂ) := by
  simp_rw [densityObs_eval]
  exact integral_ofReal

/-! ### Regularity and translation invariance -/

theorem continuous_density {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) : Continuous (density j f) := by
  have hc : Continuous (fun y => cjEval f y (densityJet j)) :=
    continuous_iff_continuousAt.2 fun y => (hasDerivAt_cjEval hf (densityJet j) y).continuousAt
  have he : density j f = fun y => (cjEval f y (densityJet j)).re := by
    funext y
    rw [cjEval_densityJet hf, Complex.ofReal_re]
  rw [he]
  exact Complex.continuous_re.comp hc

theorem measurable_densityEval (L : ℝ) (j : ℕ) :
    Measurable (fun q : SmoothPeriodic L × ℝ => density j q.1.val.toFun q.2) := by
  have he : (fun q : SmoothPeriodic L × ℝ => density j q.1.val.toFun q.2) =
      fun q => PositiveEnergy.rhohat j (q.1.val, q.2) := by
    funext q
    exact (PositiveEnergy.rhohat_eq q.1.val j q.2).symm
  rw [he]
  exact (PositiveEnergy.measurable_rhohat j).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

theorem measurable_density_at (L : ℝ) (j : ℕ) (y : ℝ) :
    Measurable (fun u : SmoothPeriodic L => density j u.val.toFun y) := by
  have he : (fun u : SmoothPeriodic L => density j u.val.toFun y) =
      fun u => PositiveEnergy.rhohat j (u.val, y) := by
    funext u
    exact (PositiveEnergy.rhohat_eq u.val j y).symm
  rw [he]
  exact (PositiveEnergy.measurable_rhohat j).comp
    (f := fun u : SmoothPeriodic L => ((u.val, y) : SmoothLocal × ℝ)) (measurable_subtype_coe.prodMk measurable_const)

/-- FP-08 translation invariance: `E ρ_{2j}(u;y)` does not depend on `y` -/
theorem lintegral_density_translate {β : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure μ] (hcan : CP7FP08Probe.IsFourierCanonicalLimit β L hL μ) (j : ℕ) (y : ℝ) :
    ∫⁻ u, ENNReal.ofReal (density j u.val.toFun y) ∂μ = ∫⁻ u, ENNReal.ofReal (density j u.val.toFun 0) ∂μ := by
  have hgm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (density j u.val.toFun 0)) :=
    ENNReal.measurable_ofReal.comp (measurable_density_at L j 0)
  obtain ⟨hTm, hT⟩ := Invariance.canonical_translate_invariant β L hL μ hcan y
  conv_rhs => rw [← hT]
  rw [lintegral_map hgm hTm]
  refine lintegral_congr fun u => ?_
  show ENNReal.ofReal (density j u.val.toFun y) = ENNReal.ofReal (density j (fun z => u.val.toFun (z + y)) 0)
  rw [NlsGge.Signed.Periodic.Invariance.density_translate, zero_add]

/-- one period: `ofReal Q_{2j,L}(u) = ∫⁻_{(0,L]} ofReal ρ_{2j}(u;y)` -/
theorem ofReal_periodCharge {L : ℝ} (hL : 0 < L) (u : SmoothPeriodic L) (j : ℕ) :
    ENNReal.ofReal (periodCharge j L u.val.toFun) =
      ∫⁻ y in Set.Ioc 0 L, ENNReal.ofReal (density j u.val.toFun y) := by
  have hcu : Continuous (density j u.val.toFun) := continuous_density (smoothPeriodic_contDiff L u) j
  have hint : IntegrableOn (density j u.val.toFun) (Set.Ioc 0 L) :=
    (hcu.integrableOn_Icc (a := 0) (b := L)).mono_set Set.Ioc_subset_Icc_self
  rw [NlsGge.Hierarchy.Positive.periodCharge, intervalIntegral.integral_of_le hL.le,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => density_nonneg j _ y)]

/-- Tonelli over one period + translation invariance, in `ℝ≥0∞` -/
theorem lintegral_periodCharge {β : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure μ] (hcan : CP7FP08Probe.IsFourierCanonicalLimit β L hL μ) (j : ℕ) :
    ∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun) ∂μ =
      ENNReal.ofReal L * ∫⁻ u, ENNReal.ofReal (density j u.val.toFun 0) ∂μ := by
  have hjoint : Measurable (Function.uncurry fun (u : SmoothPeriodic L) (y : ℝ) =>
      ENNReal.ofReal (density j u.val.toFun y)) :=
    ENNReal.measurable_ofReal.comp (measurable_densityEval L j)
  have h1 : ∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun) ∂μ =
      ∫⁻ u, (∫⁻ y in Set.Ioc (0 : ℝ) L, ENNReal.ofReal (density j u.val.toFun y)) ∂μ :=
    lintegral_congr fun u => ofReal_periodCharge hL u j
  have h2 := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc (0 : ℝ) L))
    (f := fun (u : SmoothPeriodic L) (y : ℝ) => ENNReal.ofReal (density j u.val.toFun y)) hjoint.aemeasurable
  have h3 : ∫⁻ y in Set.Ioc (0 : ℝ) L, ∫⁻ u, ENNReal.ofReal (density j u.val.toFun y) ∂μ =
      ∫⁻ y in Set.Ioc (0 : ℝ) L, ∫⁻ u, ENNReal.ofReal (density j u.val.toFun 0) ∂μ :=
    lintegral_congr fun y => lintegral_density_translate hL μ hcan j y
  rw [h1, h2, h3, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- `∫ Q_{2j,L} dμ = L ∫ ρ_{2j}(u;0) dμ` for every FP-01 canonical probability law -/
theorem integral_periodCharge (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    [IsProbabilityMeasure μ] (hcan : CP7FP01Probe.IsFourierCanonicalLimit β L hL μ) (j : ℕ) :
    ∫ u, periodCharge j L u.val.toFun ∂μ = L * ∫ u, density j u.val.toFun 0 ∂μ := by
  have hkey := lintegral_periodCharge (β := β) hL μ hcan j
  have hQm : Measurable (fun u : SmoothPeriodic L => periodCharge j L u.val.toFun) :=
    (NlsGge.Signed.Periodic.FiniteGap.measurable_periodCharge_smoothLocal L j).comp measurable_subtype_coe
  have e1 : ∫ u, periodCharge j L u.val.toFun ∂μ =
      (∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u =>
      NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL.le u.val.toFun) hQm.aestronglyMeasurable
  have e2 : ∫ u, density j u.val.toFun 0 ∂μ = (∫⁻ u, ENNReal.ofReal (density j u.val.toFun 0) ∂μ).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun u => density_nonneg j _ 0)
      (measurable_density_at L j 0).aestronglyMeasurable
  rw [e1, e2, hkey, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]

/-! ### (a) + (b) along the segment laws -/

/-- the segment law `μ_{s,L}` as a probability measure -/
def segProb (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (s : ℝ) (L : {L : ℝ // 0 < L}) :
    ProbabilityMeasure (SmoothPeriodic L.val) :=
  ⟨finiteTiltLaw' (P13PR01.auxParams t P) (P13PR01.auxTheta t P (s • P)) L.val L.property,
    finiteTiltLaw'_isProbability _ _ L.val L.property⟩

/-- MO-02 clause (3) at `O_j` + ST-02, along one sequence of periods -/
theorem P12_densityMean_seq (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (s : ℝ) (j : ℕ) (Ls : ℕ → ℝ)
    (hL1 : ∀ k, 1 ≤ Ls k) (hLt : Tendsto Ls atTop atTop) :
    Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t (s • P) : Measure SmoothLocal) ∧
    Tendsto (fun k => ∫ u, density j u.val.toFun 0
        ∂(finiteTiltLaw' (P13PR01.auxParams t P) (P13PR01.auxTheta t P (s • P)) (Ls k)
          (lt_of_lt_of_le one_pos (hL1 k)))) atTop
      (𝓝 (∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal))) := by
  set β : ℕ → ℝ := fun i => t.referenceCoefficients i + (s • P) i with hβdef
  have hβ : IsAdmissible t.p t.b β := perturbed_coefficients_admissible t (s • P)
  let μ : ∀ k, Measure (SmoothPeriodic (Ls k)) := fun k =>
    finiteTiltLaw' (P13PR01.auxParams t P) (P13PR01.auxTheta t P (s • P)) (Ls k) (lt_of_lt_of_le one_pos (hL1 k))
  have hμc : ∀ k, CP7FP01Probe.IsFourierCanonicalLimit β (Ls k) (lt_of_lt_of_le one_pos (hL1 k)) (μ k) := fun k =>
    P13PR01.aux_law_canonical t P s (Ls k) _
  let νk : ℕ → ProbabilityMeasure SmoothLocal := fun k =>
    ⟨(μ k).map (fun u : SmoothPeriodic (Ls k) => u.val), by
      haveI := finiteTiltLaw'_isProbability (P13PR01.auxParams t P) (P13PR01.auxTheta t P (s • P)) (Ls k)
        (lt_of_lt_of_le one_pos (hL1 k))
      exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance⟩
  have hsub : Tendsto (fun k : ℕ => (⟨Ls k, lt_of_lt_of_le one_pos (hL1 k)⟩ : {L : ℝ // 0 < L})) atTop atTop :=
    tendsto_atTop.2 fun B => (tendsto_atTop.1 hLt B.val).mono fun k hk => hk
  have hlim : Tendsto νk atTop (𝓝 (perturbedLineLaw t (s • P))) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h1 := ((NlsGge.Thermodynamic.canonicalStaticLaw_spec t.p t.b t.p_gt_two t.b_pos β hβ).1
      (segProb t P s) (fun L => P13PR01.aux_law_canonical t P s L.val L.property) f).comp hsub
    refine h1.congr fun k => ?_
    show ∫ u : SmoothPeriodic (Ls k), f u.val ∂(μ k) =
      ∫ x, f x ∂((μ k).map (fun u : SmoothPeriodic (Ls k) => u.val))
    rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  obtain ⟨hIν, -, hT⟩ := (NlsGge.InfiniteVolume.Moments.local_polynomial_moments.1 t.p t.b t.p_gt_two t.b_pos β
    hβ).2.2 (densityObs j) Ls hL1 hLt μ hμc νk (fun k => rfl) (perturbedLineLaw t (s • P)) hlim
  refine ⟨(hIν.re).congr (Eventually.of_forall fun u => by
    simp only [densityObs_eval, RCLike.re_to_complex, Complex.ofReal_re]), ?_⟩
  simp_rw [integral_densityObs] at hT
  have hre := (Complex.continuous_re.tendsto _).comp hT
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  have hcm : Continuous (fun u : SmoothLocal => density j u.toFun 0) := by
    have he : (fun u : SmoothLocal => density j u.toFun 0) =
        fun u => (LocalPolynomialObservable.eval (densityObs j) u).re := by
      funext u
      exact density_eq_re_densityObs j u
    rw [he]
    exact Complex.continuous_re.comp (LocalPolynomialObservable.continuous_eval (densityObs j))
  refine hre.congr fun k => ?_
  show ∫ x, density j x.toFun 0 ∂((μ k).map (fun u : SmoothPeriodic (Ls k) => u.val)) =
    ∫ u, density j u.val.toFun 0 ∂(μ k)
  rw [integral_map measurable_subtype_coe.aemeasurable hcm.aestronglyMeasurable]

/-- **H3 (a)+(b)**: integrability of `ρ_{2j}(·;0)` under `μ^∞_{S+sP}` and
`L⁻¹ E_{μ_{s,L}} Q_{2j,L} → E_{μ^∞_{S+sP}} ρ_{2j}(u;0)` along positive real periods (source :384-389). -/
theorem P12_densityMean_tendsto (t : FiniteTiltParameters) (P : ℕ →₀ ℝ) (s : ℝ) (j : ℕ) :
    Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t (s • P) : Measure SmoothLocal) ∧
    Tendsto (fun L : {L : ℝ // 0 < L} => L.val⁻¹ * ∫ u, periodCharge j L.val u.val.toFun
        ∂(finiteTiltLaw' (P13PR01.auxParams t P) (P13PR01.auxTheta t P (s • P)) L.val L.property)) atTop
      (𝓝 (∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal))) := by
  have hseq := P12_densityMean_seq t P s j (fun k : ℕ => (k : ℝ) + 1)
    (fun k => by have := k.cast_nonneg (α := ℝ); linarith)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ⟨hseq.1, ?_⟩
  have hFG : ∀ L : {L : ℝ // 0 < L}, ∫ u, density j u.val.toFun 0
      ∂(finiteTiltLaw' (P13PR01.auxParams t P) (P13PR01.auxTheta t P (s • P)) L.val L.property) =
      L.val⁻¹ * ∫ u, periodCharge j L.val u.val.toFun
        ∂(finiteTiltLaw' (P13PR01.auxParams t P) (P13PR01.auxTheta t P (s • P)) L.val L.property) := by
    intro L
    haveI := finiteTiltLaw'_isProbability (P13PR01.auxParams t P) (P13PR01.auxTheta t P (s • P)) L.val L.property
    rw [integral_periodCharge (fun i => t.referenceCoefficients i + (s • P) i) L.val L.property _
      (P13PR01.aux_law_canonical t P s L.val L.property) j, ← mul_assoc,
      inv_mul_cancel₀ L.property.ne', one_mul]
  refine Tendsto.congr hFG ?_
  haveI : Nonempty {L : ℝ // 0 < L} := ⟨⟨1, one_pos⟩⟩
  rw [Metric.tendsto_atTop]
  by_contra hcon
  push_neg at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  choose Lk hLk hdist using fun k : ℕ => hbad ⟨(k : ℝ) + 1, by positivity⟩
  have hLk' : ∀ k : ℕ, (k : ℝ) + 1 ≤ (Lk k).val := fun k => hLk k
  have hL1 : ∀ k, 1 ≤ (Lk k).val := fun k => le_trans (by have := k.cast_nonneg (α := ℝ); linarith) (hLk' k)
  have hLt : Tendsto (fun k => (Lk k).val) atTop atTop :=
    tendsto_atTop_mono hLk' (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨-, hT⟩ := P12_densityMean_seq t P s j (fun k => (Lk k).val) hL1 hLt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hT ε hε
  exact absurd (hN N le_rfl) (not_lt.2 (hdist N))

end P12H3

end NlsGge.Pressure

end

end P13H3Wrap

-- ===== P13 PREDECESSOR INCLUSION p10-pr01/h3-density/H3Shape.lean sha256 d7ac1190fb1a56b179a02e53d59560738cb3e886681524ac97ebc41fd9d2e9ae (P12 H3; job 224446 rc=0) =====
section P13H3Wrap
/-!
independent review required.  Appended after H3Density.lean (uses `densityObs`, `densityObs_eval`,
`integral_densityObs`, `density_eq_re_densityObs`, `integral_periodCharge`).
`P12_H3` is EXACTLY the hypothesis `hH3` of P13's `P13PR01.P13_main_of_H3` (p13-pr01/S7MainH3.lean fc6d1b93):
for EVERY `Q : ℕ →₀ ℝ` (admissibility of `S + Q` is the PR-01 definition-packet theorem
`perturbed_coefficients_admissible`, valid for all `Q`; no sign condition), every `j`, and EVERY family `ν` of
FP-01 canonical laws of `S + Q` (probability is derived: frozen `MO01Root.isProb_of_canonical`).  No new hypothesis. ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P12H3

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-- ST-02 + MO-02 clause (3) at `O_j`, along one sequence of periods, for an arbitrary canonical family -/
theorem P12_densityMean_seq_gen (t : FiniteTiltParameters) (Q : ℕ →₀ ℝ) (j : ℕ)
    (ν : (L : {L : ℝ // 0 < L}) → Measure (SmoothPeriodic L.val))
    (hν : ∀ L : {L : ℝ // 0 < L}, CP7FP01Probe.IsFourierCanonicalLimit (fun k => t.referenceCoefficients k + Q k)
      L.val L.property (ν L))
    (Ls : ℕ → ℝ) (hL1 : ∀ k, 1 ≤ Ls k) (hLt : Tendsto Ls atTop atTop) :
    Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t Q : Measure SmoothLocal) ∧
    Tendsto (fun k => ∫ u, density j u.val.toFun 0 ∂(ν ⟨Ls k, lt_of_lt_of_le one_pos (hL1 k)⟩)) atTop
      (𝓝 (∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t Q : Measure SmoothLocal))) := by
  set β : ℕ → ℝ := fun k => t.referenceCoefficients k + Q k with hβdef
  have hβ : IsAdmissible t.p t.b β := perturbed_coefficients_admissible t Q
  have hprob : ∀ L : {L : ℝ // 0 < L}, IsProbabilityMeasure (ν L) := fun L =>
    NlsGge.InfiniteVolume.Moments.MO01Root.isProb_of_canonical β L.val L.property (ν L) (hν L)
  let νP : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val) := fun L => ⟨ν L, hprob L⟩
  let sub : ℕ → {L : ℝ // 0 < L} := fun k => ⟨Ls k, lt_of_lt_of_le one_pos (hL1 k)⟩
  let μ : ∀ k, Measure (SmoothPeriodic (Ls k)) := fun k => ν (sub k)
  have hμc : ∀ k, CP7FP01Probe.IsFourierCanonicalLimit β (Ls k) (lt_of_lt_of_le one_pos (hL1 k)) (μ k) :=
    fun k => hν (sub k)
  let νk : ℕ → ProbabilityMeasure SmoothLocal := fun k =>
    ⟨(μ k).map (fun u : SmoothPeriodic (Ls k) => u.val), by
      haveI := hprob (sub k)
      exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance⟩
  have hsub : Tendsto sub atTop atTop :=
    tendsto_atTop.2 fun B => (tendsto_atTop.1 hLt B.val).mono fun k hk => hk
  have hlim : Tendsto νk atTop (𝓝 (perturbedLineLaw t Q)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h1 := ((NlsGge.Thermodynamic.canonicalStaticLaw_spec t.p t.b t.p_gt_two t.b_pos β hβ).1
      νP hν f).comp hsub
    refine h1.congr fun k => ?_
    show ∫ u : SmoothPeriodic (Ls k), f u.val ∂(μ k) =
      ∫ x, f x ∂((μ k).map (fun u : SmoothPeriodic (Ls k) => u.val))
    rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  obtain ⟨hIν, -, hT⟩ := (NlsGge.InfiniteVolume.Moments.local_polynomial_moments.1 t.p t.b t.p_gt_two t.b_pos β
    hβ).2.2 (densityObs j) Ls hL1 hLt μ hμc νk (fun k => rfl) (perturbedLineLaw t Q) hlim
  refine ⟨(hIν.re).congr (Eventually.of_forall fun u => by
    simp only [densityObs_eval, RCLike.re_to_complex, Complex.ofReal_re]), ?_⟩
  simp_rw [integral_densityObs] at hT
  have hre := (Complex.continuous_re.tendsto _).comp hT
  simp only [Function.comp_def, Complex.ofReal_re] at hre
  have hcm : Continuous (fun u : SmoothLocal => density j u.toFun 0) := by
    have he : (fun u : SmoothLocal => density j u.toFun 0) =
        fun u => (LocalPolynomialObservable.eval (densityObs j) u).re := by
      funext u
      exact density_eq_re_densityObs j u
    rw [he]
    exact Complex.continuous_re.comp (LocalPolynomialObservable.continuous_eval (densityObs j))
  refine hre.congr fun k => ?_
  show ∫ x, density j x.toFun 0 ∂((μ k).map (fun u : SmoothPeriodic (Ls k) => u.val)) =
    ∫ u, density j u.val.toFun 0 ∂(μ k)
  rw [integral_map measurable_subtype_coe.aemeasurable hcm.aestronglyMeasurable]

/-- **H3 in P13's shape** (the hypothesis `hH3` of `P13PR01.P13_main_of_H3`, verbatim). -/
theorem P12_H3 (t : FiniteTiltParameters) :
    ∀ (Q : ℕ →₀ ℝ) (j : ℕ),
      Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t Q : Measure SmoothLocal) ∧
      ∀ ν : (L : {L : ℝ // 0 < L}) → Measure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, CP7FP01Probe.IsFourierCanonicalLimit (fun k => t.referenceCoefficients k + Q k)
          L.val L.property (ν L)) →
        Tendsto (fun L : {L : ℝ // 0 < L} => L.val⁻¹ * ∫ u, periodCharge j L.val u.val.toFun ∂(ν L)) atTop
          (𝓝 (∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t Q : Measure SmoothLocal))) := by
  intro Q j
  -- integrability, along the canonical family `μ_{S+Q,L}` of P13's auxiliary parameters
  have hfam : ∀ L : {L : ℝ // 0 < L}, CP7FP01Probe.IsFourierCanonicalLimit
      (fun k => t.referenceCoefficients k + Q k) L.val L.property
      (finiteTiltLaw' (P13PR01.auxParams t Q) (P13PR01.auxTheta t Q Q) L.val L.property) := by
    intro L
    have h := P13PR01.aux_law_canonical t Q 1 L.val L.property
    rwa [one_smul] at h
  refine ⟨(P12_densityMean_seq_gen t Q j _ hfam (fun k : ℕ => (k : ℝ) + 1)
    (fun k => by have := k.cast_nonneg (α := ℝ); linarith)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).1, fun ν hν => ?_⟩
  have hFG : ∀ L : {L : ℝ // 0 < L}, ∫ u, density j u.val.toFun 0 ∂(ν L) =
      L.val⁻¹ * ∫ u, periodCharge j L.val u.val.toFun ∂(ν L) := by
    intro L
    haveI := NlsGge.InfiniteVolume.Moments.MO01Root.isProb_of_canonical _ L.val L.property (ν L) (hν L)
    rw [integral_periodCharge (fun k => t.referenceCoefficients k + Q k) L.val L.property _ (hν L) j, ← mul_assoc,
      inv_mul_cancel₀ L.property.ne', one_mul]
  refine Tendsto.congr hFG ?_
  haveI : Nonempty {L : ℝ // 0 < L} := ⟨⟨1, one_pos⟩⟩
  rw [Metric.tendsto_atTop]
  by_contra hcon
  push_neg at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  choose Lk hLk hdist using fun k : ℕ => hbad ⟨(k : ℝ) + 1, by positivity⟩
  have hLk' : ∀ k : ℕ, (k : ℝ) + 1 ≤ (Lk k).val := fun k => hLk k
  have hL1 : ∀ k, 1 ≤ (Lk k).val := fun k => le_trans (by have := k.cast_nonneg (α := ℝ); linarith) (hLk' k)
  have hLt : Tendsto (fun k => (Lk k).val) atTop atTop :=
    tendsto_atTop_mono hLk' (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨-, hT⟩ := P12_densityMean_seq_gen t Q j ν hν (fun k => (Lk k).val) hL1 hLt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hT ε hε
  exact absurd (hN N le_rfl) (not_lt.2 (hdist N))

end P12H3

end NlsGge.Pressure

end

end P13H3Wrap

-- ===== P15 INCLUSION C5: P13PR01Final.lean (0fbfaad5) lines 25762-25824 verbatim =====
-- ===== PR01Statement.lean sha256 9f94d36d3cc4ce76561c58d452cbd785d40839f9867d250f2ce293d005120f7d, `  sorry` replaced by the proof (statement bytes unchanged) =====

/-!

`NlsGge.Pressure.fixed_reference_pressure_exists`.  Uses the PR-01 definition packet (PR01Defs.lean) and the approved
DEF-MASS-ANCHOR `massShiftGaussianPressure` (𝔞_L).  ε(T) is the anchor error of PR-05: it is not a definition; the
statement holds for EVERY ε with PR-05's 𝔞-bound (nonnegative, ε → 0, −ε(s) ≤ 𝔞_L(s) ≤ 0 for L ≥ 1), which is
what the source proof uses (:350-354).  Integrability of |u(0)|² and of the densities is asserted before use. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
open NlsGge.Pressure.Internal

/-- `thm:PR-01`. -/
theorem fixed_reference_pressure_exists (t : FiniteTiltParameters) :
    -- 𝔭^S(θ) = lim_{L→∞} 𝔭_L^S(θ) exists and is finite for every θ ∈ ℝ^d (positive real periods)
    (∀ θ : Fin t.d → ℝ, ∃ pθ : ℝ,
      Tendsto (fun L : {L : ℝ // 0 < L} => finitePeriodPressure' t θ L.val L.property) atTop (𝓝 pθ)) ∧
    -- the physical symbol S (P = 0) and the mass formula
    ∃ (hpos₀ : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t 0 L hL)
      (hfin₀ : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t 0 L hL < ⊤) (pS : ℝ),
      Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t 0 L.val L.property (hpos₀ _ _) (hfin₀ _ _)) atTop
        (𝓝 pS) ∧
      (∀ s : ℝ, 0 ≤ s → Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) (massShiftLineLaw t s : Measure SmoothLocal)) ∧
      (∀ T : ℝ, 0 ≤ T → IntervalIntegrable
        (fun s => physicalMassDensity t s - gaussianMassDensityLine t s) volume 0 T) ∧
      Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)) atTop (𝓝 pS) ∧
      (∀ ε : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ ε s) → Tendsto ε atTop (𝓝 0) →
        (∀ (s : ℝ) (hs : 0 ≤ s) (L : ℝ) (hL : 0 < L), 1 ≤ L →
          -ε s ≤ massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex
              L hL s hs ∧
          massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs ≤ 0) →
        ∀ T : ℝ, 0 ≤ T →
          |pS - ∫ s in (0 : ℝ)..T, (physicalMassDensity t s - gaussianMassDensityLine t s)| ≤ ε T) ∧
      -- 𝔞_L(t) converge uniformly for t ∈ [0, ∞) to their thermodynamic limits
      (∃ a : ℝ → ℝ, ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ (s : ℝ) (hs : 0 ≤ s),
        |massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex L hL s hs -
          a s| < δ) ∧
      -- every finite real perturbation W̃ = S + P: finite limit, and the polynomial formula
      ∀ P : ℕ →₀ ℝ,
        ∃ (hpos : ∀ (L : ℝ) (hL : 0 < L), 0 < bracketPartition t P L hL)
          (hfin : ∀ (L : ℝ) (hL : 0 < L), bracketPartition t P L hL < ⊤) (pP : ℝ),
          Tendsto (fun L : {L : ℝ // 0 < L} => bracketPressure t P L.val L.property (hpos _ _) (hfin _ _)) atTop
            (𝓝 pP) ∧
          (∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ j ∈ P.support,
            Integrable (fun u : SmoothLocal => density j u.toFun 0) (perturbedLineLaw t (s • P) : Measure SmoothLocal)) ∧
          IntervalIntegrable (fun s : ℝ => P.sum (fun j c =>
            c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal)))
            volume 0 1 ∧
          pP = pS - ∫ s in (0 : ℝ)..1, P.sum (fun j c =>
            c * ∫ u : SmoothLocal, density j u.toFun 0 ∂(perturbedLineLaw t (s • P) : Measure SmoothLocal)) := by
  exact P13PR01.P13_main_of_H3 t (P12H3.P12_H3 t)

end NlsGge.Pressure



end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end
end P15P13Delta

-- ===== P15 PR-02: PR0723Statements_v2.lean (10cbd3a0) lines 11-18 verbatim =====
section P15PR02Wrap
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

-- ===== P15 helpers p15-pr02/PR02Helpers.lean.txt sha256 f611d8be8660c3840dc234a74c34669067790d02c34ec639a01cb1e712f88b52 =====
/-!

Inputs (all proved in this merged environment, no hypotheses):
* PR-09 `varying_parameter_local_tv_limit` (both local-TV assertions; convergence of local-polynomial means);
* PR-04(a) `finite_period_pressure_derivatives` (smoothness and ∂_ℓ 𝔭_L^S = -L⁻¹ E Q_{2j_ℓ,L});
* P12 H3 `P12H3.densityObs` / `density_eq_re_densityObs` (ρ_{2j}(u;0) = Re of a fixed DEF-LOCAL-POLYNOMIAL-TEST) and
  `P12H3.integral_periodCharge` (FP-08 translation invariance: E Q_{2j,L} = L · E ρ_{2j}(u;0));
* PR-01 `fixed_reference_pressure_exists`, conjunct 1 (the full-period limit 𝔭^S exists at every θ).
Integrability is established (from PR-09 clause 3) before any mean is used. -/

namespace P15PR02

/-- `ρ_{2j}(·;0)` is integrable whenever the fixed local test `O_j` is (it is the real part of `O_j.eval`). -/
theorem integrable_density_of_obs {m : Measure SmoothLocal} (j : ℕ)
    (h : Integrable (LocalPolynomialObservable.eval (P12H3.densityObs j)) m) :
    Integrable (fun u : SmoothLocal => density j u.toFun 0) m :=
  h.re.congr (Eventually.of_forall fun u => by
    simp only [P12H3.densityObs_eval, RCLike.re_to_complex, Complex.ofReal_re])

/-- convergence of the means of `O_j` gives convergence of the means of `ρ_{2j}(·;0)` -/
theorem mean_tendsto (j : ℕ) (P : ℕ → ProbabilityMeasure SmoothLocal) (Q : ProbabilityMeasure SmoothLocal)
    (h : Tendsto (fun n => ∫ u, LocalPolynomialObservable.eval (P12H3.densityObs j) u ∂(P n : Measure SmoothLocal))
      atTop (𝓝 (∫ u, LocalPolynomialObservable.eval (P12H3.densityObs j) u ∂(Q : Measure SmoothLocal)))) :
    Tendsto (fun n => ∫ u, density j u.toFun 0 ∂(P n : Measure SmoothLocal)) atTop
      (𝓝 (∫ u, density j u.toFun 0 ∂(Q : Measure SmoothLocal))) := by
  simp_rw [P12H3.integral_densityObs] at h
  have hre := (Complex.continuous_re.tendsto _).comp h
  simpa only [Function.comp_def, Complex.ofReal_re] using hre

/-- `hI`: `ρ_{2j_ℓ}(·;0)` is integrable under `μ^∞_{W_θ}` (PR-09 clause 3 at the constant sequence θ). -/
theorem integrable_line (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (ℓ : Fin t.d) :
    Integrable (fun u : SmoothLocal => density (t.indices ℓ) u.toFun 0) (finiteTiltLineLaw t θ : Measure SmoothLocal) :=
  integrable_density_of_obs _ ((varying_parameter_local_tv_limit t (fun _ => θ) θ tendsto_const_nhds
    (fun _ => finiteTiltLineLaw t θ) (Or.inl fun _ => rfl)).2.2 (P12H3.densityObs (t.indices ℓ))).2.1

/-- continuity of `θ ↦ 𝔪_{j_ℓ}(θ)` (PR-09 infinite-volume case along convergent parameter sequences) -/
theorem continuous_lineMean (t : FiniteTiltParameters) (ℓ : Fin t.d) :
    Continuous (fun θ : Fin t.d → ℝ =>
      ∫ u, density (t.indices ℓ) u.toFun 0 ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)) := by
  refine continuous_iff_seqContinuous.2 fun θs θ hθ => ?_
  exact mean_tendsto _ _ _ ((varying_parameter_local_tv_limit t θs θ hθ (fun n => finiteTiltLineLaw t (θs n))
    (Or.inl fun _ => rfl)).2.2 (P12H3.densityObs (t.indices ℓ))).2.2

/-- finite period: `L⁻¹ E_{μ_{θ,L}} Q_{2j,L} = E_{μ_{θ,L}} ρ_{2j}(u;0)` (translation invariance, P12 H3), written on
the periodically extended law -/
theorem periodic_mean (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) (j : ℕ) :
    L⁻¹ * ∫ u, periodCharge j L u.val.toFun ∂(finiteTiltLaw' t θ L hL) =
      ∫ u, density j u.toFun 0 ∂(periodicTiltLineView t θ L hL : Measure SmoothLocal) := by
  haveI := finiteTiltLaw'_isProbability t θ L hL
  rw [P12H3.integral_periodCharge (finiteTiltCoefficients t θ) L hL _
    (finiteTiltLaw'_isFourierCanonicalLimit t θ L hL) j, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  have hcm : Continuous (fun u : SmoothLocal => density j u.toFun 0) := by
    have he : (fun u : SmoothLocal => density j u.toFun 0) =
        fun u => (LocalPolynomialObservable.eval (P12H3.densityObs j) u).re :=
      funext fun u => P12H3.density_eq_re_densityObs j u
    rw [he]
    exact Complex.continuous_re.comp (LocalPolynomialObservable.continuous_eval (P12H3.densityObs j))
  symm
  show ∫ x, density j x.toFun 0 ∂((finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val)) = _
  rw [integral_map measurable_subtype_coe.aemeasurable hcm.aestronglyMeasurable]

/-- the line `s ↦ θ + s • e_ℓ` has derivative `e_ℓ` -/
theorem hasDerivAt_line {d : ℕ} (θ : Fin d → ℝ) (ℓ : Fin d) :
    HasDerivAt (fun s : ℝ => θ + s • (Pi.single ℓ 1 : Fin d → ℝ)) (Pi.single ℓ 1) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single ℓ (1 : ℝ) : Fin d → ℝ)).const_add θ
  rwa [one_smul] at h

/-- the finite-period pressure is differentiable (PR-04(a): it is `C^∞`) -/
theorem differentiable_finite (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    Differentiable ℝ (fun θ => finitePeriodPressure' t θ L hL) :=
  (finite_period_pressure_derivatives t L hL).1.differentiable (by simp)

/-- `D𝔭_L^S(θ) e_ℓ = -E_{μ_{θ,L}} ρ_{2j_ℓ}(u;0)` (PR-04(a) + translation invariance) -/
theorem fderiv_single (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (θ : Fin t.d → ℝ) (ℓ : Fin t.d) :
    fderiv ℝ (fun θ' => finitePeriodPressure' t θ' L hL) θ (Pi.single ℓ 1) =
      -∫ u, density (t.indices ℓ) u.toFun 0 ∂(periodicTiltLineView t θ L hL : Measure SmoothLocal) := by
  have h1 := ((differentiable_finite t L hL) θ).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_line θ ℓ)
    (by simp)
  have h2 := ((finite_period_pressure_derivatives t L hL).2 θ).2.2.1 ℓ
  rw [← periodic_mean t θ L hL (t.indices ℓ)]
  exact h1.unique h2

/-- a linear functional on `ℝ^d` is determined by its values on the basis vectors -/
theorem clm_apply_eq_sum {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    A v = ∑ ℓ : Fin d, v ℓ * A (Pi.single ℓ 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hs : (Pi.single ℓ (v ℓ) : Fin d → ℝ) = v ℓ • (Pi.single ℓ 1 : Fin d → ℝ) := by
    ext k
    by_cases h : k = ℓ
    · subst h
      simp
    · simp [Pi.single_apply, h]
  rw [hs, map_smul, smul_eq_mul]

/-- operator norm bound by the basis values -/
theorem clm_norm_le {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] ℝ) : ‖A‖ ≤ ∑ ℓ : Fin d, |A (Pi.single ℓ 1)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun ℓ _ => abs_nonneg _) fun v => ?_
  rw [clm_apply_eq_sum A v, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
  rw [abs_mul, mul_comm]
  have hv : |v ℓ| ≤ ‖v‖ := by
    have := norm_le_pi_norm v ℓ
    rwa [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

/-- the limiting gradient: a continuous field of linear functionals with `g(θ) e_ℓ = -𝔪_{j_ℓ}(θ)` -/
theorem exists_gradient (t : FiniteTiltParameters) :
    ∃ G : (Fin t.d → ℝ) → ((Fin t.d → ℝ) →L[ℝ] ℝ), Continuous G ∧ ∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
      G θ (Pi.single ℓ 1) = -∫ u, density (t.indices ℓ) u.toFun 0 ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) := by
  refine ⟨fun θ => ∑ k : Fin t.d, (-∫ u, density (t.indices k) u.toFun 0
      ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin t.d => ℝ) k,
    continuous_finset_sum _ fun k _ => (continuous_lineMean t k).neg.smul continuous_const, fun θ ℓ => ?_⟩
  rw [ContinuousLinearMap.sum_apply]
  simp [Pi.single_apply]

/-- compact-uniform convergence of each finite-period charge-density mean (source: the subsequence argument with
PR-09 and continuity of `g`) -/
theorem unif_mean (t : FiniteTiltParameters) (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) (ℓ : Fin t.d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ θ ∈ K,
      |∫ u, density (t.indices ℓ) u.toFun 0 ∂(periodicTiltLineView t θ L hL : Measure SmoothLocal) -
        ∫ u, density (t.indices ℓ) u.toFun 0 ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)| < ε := by
  by_contra hcon
  push_neg at hcon
  choose L hL hLge θs hθK hbad using fun n : ℕ => hcon ((n : ℝ) + 1)
  obtain ⟨θ, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hθK
  have hLt : Tendsto (fun n => L (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => hLge (φ n))
      ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)
  have h1 := mean_tendsto _ _ _ ((varying_parameter_local_tv_limit t (θs ∘ φ) θ hlim
    (fun n => periodicTiltLineView t (θs (φ n)) (L (φ n)) (hL (φ n)))
    (Or.inr ⟨fun n => L (φ n), fun n => hL (φ n), hLt, fun n => rfl⟩)).2.2 (P12H3.densityObs (t.indices ℓ))).2.2
  have h2 := ((continuous_lineMean t ℓ).tendsto θ).comp hlim
  have h3 := h1.sub h2
  rw [sub_self] at h3
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h3 ε hε
  have hN' := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hN'
  exact absurd (hbad (φ N)) (not_le.2 hN')

/-- compact-uniform convergence of the finite-period gradients to `g` (operator norm) -/
theorem unif_grad (t : FiniteTiltParameters) (G : (Fin t.d → ℝ) → ((Fin t.d → ℝ) →L[ℝ] ℝ))
    (hG : ∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
      G θ (Pi.single ℓ 1) = -∫ u, density (t.indices ℓ) u.toFun 0 ∂(finiteTiltLineLaw t θ : Measure SmoothLocal))
    (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ θ ∈ K,
      ‖fderiv ℝ (fun θ' => finitePeriodPressure' t θ' L hL) θ - G θ‖ < δ := by
  have hη : 0 < δ / ((t.d : ℝ) + 1) := div_pos hδ (by positivity)
  choose L₀ hL₀ using fun ℓ => unif_mean t K hK ℓ _ hη
  refine ⟨∑ ℓ : Fin t.d, |L₀ ℓ|, fun L hL hLL θ hθ => ?_⟩
  refine (clm_norm_le _).trans_lt ?_
  have hterm : ∀ ℓ : Fin t.d, |(fderiv ℝ (fun θ' => finitePeriodPressure' t θ' L hL) θ - G θ) (Pi.single ℓ 1)| ≤
      δ / ((t.d : ℝ) + 1) := by
    intro ℓ
    have hle : L₀ ℓ ≤ L := (le_abs_self _).trans
      ((Finset.single_le_sum (fun k _ => abs_nonneg (L₀ k)) (Finset.mem_univ ℓ)).trans hLL)
    rw [ContinuousLinearMap.sub_apply, fderiv_single, hG]
    have he : ∀ a b : ℝ, -a - -b = -(a - b) := fun a b => by ring
    rw [he, abs_neg]
    exact (hL₀ ℓ L hL hle θ hθ).le
  refine (Finset.sum_le_sum fun ℓ _ => hterm ℓ).trans_lt ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd : (0 : ℝ) ≤ t.d := Nat.cast_nonneg _
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

/-- `atTop` on `{L // 0 < L}` from a real threshold -/
theorem eventually_sub {P : ℝ → Prop} (L₀ : ℝ) (h : ∀ L : ℝ, 0 < L → L₀ ≤ L → P L) :
    ∀ᶠ L : {L : ℝ // 0 < L} in atTop, P L.val :=
  Filter.eventually_atTop.2 ⟨⟨max L₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _)⟩,
    fun L hL => h L.val L.property (le_trans (le_max_left _ _) (show max L₀ 1 ≤ L.val from hL))⟩

end P15PR02


-- ===== PR0723Statements_v2.lean (10cbd3a0) lines 69-100 verbatim, `  sorry` replaced by p15-pr02/PR02Proof.lean.txt sha256 78b69d3c48f1f74d8449e814502c4bb9e919ea267003449ae3e90af30b5565b1 =====
/-- Formal statement. -/
theorem finite_parameter_response (t : FiniteTiltParameters) :
    ∃ (pS : (Fin t.d → ℝ) → ℝ)
      (hI : ∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
        Integrable (fun u : SmoothLocal => density (t.indices ℓ) u.toFun 0) (finiteTiltLineLaw t θ : Measure SmoothLocal)),
    -- 𝔭^S(θ) = lim_{L→∞} 𝔭_L^S(θ) along positive real periods (PR-01's limit; unique)
    (∀ θ : Fin t.d → ℝ, Tendsto (fun L : {L : ℝ // 0 < L} => finitePeriodPressure' t θ L.val L.property) atTop
      (𝓝 (pS θ))) ∧
    -- C¹ on ℝ^d with ∂_ℓ 𝔭^S = −𝔪_{j_ℓ}
    ContDiff ℝ 1 pS ∧
    (∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
      HasDerivAt (fun s : ℝ => pS (θ + s • Pi.single ℓ 1))
        (-(chargeDensityMean (finiteTiltLineLaw t θ : Measure SmoothLocal) (t.indices ℓ) (hI θ ℓ))) 0) ∧
    -- uniform convergence of the finite-period pressures and gradients on compacts (each 𝔭_L^S is differentiable)
    (∀ (L : ℝ) (hL : 0 < L), Differentiable ℝ (fun θ => finitePeriodPressure' t θ L hL)) ∧
    (∀ K : Set (Fin t.d → ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ θ ∈ K,
      |finitePeriodPressure' t θ L hL - pS θ| +
        ‖fderiv ℝ (fun θ' => finitePeriodPressure' t θ' L hL) θ - fderiv ℝ pS θ‖ < ε) ∧
    -- local TV continuity of the line laws on every bounded open interval, and the varying-period version
    (∀ a b : ℝ, a < b →
      (∀ θ : Fin t.d → ℝ, Tendsto (fun θ' => NlsGge.Probability.probabilityTV
          (patchMarginal (finiteTiltLineLaw t θ') ⟨Set.Ioo a b, isOpen_Ioo⟩ : Measure (SmoothField ⟨Set.Ioo a b, isOpen_Ioo⟩))
          (patchMarginal (finiteTiltLineLaw t θ) ⟨Set.Ioo a b, isOpen_Ioo⟩ : Measure (SmoothField ⟨Set.Ioo a b, isOpen_Ioo⟩)))
        (𝓝 θ) (𝓝 0)) ∧
      ∀ (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ), Tendsto θs atTop (𝓝 θ) →
        ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
          Tendsto (fun n => NlsGge.Probability.probabilityTV
            (patchMarginal (periodicTiltLineView t (θs n) (L n) (hL n)) ⟨Set.Ioo a b, isOpen_Ioo⟩ :
              Measure (SmoothField ⟨Set.Ioo a b, isOpen_Ioo⟩))
            (patchMarginal (finiteTiltLineLaw t θ) ⟨Set.Ioo a b, isOpen_Ioo⟩ :
              Measure (SmoothField ⟨Set.Ioo a b, isOpen_Ioo⟩))) atTop (𝓝 0)) := by
  -- P15 (CP7, 2026-11-24): source proof 06_pressure_parameters.tex:366-431 (helpers in namespace P15PR02).
  -- g(θ) = -(𝔪_{j_ℓ}(θ))_ℓ, continuous (PR-09)
  obtain ⟨G, hGc, hG⟩ := P15PR02.exists_gradient t
  -- 𝔭^S(θ) = lim 𝔭_L^S(θ) (PR-01, conjunct 1)
  choose pS hpS using (fixed_reference_pressure_exists t).1
  have hdiff : ∀ (L : ℝ) (hL : 0 < L), Differentiable ℝ (fun θ => finitePeriodPressure' t θ L hL) :=
    fun L hL => P15PR02.differentiable_finite t L hL
  -- Fréchet differentiability of 𝔭^S with derivative g: pointwise limits + compact-uniform gradient convergence
  have hF : ∀ θ : Fin t.d → ℝ, HasFDerivAt pS (G θ) θ := by
    intro θ
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (l := (atTop : Filter {L : ℝ // 0 < L}))
      (f := fun L θ' => finitePeriodPressure' t θ' L.val L.property)
      (f' := fun L θ' => fderiv ℝ (fun θ'' => finitePeriodPressure' t θ'' L.val L.property) θ')
      isOpen_univ ?_ (fun L θ' _ => (hdiff L.val L.property θ').hasFDerivAt) (fun θ' _ => hpS θ')
      (Set.mem_univ θ)
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨L₀, hL₀⟩ := P15PR02.unif_grad t G hG K hK δ hδ
    filter_upwards [P15PR02.eventually_sub (P := fun L => ∀ (hL : 0 < L), ∀ θ' ∈ K,
        ‖fderiv ℝ (fun θ'' => finitePeriodPressure' t θ'' L hL) θ' - G θ'‖ < δ) L₀
        (fun L _ hLL hL θ' hθ' => hL₀ L hL hLL θ' hθ')] with L hL θ' hθ'
    rw [dist_comm, dist_eq_norm]
    exact hL L.property θ' hθ'
  have hFd : fderiv ℝ pS = G := funext fun θ => (hF θ).fderiv
  refine ⟨pS, fun θ ℓ => P15PR02.integrable_line t θ ℓ, hpS, ?_, ?_, hdiff, ?_, ?_⟩
  · -- C¹
    exact contDiff_one_iff_fderiv.2 ⟨fun θ => (hF θ).differentiableAt, by rw [hFd]; exact hGc⟩
  · -- ∂_ℓ 𝔭^S = -𝔪_{j_ℓ}
    intro θ ℓ
    have h := (hF θ).comp_hasDerivAt_of_eq 0 (P15PR02.hasDerivAt_line θ ℓ) (by simp)
    rw [hG] at h
    exact h
  · -- sup_K (|𝔭_L^S - 𝔭^S| + ‖∇𝔭_L^S - ∇𝔭^S‖) → 0 (segment from 0 inside a closed ball containing K ∪ {0})
    intro K hK ε hε
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : Fin t.d → ℝ)
    have hR0 : (0 : ℝ) ≤ max r 0 := le_max_right _ _
    have hKB : K ⊆ Metric.closedBall 0 (max r 0) :=
      hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have hδ : 0 < ε / (4 * (max r 0 + 1)) := div_pos hε (by positivity)
    obtain ⟨L₁, hL₁⟩ := P15PR02.unif_grad t G hG _ (isCompact_closedBall 0 (max r 0)) _ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hpS 0) (ε / 4) (by positivity)
    refine ⟨max L₁ N.val, fun L hL hLL θ hθ => ?_⟩
    have hL1 : L₁ ≤ L := (le_max_left _ _).trans hLL
    have h0 : |finitePeriodPressure' t 0 L hL - pS 0| < ε / 4 := by
      have h := hN ⟨L, hL⟩ (show N.val ≤ L from (le_max_right _ _).trans hLL)
      rw [Real.dist_eq] at h
      exact h
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun θ' => finitePeriodPressure' t θ' L hL - pS θ')
      (f' := fun θ' => fderiv ℝ (fun θ'' => finitePeriodPressure' t θ'' L hL) θ' - G θ')
      (fun θ' _ => (((hdiff L hL) θ').hasFDerivAt.sub (hF θ')).hasFDerivWithinAt)
      (fun θ' h => (hL₁ L hL hL1 θ' h).le) (convex_closedBall (0 : Fin t.d → ℝ) (max r 0))
      (Metric.mem_closedBall_self hR0) (hKB hθ)
    simp only [sub_zero] at hmv
    rw [Real.norm_eq_abs] at hmv
    have hθB : ‖θ‖ ≤ max r 0 := mem_closedBall_zero_iff.1 (hKB hθ)
    have hgr := hL₁ L hL hL1 θ (hKB hθ)
    have hA := abs_sub_abs_le_abs_sub (finitePeriodPressure' t θ L hL - pS θ) (finitePeriodPressure' t 0 L hL - pS 0)
    have hB : ε / (4 * (max r 0 + 1)) * ‖θ‖ ≤ ε / 4 := by
      calc ε / (4 * (max r 0 + 1)) * ‖θ‖ ≤ ε / (4 * (max r 0 + 1)) * max r 0 :=
            mul_le_mul_of_nonneg_left hθB hδ.le
        _ ≤ ε / 4 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have hC : ε / (4 * (max r 0 + 1)) ≤ ε / 4 :=
      div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
    rw [hFd]
    linarith
  · -- local TV (PR-09)
    intro a b _
    have hU : Bornology.IsBounded ((⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ) :=
      Metric.isBounded_Ioo a b
    refine ⟨fun θ => ?_, fun θs θ hθ L hL hLt => ?_⟩
    · refine tendsto_nhds_iff_seq_tendsto.2 fun θs hθs => ?_
      exact ((varying_parameter_local_tv_limit t θs θ hθs (fun n => finiteTiltLineLaw t (θs n))
        (Or.inl fun _ => rfl)).2.1 _ hU).2
    · exact ((varying_parameter_local_tv_limit t θs θ hθ (fun n => periodicTiltLineView t (θs n) (L n) (hL n))
        (Or.inr ⟨L, hL, hLt, fun _ => rfl⟩)).2.1 _ hU).2

end NlsGge.Pressure

end
end P15PR02Wrap


-- ===== S7 R-4 (ruling R-4 / D-45): explicit-threshold COPIES.  Generated by s7-pr10/build_r4.py; AUTHOR artifact.
-- `padThr B = max (2 * sup|padded B|) 1`.  `explicit_threshold` COPIES `SP05S1.exists_threshold_below_canonical`
-- (frozen SP01FullAssembly lines 6665-6691): same proof; the witness `max (2*S) 1` that the original hides behind `∃`
-- is exposed as `padThr B`.  No predecessor is edited. =====
namespace NlsGge.Specification.SP05S1
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Probability NlsGge.Specification
open NlsGge.Thermodynamic.GaussianLocalization NlsGge.Specification.SonnetBR3
noncomputable section
/-- explicit threshold: twice the supremum of `|x|` over the padded patch, or `1` -/
def padThr (B : CollaredRegion) : ℝ := max (2 * sSup ((fun y : ℝ => |y|) '' (B.paddedPatch : Set ℝ))) 1

/-- COPY of `SP05S1.exists_threshold_below_canonical` with the threshold `padThr B` explicit. -/
theorem explicit_threshold (B : CollaredRegion) :
    0 < padThr B ∧ 1 ≤ padThr B ∧ padThr B < canonicalPatchPeriod B.paddedPatch ∧
      ∀ L : ℝ, padThr B < L → PatchInCell B.paddedPatch L := by
  obtain ⟨T, hT⟩ := NlsGge.Specification.SP03Assembly.exists_patchInCell_one_le B
  have hcellT := (hT (T + 1) (by linarith)).1
  have hbd : Bornology.IsBounded (B.paddedPatch : Set ℝ) :=
    (Metric.isBounded_Ioo (-((T + 1) / 2)) ((T + 1) / 2)).subset (subset_closure.trans hcellT)
  obtain ⟨C, hC⟩ := hbd.exists_norm_le
  have hbdd : BddAbove ((fun y : ℝ => |y|) '' (B.paddedPatch : Set ℝ)) :=
    ⟨C, by rintro _ ⟨y, hy, rfl⟩; simpa [Real.norm_eq_abs] using hC y hy⟩
  set S := sSup ((fun y : ℝ => |y|) '' (B.paddedPatch : Set ℝ)) with hS
  have hS0 : 0 ≤ S := Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact abs_nonneg y)
  have hsub : (B.paddedPatch : Set ℝ) ⊆ {y | |y| ≤ S} := fun y hy => le_csSup hbdd ⟨y, hy, rfl⟩
  have hclosed : IsClosed {y : ℝ | |y| ≤ S} := isClosed_le continuous_abs continuous_const
  have hdef : padThr B = max (2 * S) 1 := rfl
  rw [hdef]
  refine ⟨lt_of_lt_of_le one_pos (le_max_right _ _), le_max_right _ _, ?_, fun L hL => ?_⟩
  · show max (2 * S) 1 < 2 * (S + 1)
    exact max_lt (by linarith) (by linarith)
  · intro x hx
    have hxS : |x| ≤ S := closure_minimal hsub hclosed hx
    have hL2 : 2 * S < L := lt_of_le_of_lt (le_max_left _ _) hL
    rw [abs_le] at hxS
    exact ⟨by linarith, by linarith⟩
end
end NlsGge.Specification.SP05S1

-- ===== `gk_exterior_explicit` COPIES `SP05B5.gk_exterior_large` (frozen SP01FullAssembly lines 6828-6880): same proof;
-- the existential threshold `T₀` (from `exists_threshold_below_canonical`) is replaced by `padThr B`, so the conclusion
-- holds for every `L` with `padThr B < L`. =====
namespace NlsGge.Specification.SP05B5
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1
noncomputable section
section KernelExplicit
variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))

theorem gk_exterior_explicit (B : CollaredRegion) :
    ∀ (L : ℝ) (hL0 : 0 < L), NlsGge.Specification.SP05S1.padThr B < L → PatchInCell B.paddedPatch L ∧
      ∀ E : Set (SmoothPeriodic L), MeasurableSet[circExt B L] E →
        ∀ D : Set (SmoothField B.interiorPatch), MeasurableSet D →
          physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL0
            (E ∩ (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : B.interiorPatch ≤ ⊤) u.1) ⁻¹' D) =
          ∫⁻ u in E, gaussianCollarKernel hp hb hsc B
              (SmoothField.restrict (le_top : B.collarPatch ≤ ⊤) u.1) D
            ∂physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL0 := by
  have hex := NlsGge.Specification.SP05S1.explicit_threshold B
  generalize NlsGge.Specification.SP05S1.padThr B = T₀ at hex ⊢
  obtain ⟨hT₀, h1T, hTc, hcell⟩ := hex
  have hLAC : ∀ (L₁ L₂ : ℝ) (h₁ : T₀ < L₁) (h₂ : T₀ < L₂),
      LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc B.paddedPatch L₁ (lt_trans hT₀ h₁) ≪
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc B.paddedPatch L₂ (lt_trans hT₀ h₂) :=
    fun L₁ L₂ h₁ h₂ => (NlsGge.SP03.K4Positive.hreg p b hp hb _ hsc B L₁ L₂ _ _ (hcell L₁ h₁) (hcell L₂ h₂)).1
  have hdat := NlsGge.SP03.SolInterimIntegration.hdata p b hp hb _ hsc B T₀ hT₀ h1T hcell
  obtain ⟨q', hq', hq'L⟩ := NlsGge.SP03.T27.common_kernel_conditional p b hp hb _ hsc B T₀ hT₀ hLAC hdat
  haveI := hq'
  refine fun L hL0 hTL => ⟨hcell L hTL, ?_⟩
  set Lc := canonicalPatchPeriod B.paddedPatch with hLc
  have hLc0 : 0 < Lc := canonicalPatchPeriod_pos B.paddedPatch
  haveI : IsProbabilityMeasure (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc Lc hLc0) :=
    (physicalGaussianLaw_characterization p b hp hb _ hsc Lc hLc0).1
  -- q' and the actual kernel agree a.e. on the canonical collar law
  have hrc := (hq'L Lc hTc).1
  have hq1 := NlsGge.SP03.T27.joint_eq_compProd_of_rectangle
    (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc Lc hLc0)
    (NlsGge.SP03.T27.collarObs B Lc) (NlsGge.SP03.T27.interiorObs B Lc)
    (NlsGge.SP03.T27.measurable_collarObs B Lc) (NlsGge.SP03.T27.measurable_interiorObs B Lc) q' hrc
  have hq2 := NlsGge.SP03.T27.joint_eq_compProd_of_rectangle
    (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc Lc hLc0)
    (NlsGge.SP03.T27.collarObs B Lc) (NlsGge.SP03.T27.interiorObs B Lc)
    (NlsGge.SP03.T27.measurable_collarObs B Lc) (NlsGge.SP03.T27.measurable_interiorObs B Lc)
    (gaussianCollarKernel hp hb hsc B)
    (fun Bc hBc D hD => NlsGge.Specification.SP05Cond.gaussianCollarKernel_rect hp hb hsc B Bc hBc D hD)
  have hae : ∀ᵐ c ∂((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc Lc hLc0).map
      (NlsGge.SP03.T27.collarObs B Lc)), q' c = gaussianCollarKernel hp hb hsc B c :=
    Kernel.ae_eq_of_compProd_eq (hq1.symm.trans hq2)
  -- transfer to the collar law at `L`
  have hac := NlsGge.Specification.SP05S1.collar_ac p b hp hb _ hsc B L Lc hL0 hLc0 (hcell L hTL) (hcell Lc hTc)
  have haeL : ∀ᵐ c ∂((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL0).map
      (NlsGge.SP03.T27.collarObs B L)), q' c = gaussianCollarKernel hp hb hsc B c := hac.ae_le hae
  have hrL : NlsGge.SP03.T27.RectId (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL0)
      (NlsGge.SP03.T27.collarObs B L) (NlsGge.SP03.T27.interiorObs B L) (gaussianCollarKernel hp hb hsc B) :=
    NlsGge.SP03.T27.rectId_of_ae_eq _ _ _ q' _ haeL (hq'L L hTL).1
  exact NlsGge.Specification.SP03Assembly.exterior_conditioning_of_rectangle p b hp hb _ hsc B L hL0
    (hcell L hTL) (gaussianCollarKernel hp hb hsc B) (fun Bc hBc D hD => hrL Bc hBc D hD)
end KernelExplicit
end
end NlsGge.Specification.SP05B5

-- ===== `tilted_circle_identity_explicit` COPIES `PR08Support.tilted_circle_identity` (base lines 897-979): same proof;
-- (a) `∃ L₀` replaced by the explicit threshold `padThr R < L` (L₀ = T₀+1 there, T₀ from `gk_exterior_large`);
-- (b) the conclusion is the ENNReal form `hid` (the `CondKernelId` shape of S7A) instead of its bounded-real corollary. =====
namespace NlsGge.Specification.PR08Support
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section
section M2explicit
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05C2
open NlsGge.Specification.SP01R4
local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

theorem tilted_circle_identity_explicit {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (R : CollaredRegion) (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ)
    {d : ℕ} (idx : Fin d → ℕ) :
    ∀ θ : Fin d → ℝ, ∀ (L : ℝ) (hL : 0 < L), NlsGge.Specification.SP05S1.padThr R < L → ∀ o : ℝ,
      (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      ∫⁻ u, tiltedDensity β a₀ a₂ idx θ L u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) < ⊤ →
      ∀ (μ : Measure (SmoothPeriodic L)) [IsFiniteMeasure μ] (c : ℝ≥0∞),
        μ = c • (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).withDensity
          (tiltedDensity β a₀ a₂ idx θ L) →
      ∀ G₀ : SmoothPeriodic L → ℝ≥0∞, Measurable[CS[R, L, o]] G₀ → ∀ T₀ : SmoothField R.interiorPatch → ℝ≥0∞,
        Measurable T₀ →
        ∫⁻ u, G₀ u * T₀ (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂μ =
          ∫⁻ u, G₀ u * (∫⁻ v, T₀ v ∂(tiltedCollarKernel hp hb hsc R χ cell idx θ
            (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) ∂μ := by
  intro θ L hL hLL o hpad hFfin μ _ c hμeq
  obtain ⟨hcellL, hE⟩ := NlsGge.Specification.SP05B5.gk_exterior_explicit hp hb hsc R L hL hLL
  haveI hγprob : IsProbabilityMeasure (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) :=
    (physicalGaussianLaw_characterization p b hp hb _ hsc L hL).1
  have hpc : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (L / 2) := subset_closure.trans hcellL
  have hmle : CS[R, L, o] ≤ NlsGge.Specification.SP05B5.circExt R L :=
    circSig_le_circExt R L o hL hpad hpc
  have hmle' : CS[R, L, o] ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
    hmle.trans (NlsGge.Specification.SP05B5.circExt_le R L)
  have hOcell : ∀ x ∈ ((cellExtO R.interior o L : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ R.interior := fun x hx =>
    ⟨Set.Ioo_subset_Ico_self hx.1, fun hi => hx.2 (subset_closure hi)⟩
  have hOcol : ∀ x ∈ ((R.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ R.interior := fun x hx =>
    ⟨Set.Ioo_subset_Ico_self (hpad (SetLike.coe_subset_coe.mpr R.collars_subset_padded hx)),
      fun hi => (NlsGge.Specification.SP05G4.collarPatch_le_exteriorPatch R hx) (subset_closure hi)⟩
  have hfm := measurable_tiltedDensity β a₀ a₂ idx θ L
  have hX : Measurable fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val :=
    (measurable_restrict_collar R).comp measurable_subtype_coe
  have hY : Measurable fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val :=
    (NlsGge.InfiniteVolume.smooth_structure_maps_measurable.1 (le_top : R.interiorPatch ≤ ⊤)).comp
      measurable_subtype_coe
  have hXm : @Measurable (SmoothPeriodic L) _ CS[R, L, o] _
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) :=
    NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig R L o R.collarPatch hOcol
  have hE' : ∀ E : Set (SmoothPeriodic L), MeasurableSet[CS[R, L, o]] E → ∀ D, MeasurableSet D →
      physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
        (E ∩ (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ⁻¹' D) =
      ∫⁻ u in E, gaussianCollarKernel hp hb hsc R
        (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val) D
        ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL) :=
    fun E hEm D hD => hE E (hmle E hEm) D hD
  have hΦ : Measurable (Function.uncurry fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
      tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) :=
    measurable_tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ
  have hRm := tilted_exterior_measurable hp hb β a₀ a₂ hsc R χ cell idx θ L hL o hOcell
  have hadm := admissible_ae hp hb hsc R χ cell L hL hcellL
  have hFw := tilted_density_factor hp hb β a₀ a₂ hsc R χ cell idx θ L hL o hpad hcellL
  have hFpos : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      0 < tiltedDensity β a₀ a₂ idx θ L u :=
    Filter.Eventually.of_forall fun u => ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hfib := fibre_ae CS[R, L, o] hmle' _ _ hX hXm _ hY _ hE'
    (R.admissibleCollarPairs χ cell (physicalWeight hp hsc))
    (R.measurableSet_admissibleCollarPairs χ cell (physicalWeight hp hsc)) hadm
  have hnorm := NlsGge.Specification.SP05C2P7.normalizer_pos_finite_ae CS[R, L, o] hmle' _ _ hX hXm _ hY _ hE'
    (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
      tiltedLocalPotential R χ cell (physicalWeight hp hsc) β a₀ a₂ idx θ (c, v)) hΦ _ hRm _ hfm hFw hFpos hFfin
  have hgood : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val ∈ tiltedGoodCollarSet hp hb hsc R χ cell idx θ := by
    filter_upwards [hfib, hnorm] with u h1 h2
    simp only [tiltedGoodCollarSet, goodCollarSet, Set.mem_setOf_eq, Set.mem_univ, implies_true, and_true]
    exact ⟨h1, h2.1, h2.2⟩
  have hKg := tiltedGood_normalizer hp hb hsc R χ cell idx θ
  have hid : ∀ G₀ : SmoothPeriodic L → ℝ≥0∞, Measurable[CS[R, L, o]] G₀ → ∀ T₀ : SmoothField R.interiorPatch → ℝ≥0∞,
      Measurable T₀ →
      ∫⁻ u, G₀ u * T₀ (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂μ =
        ∫⁻ u, G₀ u * (∫⁻ v, T₀ v ∂(tiltedCollarKernel hp hb hsc R χ cell idx θ
          (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val))) ∂μ := by
    intro G₀ hG T₀ hT
    rw [hμeq, lintegral_smul_measure, lintegral_smul_measure]
    congr 1
    exact NlsGge.Specification.SP05C2P6.density_conditioning CS[R, L, o] hmle' _ _ hX hXm _ hY _ hE' _ hΦ _ hRm
      _ hfm hFw _ _ hKg hgood G₀ hG T₀ hT
  exact hid

end M2explicit
end
end NlsGge.Specification.PR08Support



-- ===== S7S2.lean d72f8e76 (verbatim minus imports) =====

-- ===== R3Poly.lean sha256 b7dafd515e2077e4900b0eb6ee2eccb6d48b50863f70ad6d4b26e78c2a46a107 =====
/-!

≤ j + 1; `ρ_{2j}(u + tφ; x)` is a real polynomial of degree ≤ 2j + 2 in `t` whose degree-(2j+2) coefficient is a sum of
squares of top coefficients, ≥ |φ(x)|^{2j+2} via `F_{j,j+1} = i^j ū^{j+1}`).
* `fPoly_totalDegree`: the frozen jet polynomial `fPoly j m` of `F_{j,m}` (`gradedVector_eq_fPoly`, Densities.lean)
  has total degree ≤ j + 1 (induction over the frozen recursion `fPoly`; the spatial derivation `cjD` does not raise
  the total degree, `cjD_totalDegree`).
* `linSub u φ x Q`: substitution of the jets of `u + tφ` at `x` (affine in `t`) into `Q`, a complex polynomial in `t`;
  `natDegree_linSub` (≤ total degree), `eval_linSub` (value at real `t` = `cjEval (u + tφ) x Q`).
* `gradedComponent_line_polynomial`: `t ↦ F_{j,m}(u + tφ; x)` is a complex polynomial of degree ≤ j + 1;
  `linSub_top_coeff`: for `m = j + 1` its `t^{j+1}` coefficient is `i^j conj(φ(x))^{j+1}` (IN-TOP-GRADES
  `top_two_grades`).
* `density_line_polynomial` (R-3): `t ↦ ρ_{2j}(u + tφ; x)` is a real polynomial of degree ≤ 2j + 2 with
  `|φ(x)|^{2j+2} ≤` its degree-(2j+2) coefficient (= Σ_m |top coefficient of F_{j,m}|²). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

namespace P12R3

open NlsGge.Hierarchy.Positive
open scoped ComplexConjugate ContDiff

/-! ### Total degree of the jet polynomials `fPoly j m` -/

theorem cjD_monomial_totalDegree (s : (Bool × ℕ) →₀ ℕ) (r : ℂ) :
    (cjD (MvPolynomial.monomial s r)).totalDegree ≤ Finsupp.degree s := by
  rw [cjD, MvPolynomial.mkDerivation_monomial]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
  rw [smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : (MvPolynomial.monomial (s - Finsupp.single i 1) ((s i : ℕ) : ℂ)).totalDegree ≤
      Finsupp.degree (s - Finsupp.single i 1) := MvPolynomial.totalDegree_monomial_le _ _
  have h2 : (MvPolynomial.X (i.1, i.2 + 1) : CJet).totalDegree ≤ 1 := by rw [MvPolynomial.totalDegree_X]
  have hle : Finsupp.single i 1 ≤ s :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  have hdeg : Finsupp.degree (s - Finsupp.single i 1) + 1 = Finsupp.degree s := by
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    rw [map_add, Finsupp.degree_single]
  exact (add_le_add h1 h2).trans hdeg.le

/-- the spatial derivation of jet polynomials does not raise the total degree -/
theorem cjD_totalDegree (Q : CJet) : (cjD Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum Q, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => (cjD_monomial_totalDegree s _).trans ?_
  exact MvPolynomial.le_totalDegree hs

theorem totalDegree_smul_X_le (c : ℂ) (v : Bool × ℕ) : (c • (MvPolynomial.X v : CJet)).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_smul_le c _).trans (by rw [MvPolynomial.totalDegree_X])

/-- **field degree**: `F_{j,m}` is a jet polynomial of total degree ≤ j + 1 -/
theorem fPoly_totalDegree : ∀ j m : ℕ, (fPoly j m).totalDegree ≤ j + 1
  | 0, m => by
      simp only [fPoly]
      split_ifs
      · rw [MvPolynomial.totalDegree_X]
      · rw [MvPolynomial.totalDegree_zero]
        omega
  | j + 1, m => by
      simp only [fPoly]
      split_ifs
      · rw [MvPolynomial.totalDegree_zero]
        omega
      · have h1 := fPoly_totalDegree j m
        have h2 := fPoly_totalDegree j (m - 1)
        have h3 := fPoly_totalDegree j (m + 1)
        have hA := (MvPolynomial.totalDegree_smul_le (-(Complex.I / (m : ℂ))) (cjD (fPoly j m))).trans
          (cjD_totalDegree _)
        have hB := MvPolynomial.totalDegree_mul (Complex.I • (MvPolynomial.X (true, 0) : CJet)) (fPoly j (m - 1))
        have hC := MvPolynomial.totalDegree_mul (Complex.I • (MvPolynomial.X (false, 0) : CJet)) (fPoly j (m + 1))
        have hXt := totalDegree_smul_X_le Complex.I (true, 0)
        have hXf := totalDegree_smul_X_le Complex.I (false, 0)
        refine (MvPolynomial.totalDegree_sub _ _).trans
          (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
        · exact hA.trans (h1.trans (Nat.le_succ _))
        · exact hB.trans (by omega)
        · exact hC.trans (by omega)

/-! ### Substitution of the line `u + tφ` -/

/-- the jet polynomial `Q` along the line `u + tφ` at `x`, as a complex polynomial in `t` -/
def linSub (u φ : ℝ → ℂ) (x : ℝ) (Q : CJet) : Polynomial ℂ :=
  MvPolynomial.aeval (fun v => Polynomial.C (cjVal u x v) + Polynomial.X * Polynomial.C (cjVal φ x v)) Q

theorem natDegree_lin (a b : ℂ) : (Polynomial.C a + Polynomial.X * Polynomial.C b).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))

theorem natDegree_linSub (u φ : ℝ → ℂ) (x : ℝ) (Q : CJet) : (linSub u φ x Q).natDegree ≤ Q.totalDegree := by
  rw [linSub, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le ..).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  refine (Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans
    (Nat.mul_le_mul_left _ (natDegree_lin _ _))).trans ?_
  simp only [mul_one]
  exact le_rfl

theorem iteratedDeriv_lin {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (c : ℂ) (x : ℝ) :
    iteratedDeriv n (fun y => u y + c * φ y) x = iteratedDeriv n u x + c * iteratedDeriv n φ x := by
  have h1 : ContDiffAt ℝ n u x := hu.contDiffAt.of_le (by exact_mod_cast le_top)
  have h2 : ContDiffAt ℝ n (fun y => c * φ y) x :=
    (contDiff_const.mul hφ).contDiffAt.of_le (by exact_mod_cast le_top)
  rw [show (fun y => u y + c * φ y) = u + (fun y => c * φ y) from rfl, iteratedDeriv_add h1 h2,
    iteratedDeriv_const_mul_field]

theorem cjVal_lin {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (x t : ℝ) (v : Bool × ℕ) :
    cjVal (fun y => u y + (t : ℂ) * φ y) x v = cjVal u x v + (t : ℂ) * cjVal φ x v := by
  rcases v with ⟨b, n⟩
  have h := iteratedDeriv_lin hu hφ n (t : ℂ) x
  cases b <;> simp [cjVal, h]

theorem eval_linSub {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (x t : ℝ) (Q : CJet) :
    (linSub u φ x Q).eval (t : ℂ) = cjEval (fun y => u y + (t : ℂ) * φ y) x Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [linSub, cjEval]
  | add p q hp hq =>
      simp only [linSub, map_add, Polynomial.eval_add] at hp hq ⊢
      rw [hp, hq]
  | mul_X p v hp =>
      simp only [linSub, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X] at hp ⊢
      rw [hp]
      congr 1
      rw [show cjEval (fun y => u y + (t : ℂ) * φ y) x (MvPolynomial.X v) =
          cjVal (fun y => u y + (t : ℂ) * φ y) x v from MvPolynomial.eval_X _, cjVal_lin hu hφ x t v]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      all_goals ring

theorem gc_eq {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (j m : ℕ) (x : ℝ) :
    gradedComponent j m w x = cjEval w x (fPoly j m) := by
  rw [gradedComponent, gradedVector_eq_fPoly hw j m]

theorem contDiff_line {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    ContDiff ℝ ∞ (fun y => u y + (t : ℂ) * φ y) :=
  hu.add (contDiff_const.mul hφ)

/-- `t ↦ F_{j,m}(u + tφ; x)` is a complex polynomial of degree ≤ j + 1 -/
theorem gradedComponent_line_polynomial {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j m : ℕ)
    (x : ℝ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ j + 1 ∧
      ∀ t : ℝ, P.eval (t : ℂ) = gradedComponent j m (fun y => u y + (t : ℂ) * φ y) x :=
  ⟨linSub u φ x (fPoly j m), (natDegree_linSub u φ x _).trans (fPoly_totalDegree j m), fun t => by
    rw [eval_linSub hu hφ, gc_eq (contDiff_line hu hφ t)]⟩

/-! ### The top component -/

theorem coeff_lin_pow (a b : ℂ) : ∀ n : ℕ,
    ((Polynomial.C a + Polynomial.X * Polynomial.C b) ^ n).natDegree ≤ n ∧
      ((Polynomial.C a + Polynomial.X * Polynomial.C b) ^ n).coeff n = b ^ n
  | 0 => by simp
  | n + 1 => by
      obtain ⟨h1, h2⟩ := coeff_lin_pow a b n
      set q := (Polynomial.C a + Polynomial.X * Polynomial.C b) ^ n with hq
      refine ⟨?_, ?_⟩
      · rw [pow_succ, ← hq]
        exact (Polynomial.natDegree_mul_le).trans (add_le_add h1 (natDegree_lin a b))
      · rw [pow_succ, ← hq, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_X, h2,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (Nat.lt_succ_self n)), zero_mul, zero_add,
          pow_succ]

/-- the `t^{j+1}` coefficient of `F_{j,j+1}(u + tφ; x)` is `i^j conj(φ(x))^{j+1}` (IN-TOP-GRADES) -/
theorem linSub_top_coeff {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j : ℕ) (x : ℝ) :
    (linSub u φ x (fPoly j (j + 1))).coeff (j + 1) = Complex.I ^ j * conj (φ x) ^ (j + 1) := by
  set R : Polynomial ℂ := Polynomial.C (Complex.I ^ j) *
    (Polynomial.C (conj (u x)) + Polynomial.X * Polynomial.C (conj (φ x))) ^ (j + 1) with hR
  have heq : linSub u φ x (fPoly j (j + 1)) = R := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
    rintro _ ⟨t, rfl⟩
    show Polynomial.eval (t : ℂ) (linSub u φ x (fPoly j (j + 1))) = Polynomial.eval (t : ℂ) R
    rw [eval_linSub hu hφ, ← gc_eq (contDiff_line hu hφ t), top_two_grades.1 _ (contDiff_line hu hφ t) j x, hR]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      map_add, map_mul, Complex.conj_ofReal]
  rw [heq, hR, Polynomial.coeff_C_mul, (coeff_lin_pow _ _ (j + 1)).2]

/-! ### R-3: the density along the line -/

/-- `Σ_m F_{j,m} · conj F_{j,m}` along the line, as a complex polynomial in `t` -/
def rhoC (u φ : ℝ → ℂ) (x : ℝ) (j : ℕ) : Polynomial ℂ :=
  ∑ m ∈ Finset.Icc 1 (j + 1), linSub u φ x (fPoly j m) * (linSub u φ x (fPoly j m)).map (starRingEnd ℂ)

/-- its real-part polynomial (degrees `< 2j + 3`) -/
def rhoR (u φ : ℝ → ℂ) (x : ℝ) (j : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (2 * j + 3), Polynomial.C ((rhoC u φ x j).coeff k).re * Polynomial.X ^ k

theorem eval_map_conj (p : Polynomial ℂ) (t : ℝ) :
    (p.map (starRingEnd ℂ)).eval (t : ℂ) = conj (p.eval (t : ℂ)) := by
  rw [Polynomial.eval_map, ← Polynomial.eval₂_hom, Complex.conj_ofReal]

/-- **R-3**: `t ↦ ρ_{2j}(u + tφ; x)` is a real polynomial of degree ≤ 2j + 2 whose degree-(2j+2) coefficient is
`≥ |φ(x)|^{2j+2}` -/
theorem density_line_polynomial {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j : ℕ) (x : ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * j + 2 ∧
      (∀ t : ℝ, p.eval t = density j (fun y => u y + (t : ℂ) * φ y) x) ∧
      ‖φ x‖ ^ (2 * j + 2) ≤ p.coeff (2 * j + 2) := by
  have hP : ∀ m, (linSub u φ x (fPoly j m)).natDegree ≤ j + 1 := fun m =>
    (natDegree_linSub u φ x _).trans (fPoly_totalDegree j m)
  have hPc : ∀ m, ((linSub u φ x (fPoly j m)).map (starRingEnd ℂ)).natDegree ≤ j + 1 := fun m =>
    Polynomial.natDegree_map_le.trans (hP m)
  have hdegC : (rhoC u φ x j).natDegree ≤ 2 * j + 2 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
      (Polynomial.natDegree_mul_le).trans (by have := hP m; have := hPc m; omega)
  -- values
  have hevC : ∀ t : ℝ, (rhoC u φ x j).eval (t : ℂ) =
      ((density j (fun y => u y + (t : ℂ) * φ y) x : ℝ) : ℂ) := by
    intro t
    rw [rhoC, Polynomial.eval_finsetSum, density, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_mul, eval_map_conj, eval_linSub hu hφ, ← gc_eq (contDiff_line hu hφ t), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have hevR : ∀ t : ℝ, (rhoR u φ x j).eval t = ((rhoC u φ x j).eval (t : ℂ)).re := by
    intro t
    rw [rhoR, Polynomial.eval_finsetSum,
      Polynomial.eval_eq_sum_range' (n := 2 * j + 3) (by omega) (t : ℂ), Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  -- degree
  have hdegR : (rhoR u φ x j).natDegree ≤ 2 * j + 2 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hk; omega)
  -- top coefficient
  have hcoefR : (rhoR u φ x j).coeff (2 * j + 2) = ((rhoC u φ x j).coeff (2 * j + 2)).re := by
    simp only [rhoR, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
    rw [if_pos (by omega)]
  have hcoefC : (rhoC u φ x j).coeff (2 * j + 2) = ∑ m ∈ Finset.Icc 1 (j + 1),
      (linSub u φ x (fPoly j m)).coeff (j + 1) * conj ((linSub u φ x (fPoly j m)).coeff (j + 1)) := by
    rw [rhoC, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show 2 * j + 2 = (j + 1) + (j + 1) by ring, Polynomial.coeff_mul_add_eq_of_natDegree_le (hP m) (hPc m),
      Polynomial.coeff_map]
  have hge : ‖φ x‖ ^ (2 * j + 2) ≤ ((rhoC u φ x j).coeff (2 * j + 2)).re := by
    rw [hcoefC, Complex.re_sum]
    simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hmem : j + 1 ∈ Finset.Icc 1 (j + 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun m => ‖(linSub u φ x (fPoly j m)).coeff (j + 1)‖ ^ 2)
      (fun m _ => by positivity) hmem)
    show ‖φ x‖ ^ (2 * j + 2) ≤ ‖(linSub u φ x (fPoly j (j + 1))).coeff (j + 1)‖ ^ 2
    rw [linSub_top_coeff hu hφ, norm_mul, norm_pow, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_conj,
      ← pow_mul]
    exact le_of_eq (by ring_nf)
  exact ⟨rhoR u φ x j, hdegR, fun t => by rw [hevR, hevC, Complex.ofReal_re], hcoefR ▸ hge⟩

end P12R3

end NlsGge.Pressure

end

-- ===== S2Poly.lean =====
/-!
06_pressure_convexity.tex:33-57.  Builds on R-3 (`P12R3`, verbatim above): the coefficient functions
`x ↦ (rhoR u φ x j).coeff k` are continuous (`continuous_rhoR_coeff`), the charge along the line is the real
polynomial `chargeLinePoly` (`eval_chargeLinePoly`, degree ≤ 2j+2), its top coefficient is ≥ ∫₀ᵀ |φ|^{2j+2}
(`charge_line_polynomial`), and the combination Σ_ℓ v_ℓ Q_{2j_ℓ} (distinct indices, v ≠ 0) is a real polynomial in `t` of
positive degree (`combo_line_polynomial`, the in-route extension flagged in the PR-10 plan). ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.S7

open NlsGge.Hierarchy.Positive NlsGge.Pressure.P12R3
open scoped ComplexConjugate ContDiff

theorem continuous_cjVal {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (v : Bool × ℕ) : Continuous fun x => cjVal u x v := by
  rcases v with ⟨b, n⟩
  have hc : Continuous (iteratedDeriv n u) := by
    rw [iteratedDeriv_eq_iterate]
    exact (ContDiff.iterate_deriv n hu).continuous
  cases b
  · simpa [cjVal] using hc
  · have h2 : Continuous fun x => conj (iteratedDeriv n u x) := Complex.continuous_conj.comp hc
    simpa [cjVal] using h2

theorem linSub_C (u φ : ℝ → ℂ) (x : ℝ) (a : ℂ) : linSub u φ x (MvPolynomial.C a) = Polynomial.C a := by
  simp [linSub, Polynomial.algebraMap_eq]

theorem linSub_add (u φ : ℝ → ℂ) (x : ℝ) (p q : CJet) : linSub u φ x (p + q) = linSub u φ x p + linSub u φ x q := by
  simp [linSub]

theorem linSub_mul_X (u φ : ℝ → ℂ) (x : ℝ) (p : CJet) (v : Bool × ℕ) :
    linSub u φ x (p * MvPolynomial.X v) =
      linSub u φ x p * (Polynomial.C (cjVal u x v) + Polynomial.X * Polynomial.C (cjVal φ x v)) := by
  simp [linSub]

theorem continuous_linSub_coeff {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (Q : CJet) :
    ∀ k : ℕ, Continuous fun x => (linSub u φ x Q).coeff k := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
      intro k
      have : (fun x => (linSub u φ x (MvPolynomial.C a)).coeff k) = fun _ => (Polynomial.C a).coeff k := by
        funext x
        rw [linSub_C]
      rw [this]
      exact continuous_const
  | add p q hp hq =>
      intro k
      simp only [linSub_add, Polynomial.coeff_add]
      exact (hp k).add (hq k)
  | mul_X p v hp =>
      intro k
      simp only [linSub_mul_X]
      rcases k with _ | k
      · have e : ∀ x, (linSub u φ x p * (Polynomial.C (cjVal u x v) + Polynomial.X * Polynomial.C (cjVal φ x v))).coeff 0
            = (linSub u φ x p).coeff 0 * cjVal u x v := by
          intro x
          rw [mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
            Polynomial.coeff_mul_X_zero]
          ring
        simp only [e]
        exact (hp 0).mul (continuous_cjVal hu v)
      · have e : ∀ x, (linSub u φ x p * (Polynomial.C (cjVal u x v) + Polynomial.X * Polynomial.C (cjVal φ x v))).coeff
            (k + 1) = (linSub u φ x p).coeff (k + 1) * cjVal u x v + (linSub u φ x p).coeff k * cjVal φ x v := by
          intro x
          rw [mul_add, ← mul_assoc, Polynomial.coeff_add, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
            Polynomial.coeff_mul_X]
        simp only [e]
        exact ((hp (k + 1)).mul (continuous_cjVal hu v)).add ((hp k).mul (continuous_cjVal hφ v))

theorem continuous_rhoC_coeff {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j k : ℕ) :
    Continuous fun x => (rhoC u φ x j).coeff k := by
  simp only [rhoC, Polynomial.finsetSum_coeff]
  refine continuous_finsetSum _ fun m _ => ?_
  simp only [Polynomial.coeff_mul, Polynomial.coeff_map]
  refine continuous_finsetSum _ fun p _ => ?_
  exact (continuous_linSub_coeff hu hφ _ p.1).mul
    (Complex.continuous_conj.comp (continuous_linSub_coeff hu hφ _ p.2))

theorem coeff_rhoR (u φ : ℝ → ℂ) (x : ℝ) (j k : ℕ) :
    (rhoR u φ x j).coeff k = if k < 2 * j + 3 then ((rhoC u φ x j).coeff k).re else 0 := by
  simp only [rhoR, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem continuous_rhoR_coeff {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j k : ℕ) :
    Continuous fun x => (rhoR u φ x j).coeff k := by
  by_cases hk : k < 2 * j + 3
  · simp only [coeff_rhoR, hk, if_true]
    exact Complex.continuous_re.comp (continuous_rhoC_coeff hu hφ j k)
  · simp only [coeff_rhoR, hk, if_false]
    exact continuous_const

theorem eval_rhoC {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j : ℕ) (x t : ℝ) :
    (rhoC u φ x j).eval (t : ℂ) = ((density j (fun y => u y + (t : ℂ) * φ y) x : ℝ) : ℂ) := by
  rw [rhoC, Polynomial.eval_finsetSum, density, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.eval_mul, eval_map_conj, eval_linSub hu hφ, ← gc_eq (contDiff_line hu hφ t), Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

theorem natDegree_rhoC_le {u φ : ℝ → ℂ} (j : ℕ) (x : ℝ) : (rhoC u φ x j).natDegree ≤ 2 * j + 2 := by
  have hP : ∀ m, (linSub u φ x (fPoly j m)).natDegree ≤ j + 1 := fun m =>
    (natDegree_linSub u φ x _).trans (fPoly_totalDegree j m)
  have hPc : ∀ m, ((linSub u φ x (fPoly j m)).map (starRingEnd ℂ)).natDegree ≤ j + 1 := fun m =>
    Polynomial.natDegree_map_le.trans (hP m)
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_mul_le).trans (by have := hP m; have := hPc m; omega)

theorem eval_rhoR {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j : ℕ) (x t : ℝ) :
    (rhoR u φ x j).eval t = density j (fun y => u y + (t : ℂ) * φ y) x := by
  have hdegC := natDegree_rhoC_le (u := u) (φ := φ) j x
  have h1 : (rhoR u φ x j).eval t = ((rhoC u φ x j).eval (t : ℂ)).re := by
    rw [rhoR, Polynomial.eval_finsetSum,
      Polynomial.eval_eq_sum_range' (n := 2 * j + 3) (by omega) (t : ℂ), Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  rw [h1, eval_rhoC hu hφ, Complex.ofReal_re]

theorem natDegree_rhoR_le (u φ : ℝ → ℂ) (x : ℝ) (j : ℕ) : (rhoR u φ x j).natDegree ≤ 2 * j + 2 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hk; omega)

/-- the charge along the line `u + tφ` as a real polynomial in `t` -/
def chargeLinePoly (u φ : ℝ → ℂ) (T : ℝ) (j : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (2 * j + 3), Polynomial.C (∫ x in (0 : ℝ)..T, (rhoR u φ x j).coeff k) * Polynomial.X ^ k

theorem eval_chargeLinePoly {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (T : ℝ) (j : ℕ) (t : ℝ) :
    (chargeLinePoly u φ T j).eval t = periodCharge j T (fun y => u y + (t : ℂ) * φ y) := by
  unfold periodCharge
  have h1 : ∀ x, density j (fun y => u y + (t : ℂ) * φ y) x =
      ∑ k ∈ Finset.range (2 * j + 3), (rhoR u φ x j).coeff k * t ^ k := by
    intro x
    rw [← eval_rhoR hu hφ, Polynomial.eval_eq_sum_range' (n := 2 * j + 3)
      (by have := natDegree_rhoR_le u φ x j; omega)]
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · rw [chargeLinePoly, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_mul_const]
    simp
  · intro k _
    exact ((continuous_rhoR_coeff hu hφ j k).mul continuous_const).intervalIntegrable _ _

theorem natDegree_chargeLinePoly_le (u φ : ℝ → ℂ) (T : ℝ) (j : ℕ) : (chargeLinePoly u φ T j).natDegree ≤ 2 * j + 2 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hk; omega)

theorem coeff_chargeLinePoly_top (u φ : ℝ → ℂ) (T : ℝ) (j : ℕ) :
    (chargeLinePoly u φ T j).coeff (2 * j + 2) = ∫ x in (0 : ℝ)..T, (rhoR u φ x j).coeff (2 * j + 2) := by
  simp only [chargeLinePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  rw [if_pos (by omega)]

/-- pointwise: the top coefficient of the real density polynomial is ≥ |φ(x)|^{2j+2} (R-3) -/
theorem rhoR_top_ge {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j : ℕ) (x : ℝ) :
    ‖φ x‖ ^ (2 * j + 2) ≤ (rhoR u φ x j).coeff (2 * j + 2) := by
  obtain ⟨p, _, hp, hge⟩ := density_line_polynomial hu hφ j x
  have : rhoR u φ x j = p := Polynomial.funext fun t => by rw [eval_rhoR hu hφ, hp]
  rw [this]
  exact hge

/-- **R-3b**: the charge `Q_{2j,T}(u + tφ)` is a real polynomial in `t` of degree ≤ 2j+2 with top coefficient
≥ ∫₀ᵀ |φ|^{2j+2}. -/
theorem charge_line_polynomial {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j : ℕ) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * j + 2 ∧
      (∀ t : ℝ, p.eval t = periodCharge j T (fun y => u y + (t : ℂ) * φ y)) ∧
      (∫ x in (0 : ℝ)..T, ‖φ x‖ ^ (2 * j + 2)) ≤ p.coeff (2 * j + 2) := by
  refine ⟨chargeLinePoly u φ T j, natDegree_chargeLinePoly_le u φ T j, eval_chargeLinePoly hu hφ T j, ?_⟩
  rw [coeff_chargeLinePoly_top]
  refine intervalIntegral.integral_mono_on hT ?_ ?_ fun x _ => rhoR_top_ge hu hφ j x
  · exact (hφ.continuous.norm.pow _).intervalIntegrable _ _
  · exact (continuous_rhoR_coeff hu hφ j _).intervalIntegrable _ _

theorem integral_norm_pow_pos {φ : ℝ → ℂ} (hφ : Continuous φ) {T : ℝ} (hT : 0 < T)
    (hφ0 : ∃ x ∈ Set.Ioo (0 : ℝ) T, φ x ≠ 0) (n : ℕ) (hn : 0 < n) :
    0 < ∫ x in (0 : ℝ)..T, ‖φ x‖ ^ n := by
  have hcont : Continuous fun x => ‖φ x‖ ^ n := hφ.norm.pow n
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' (MeasureTheory.ae_of_all _ fun x => by positivity)
    (hcont.intervalIntegrable _ _)]
  refine ⟨hT, ?_⟩
  obtain ⟨x₀, hx₀, hne⟩ := hφ0
  have hsupp : x₀ ∈ Function.support fun x => ‖φ x‖ ^ n := by
    simp only [Function.mem_support]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hne)
  have hopen : IsOpen ((Function.support fun x => ‖φ x‖ ^ n) ∩ Set.Ioo (0 : ℝ) T) :=
    hcont.isOpen_support.inter isOpen_Ioo
  have hpos := hopen.measure_pos MeasureTheory.volume ⟨x₀, hsupp, hx₀⟩
  exact lt_of_lt_of_le hpos (MeasureTheory.measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))

/-- The combination `Σ_ℓ v_ℓ Q_{2j_ℓ}(u + tφ)` (distinct indices, `v ≠ 0`) is a real polynomial in `t` of positive
degree (source 06:41-57). -/
theorem combo_line_polynomial {d : ℕ} (idx : Fin d → ℕ) (hidx : Function.Injective idx) (v : Fin d → ℝ)
    (hv : ∃ ℓ, v ℓ ≠ 0) {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) {T : ℝ} (hT : 0 < T)
    (hφ0 : ∃ x ∈ Set.Ioo (0 : ℝ) T, φ x ≠ 0) :
    ∃ p : Polynomial ℝ, 0 < p.natDegree ∧
      ∀ t : ℝ, p.eval t = ∑ ℓ, v ℓ * periodCharge (idx ℓ) T (fun y => u y + (t : ℂ) * φ y) := by
  classical
  choose pℓ hdeg hev hge using fun ℓ => charge_line_polynomial hu hφ (idx ℓ) hT.le
  obtain ⟨ℓ₀, hℓ₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun ℓ => v ℓ ≠ 0) idx
    (by obtain ⟨ℓ, hℓ⟩ := hv; exact ⟨ℓ, by simpa using hℓ⟩)
  have hv0 : v ℓ₀ ≠ 0 := by simpa using hℓ₀
  set n := 2 * idx ℓ₀ + 2 with hn
  refine ⟨∑ ℓ, Polynomial.C (v ℓ) * pℓ ℓ, ?_, fun t => ?_⟩
  · have hcoeff : (∑ ℓ, Polynomial.C (v ℓ) * pℓ ℓ).coeff n = v ℓ₀ * (pℓ ℓ₀).coeff n := by
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single ℓ₀]
      · rw [Polynomial.coeff_C_mul]
      · intro ℓ _ hne
        rw [Polynomial.coeff_C_mul]
        by_cases hvℓ : v ℓ = 0
        · simp [hvℓ]
        · have hle : idx ℓ ≤ idx ℓ₀ := hmax ℓ (by simpa using hvℓ)
          have hlt : idx ℓ < idx ℓ₀ := lt_of_le_of_ne hle fun h => hne (hidx h)
          have : (pℓ ℓ).coeff n = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg ℓ) (by omega))
          simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpos := integral_norm_pow_pos hφ.continuous hT hφ0 n (by omega)
    have hne : (∑ ℓ, Polynomial.C (v ℓ) * pℓ ℓ).coeff n ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero hv0 (ne_of_gt (lt_of_lt_of_le hpos (hge ℓ₀)))
    exact lt_of_lt_of_le (by omega) (Polynomial.le_natDegree_of_ne_zero hne)
  · rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hev ℓ t]

end NlsGge.Pressure.S7



-- ===== S5Interface.lean 1297e5ce (verbatim minus imports) =====

/-!
self-reviewed.  Statement-level content only about FROZEN definitions (KernelDefinitions): for a smooth φ with
`tsupport φ ⊆ r.interior` and a compatible collar/interior pair `cv`, the pair with interior field `w + tφ` and the same
collar is again compatible, and the cutoff cell field of the shifted pair is `(cutoff cell field of cv) + t · φ(· + origin)`
(the cutoff is `1` on `tsupport φ ⊆ closure interior`, `CutoffData.one_near`).  Consequence (in the PR-08 environment, by
`localChargeIncrement_of_mem` and the admissibility test): `H_j(c, w + tφ) = Q_{2j,T}(u_w + tφ')`, `φ' = φ(· + origin)`. ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.S7

open NlsGge.InfiniteVolume NlsGge.Specification MeasureTheory
open scoped ContDiff

/-- `w ↦ w + tφ` on interior fields, for `φ` smooth with `tsupport φ ⊆ interior`. -/
def interiorShift (r : CollaredRegion) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ r.interior) (t : ℝ)
    (w : SmoothField r.interiorPatch) : SmoothField r.interiorPatch where
  toFun x := w.toFun x + (t : ℂ) * φ x
  contDiffOn := w.contDiffOn.add (contDiff_const.mul hφ).contDiffOn
  zero_off x hx := by
    have h1 := w.zero_off x hx
    have h2 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    simp [h1, h2]

/-- `g ↦ g + tφ` on padded fields. -/
def paddedShift (r : CollaredRegion) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ r.interior) (t : ℝ)
    (g : SmoothField r.paddedPatch) : SmoothField r.paddedPatch where
  toFun x := g.toFun x + (t : ℂ) * φ x
  contDiffOn := g.contDiffOn.add (contDiff_const.mul hφ).contDiffOn
  zero_off x hx := by
    have h1 := g.zero_off x hx
    have h2 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (r.interior_subset_padded (hs h)))
    simp [h1, h2]

theorem compatibleCutoffField_shift (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ) (origin : ℝ)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ r.interior) (t : ℝ) (cv : r.collarCompatibility) :
    ∃ cv' : r.collarCompatibility, cv'.1 = (cv.1.1, interiorShift r hφ hs t cv.1.2) ∧
      ∀ x, (r.compatibleCutoffField χ origin cv').toFun x =
        (r.compatibleCutoffField χ origin cv).toFun x + (t : ℂ) * φ (x + origin) := by
  set g : SmoothField r.paddedPatch := r.collarConcatenationEquiv.symm cv with hg
  have hcv : patchRestrictionPair r.collars_subset_padded r.interior_subset_padded g = cv.1 :=
    patchRestrictionPair_concatenation _ _ _ cv
  have hφcol : ∀ x ∈ (r.collarPatch : Set ℝ), φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h =>
      Set.disjoint_left.mp (NlsGge.SP03.T14.interior_disjoint_collars r) (hs h) hx)
  have hφint : ∀ x, x ∉ (r.interiorPatch : Set ℝ) → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  set g' : SmoothField r.paddedPatch := paddedShift r hφ hs t g with hg'
  let cv' : r.collarCompatibility :=
    ⟨patchRestrictionPair r.collars_subset_padded r.interior_subset_padded g', ⟨g', rfl⟩⟩
  have hsymm : r.collarConcatenationEquiv.symm cv' = g' := by
    rw [MeasurableEquiv.symm_apply_eq]
    exact ((measurableEmbedding_patchRestrictionPair r.collars_subset_padded r.interior_subset_padded
      r.padded_subset_closure_collars_union_interior).equivRange_apply g').symm
  refine ⟨cv', ?_, ?_⟩
  · rw [← hcv]
    refine Prod.ext ?_ ?_
    · apply SmoothField.ext
      funext x
      by_cases hx : x ∈ (r.collarPatch : Set ℝ)
      · simp [cv', patchRestrictionPair, SmoothField.restrict, hg', paddedShift, hx, hφcol x hx]
      · simp [cv', patchRestrictionPair, SmoothField.restrict, hx]
    · apply SmoothField.ext
      funext x
      by_cases hx : x ∈ (r.interiorPatch : Set ℝ)
      · simp [cv', patchRestrictionPair, SmoothField.restrict, hg', paddedShift, interiorShift, hx]
      · simp [cv', patchRestrictionPair, SmoothField.restrict, interiorShift, hx, hφint x hx]
  · intro x
    have e1 : r.compatibleCutoffField χ origin cv' = SmoothField.translate origin
        (cutoffPatchField r.paddedPatch χ.toFun χ.gevrey.1 χ.support_subset g') := by
      simp only [CollaredRegion.compatibleCutoffField, hsymm]
      rfl
    have e0 : r.compatibleCutoffField χ origin cv = SmoothField.translate origin
        (cutoffPatchField r.paddedPatch χ.toFun χ.gevrey.1 χ.support_subset g) := by
      simp only [CollaredRegion.compatibleCutoffField, hg]
      rfl
    rw [e1, e0]
    simp only [SmoothField.translate, cutoffPatchField, SmoothField.ofContDiff, hg', paddedShift]
    by_cases hφx : φ (x + origin) = 0
    · simp [hφx]
    · have hmem : x + origin ∈ tsupport φ := subset_tsupport _ hφx
      have h1 : χ.toFun (x + origin) = 1 :=
        (χ.one_near _ (subset_closure (hs hmem))).self_of_nhds
      simp [h1]

end NlsGge.Pressure.S7



-- ===== S7A.lean 4e79e86e (verbatim minus import) =====

/-!
self-reviewed.  Generic measure-theoretic engine (Mathlib only, no NLS objects):
(A1) nonconstancy from a polynomial along rational translations (source 06:59-74);
(A2) positivity of the two-sample quantity `B` for non-a.s.-constant scalars (source 06:76-92);
(A3) `Var >= B/2` (source 06:171-173);
(A5) uniform lower bound from a diagonal limit on a compact set (source 06:118-125);
(A6) variance of a sum >= expected conditional variance under a kernel version of the conditional law
     (law of total variance; source 06:165-175);
(A9) the multi-cell statement `Var >= (1/2) Σ_i E B_i` from the product factorization of the conditional law
     (source 06:147-175). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.S7

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-! ### A1: nonconstancy -/

theorem not_ae_const_of_poly {E : Type*} [MeasurableSpace E] (γ : Measure E) [IsProbabilityMeasure γ]
    (f : E → ℝ) (s : ℚ → E → E) (hs : ∀ r : ℚ, Measure.QuasiMeasurePreserving (s r) γ γ)
    (hp : ∀ w : E, ∃ p : Polynomial ℝ, 0 < p.natDegree ∧ ∀ r : ℚ, f (s r w) = p.eval (r : ℝ)) :
    ¬ ∃ a : ℝ, f =ᵐ[γ] fun _ => a := by
  rintro ⟨a, ha⟩
  have h1 : ∀ r : ℚ, ∀ᵐ w ∂γ, f (s r w) = a := fun r => (hs r).ae (p := fun x => f x = a) ha
  have h2 : ∀ᵐ w ∂γ, ∀ r : ℚ, f (s r w) = a := ae_all_iff.2 h1
  obtain ⟨w, hw⟩ := h2.exists
  obtain ⟨p, hpd, hpw⟩ := hp w
  have hzero : p - Polynomial.C a = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Rat.cast_injective (α := ℝ)))
    rintro _ ⟨r, rfl⟩
    simp [Polynomial.IsRoot, ← hpw r, hw r]
  have hC : p = Polynomial.C a := sub_eq_zero.1 hzero
  rw [hC, Polynomial.natDegree_C] at hpd
  exact lt_irrefl _ hpd

/-! ### A2, A3: the two-sample quantity -/

section TwoSample

variable {W : Type*} [MeasurableSpace W]

/-- `B = ∬ min{1, (f(w) - f(w'))²} κ(dw) κ(dw')` (source 06 eq. pressure-two-sample). -/
def twoSample (κ : Measure W) (f : W → ℝ) : ℝ :=
  ∫ w, ∫ w', min 1 ((f w - f w') ^ 2) ∂κ ∂κ

theorem measurable_twoSampleIntegrand {f : W → ℝ} (hf : Measurable f) :
    Measurable (fun p : W × W => min 1 ((f p.1 - f p.2) ^ 2)) :=
  measurable_const.min (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2)

theorem integrable_twoSampleIntegrand (κ : Measure W) [IsProbabilityMeasure κ] {f : W → ℝ} (hf : Measurable f) :
    Integrable (fun p : W × W => min 1 ((f p.1 - f p.2) ^ 2)) (κ.prod κ) := by
  refine Integrable.mono' (integrable_const (1 : ℝ)) (measurable_twoSampleIntegrand hf).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have h0 : 0 ≤ min 1 ((f p.1 - f p.2) ^ 2) := le_min zero_le_one (sq_nonneg _)
  rw [Real.norm_of_nonneg h0]
  exact min_le_left _ _

theorem twoSample_eq_prod (κ : Measure W) [IsProbabilityMeasure κ] {f : W → ℝ} (hf : Measurable f) :
    twoSample κ f = ∫ p, min 1 ((f p.1 - f p.2) ^ 2) ∂(κ.prod κ) :=
  (integral_prod _ (integrable_twoSampleIntegrand κ hf)).symm

theorem twoSample_nonneg (κ : Measure W) (f : W → ℝ) : 0 ≤ twoSample κ f :=
  integral_nonneg fun _ => integral_nonneg fun _ => le_min zero_le_one (sq_nonneg _)

theorem twoSample_le_one (κ : Measure W) [IsProbabilityMeasure κ] {f : W → ℝ} (hf : Measurable f) :
    twoSample κ f ≤ 1 := by
  rw [twoSample_eq_prod κ hf]
  calc ∫ p, min 1 ((f p.1 - f p.2) ^ 2) ∂(κ.prod κ) ≤ ∫ _p, (1 : ℝ) ∂(κ.prod κ) :=
        integral_mono (integrable_twoSampleIntegrand κ hf) (integrable_const 1) fun p => min_le_left _ _
    _ = 1 := by simp

theorem twoSample_pos (κ : Measure W) [IsProbabilityMeasure κ] {f : W → ℝ} (hf : Measurable f)
    (hnc : ¬ ∃ a : ℝ, f =ᵐ[κ] fun _ => a) : 0 < twoSample κ f := by
  refine lt_of_le_of_ne (twoSample_nonneg κ f) (fun h0 => hnc ?_)
  rw [twoSample_eq_prod κ hf] at h0
  have hint := integrable_twoSampleIntegrand κ hf
  have hnn : 0 ≤ᵐ[κ.prod κ] fun p : W × W => min 1 ((f p.1 - f p.2) ^ 2) :=
    Eventually.of_forall fun p => le_min zero_le_one (sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0.symm
  have hae : ∀ᵐ p ∂(κ.prod κ), f p.1 = f p.2 := by
    filter_upwards [hz] with p hp
    have hp' : min 1 ((f p.1 - f p.2) ^ 2) = 0 := by simpa using hp
    rcases min_eq_iff.1 hp' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 one_ne_zero
    · exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)
  have h2 := Measure.ae_ae_of_ae_prod hae
  obtain ⟨w₀, hw₀⟩ := h2.exists
  exact ⟨f w₀, hw₀.mono fun w' hw' => hw'.symm⟩

theorem twoSample_div_two_le_variance (κ : Measure W) [IsProbabilityMeasure κ] {f : W → ℝ}
    (hfm : Measurable f) (hf : MemLp f 2 κ) : twoSample κ f / 2 ≤ variance f κ := by
  set P := κ.prod κ with hPdef
  have hX : MemLp (fun p : W × W => f p.1) 2 P := hf.comp_measurePreserving measurePreserving_fst
  have hY0 : MemLp (fun p : W × W => f p.2) 2 P := hf.comp_measurePreserving measurePreserving_snd
  have hY : MemLp (fun p : W × W => -f p.2) 2 P := hY0.neg
  have hind : IndepFun (fun p : W × W => f p.1) (fun p : W × W => -f p.2) P :=
    indepFun_prod (μ := κ) (ν := κ) hfm hfm.neg
  have hvar := hind.variance_add hX hY
  have e1 : variance (fun p : W × W => f p.1) P = variance f κ := by
    have := variance_map (X := f) (μ := P) (Y := Prod.fst)
      (by rw [measurePreserving_fst.map_eq]; exact hf.aemeasurable) measurable_fst.aemeasurable
    rw [measurePreserving_fst.map_eq] at this
    exact this.symm
  have e2 : variance (fun p : W × W => -f p.2) P = variance f κ := by
    have := variance_map (X := f) (μ := P) (Y := Prod.snd)
      (by rw [measurePreserving_snd.map_eq]; exact hf.aemeasurable) measurable_snd.aemeasurable
    rw [measurePreserving_snd.map_eq] at this
    rw [variance_fun_neg]
    exact this.symm
  have m1 : ∫ p : W × W, f p.1 ∂P = ∫ w, f w ∂κ := by
    have := integral_map (μ := P) (φ := Prod.fst) measurable_fst.aemeasurable (f := f)
      (by rw [measurePreserving_fst.map_eq]; exact hf.aestronglyMeasurable)
    rw [measurePreserving_fst.map_eq] at this
    exact this.symm
  have m2 : ∫ p : W × W, f p.2 ∂P = ∫ w, f w ∂κ := by
    have := integral_map (μ := P) (φ := Prod.snd) measurable_snd.aemeasurable (f := f)
      (by rw [measurePreserving_snd.map_eq]; exact hf.aestronglyMeasurable)
    rw [measurePreserving_snd.map_eq] at this
    exact this.symm
  have hmean : ∫ p : W × W, ((fun p : W × W => f p.1) + (fun p : W × W => -f p.2)) p ∂P = 0 := by
    simp only [Pi.add_apply]
    rw [integral_add (hX.integrable one_le_two) (hY.integrable one_le_two), integral_neg, m1, m2]
    ring
  have hsq : variance ((fun p : W × W => f p.1) + (fun p : W × W => -f p.2)) P =
      ∫ p : W × W, (f p.1 - f p.2) ^ 2 ∂P := by
    rw [variance_of_integral_eq_zero (hX.add hY).aemeasurable hmean]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply]
    ring
  have hle : twoSample κ f ≤ ∫ p : W × W, (f p.1 - f p.2) ^ 2 ∂P := by
    rw [twoSample_eq_prod κ hfm]
    refine integral_mono (integrable_twoSampleIntegrand κ hfm) ?_ fun p => min_le_right _ _
    have := (hX.add hY).integrable_sq
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply]
    ring
  have h2 : 2 * variance f κ = ∫ p : W × W, (f p.1 - f p.2) ^ 2 ∂P := by
    rw [← hsq, hvar, e1, e2]
    ring
  linarith

theorem measurable_twoSample {C : Type*} [MeasurableSpace C] (κ : Kernel C W) [IsMarkovKernel κ] {f : W → ℝ}
    (hf : Measurable f) : Measurable fun c => twoSample (κ c) f := by
  have h : ∀ c, twoSample (κ c) f = ∫ p, min 1 ((f p.1 - f p.2) ^ 2) ∂((Kernel.prod κ κ) c) := fun c => by
    rw [Kernel.prod_apply]
    exact twoSample_eq_prod (κ c) hf
  have h' : (fun c => twoSample (κ c) f) = fun c => ∫ p, min 1 ((f p.1 - f p.2) ^ 2) ∂((Kernel.prod κ κ) c) :=
    funext h
  rw [h']
  exact ((measurable_twoSampleIntegrand hf).stronglyMeasurable.integral_kernel).measurable

end TwoSample

/-! ### A5: compactness -/

theorem exists_uniform_lower {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {T : Set X} (hT : IsCompact T) (b : X → ℝ) (hb : ContinuousOn b T) (hpos : ∀ x ∈ T, 0 < b x)
    (bL : ℝ → X → ℝ)
    (hdiag : ∀ (x : ℕ → X) (L : ℕ → ℝ) (x₀ : X), x₀ ∈ T → (∀ n, x n ∈ T) → Tendsto L atTop atTop →
      Tendsto x atTop (𝓝 x₀) → Tendsto (fun n => bL (L n) (x n)) atTop (𝓝 (b x₀))) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∀ x ∈ T, δ ≤ bL L x := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 0, fun L _ x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hT.exists_isMinOn hne hb
  refine ⟨b x₀ / 2, half_pos (hpos x₀ hx₀), ?_⟩
  by_contra hcon
  push Not at hcon
  choose L hL x hxT hlt using fun n : ℕ => hcon (n : ℝ)
  obtain ⟨a, haT, φ, hφ, hlim⟩ := hT.tendsto_subseq hxT
  have hLφ : Tendsto (fun n => L (φ n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    exact hL (φ n)
  have hT' := hdiag (fun n => x (φ n)) (fun n => L (φ n)) a haT (fun n => hxT _) hLφ hlim
  have hle : b a ≤ b x₀ / 2 := le_of_tendsto hT' (Eventually.of_forall fun n => (hlt (φ n)).le)
  have hge : b x₀ ≤ b a := isMinOn_iff.1 hmin a haT
  linarith [hpos x₀ hx₀]

/-! ### A6: conditional variance through a kernel version of the conditional law -/

section CondKernel

variable {Ω C W : Type*} [MeasurableSpace C] [MeasurableSpace W]

/-- `κ ∘ c` is a version of the conditional law of `w` given `𝒢` (ENNReal form of the circle identity). -/
def CondKernelId {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (c : Ω → C) (w : Ω → W) (κ : Kernel C W) : Prop :=
  ∀ G : Ω → ℝ≥0∞, Measurable[𝒢] G → ∀ T : W → ℝ≥0∞, Measurable T →
    ∫⁻ u, G u * T (w u) ∂μ = ∫⁻ u, G u * ∫⁻ v, T v ∂κ (c u) ∂μ

theorem ck_set_lintegral {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (h𝒢 : 𝒢 ≤ mΩ) {c : Ω → C} {w : Ω → W}
    {κ : Kernel C W} (hid : CondKernelId μ 𝒢 c w κ) {s : Set Ω} (hs : MeasurableSet[𝒢] s)
    {T : W → ℝ≥0∞} (hT : Measurable T) :
    ∫⁻ u in s, T (w u) ∂μ = ∫⁻ u in s, ∫⁻ v, T v ∂κ (c u) ∂μ := by
  have hs' : MeasurableSet s := h𝒢 s hs
  have hGm : Measurable[𝒢] (s.indicator (1 : Ω → ℝ≥0∞)) := by
    letI : MeasurableSpace Ω := 𝒢
    exact measurable_const.indicator hs
  have := hid _ hGm T hT
  calc ∫⁻ u in s, T (w u) ∂μ = ∫⁻ u, s.indicator (fun u => T (w u)) u ∂μ := (lintegral_indicator hs' _).symm
    _ = ∫⁻ u, s.indicator 1 u * T (w u) ∂μ := lintegral_congr fun u => by
        by_cases hu : u ∈ s <;> simp [hu]
    _ = ∫⁻ u, s.indicator 1 u * ∫⁻ v, T v ∂κ (c u) ∂μ := this
    _ = ∫⁻ u, s.indicator (fun u => ∫⁻ v, T v ∂κ (c u)) u ∂μ := lintegral_congr fun u => by
        by_cases hu : u ∈ s <;> simp [hu]
    _ = ∫⁻ u in s, ∫⁻ v, T v ∂κ (c u) ∂μ := lintegral_indicator hs' _

theorem ck_ae_integrable {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (h𝒢 : 𝒢 ≤ mΩ) {c : Ω → C}
    (hc : Measurable[𝒢] c) {w : Ω → W} {κ : Kernel C W} [IsMarkovKernel κ] (hid : CondKernelId μ 𝒢 c w κ)
    {H : W → ℝ} (hH : Measurable H) (hHint : Integrable (fun u => H (w u)) μ) :
    ∀ᵐ u ∂μ, Integrable H (κ (c u)) := by
  have h1 := hid (fun _ => 1) measurable_const (fun v => ‖H v‖ₑ) hH.enorm
  simp only [one_mul] at h1
  have hfin : ∫⁻ u, ‖H (w u)‖ₑ ∂μ ≠ ∞ := (hHint.2 : ∫⁻ u, ‖H (w u)‖ₑ ∂μ < ∞).ne
  rw [h1] at hfin
  have hcm : Measurable c := hc.mono h𝒢 le_rfl
  have hmeas : Measurable fun u => ∫⁻ v, ‖H v‖ₑ ∂κ (c u) := (hH.enorm.lintegral_kernel).comp hcm
  filter_upwards [ae_lt_top hmeas hfin] with u hu
  exact ⟨hH.aestronglyMeasurable, hu⟩

theorem ck_integral_integrable {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {c : Ω → C} (hc : Measurable[𝒢] c) {w : Ω → W} {κ : Kernel C W} [IsMarkovKernel κ]
    (hid : CondKernelId μ 𝒢 c w κ) {H : W → ℝ} (hH : Measurable H) (hHint : Integrable (fun u => H (w u)) μ) :
    Integrable (fun u => ∫ v, H v ∂κ (c u)) μ := by
  have hcm : Measurable c := hc.mono h𝒢 le_rfl
  have hae := ck_ae_integrable h𝒢 hc hid hH hHint
  have hnegm : Measurable (fun v => -H v) := hH.neg
  have hHn : Integrable (fun u => -H (w u)) μ := hHint.neg
  have hPm : Measurable fun u => ∫⁻ v, ENNReal.ofReal (H v) ∂κ (c u) :=
    (hH.ennreal_ofReal.lintegral_kernel).comp hcm
  have hNm : Measurable fun u => ∫⁻ v, ENNReal.ofReal (-H v) ∂κ (c u) :=
    (hnegm.ennreal_ofReal.lintegral_kernel).comp hcm
  have hP : ∫⁻ u, ∫⁻ v, ENNReal.ofReal (H v) ∂κ (c u) ∂μ ≠ ∞ := by
    have := ck_set_lintegral h𝒢 hid (MeasurableSet.univ : MeasurableSet[𝒢] Set.univ) (hH.ennreal_ofReal)
    simp only [Measure.restrict_univ] at this
    rw [← this]
    exact hHint.lintegral_lt_top.ne
  have hN : ∫⁻ u, ∫⁻ v, ENNReal.ofReal (-H v) ∂κ (c u) ∂μ ≠ ∞ := by
    have := ck_set_lintegral h𝒢 hid (MeasurableSet.univ : MeasurableSet[𝒢] Set.univ) (hnegm.ennreal_ofReal)
    simp only [Measure.restrict_univ] at this
    rw [← this]
    exact hHn.lintegral_lt_top.ne
  have hPi := integrable_toReal_of_lintegral_ne_top hPm.aemeasurable hP
  have hNi := integrable_toReal_of_lintegral_ne_top hNm.aemeasurable hN
  refine (hPi.sub hNi).congr ?_
  filter_upwards [hae] with u hu
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu).symm

theorem ck_setIntegral {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {c : Ω → C} (hc : Measurable[𝒢] c) {w : Ω → W} {κ : Kernel C W} [IsMarkovKernel κ]
    (hid : CondKernelId μ 𝒢 c w κ) {H : W → ℝ} (hH : Measurable H) (hHint : Integrable (fun u => H (w u)) μ)
    {s : Set Ω} (hs : MeasurableSet[𝒢] s) :
    ∫ u in s, ∫ v, H v ∂κ (c u) ∂μ = ∫ u in s, H (w u) ∂μ := by
  have hcm : Measurable c := hc.mono h𝒢 le_rfl
  have hs' : MeasurableSet s := h𝒢 s hs
  have hae := ck_ae_integrable h𝒢 hc hid hH hHint
  have hnegm : Measurable (fun v => -H v) := hH.neg
  have hHn : Integrable (fun u => -H (w u)) μ := hHint.neg
  have hPm : Measurable fun u => ∫⁻ v, ENNReal.ofReal (H v) ∂κ (c u) :=
    (hH.ennreal_ofReal.lintegral_kernel).comp hcm
  have hNm : Measurable fun u => ∫⁻ v, ENNReal.ofReal (-H v) ∂κ (c u) :=
    (hnegm.ennreal_ofReal.lintegral_kernel).comp hcm
  have e1 := ck_set_lintegral h𝒢 hid hs (hH.ennreal_ofReal)
  have e2 := ck_set_lintegral h𝒢 hid hs (hnegm.ennreal_ofReal)
  have hne1 : ∫⁻ u in s, ENNReal.ofReal (H (w u)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hHint.lintegral_lt_top.ne (setLIntegral_le_lintegral s _)
  have hne2 : ∫⁻ u in s, ENNReal.ofReal (-H (w u)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top hHn.lintegral_lt_top.ne (setLIntegral_le_lintegral s _)
  have hPne : ∫⁻ u in s, ∫⁻ v, ENNReal.ofReal (H v) ∂κ (c u) ∂μ ≠ ∞ := by rw [← e1]; exact hne1
  have hNne : ∫⁻ u in s, ∫⁻ v, ENNReal.ofReal (-H v) ∂κ (c u) ∂μ ≠ ∞ := by rw [← e2]; exact hne2
  have hPi := integrable_toReal_of_lintegral_ne_top (μ := μ.restrict s) hPm.aemeasurable hPne
  have hNi := integrable_toReal_of_lintegral_ne_top (μ := μ.restrict s) hNm.aemeasurable hNne
  have hPlt : ∀ᵐ u ∂(μ.restrict s), ∫⁻ v, ENNReal.ofReal (H v) ∂κ (c u) < ∞ := ae_lt_top hPm hPne
  have hNlt : ∀ᵐ u ∂(μ.restrict s), ∫⁻ v, ENNReal.ofReal (-H v) ∂κ (c u) < ∞ := ae_lt_top hNm hNne
  have hG : ∫ u in s, ∫ v, H v ∂κ (c u) ∂μ =
      ∫ u in s, ((∫⁻ v, ENNReal.ofReal (H v) ∂κ (c u)).toReal -
        (∫⁻ v, ENNReal.ofReal (-H v) ∂κ (c u)).toReal) ∂μ := by
    refine setIntegral_congr_ae hs' ?_
    filter_upwards [hae] with u hu _
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hu
  rw [hG, integral_sub hPi hNi, integral_toReal hPm.aemeasurable hPlt, integral_toReal hNm.aemeasurable hNlt,
    ← e1, ← e2]
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (μ := μ.restrict s) hHint.integrableOn).symm

theorem ck_condExp {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {c : Ω → C} (hc : Measurable[𝒢] c) {w : Ω → W} {κ : Kernel C W} [IsMarkovKernel κ]
    (hid : CondKernelId μ 𝒢 c w κ) {H : W → ℝ} (hH : Measurable H) (hHint : Integrable (fun u => H (w u)) μ) :
    (fun u => ∫ v, H v ∂κ (c u)) =ᵐ[μ] μ[fun u => H (w u) | 𝒢] := by
  have hGm : StronglyMeasurable[𝒢] (fun u => ∫ v, H v ∂κ (c u)) := by
    letI : MeasurableSpace Ω := 𝒢
    exact (hH.stronglyMeasurable.integral_kernel).comp_measurable hc
  have hGi := ck_integral_integrable h𝒢 hc hid hH hHint
  exact ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hHint (fun s _ _ => hGi.integrableOn)
    (fun s hs _ => ck_setIntegral h𝒢 hc hid hH hHint hs) hGm.aestronglyMeasurable

theorem variance_ge_integral_kernel_variance
    (𝒢 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    (c : Ω → C) (hc : Measurable[𝒢] c) (w : Ω → W)
    (κ : Kernel C W) [IsMarkovKernel κ] (hid : CondKernelId μ 𝒢 c w κ)
    (F : W → ℝ) (hF : Measurable F) (C₀ : Ω → ℝ) (hC₀ : Measurable[𝒢] C₀)
    (hFw : MemLp (fun u => F (w u)) 2 μ) (hX : MemLp (fun u => C₀ u + F (w u)) 2 μ) :
    Integrable (fun u => variance F (κ (c u))) μ ∧
      ∫ u, variance F (κ (c u)) ∂μ ≤ variance (fun u => C₀ u + F (w u)) μ := by
  have hC₀L2 : MemLp C₀ 2 μ := by
    have h := hX.sub hFw
    refine h.ae_eq (Eventually.of_forall fun u => ?_)
    simp
  have hC₀i : Integrable C₀ μ := hC₀L2.integrable one_le_two
  have hFi : Integrable (fun u => F (w u)) μ := hFw.integrable one_le_two
  have hC₀sm : StronglyMeasurable[𝒢] C₀ := by
    letI : MeasurableSpace Ω := 𝒢
    exact hC₀.stronglyMeasurable
  -- kernel versions
  have hFce := ck_condExp h𝒢 hc hid hF hFi
  have hF2 : Integrable (fun u => (fun v => F v ^ 2) (w u)) μ := hFw.integrable_sq
  have hF2ce := ck_condExp h𝒢 hc hid (hF.pow_const 2) hF2
  have hL2ker : ∀ᵐ u ∂μ, MemLp F 2 (κ (c u)) := by
    filter_upwards [ck_ae_integrable h𝒢 hc hid (hF.pow_const 2) hF2] with u hu
    exact (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 hu
  -- conditional expectation of X
  have hce : μ[fun u => C₀ u + F (w u) | 𝒢] =ᵐ[μ] fun u => C₀ u + (μ[fun u => F (w u) | 𝒢]) u := by
    have h1 := condExp_add (m := 𝒢) hC₀i hFi
    have h2 : μ[C₀ | 𝒢] = C₀ := condExp_of_stronglyMeasurable h𝒢 hC₀sm hC₀i
    filter_upwards [h1] with u hu
    simp only [Pi.add_apply] at hu
    rw [h2] at hu
    exact hu
  have hvarX : Var[fun u => C₀ u + F (w u); μ | 𝒢] =ᵐ[μ] Var[fun u => F (w u); μ | 𝒢] := by
    unfold condVar
    refine condExp_congr_ae ?_
    filter_upwards [hce] with u hu
    simp only [Pi.pow_apply, Pi.sub_apply]
    rw [hu]
    ring
  have hvarFw := condVar_ae_eq_condExp_sq_sub_sq_condExp h𝒢 hFw
  have hmain : (fun u => variance F (κ (c u))) =ᵐ[μ] Var[fun u => C₀ u + F (w u); μ | 𝒢] := by
    refine Filter.EventuallyEq.trans ?_ hvarX.symm
    filter_upwards [hFce, hF2ce, hvarFw, hL2ker] with u h1 h2 h3 h4
    have e := variance_eq_sub h4
    simp only [Pi.pow_apply] at e
    have h1' : ∫ v, F v ∂κ (c u) = (μ[fun u => F (w u) | 𝒢]) u := h1
    have h2' : ∫ v, F v ^ 2 ∂κ (c u) = (μ[fun u => F (w u) ^ 2 | 𝒢]) u := h2
    show variance F (κ (c u)) = _
    rw [e, h3, h1', h2']
    simp only [Pi.sub_apply, Pi.pow_apply]
    rfl
  have hint : Integrable (fun u => variance F (κ (c u))) μ :=
    (integrable_condVar (m := 𝒢) (X := fun u => C₀ u + F (w u)) (μ := μ)).congr hmain.symm
  refine ⟨hint, ?_⟩
  have htot := integral_condVar_add_variance_condExp h𝒢 hX
  have hnn := variance_nonneg (μ[fun u => C₀ u + F (w u) | 𝒢]) μ
  rw [integral_congr_ae hmain]
  linarith

end CondKernel

/-! ### A9: the multi-cell lower bound -/

section MultiCell

variable {Ω : Type*}

theorem variance_ge_half_sum_twoSample
    (𝒢 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {C W : Type*} [MeasurableSpace C] [MeasurableSpace W]
    (c : Ω → C) (hc : Measurable[𝒢] c) (w : Ω → W) (hw : Measurable w)
    (κ : Kernel C W) [IsMarkovKernel κ] (hid : CondKernelId μ 𝒢 c w κ)
    {ι : Type*} [Fintype ι] {Ci : ι → Type*} [∀ i, MeasurableSpace (Ci i)]
    {Wi : ι → Type*} [∀ i, MeasurableSpace (Wi i)]
    (ci : ∀ i, Ω → Ci i) (hci : ∀ i, Measurable (ci i))
    (κi : ∀ i, Kernel (Ci i) (Wi i)) [∀ i, IsMarkovKernel (κi i)]
    (τ : W → ∀ i, Wi i) (hτ : Measurable τ)
    (hprod : ∀ᵐ u ∂μ, (κ (c u)).map τ = Measure.pi (fun i => κi i (ci i u)))
    (Y : ∀ i, Wi i → ℝ) (hY : ∀ i, Measurable (Y i))
    (hYL2 : ∀ i, MemLp (fun u => Y i (τ (w u) i)) 2 μ)
    (C₀ : Ω → ℝ) (hC₀ : Measurable[𝒢] C₀)
    (hX : MemLp (fun u => C₀ u + ∑ i, Y i (τ (w u) i)) 2 μ) :
    (1 / 2) * ∑ i, ∫ u, twoSample (κi i (ci i u)) (Y i) ∂μ ≤
      variance (fun u => C₀ u + ∑ i, Y i (τ (w u) i)) μ := by
  classical
  set F : W → ℝ := fun v => ∑ i, Y i (τ v i) with hFdef
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ => (hY i).comp ((measurable_pi_apply i).comp hτ)
  have hFw : MemLp (fun u => F (w u)) 2 μ := memLp_finsetSum Finset.univ fun i _ => hYL2 i
  obtain ⟨hint, hle⟩ := variance_ge_integral_kernel_variance 𝒢 μ h𝒢 c hc w κ hid F hFm C₀ hC₀ hFw hX
  -- fibrewise L² of the cell observables
  have hcell : ∀ i, ∀ᵐ u ∂μ, MemLp (Y i) 2 (κi i (ci i u)) := by
    intro i
    have hHm : Measurable fun v : W => (Y i (τ v i)) ^ 2 :=
      ((hY i).comp ((measurable_pi_apply i).comp hτ)).pow_const 2
    have hHint : Integrable (fun u => (fun v : W => (Y i (τ v i)) ^ 2) (w u)) μ := (hYL2 i).integrable_sq
    filter_upwards [ck_ae_integrable h𝒢 hc hid hHm hHint, hprod] with u hu hpu
    have hg : Measurable fun x : (∀ j, Wi j) => (Y i (x i)) ^ 2 :=
      ((hY i).comp (measurable_pi_apply i)).pow_const 2
    have h1 : Integrable (fun x : (∀ j, Wi j) => (Y i (x i)) ^ 2) ((κ (c u)).map τ) :=
      (integrable_map_measure hg.aestronglyMeasurable hτ.aemeasurable).2 hu
    rw [hpu] at h1
    have hg' : Measurable fun y : Wi i => (Y i y) ^ 2 := (hY i).pow_const 2
    have h2 : Integrable (fun y : Wi i => (Y i y) ^ 2)
        ((Measure.pi (fun j => κi j (ci j u))).map (Function.eval i)) :=
      (integrable_map_measure hg'.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).2 h1
    rw [(measurePreserving_eval (fun j => κi j (ci j u)) i).map_eq] at h2
    exact (memLp_two_iff_integrable_sq (hY i).aestronglyMeasurable).2 h2
  have hvar : ∀ᵐ u ∂μ, variance F (κ (c u)) = ∑ i, variance (Y i) (κi i (ci i u)) := by
    filter_upwards [hprod, ae_all_iff.2 hcell] with u hpu hL
    set G : (∀ j, Wi j) → ℝ := fun x => ∑ i, Y i (x i) with hGdef
    have hGm : Measurable G := Finset.measurable_sum _ fun i _ => (hY i).comp (measurable_pi_apply i)
    have hv := variance_map (X := G) (μ := κ (c u)) (Y := τ) (by rw [hpu]; exact hGm.aemeasurable)
      hτ.aemeasurable
    rw [hpu] at hv
    have hGsum : G = ∑ i, fun ω : (∀ j, Wi j) => Y i (ω i) := by
      funext x
      simp [hGdef, Finset.sum_apply]
    have hs := variance_sum_pi (μ := fun j => κi j (ci j u)) (X := Y) hL
    rw [← hGsum] at hs
    exact hv.symm.trans hs
  -- bounded two-sample integrands
  have hTm : ∀ i, Measurable fun u => twoSample (κi i (ci i u)) (Y i) := fun i =>
    (measurable_twoSample (κi i) (hY i)).comp (hci i)
  have hTi : ∀ i, Integrable (fun u => twoSample (κi i (ci i u)) (Y i)) μ := fun i =>
    Integrable.of_bound (hTm i).aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (twoSample_nonneg _ _)]
      exact twoSample_le_one _ (hY i))
  have hbound : ∀ᵐ u ∂μ, ∑ i, twoSample (κi i (ci i u)) (Y i) / 2 ≤ variance F (κ (c u)) := by
    filter_upwards [hvar, ae_all_iff.2 hcell] with u hu hL
    rw [hu]
    exact Finset.sum_le_sum fun i _ => twoSample_div_two_le_variance _ (hY i) (hL i)
  have e : ∫ u, ∑ i, twoSample (κi i (ci i u)) (Y i) / 2 ∂μ =
      (1 / 2) * ∑ i, ∫ u, twoSample (κi i (ci i u)) (Y i) ∂μ := by
    rw [integral_finsetSum _ (fun i _ => (hTi i).div_const 2), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_div]
    ring
  calc (1 / 2) * ∑ i, ∫ u, twoSample (κi i (ci i u)) (Y i) ∂μ
      = ∫ u, ∑ i, twoSample (κi i (ci i u)) (Y i) / 2 ∂μ := e.symm
    _ ≤ ∫ u, variance F (κ (c u)) ∂μ :=
        integral_mono_ae (integrable_finsetSum _ fun i _ => (hTi i).div_const 2) hint hbound
    _ ≤ _ := hle

end MultiCell

end NlsGge.Pressure.S7



-- ===== S10A_new.lean =====

/-!
(N1) `not_ae_const_of_poly_ae`: the polynomial identity is required only for a.e. starting field.
(N2) `variance_ge_half_sum_twoSample_dep`: A9 with cell observables `Y i : Ci i → Wi i → ℝ` that also depend on the
conditioning data `ci i u` (a `𝒢`-measurable function); proved by the pair trick `Wi' i = Ci i × Wi i`. -/

namespace NlsGge.Pressure.S10

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open NlsGge.Pressure.S7

/-! ### N1 -/

theorem not_ae_const_of_poly_ae {E : Type*} [MeasurableSpace E] (γ : Measure E) [IsProbabilityMeasure γ]
    (f : E → ℝ) (s : ℚ → E → E) (hs : ∀ r : ℚ, Measure.QuasiMeasurePreserving (s r) γ γ)
    (hp : ∀ᵐ w ∂γ, ∃ p : Polynomial ℝ, 0 < p.natDegree ∧ ∀ r : ℚ, f (s r w) = p.eval (r : ℝ)) :
    ¬ ∃ a : ℝ, f =ᵐ[γ] fun _ => a := by
  rintro ⟨a, ha⟩
  have h1 : ∀ r : ℚ, ∀ᵐ w ∂γ, f (s r w) = a := fun r => (hs r).ae (p := fun x => f x = a) ha
  have h2 : ∀ᵐ w ∂γ, ∀ r : ℚ, f (s r w) = a := ae_all_iff.2 h1
  obtain ⟨w, hw, hpw0⟩ := (h2.and hp).exists
  obtain ⟨p, hpd, hpw⟩ := hpw0
  have hzero : p - Polynomial.C a = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Rat.cast_injective (α := ℝ)))
    rintro _ ⟨r, rfl⟩
    simp [Polynomial.IsRoot, ← hpw r, hw r]
  have hC : p = Polynomial.C a := sub_eq_zero.1 hzero
  rw [hC, Polynomial.natDegree_C] at hpd
  exact lt_irrefl _ hpd

/-! ### N2: joint (collar-dependent) kernel identity -/

section Joint

variable {Ω C W : Type*}

/-- The version of the conditional-law identity for observables depending jointly on `(c u, w u)`, on `𝒢`-sets. -/
theorem condKernelId_sets_joint {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [MeasurableSpace C]
    [MeasurableSpace W] {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ) {c : Ω → C} (hc : Measurable[𝒢] c)
    {w : Ω → W} (hw : Measurable w) {κ : Kernel C W} [IsMarkovKernel κ] (hid : CondKernelId μ 𝒢 c w κ)
    {s : Set Ω} (hs : MeasurableSet[𝒢] s) {T : C × W → ℝ≥0∞} (hT : Measurable T) :
    ∫⁻ u in s, T (c u, w u) ∂μ = ∫⁻ u in s, ∫⁻ v, T (c u, v) ∂κ (c u) ∂μ := by
  have hs' : MeasurableSet s := h𝒢 s hs
  have hcm : Measurable c := hc.mono h𝒢 le_rfl
  have hcw : Measurable fun u => (c u, w u) := hcm.prodMk hw
  have hrect : ∀ {A : Set C} {B : Set W}, MeasurableSet A → MeasurableSet B →
      ((μ.restrict s).map fun u => (c u, w u)) (A ×ˢ B) = ((μ.restrict s).map c ⊗ₘ κ) (A ×ˢ B) := by
    intro A B hA hB
    have hS : MeasurableSet[𝒢] (c ⁻¹' A ∩ s) := (hc hA).inter hs
    have hS' : MeasurableSet (c ⁻¹' A ∩ s) := h𝒢 _ hS
    have key := ck_set_lintegral h𝒢 hid hS (T := B.indicator 1) (measurable_one.indicator hB)
    have eL : ∫⁻ u in c ⁻¹' A ∩ s, B.indicator (1 : W → ℝ≥0∞) (w u) ∂μ = μ (c ⁻¹' A ∩ s ∩ w ⁻¹' B) := by
      have : (fun u => B.indicator (1 : W → ℝ≥0∞) (w u)) = (w ⁻¹' B).indicator 1 := by
        funext u; by_cases h : w u ∈ B <;> simp [Set.indicator, h]
      rw [this, lintegral_indicator_one (hw hB), Measure.restrict_apply (hw hB), Set.inter_comm]
    have eR : ∫⁻ u in c ⁻¹' A ∩ s, ∫⁻ v, B.indicator (1 : W → ℝ≥0∞) v ∂κ (c u) ∂μ =
        ∫⁻ u in c ⁻¹' A ∩ s, κ (c u) B ∂μ :=
      lintegral_congr fun u => lintegral_indicator_one hB
    rw [eL, eR] at key
    rw [Measure.map_apply hcw (hA.prod hB), Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (κ.measurable_coe hB) hcm, Measure.restrict_apply (hcw (hA.prod hB))]
    rw [Measure.restrict_restrict (hcm hA)]
    have e1 : ((fun u => (c u, w u)) ⁻¹' (A ×ˢ B)) ∩ s = c ⁻¹' A ∩ s ∩ w ⁻¹' B := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
    rw [e1, key]
  have h1 : (μ.restrict s).map (fun u => (c u, w u)) = ((μ.restrict s).map c) ⊗ₘ κ := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hrect hA hB
    · have := hrect (A := Set.univ) (B := Set.univ) MeasurableSet.univ MeasurableSet.univ
      rwa [Set.univ_prod_univ] at this
  calc ∫⁻ u in s, T (c u, w u) ∂μ = ∫⁻ x, T x ∂((μ.restrict s).map fun u => (c u, w u)) :=
        (lintegral_map hT hcw).symm
    _ = ∫⁻ x, T x ∂(((μ.restrict s).map c) ⊗ₘ κ) := by rw [h1]
    _ = ∫⁻ a, ∫⁻ v, T (a, v) ∂κ a ∂((μ.restrict s).map c) := Measure.lintegral_compProd hT
    _ = ∫⁻ u in s, ∫⁻ v, T (c u, v) ∂κ (c u) ∂μ :=
        lintegral_map (hT.lintegral_kernel_prod_right') hcm

/-- Conditional-law identity from its restriction to `𝒢`-sets (monotone class in `G`). -/
theorem condKernelId_of_sets {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [MeasurableSpace C]
    [MeasurableSpace W] {μ : Measure Ω} (h𝒢 : 𝒢 ≤ mΩ) {c : Ω → C} (hc : Measurable[𝒢] c) {w : Ω → W}
    (hw : Measurable w) {κ : Kernel C W} [IsMarkovKernel κ]
    (hsets : ∀ s : Set Ω, MeasurableSet[𝒢] s → ∀ T : W → ℝ≥0∞, Measurable T →
      ∫⁻ u in s, T (w u) ∂μ = ∫⁻ u in s, ∫⁻ v, T v ∂κ (c u) ∂μ) :
    CondKernelId μ 𝒢 c w κ := by
  intro G hG T hT
  have hTw : Measurable fun u => T (w u) := hT.comp hw
  have hTk : Measurable fun u => ∫⁻ v, T v ∂κ (c u) := (hT.lintegral_kernel).comp (hc.mono h𝒢 le_rfl)
  refine @Measurable.ennreal_induction Ω 𝒢
    (fun G => ∫⁻ u, G u * T (w u) ∂μ = ∫⁻ u, G u * ∫⁻ v, T v ∂κ (c u) ∂μ) ?_ ?_ ?_ G hG
  · intro a s hs
    have hs' : MeasurableSet s := h𝒢 s hs
    have e1 : (fun u => s.indicator (fun _ => a) u * T (w u)) = fun u => a * s.indicator (fun u => T (w u)) u := by
      funext u; by_cases h : u ∈ s <;> simp [h]
    have e2 : (fun u => s.indicator (fun _ => a) u * ∫⁻ v, T v ∂κ (c u)) =
        fun u => a * s.indicator (fun u => ∫⁻ v, T v ∂κ (c u)) u := by
      funext u; by_cases h : u ∈ s <;> simp [h]
    rw [e1, e2, lintegral_const_mul a (hTw.indicator hs'), lintegral_const_mul a (hTk.indicator hs'),
      lintegral_indicator hs', lintegral_indicator hs', hsets s hs T hT]
  · intro f g _ hf hg hPf hPg
    have hf' : Measurable f := hf.mono h𝒢 le_rfl
    have hg' : Measurable g := hg.mono h𝒢 le_rfl
    simp only [Pi.add_apply, add_mul]
    have hm1 : Measurable fun u => f u * T (w u) := hf'.mul hTw
    have hm2 : Measurable fun u => f u * ∫⁻ v, T v ∂κ (c u) := hf'.mul hTk
    rw [lintegral_add_left hm1, lintegral_add_left hm2, hPf, hPg]
  · intro f hfm hmono hP
    have hfm' : ∀ n, Measurable (f n) := fun n => (hfm n).mono h𝒢 le_rfl
    simp only [ENNReal.iSup_mul]
    have hm1 : ∀ n, Measurable fun u => f n u * T (w u) := fun n => (hfm' n).mul hTw
    have hm2 : ∀ n, Measurable fun u => f n u * ∫⁻ v, T v ∂κ (c u) := fun n => (hfm' n).mul hTk
    rw [lintegral_iSup hm1 (fun m n hmn u => mul_le_mul_left (hmono hmn u) _),
      lintegral_iSup hm2 (fun m n hmn u => mul_le_mul_left (hmono hmn u) _)]
    exact iSup_congr hP

/-- The kernel `a ↦ δ_{f a} ⊗ κ a`. -/
def pairK {A E V : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace V] (f : A → E)
    (hf : Measurable f) (κ : Kernel A V) : Kernel A (E × V) :=
  Kernel.deterministic f hf ×ₖ κ

theorem pairK_apply {A E V : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace V] (f : A → E)
    (hf : Measurable f) (κ : Kernel A V) [IsMarkovKernel κ] (a : A) :
    pairK f hf κ a = (κ a).map (Prod.mk (f a)) := by
  simp [pairK, Kernel.prod_apply, Kernel.deterministic_apply, Measure.dirac_prod]

instance pairK_markov {A E V : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace V] (f : A → E)
    (hf : Measurable f) (κ : Kernel A V) [IsMarkovKernel κ] : IsMarkovKernel (pairK f hf κ) := by
  unfold pairK; infer_instance

theorem pairK_lintegral {A E V : Type*} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace V] (f : A → E)
    (hf : Measurable f) (κ : Kernel A V) [IsMarkovKernel κ] (a : A) {T : E × V → ℝ≥0∞} (hT : Measurable T) :
    ∫⁻ x, T x ∂pairK f hf κ a = ∫⁻ v, T (f a, v) ∂κ a := by
  rw [pairK_apply, lintegral_map hT measurable_prodMk_left]

/-- Pair trick: the conditional-law identity with the `𝒢`-measurable datum `e` carried along. -/
theorem condKernelId_pair {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} [MeasurableSpace C]
    [MeasurableSpace W] {μ : Measure Ω} [IsFiniteMeasure μ] (h𝒢 : 𝒢 ≤ mΩ) {c : Ω → C} (hc : Measurable[𝒢] c)
    {w : Ω → W} (hw : Measurable w) {κ : Kernel C W} [IsMarkovKernel κ] (hid : CondKernelId μ 𝒢 c w κ)
    {E : Type*} [MeasurableSpace E] (e : Ω → E) (he : Measurable[𝒢] e) :
    CondKernelId μ 𝒢 (fun u => (e u, c u)) (fun u => (e u, w u))
      (pairK (Prod.fst : E × C → E) measurable_fst (Kernel.comap κ Prod.snd measurable_snd)) := by
  have hc' : Measurable[𝒢] (fun u => (e u, c u)) := by
    letI : MeasurableSpace Ω := 𝒢
    exact he.prodMk hc
  have hw' : Measurable (fun u => (e u, w u)) := (he.mono h𝒢 le_rfl).prodMk hw
  have hid' : CondKernelId μ 𝒢 (fun u => (e u, c u)) w (Kernel.comap κ Prod.snd measurable_snd) := by
    intro G hG T hT
    simpa [Kernel.comap_apply] using hid G hG T hT
  refine condKernelId_of_sets h𝒢 hc' hw' fun s hs T hT => ?_
  have hT' : Measurable (fun x : (E × C) × W => T (x.1.1, x.2)) :=
    hT.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have := condKernelId_sets_joint h𝒢 hc' hw hid' hs hT'
  simp only [Kernel.comap_apply] at this
  rw [this]
  refine lintegral_congr fun u => ?_
  rw [pairK_lintegral _ _ _ _ hT]
  simp [Kernel.comap_apply]

end Joint

/-! ### N2: the two-sample quantity for pair kernels -/

theorem twoSample_map_mk {A Wd : Type*} [MeasurableSpace A] [MeasurableSpace Wd] (κ : Measure Wd)
    [IsProbabilityMeasure κ] (a : A) (g : A × Wd → ℝ) (hg : Measurable g) :
    twoSample (κ.map (Prod.mk a)) g = twoSample κ (fun v => g (a, v)) := by
  have hΦ : Measurable (fun p : (A × Wd) × (A × Wd) => min 1 ((g p.1 - g p.2) ^ 2)) :=
    measurable_twoSampleIntegrand hg
  unfold twoSample
  have step1 : ∀ x : A × Wd, ∫ x', min 1 ((g x - g x') ^ 2) ∂(κ.map (Prod.mk a)) =
      ∫ v', min 1 ((g x - g (a, v')) ^ 2) ∂κ := fun x => by
    refine integral_map measurable_prodMk_left.aemeasurable ?_
    exact (measurable_const.min (((measurable_const.sub hg).pow_const 2))).aestronglyMeasurable
  simp_rw [step1]
  have hF : Measurable (fun x : A × Wd => ∫ v', min 1 ((g x - g (a, v')) ^ 2) ∂κ) := by
    have hΨ : Measurable (fun p : (A × Wd) × Wd => min 1 ((g p.1 - g (a, p.2)) ^ 2)) :=
      measurable_const.min (((hg.comp measurable_fst).sub (hg.comp (measurable_prodMk_left.comp measurable_snd))).pow_const 2)
    exact (hΨ.stronglyMeasurable.integral_prod_right' (ν := κ)).measurable
  exact integral_map measurable_prodMk_left.aemeasurable hF.aestronglyMeasurable

/-! ### N2: A9 with collar-dependent cell observables -/

section MultiCellDep

variable {Ω : Type*}

theorem variance_ge_half_sum_twoSample_dep
    (𝒢 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    {C W : Type*} [MeasurableSpace C] [MeasurableSpace W]
    (c : Ω → C) (hc : Measurable[𝒢] c) (w : Ω → W) (hw : Measurable w)
    (κ : Kernel C W) [IsMarkovKernel κ] (hid : CondKernelId μ 𝒢 c w κ)
    {ι : Type*} [Fintype ι] {Ci : ι → Type*} [∀ i, MeasurableSpace (Ci i)]
    {Wi : ι → Type*} [∀ i, MeasurableSpace (Wi i)]
    (ci : ∀ i, Ω → Ci i) (hci : ∀ i, Measurable[𝒢] (ci i))
    (κi : ∀ i, Kernel (Ci i) (Wi i)) [∀ i, IsMarkovKernel (κi i)]
    (τ : W → ∀ i, Wi i) (hτ : Measurable τ)
    (hprod : ∀ᵐ u ∂μ, (κ (c u)).map τ = Measure.pi (fun i => κi i (ci i u)))
    (Y : ∀ i, Ci i → Wi i → ℝ) (hY : ∀ i, Measurable (Function.uncurry (Y i)))
    (hYL2 : ∀ i, MemLp (fun u => Y i (ci i u) (τ (w u) i)) 2 μ)
    (C₀ : Ω → ℝ) (hC₀ : Measurable[𝒢] C₀)
    (hX : MemLp (fun u => C₀ u + ∑ i, Y i (ci i u) (τ (w u) i)) 2 μ) :
    (1 / 2) * ∑ i, ∫ u, twoSample (κi i (ci i u)) (Y i (ci i u)) ∂μ ≤
      variance (fun u => C₀ u + ∑ i, Y i (ci i u) (τ (w u) i)) μ := by
  classical
  set e : Ω → (∀ i, Ci i) := fun u i => ci i u with hedef
  have he : Measurable[𝒢] e := by
    letI : MeasurableSpace Ω := 𝒢
    exact measurable_pi_iff.2 hci
  have hem : Measurable e := he.mono h𝒢 le_rfl
  have hc' : Measurable[𝒢] (fun u => (e u, c u)) := by
    letI : MeasurableSpace Ω := 𝒢
    exact he.prodMk hc
  have hw' : Measurable (fun u => (e u, w u)) := hem.prodMk hw
  have hid' := condKernelId_pair h𝒢 hc hw hid e he
  have hτ' : Measurable (fun x : (∀ i, Ci i) × W => fun i => (x.1 i, τ x.2 i)) :=
    measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp (hτ.comp measurable_snd))
  have hprod' : ∀ᵐ u ∂μ, ((pairK (Prod.fst : (∀ i, Ci i) × C → (∀ i, Ci i)) measurable_fst
        (Kernel.comap κ Prod.snd measurable_snd)) (e u, c u)).map (fun x i => (x.1 i, τ x.2 i)) =
      Measure.pi (fun i => pairK (id : Ci i → Ci i) measurable_id (κi i) (ci i u)) := by
    filter_upwards [hprod] with u hu
    have h1 : (pairK (Prod.fst : (∀ i, Ci i) × C → (∀ i, Ci i)) measurable_fst
        (Kernel.comap κ Prod.snd measurable_snd)) (e u, c u) = (κ (c u)).map (Prod.mk (e u)) := by
      rw [pairK_apply]; simp [Kernel.comap_apply]
    have hmk : Measurable (Prod.mk (e u) : W → (∀ i, Ci i) × W) := measurable_prodMk_left
    have hmy : Measurable (fun y : (∀ i, Wi i) => fun i => (ci i u, y i)) :=
      measurable_pi_iff.2 fun i => measurable_const.prodMk (measurable_pi_apply i)
    rw [h1, Measure.map_map hτ' hmk]
    have h2 : ((fun x : (∀ i, Ci i) × W => fun i => (x.1 i, τ x.2 i)) ∘ Prod.mk (e u)) =
        (fun y : (∀ i, Wi i) => fun i => (ci i u, y i)) ∘ τ := by
      funext w i; rfl
    rw [h2, ← Measure.map_map hmy hτ, hu]
    have := Measure.pi_map_pi (μ := fun i => κi i (ci i u)) (f := fun i => Prod.mk (ci i u))
      (fun i => measurable_prodMk_left.aemeasurable)
    refine Eq.trans this ?_
    congr 1
    funext i
    rw [pairK_apply]
    rfl
  have hmain := variance_ge_half_sum_twoSample 𝒢 μ h𝒢 (fun u => (e u, c u)) hc' (fun u => (e u, w u)) hw'
    (pairK (Prod.fst : (∀ i, Ci i) × C → (∀ i, Ci i)) measurable_fst (Kernel.comap κ Prod.snd measurable_snd))
    hid' (Ci := Ci) (Wi := fun i => Ci i × Wi i) ci (fun i => (hci i).mono h𝒢 le_rfl)
    (fun i => pairK (id : Ci i → Ci i) measurable_id (κi i)) (fun x i => (x.1 i, τ x.2 i)) hτ' hprod'
    (fun i => Function.uncurry (Y i)) hY hYL2 C₀ hC₀ hX
  have heq : ∀ i u, twoSample (pairK (id : Ci i → Ci i) measurable_id (κi i) (ci i u))
      (Function.uncurry (Y i)) = twoSample (κi i (ci i u)) (Y i (ci i u)) := fun i u => by
    rw [pairK_apply]
    exact twoSample_map_mk (κi i (ci i u)) (ci i u) _ (hY i)
  simp only [heq] at hmain
  exact hmain

end MultiCellDep

end NlsGge.Pressure.S10



-- ===== S10B_body.lean =====

/-!
(G1) a compactly supported smooth field with a Gevrey derivative bound of order `σ`, `2σ < p`, has finite intrinsic
     Cameron--Martin energy (source 06:21-27: Fourier decay of Gevrey functions vs precision growth, in the equivalent
     derivative-series form: `|sc_j| ∫|f^{(j)}|² ≲ D^j ((2j)!)^σ/(j!)^p`, summable by `summable_factorialDerivativeMajorant`);
(G2) `translate_equiv_obs`: for an observable `Obs` of the sample of the periodic Gaussian that is covariant under the
     Cameron--Martin shift by `x₀` (finite energy), the law of `Obs` is equivalent to its translate
     (copy of the argument of C3 `cm_window_translate`, with the window restriction replaced by a general `Obs`);
(G3) `gaussianCollarKernel_translate_equiv`: full-interior quasi-invariance of `q_A(c,·)` under `w ↦ w + f|int` for a.e. collar. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.S10B

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.Specification NlsGge.Specification.SonnetBR3

/-! ### G1 -/

theorem iteratedDeriv_ofReal_fun {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (j : ℕ) :
    iteratedDeriv j (fun x => (g x : ℂ)) = fun x => ((iteratedDeriv j g x : ℝ) : ℂ) := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    have h1 := contDiff_infty_iff_deriv.1 hg
    have hd : deriv (fun x => (g x : ℂ)) = fun x => ((deriv g x : ℝ) : ℂ) := by
      funext x
      exact ((h1.1 x).hasDerivAt.ofReal_comp).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hd]
    exact ih h1.2

theorem gevrey_intrinsicEnergy_lt_top {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    {σ : ℝ} (hσ : 0 ≤ σ) (hgap : 2 * σ < p) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {T a : ℝ} (hT : 0 < T) (hsupp : tsupport f ⊆ Set.Ioo a (a + T)) (M C : ℝ) (hM : 0 ≤ M) (hC : 0 < C)
    (hbd : ∀ (j : ℕ) (x : ℝ), ‖iteratedDeriv j f x‖ ≤ M * C ^ j * ((j.factorial : ℝ) ^ σ)) :
    intrinsicEnergy (evenSeries sc) (hsc.evenSeries_pos hp) T f < ⊤ := by
  obtain ⟨B, η, hB, hη, hbound, -, -⟩ := id hsc
  set q : ℕ → ℝ := fun j => ∫ x : ℝ, ‖iteratedDeriv j f x‖ ^ 2 with hqdef
  have hmom : ∀ j : ℕ, HasSum (fun n : ℤ => freq T n ^ (2 * j) * ‖cellFourierCoeff T f n‖ ^ 2) (q j) :=
    fun j => cellFourierCoeff_moment hT hf hc hsupp j
  have hq0 : ∀ j, 0 ≤ q j := fun j => integral_nonneg fun x => by positivity
  have hq : ∀ j : ℕ, q j ≤ (M * C ^ j * ((j.factorial : ℝ) ^ σ)) ^ 2 * T := by
    intro j
    have hsub : ∀ x : ℝ, ‖iteratedDeriv j f x‖ ^ 2 ≤
        (Set.Ioo a (a + T)).indicator (fun _ => (M * C ^ j * ((j.factorial : ℝ) ^ σ)) ^ 2) x := by
      intro x
      by_cases hx : x ∈ Set.Ioo a (a + T)
      · rw [Set.indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbd j x) 2
      · rw [Set.indicator_of_notMem hx]
        have h0 : iteratedDeriv j f x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp (tsupport_iteratedDeriv_subset f j h)))
        simp [h0]
    have hint : Integrable ((Set.Ioo a (a + T)).indicator
        (fun _ => (M * C ^ j * ((j.factorial : ℝ) ^ σ)) ^ 2)) := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact integrableOn_const (by simp)
    calc q j ≤ ∫ x, (Set.Ioo a (a + T)).indicator (fun _ => (M * C ^ j * ((j.factorial : ℝ) ^ σ)) ^ 2) x :=
          integral_mono (integrable_sq_iteratedDeriv hf hc j) hint hsub
      _ = (M * C ^ j * ((j.factorial : ℝ) ^ σ)) ^ 2 * T := by
          rw [integral_indicator measurableSet_Ioo, setIntegral_const]
          simp [Measure.real, Real.volume_Ioo, hT.le, mul_comm]
  set D : ℝ := (b * C) ^ 2 + 1 with hD
  have hDpos : 0 < D := by positivity
  have hkey : ∀ j : ℕ, |sc j| * q j ≤ (B * T * M ^ 2) * factorialDerivativeMajorant p σ D 0 j := by
    intro j
    have h1 : |sc j| ≤ B * (b ^ (2 * j) / ((j.factorial : ℝ) ^ p)) := hbound j
    have hj : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hle : ((j.factorial : ℝ) * (j.factorial : ℝ)) ≤ (((2 * j + 0).factorial : ℕ) : ℝ) := by
      have : j.factorial * j.factorial ≤ (j + j).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j j)
      have h2 : (((j.factorial * j.factorial : ℕ)) : ℝ) ≤ (((j + j).factorial : ℕ) : ℝ) := by exact_mod_cast this
      rw [show 2 * j + 0 = j + j by ring]
      simpa only [Nat.cast_mul] using h2
    have hfac : ((j.factorial : ℝ) ^ σ) ^ 2 ≤ (((2 * j + 0).factorial : ℕ) : ℝ) ^ σ :=
      calc ((j.factorial : ℝ) ^ σ) ^ 2 = (j.factorial : ℝ) ^ σ * (j.factorial : ℝ) ^ σ := sq _
        _ = ((j.factorial : ℝ) * (j.factorial : ℝ)) ^ σ := (Real.mul_rpow hj.le hj.le).symm
        _ ≤ (((2 * j + 0).factorial : ℕ) : ℝ) ^ σ := Real.rpow_le_rpow (by positivity) hle hσ
    have hDj : ((b * C) ^ 2) ^ j ≤ D ^ j := pow_le_pow_left₀ (by positivity) (by rw [hD]; linarith) j
    calc |sc j| * q j ≤ (B * (b ^ (2 * j) / ((j.factorial : ℝ) ^ p))) *
          ((M * C ^ j * ((j.factorial : ℝ) ^ σ)) ^ 2 * T) :=
          mul_le_mul h1 (hq j) (hq0 j)
            (mul_nonneg hB.le (div_nonneg (by rw [pow_mul]; positivity) (by positivity)))
      _ = (B * T * M ^ 2) * (((b * C) ^ 2) ^ j * (((j.factorial : ℝ) ^ σ) ^ 2) / ((j.factorial : ℝ) ^ p)) := by
          ring
      _ ≤ (B * T * M ^ 2) * (D ^ j * (((2 * j + 0).factorial : ℕ) : ℝ) ^ σ / ((j.factorial : ℝ) ^ p)) := by
          gcongr
      _ = _ := rfl
  have habs : Summable (fun j : ℕ => |sc j| * q j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hq0 j)) hkey
      ((summable_factorialDerivativeMajorant hσ hgap hDpos 0).mul_left _)
  have he := (convex_energy_of_absolute_moments hp hsc T (cellFourierCoeff T f) q hmom habs).2.2
  rw [physicalCMEnergy_cell_eq _ (hsc.evenSeries_pos hp)] at he
  show 2 * cellWeightedNormSq (sobolevWeight (evenSeries sc) (hsc.evenSeries_pos hp) 0) T f < ⊤
  rw [he]
  exact ENNReal.ofReal_lt_top

/-! ### G2 -/

theorem translate_equiv_obs (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) {β' : Type*} [MeasurableSpace β'] (Obs : SmoothPeriodic L → β') (hObs : Measurable Obs)
    (Tr : β' → β') (hTr : Measurable Tr) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
    ∀ x₀ : GaussianHilbert (evenSeries sc) L 1,
      NlsGge.Probability.cmPhysicalEnergy (evenSeries sc) L
          (NlsGge.Probability.cmPhysicalCoefficients (evenSeries sc) L 1 x₀) < ⊤ →
      (∀ x : GaussianHilbert (evenSeries sc) L 1,
        Obs (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth (lt_trans (by norm_num) hp) hb hsc 1 hL (x + x₀)) =
          Tr (Obs (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth (lt_trans (by norm_num) hp) hb hsc 1 hL x))) →
      ((physicalGaussianLaw p b hp hb sc hsc L hL).map Obs).map Tr ≪ (physicalGaussianLaw p b hp hb sc hsc L hL).map Obs ∧
      (physicalGaussianLaw p b hp hb sc hsc L hL).map Obs ≪ ((physicalGaussianLaw p b hp hb sc hsc L hL).map Obs).map Tr := by
  intro x₀ hE hcomm
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := ⟨hsc.evenSeries_pos hp₀⟩
  set hS := NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL with hSdef
  set γ := physicalGaussianLaw p b hp hb sc hsc L hL with hγdef
  obtain ⟨_, _, _, _, _, _, Γ, hΓ, _⟩ := gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  rcases hΓ with ⟨hprob, hcoord, hrep, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  obtain ⟨Γc, ⟨hcp, hcmap, hG, hcenter, _, _, hrange⟩, _⟩ :=
    NlsGge.Probability.physicalFourierGaussian_existsUnique_cameronMartin (evenSeries sc) L hL 1 (by norm_num)
  obtain ⟨Γ0, _, hu0⟩ :=
    NlsGge.Probability.physicalFourierGaussian_existsUnique_lift (evenSeries sc) L hL 1 (by norm_num)
  have hΓΓc : Γ = Γc := (hu0 Γ ⟨hprob, hcoord⟩).trans (hu0 Γc ⟨hcp, hcmap⟩).symm
  subst hΓΓc
  haveI hGi : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
      (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
  haveI : IsProbabilityMeasure Γ := hprob
  obtain ⟨v, hv⟩ := (hrange x₀).2 hE
  have hSm : Measurable hS := NlsGge.Thermodynamic.GaussianLocalization.measurable_hilbertSmooth hp₀ hb hsc 1 hL
  have hγΓ : γ = Γ.map hS := by
    rw [← hmap, Measure.map_map hSm hK]
    conv_lhs => rw [← Measure.map_id (μ := γ)]
    refine Measure.map_congr ?_
    filter_upwards [hsample] with u hu
    exact (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth_eq_of_fourier hp₀ hb hsc 1 hL (K u) u hu).symm
  have hlaw : γ.map Obs = Γ.map (Obs ∘ hS) := by
    rw [hγΓ, Measure.map_map hObs hSm]
  have hshift : (Γ.map (Obs ∘ hS)).map Tr = (Γ.map (fun x => x + x₀)).map (Obs ∘ hS) := by
    rw [Measure.map_map hTr (hObs.comp hSm), Measure.map_map (hObs.comp hSm) (measurable_add_const _)]
    congr 1
    funext x
    exact (hcomm x).symm
  have hT := NlsGge.SP03.HC36.map_translate_equivalent Γ hcenter v (Obs ∘ hS) (hObs.comp hSm)
  have hx : (fun x => x + NlsGge.Probability.cameronMartinInclusion Γ v) = (fun x => x + x₀) := by
    funext x; exact congrArg (x + ·) hv
  rw [hx] at hT
  rw [hlaw, hshift]
  exact hT

/-! ### G3 -/

/-- translation by a fixed field is continuous on `SmoothField V` (same proof as the P15 base lemma of the same name). -/
theorem continuous_addSmoothField_right' {V : TopologicalSpace.Opens ℝ} (w : SmoothField V) :
    Continuous (fun v : SmoothField V => NlsGge.SP03.K3Inputs.T31B.addSmoothField v w) := by
  refine (SmoothField.continuous_iff_jet _).2 fun k => ?_
  simp only [NlsGge.SP03.K3Inputs.T31B.jet_add]
  exact (SmoothField.continuous_jet k).add continuous_const

/-- The interior restriction of a smooth function on the line, as an interior field. -/
def phiInt (R : CollaredRegion) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) : SmoothField R.interiorPatch :=
  SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) (SmoothField.ofContDiff f hf)

theorem phiInt_apply {R : CollaredRegion} {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {z : ℝ} (hz : z ∈ R.interior) :
    (phiInt R f hf).toFun z = f z := by
  have hz' : z ∈ (R.interiorPatch : Set ℝ) := hz
  simp [phiInt, SmoothField.restrict, Set.indicator_of_mem hz', SmoothField.ofContDiff]

theorem gaussianCollarKernel_translate_equiv {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (R : CollaredRegion)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ R.interior)
    (hE : ∀ (T : ℝ), 0 < T → ∀ a : ℝ, tsupport f ⊆ Set.Ioo a (a + T) →
      intrinsicEnergy (evenSeries (physicalCorrection β a₀ a₂))
        (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) T f < ⊤) :
    ∀ᵐ c ∂(NlsGge.Specification.SP05GoodCollar.gaussCollarLaw hp hb hsc R),
      (gaussianCollarKernel hp hb hsc R c).map
          (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (phiInt R f hf)) ≪
        gaussianCollarKernel hp hb hsc R c ∧
      gaussianCollarKernel hp hb hsc R c ≪ (gaussianCollarKernel hp hb hsc R c).map
          (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (phiInt R f hf)) := by
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  have hS' : ∀ r, 0 < evenSeries (physicalCorrection β a₀ a₂) r := hsc.evenSeries_pos hp₀
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) := ⟨hS'⟩
  set sc := physicalCorrection β a₀ a₂ with hscdef
  set L := canonicalPatchPeriod R.paddedPatch with hLdef
  have hL : 0 < L := canonicalPatchPeriod_pos R.paddedPatch
  have hcell : PatchInCell R.paddedPatch L :=
    patchInCell_canonicalPatchPeriod _ (NlsGge.Specification.SP05M2.isBounded_padded R)
  set γ := physicalGaussianLaw p b hp hb sc hsc L hL with hγdef
  haveI : IsProbabilityMeasure γ := (physicalGaussianLaw_characterization p b hp hb sc hsc L hL).1
  set M := NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb sc hsc L hL R.collarPatch with hMdef
  obtain ⟨g, hg, hgeq, hae⟩ := NlsGge.SP03.K3Inputs.T31B.conditional_law_condMeanM p b hp hb sc hsc R L hL
    (gaussianCollarKernel hp hb hsc R) (NlsGge.Specification.SP05Cond.gaussianCollarKernel_rect hp hb hsc R)
  -- geometry: the support of `f` lies in the cell and in the interior
  have hpad : (R.interior : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (L / 2) := fun x hx =>
    hcell (subset_closure (R.interior_subset_padded hx))
  have hfs1 : tsupport f ⊆ Set.Ioo (-(L / 2)) (L / 2) := hfs.trans hpad
  have hfs' : tsupport f ⊆ Set.Ioo (-(L / 2)) (-(L / 2) + L) := by
    rw [show -(L / 2) + L = L / 2 by ring]; exact hfs1
  have hz : ∀ y, y ∉ Set.Ioo (-(L / 2)) (L / 2) → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hfs1 h))
  -- the periodic lift of `f`
  let F : SmoothPeriodic L :=
    ⟨SmoothField.ofContDiff (cellPeriodicLift L (-(L / 2)) hL f)
      (NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L (-(L / 2)) hL f hf hfs'),
      cellPeriodicLift_periodic L (-(L / 2)) hL f⟩
  have hag : ∀ x ∈ Set.Icc (-(L / 2)) (L / 2), f x = F.val.toFun x := by
    intro x hx
    show f x = cellPeriodicLift L (-(L / 2)) hL f x
    rw [NlsGge.Specification.SP04O3.cellPeriodicLift_apply_toIocMod]
    by_cases hxo : x ∈ Set.Ioo (-(L / 2)) (L / 2)
    · rw [(toIocMod_eq_self hL).2 ⟨hxo.1, by linarith [hxo.2]⟩]
    · rcases eq_or_lt_of_le hx.1 with h1 | h1
      · rw [← h1, toIocMod_apply_left, show -(L / 2) + L = L / 2 by ring,
          hz _ (fun h => lt_irrefl _ h.2), hz _ (fun h => lt_irrefl _ h.1)]
      · have hxe : x = L / 2 := le_antisymm hx.2 (not_lt.mp fun h => hxo ⟨h1, h⟩)
        rw [(toIocMod_eq_self hL).2 ⟨h1, by linarith [hx.2]⟩]
  have hcoef : smoothFourierCoefficients L F = cellFourierCoeff L f :=
    NlsGge.SP03.T4.smoothFourierCoefficients_eq_cellFourierCoeff L hL F f hfs1 hag
  have hEf : intrinsicEnergy (evenSeries sc) hS' L f < ⊤ := hE L hL (-(L / 2)) hfs'
  obtain ⟨Γ, -, -, hG, v, hv, -⟩ :=
    NlsGge.Thermodynamic.GaussianLocalization.exists_supported_cameronMartin (evenSeries sc) hS' hL f hEf
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : GaussianHilbert (evenSeries sc) L 1,
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries sc) L 1 x₀ = cellFourierCoeff L f := ⟨_, hv⟩
  have hEx : NlsGge.Probability.cmPhysicalEnergy (evenSeries sc) L
      (NlsGge.Probability.cmPhysicalCoefficients (evenSeries sc) L 1 x₀) < ⊤ := by
    rw [hx₀]
    exact lt_of_eq_of_lt (NlsGge.Thermodynamic.GaussianLocalization.physicalCMEnergy_cell_eq (evenSeries sc) hS' L f) hEf
  have hFx : NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL x₀ = F :=
    NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth_eq_of_fourier hp₀ hb hsc 1 hL x₀ F
      (hx₀.trans hcoef.symm)
  -- pointwise addition formula on the cell
  have hadd : ∀ (x : GaussianHilbert (evenSeries sc) L 1) (z : ℝ), z ∈ Set.Icc (-(L / 2)) (L / 2) →
      (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL (x + x₀)).val.toFun z =
        (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL x).val.toFun z + f z := by
    intro x z hzc
    rw [NlsGge.Specification.SP03Assembly.hilbertSmooth_add_apply hp₀ hb hsc hL x x₀ z, hFx, hag z hzc]
  have hcolz : ∀ z ∈ (R.collarPatch : Set ℝ), f z = 0 := by
    intro z hzc
    refine image_eq_zero_of_notMem_tsupport (fun h => ?_)
    exact Set.disjoint_left.mp (NlsGge.SP03.T14.interior_disjoint_collars R) (hfs h) hzc
  have hcolcell : ∀ z ∈ (R.collarPatch : Set ℝ), z ∈ Set.Icc (-(L / 2)) (L / 2) := fun z hzc =>
    ⟨(hcell (subset_closure (R.collars_subset_padded hzc))).1.le, (hcell (subset_closure (R.collars_subset_padded hzc))).2.le⟩
  have hintcell : ∀ z ∈ (R.interior : Set ℝ), z ∈ Set.Icc (-(L / 2)) (L / 2) := fun z hz =>
    ⟨(hpad hz).1.le, (hpad hz).2.le⟩
  have hcomm : ∀ x : GaussianHilbert (evenSeries sc) L 1,
      NlsGge.SP03.K3Inputs.T30.resField R L M
          (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL (x + x₀)) =
        NlsGge.SP03.K3Inputs.T31B.addSmoothField
          (NlsGge.SP03.K3Inputs.T30.resField R L M
            (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL x)) (phiInt R f hf) := by
    intro x
    set u := NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL (x + x₀) with hu
    set u' := NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL x with hu'
    have hcol : NlsGge.SP03.K3Inputs.T31B.collarObs R L u = NlsGge.SP03.K3Inputs.T31B.collarObs R L u' := by
      apply SmoothField.ext
      funext z
      by_cases hzc : z ∈ (R.collarPatch : Set ℝ)
      · simp only [NlsGge.SP03.K3Inputs.T31B.collarObs, SmoothField.restrict, Set.indicator_of_mem hzc]
        rw [hu, hu', hadd x z (hcolcell z hzc), hcolz z hzc, add_zero]
      · simp only [NlsGge.SP03.K3Inputs.T31B.collarObs, SmoothField.restrict, Set.indicator_of_notMem hzc]
    have hMeq : (M u).val = (M u').val := by rw [hgeq u, hgeq u', hcol]
    apply SmoothField.ext
    funext z
    by_cases hzi : z ∈ (R.interiorPatch : Set ℝ)
    · have hzi' : z ∈ R.interior := hzi
      show (NlsGge.SP03.K3Inputs.T30.resField R L M u).toFun z =
        (NlsGge.SP03.K3Inputs.T30.resField R L M u').toFun z + (phiInt R f hf).toFun z
      rw [NlsGge.SP03.K3Inputs.T30.resField_toFun R L M u hzi', NlsGge.SP03.K3Inputs.T30.resField_toFun R L M u' hzi',
        phiInt_apply hf hzi', hMeq, hu, hu', hadd x z (hintcell z hzi')]
      ring
    · show (NlsGge.SP03.K3Inputs.T30.resField R L M u).toFun z =
        (NlsGge.SP03.K3Inputs.T30.resField R L M u').toFun z + (phiInt R f hf).toFun z
      rw [(NlsGge.SP03.K3Inputs.T30.resField R L M u).zero_off z hzi,
        (NlsGge.SP03.K3Inputs.T30.resField R L M u').zero_off z hzi, (phiInt R f hf).zero_off z hzi]
      simp
  have hMmeas : Measurable M := NlsGge.SP03.T14.measurable_condMeanM p b hp hb sc hsc L hL R.collarPatch
  have hWm : Measurable (NlsGge.SP03.K3Inputs.T30.resField R L M) :=
    NlsGge.SP03.K3Inputs.T30.measurable_resField R L M hMmeas
  have hTrm : Measurable (fun w : SmoothField R.interiorPatch =>
      NlsGge.SP03.K3Inputs.T31B.addSmoothField w (phiInt R f hf)) :=
    (continuous_addSmoothField_right' (phiInt R f hf)).measurable
  have hKL := translate_equiv_obs p b hp hb sc hsc L hL (NlsGge.SP03.K3Inputs.T30.resField R L M) hWm
    (fun w => NlsGge.SP03.K3Inputs.T31B.addSmoothField w (phiInt R f hf)) hTrm x₀ hEx hcomm
  show ∀ᵐ c ∂(γ.map (NlsGge.SP03.K3Inputs.T31B.collarObs R L)), _
  filter_upwards [hae] with c hc
  rw [hc]
  have hm1 : Measurable (fun w : SmoothField R.interiorPatch => NlsGge.SP03.K3Inputs.T31B.shiftInt R (w, g c)) :=
    (NlsGge.SP03.K3Inputs.T31B.measurable_shiftInt R).comp (measurable_id.prodMk measurable_const)
  have hs : (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (phiInt R f hf)) ∘
      (fun w => NlsGge.SP03.K3Inputs.T31B.shiftInt R (w, g c)) =
      (fun w => NlsGge.SP03.K3Inputs.T31B.shiftInt R (w, g c)) ∘
        (fun w => NlsGge.SP03.K3Inputs.T31B.addSmoothField w (phiInt R f hf)) := by
    funext w
    apply SmoothField.ext
    funext z
    simp only [Function.comp, NlsGge.SP03.K3Inputs.T31B.shiftInt, NlsGge.SP03.K3Inputs.T31B.addSmoothField]
    ring
  rw [Measure.map_map hTrm hm1, hs, ← Measure.map_map hm1 hTrm]
  exact ⟨hKL.1.map hm1, hKL.2.map hm1⟩

/-! ### S1: a nonzero Gevrey test function of finite energy in an interval, and its rational multiples -/

theorem exists_gevrey_test {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (a c : ℝ)
    (hac : a < c) :
    ∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioo a c ∧
      (∃ x ∈ Set.Ioo a c, φ x ≠ 0) ∧
      ∀ r : ℝ, ∀ (T : ℝ) (hT : 0 < T), ∀ a' : ℝ, tsupport (fun x => (r : ℂ) * φ x) ⊆ Set.Ioo a' (a' + T) →
        intrinsicEnergy (evenSeries sc) (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) T
          (fun x => (r : ℂ) * φ x) < ⊤ := by
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  obtain ⟨σ, hσ1, hσp⟩ := NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs.1 p hp
  obtain ⟨χ, hχd, hχc, hχs, -, hχ1, C, hC1, hCb⟩ :=
    (NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs.2 σ hσ1).1
      (Set.Ioo ((a + c) / 2 - (c - a) / 4) ((a + c) / 2 + (c - a) / 4)) (Set.Ioo a c)
      (Metric.isBounded_Ioo _ _)
      (by
        rw [closure_Ioo (by linarith), interior_Ioo]
        intro x hx
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rw [interior_Ioo] at hχs
  have hmI : (a + c) / 2 ∈ Set.Ioo ((a + c) / 2 - (c - a) / 4) ((a + c) / 2 + (c - a) / 4) :=
    ⟨by linarith, by linarith⟩
  have hφd : ContDiff ℝ ∞ (fun x => (χ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hχd
  have hφc : HasCompactSupport (fun x => (χ x : ℂ)) :=
    hχc.comp_left (g := fun y : ℝ => (y : ℂ)) (by simp)
  have hφs : tsupport (fun x => (χ x : ℂ)) ⊆ tsupport χ :=
    closure_mono fun x hx => by
      simp only [Function.mem_support] at hx ⊢
      exact fun h => hx (by simp [h])
  refine ⟨fun x => (χ x : ℂ), hφd, hφc, hφs.trans hχs,
    ⟨(a + c) / 2, ⟨by linarith, by linarith⟩, by simp [hχ1 _ hmI]⟩, ?_⟩
  intro r T hT a' hsupp
  have hfd : ContDiff ℝ ∞ (fun x => (r : ℂ) * (χ x : ℂ)) := contDiff_const.mul hφd
  have hfc : HasCompactSupport (fun x => (r : ℂ) * (χ x : ℂ)) := hφc.mul_left
  refine gevrey_intrinsicEnergy_lt_top hp₀ hsc (σ := σ) (by linarith) (by linarith) hfd hfc hT hsupp
    (‖(r : ℂ)‖ * C) C (by positivity) (by linarith) ?_
  intro j x
  have h1 : iteratedDeriv j (fun x => (r : ℂ) * (χ x : ℂ)) x = (r : ℂ) * iteratedDeriv j (fun x => (χ x : ℂ)) x :=
    iteratedDeriv_const_mul (r : ℂ) ((contDiff_infty.1 hφd j).contDiffAt)
  rw [h1, iteratedDeriv_ofReal_fun hχd j]
  show ‖(r : ℂ) * ((iteratedDeriv j χ x : ℝ) : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real (iteratedDeriv j χ x)]
  have h2 := hCb j x
  calc ‖(r : ℂ)‖ * ‖iteratedDeriv j χ x‖ ≤ ‖(r : ℂ)‖ * (C ^ (j + 1) * ((j.factorial : ℝ) ^ σ)) := by
        gcongr
        rw [Real.norm_eq_abs]; exact h2
    _ = ‖(r : ℂ)‖ * C * C ^ j * ((j.factorial : ℝ) ^ σ) := by ring

/-! ### Transfer to the common local class and to any kernel equivalent to `q_A` -/

theorem tilted_translate_qmp {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (R : CollaredRegion)
    (f : ℚ → ℝ → ℂ) (hf : ∀ r, ContDiff ℝ ∞ (f r)) (hfc : ∀ r, HasCompactSupport (f r))
    (hfs : ∀ r, tsupport (f r) ⊆ R.interior)
    (hE : ∀ r : ℚ, ∀ (T : ℝ), 0 < T → ∀ a : ℝ, tsupport (f r) ⊆ Set.Ioo a (a + T) →
      intrinsicEnergy (evenSeries (physicalCorrection β a₀ a₂))
        (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) T (f r) < ⊤)
    (P : Measure SmoothLocal) (hP : SP01R4.CommonLocalGaussianClass hp hb hsc P)
    (κ : Kernel (SmoothField R.collarPatch) (SmoothField R.interiorPatch)) (G : Set (SmoothField R.collarPatch))
    (hκ : ∀ c ∈ G, κ c ≪ gaussianCollarKernel hp hb hsc R c ∧ gaussianCollarKernel hp hb hsc R c ≪ κ c) :
    ∀ᵐ c ∂(P.map (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤))), c ∈ G → ∀ r : ℚ,
      Measure.QuasiMeasurePreserving
        (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (phiInt R (f r) (hf r))) (κ c) (κ c) := by
  have hall : ∀ᵐ c ∂(NlsGge.Specification.SP05GoodCollar.gaussCollarLaw hp hb hsc R), ∀ r : ℚ,
      (gaussianCollarKernel hp hb hsc R c).map
          (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (phiInt R (f r) (hf r))) ≪
        gaussianCollarKernel hp hb hsc R c ∧
      gaussianCollarKernel hp hb hsc R c ≪ (gaussianCollarKernel hp hb hsc R c).map
          (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (phiInt R (f r) (hf r))) :=
    ae_all_iff.2 fun r => gaussianCollarKernel_translate_equiv hp hb hsc R (f r) (hf r) (hfc r) (hfs r) (hE r)
  have hAC := NlsGge.Specification.SP05GoodCollar.collarLaw_ac hp hb hsc R P hP.2
  filter_upwards [hAC.ae_le hall] with c hc hcG r
  refine ⟨(continuous_addSmoothField_right' (phiInt R (f r) (hf r))).measurable, ?_⟩
  exact ((hκ c hcG).1.map (continuous_addSmoothField_right' (phiInt R (f r) (hf r))).measurable).trans
    ((hc r).1.trans (hκ c hcG).2)

end NlsGge.Pressure.S10B



-- ===== S10C_body.lean =====

/-!
local charge combination `w ↦ Σ_ℓ v_ℓ H_{j_ℓ}(c,w)` under a fibre measure `κ` quasi-invariant under `w ↦ w + rφ` and
admissible a.e. (source 06:59-92): A1 (`not_ae_const_of_poly_ae`) + S2 (`combo_line_polynomial`) + S5Interface
(`compatibleCutoffField_shift`) + `localChargeIncrement_of_mem`; `twoSample_pos` gives `B > 0`. ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.S10

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification NlsGge.Specification.SonnetBR3
open NlsGge.Pressure.S7 NlsGge.Specification.PR08Support

/-- `S10B.phiInt` of the real multiple of `φ` is the `S7.interiorShift` increment. -/
theorem addSmoothField_phiInt_eq (R : CollaredRegion) {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ R.interior) (t : ℝ) (w : SmoothField R.interiorPatch) :
    NlsGge.SP03.K3Inputs.T31B.addSmoothField w
        (NlsGge.Pressure.S10B.phiInt R (fun x => (t : ℂ) * φ x) (contDiff_const.mul hφ)) =
      interiorShift R hφ hs t w := by
  apply SmoothField.ext
  funext z
  by_cases hz : z ∈ R.interior
  · show w.toFun z + (NlsGge.Pressure.S10B.phiInt R (fun x => (t : ℂ) * φ x) (contDiff_const.mul hφ)).toFun z =
      w.toFun z + (t : ℂ) * φ z
    rw [NlsGge.Pressure.S10B.phiInt_apply (contDiff_const.mul hφ) hz]
  · have hz' : z ∉ (R.interiorPatch : Set ℝ) := hz
    have h1 := w.zero_off z hz'
    have h2 := (NlsGge.Pressure.S10B.phiInt R (fun x => (t : ℂ) * φ x) (contDiff_const.mul hφ)).zero_off z hz'
    have h3 : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hs h))
    show w.toFun z + (NlsGge.Pressure.S10B.phiInt R (fun x => (t : ℂ) * φ x) (contDiff_const.mul hφ)).toFun z =
      w.toFun z + (t : ℂ) * φ z
    rw [h2, h3]
    simp

theorem tilted_charge_twoSample_pos {p : ℝ} {b : ℝ} (hp : 2 < p) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (R : CollaredRegion)
    (χ : R.CutoffData (sigmaStar p)) (cell : R.AuxiliaryCellData χ) {d : ℕ} (idx : Fin d → ℕ)
    (hidx : Function.Injective idx) (v : Fin d → ℝ) (hv : ∃ ℓ, v ℓ ≠ 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ R.interior) (hφ0 : ∃ x ∈ R.interior, φ x ≠ 0)
    (c : SmoothField R.collarPatch) (κ : Measure (SmoothField R.interiorPatch)) [IsProbabilityMeasure κ]
    (hadm : ∀ᵐ w ∂κ, (c, w) ∈ R.admissibleCollarPairs χ cell (physicalWeight hp hsc))
    (hqmp : ∀ r : ℚ, Measure.QuasiMeasurePreserving (fun w => interiorShift R hφ hφs (r : ℝ) w) κ κ) :
    0 < twoSample κ (fun w => ∑ ℓ, v ℓ * localChargeIncrement R χ cell (physicalWeight hp hsc) (idx ℓ) (c, w)) := by
  classical
  have hfm : Measurable (fun w : SmoothField R.interiorPatch =>
      ∑ ℓ, v ℓ * localChargeIncrement R χ cell (physicalWeight hp hsc) (idx ℓ) (c, w)) :=
    Finset.measurable_sum _ fun ℓ _ => measurable_const.mul
      ((measurable_localChargeIncrement R χ cell (physicalWeight hp hsc) (idx ℓ)).comp
        (measurable_prodMk_left))
  refine twoSample_pos κ hfm ?_
  refine not_ae_const_of_poly_ae κ _ (fun r w => interiorShift R hφ hφs (r : ℝ) w) hqmp ?_
  have hall : ∀ᵐ w ∂κ, ∀ r : ℚ, (c, interiorShift R hφ hφs (r : ℝ) w) ∈
      R.admissibleCollarPairs χ cell (physicalWeight hp hsc) :=
    ae_all_iff.2 fun r => (hqmp r).ae hadm
  filter_upwards [hadm, hall] with w hw hwr
  obtain ⟨cv, hcvD, hcv1⟩ := hw
  set origin := cell.origin with horigin
  set T := cell.period with hTdef
  have hT : 0 < T := lt_of_lt_of_le one_pos cell.period_ge_one
  set u := (R.compatibleCutoffField χ origin cv).toFun with hudef
  have hu : ContDiff ℝ ∞ u := contDiffOn_univ.mp (by simpa using (R.compatibleCutoffField χ origin cv).contDiffOn)
  have hφ' : ContDiff ℝ ∞ (fun x => φ (x + origin)) := hφ.comp (contDiff_id.add contDiff_const)
  have hφ0' : ∃ x ∈ Set.Ioo (0 : ℝ) T, φ (x + origin) ≠ 0 := by
    obtain ⟨x₀, hx₀, hφx₀⟩ := hφ0
    have hx₁ : x₀ ∈ tsupport χ.toFun :=
      NlsGge.Specification.closure_interior_subset_tsupport R χ (subset_closure hx₀)
    have hx₂ := cell.support_in_cell hx₁
    exact ⟨x₀ - origin, ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩, by simpa using hφx₀⟩
  obtain ⟨pp, hpd, hpev⟩ := combo_line_polynomial idx hidx v hv hu hφ' hT hφ0'
  refine ⟨pp, hpd, fun r => ?_⟩
  obtain ⟨cv', hcv'1, hcv'f⟩ := compatibleCutoffField_shift R χ origin hφ hφs (r : ℝ) cv
  have hcv'1' : cv'.1 = (c, interiorShift R hφ hφs (r : ℝ) w) := by
    rw [hcv'1]
    have : cv.1.1 = c ∧ cv.1.2 = w := by rw [hcv1]; exact ⟨rfl, rfl⟩
    rw [this.1, this.2]
  obtain ⟨cs, hcsD, hcs1⟩ := hwr r
  have hcs : cs = cv' := Subtype.ext (hcs1.trans hcv'1'.symm)
  have hcv'D : cv' ∈ R.compatibleWeightedDomain χ origin T (physicalWeight hp hsc) := hcs ▸ hcsD
  have hH := fun ℓ : Fin d => localChargeIncrement_of_mem R χ cell (physicalWeight hp hsc) (idx ℓ) cv' hcv'D
  rw [hpev (r : ℝ)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← hcv'1', hH ℓ]
  congr 1
  congr 1
  funext x
  rw [hcv'f x]

end NlsGge.Pressure.S10



-- ===== S10D_body.lean =====

/-!
(D1) `abs_twoSample_sub_le`: `|B(p) - B(q)| ≤ 2 TV(p,q)` for the two-sample quantity (source 06:94-100: replacing one factor at a time);
(D2) `twoSample_tendsto_of_pointwise`: bounded dominated convergence in the observable, kernel fixed (06:100-102);
(D3) `integral_diag_tendsto`: `∫ B_n dπ_n → ∫ B dπ` for `[0,1]`-valued `B_n → B` π-a.e. and `TV(π_n,π) → 0` (06:111-118). ===== -/

namespace NlsGge.Pressure.S10D

open MeasureTheory ProbabilityTheory Filter Topology NlsGge.Probability NlsGge.Pressure.S7
open scoped ENNReal

section D1

variable {W : Type*} [MeasurableSpace W]

private theorem g_meas {f : W → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry fun w w' : W => min 1 ((f w - f w') ^ 2)) :=
  measurable_twoSampleIntegrand hf

private theorem g_nonneg (f : W → ℝ) (w w' : W) : 0 ≤ min 1 ((f w - f w') ^ 2) :=
  le_min zero_le_one (sq_nonneg _)

private theorem g_le_one (f : W → ℝ) (w w' : W) : min 1 ((f w - f w') ^ 2) ≤ 1 := min_le_left _ _

private theorem inner_meas (p : Measure W) [IsProbabilityMeasure p] {f : W → ℝ} (hf : Measurable f) :
    Measurable fun w => ∫ w', min 1 ((f w - f w') ^ 2) ∂p :=
  ((g_meas hf).stronglyMeasurable.integral_prod_right' (ν := p)).measurable

private theorem inner_nonneg (p : Measure W) (f : W → ℝ) (w : W) : 0 ≤ ∫ w', min 1 ((f w - f w') ^ 2) ∂p :=
  integral_nonneg fun w' => g_nonneg f w w'

private theorem inner_le_one (p : Measure W) [IsProbabilityMeasure p] {f : W → ℝ} (hf : Measurable f) (w : W) :
    ∫ w', min 1 ((f w - f w') ^ 2) ∂p ≤ 1 := by
  have hm : Measurable fun w' => min 1 ((f w - f w') ^ 2) :=
    measurable_const.min ((measurable_const.sub hf).pow_const 2)
  calc ∫ w', min 1 ((f w - f w') ^ 2) ∂p ≤ ∫ _w', (1 : ℝ) ∂p :=
        integral_mono (Integrable.of_bound hm.aestronglyMeasurable 1
          (Eventually.of_forall fun w' => by rw [Real.norm_of_nonneg (g_nonneg f w w')]; exact g_le_one f w w'))
          (integrable_const 1) fun w' => g_le_one f w w'
    _ = 1 := by simp

theorem abs_twoSample_sub_le (p q : Measure W) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {f : W → ℝ}
    (hf : Measurable f) : |twoSample p f - twoSample q f| ≤ 2 * probabilityTV p q := by
  have hm' : ∀ w, Measurable fun w' => min 1 ((f w - f w') ^ 2) := fun w =>
    measurable_const.min ((measurable_const.sub hf).pow_const 2)
  have hi : ∀ (μ : Measure W) [IsProbabilityMeasure μ], Integrable (fun w => ∫ w', min 1 ((f w - f w') ^ 2) ∂p) μ :=
    fun μ _ => Integrable.of_bound (inner_meas p hf).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (inner_nonneg p f w)]; exact inner_le_one p hf w)
  have hiq : Integrable (fun w => ∫ w', min 1 ((f w - f w') ^ 2) ∂q) q :=
    Integrable.of_bound (inner_meas q hf).aestronglyMeasurable 1
      (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (inner_nonneg q f w)]; exact inner_le_one q hf w)
  -- step 1: change the outer measure
  have s1 : |∫ w, (∫ w', min 1 ((f w - f w') ^ 2) ∂p) ∂p - ∫ w, (∫ w', min 1 ((f w - f w') ^ 2) ∂p) ∂q| ≤
      probabilityTV p q :=
    abs_integral_sub_le_probabilityTV p q (inner_meas p hf) (inner_nonneg p f) (inner_le_one p hf)
  -- step 2: change the inner measure
  have s2 : |∫ w, (∫ w', min 1 ((f w - f w') ^ 2) ∂p) ∂q - ∫ w, (∫ w', min 1 ((f w - f w') ^ 2) ∂q) ∂q| ≤
      probabilityTV p q := by
    rw [← integral_sub (hi q) hiq]
    have := norm_integral_le_of_norm_le_const (μ := q) (C := probabilityTV p q)
      (f := fun w => ∫ w', min 1 ((f w - f w') ^ 2) ∂p - ∫ w', min 1 ((f w - f w') ^ 2) ∂q)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact abs_integral_sub_le_probabilityTV p q (hm' w) (g_nonneg f w) (g_le_one f w))
    simpa [Real.norm_eq_abs] using this
  unfold twoSample
  have := abs_add_le (∫ w, (∫ w', min 1 ((f w - f w') ^ 2) ∂p) ∂p - ∫ w, (∫ w', min 1 ((f w - f w') ^ 2) ∂p) ∂q)
    (∫ w, (∫ w', min 1 ((f w - f w') ^ 2) ∂p) ∂q - ∫ w, (∫ w', min 1 ((f w - f w') ^ 2) ∂q) ∂q)
  simp only [sub_add_sub_cancel] at this
  linarith

theorem twoSample_tendsto_of_pointwise (κ : Measure W) [IsProbabilityMeasure κ] {fn : ℕ → W → ℝ} {f : W → ℝ}
    (hfn : ∀ n, Measurable (fn n)) (hf : Measurable f)
    (hlim : ∀ w, Tendsto (fun n => fn n w) atTop (𝓝 (f w))) :
    Tendsto (fun n => twoSample κ (fn n)) atTop (𝓝 (twoSample κ f)) := by
  simp_rw [twoSample_eq_prod κ (hfn _)]
  rw [twoSample_eq_prod κ hf]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (measurable_twoSampleIntegrand (hfn n)).aestronglyMeasurable) (integrable_const 1)
    (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
  · rw [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))]; exact min_le_left _ _
  · exact tendsto_const_nhds.min (((hlim p.1).sub (hlim p.2)).pow 2)

end D1

theorem integral_diag_tendsto {C : Type*} [MeasurableSpace C] {Bn : ℕ → C → ℝ} {B : C → ℝ}
    (hBn : ∀ n, Measurable (Bn n)) (hB : Measurable B) (h0 : ∀ n c, 0 ≤ Bn n c) (h1 : ∀ n c, Bn n c ≤ 1)
    (hB0 : ∀ c, 0 ≤ B c) (hB1 : ∀ c, B c ≤ 1) {πn : ℕ → Measure C} [∀ n, IsProbabilityMeasure (πn n)]
    {π : Measure C} [IsProbabilityMeasure π]
    (hTV : Tendsto (fun n => probabilityTV (πn n) π) atTop (𝓝 0))
    (hae : ∀ᵐ c ∂π, Tendsto (fun n => Bn n c) atTop (𝓝 (B c))) :
    Tendsto (fun n => ∫ c, Bn n c ∂(πn n)) atTop (𝓝 (∫ c, B c ∂π)) := by
  have hdct : Tendsto (fun n => ∫ c, Bn n c ∂π) atTop (𝓝 (∫ c, B c ∂π)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => (hBn n).aestronglyMeasurable)
      (integrable_const 1) (fun n => Eventually.of_forall fun c => by
        rw [Real.norm_of_nonneg (h0 n c)]; exact h1 n c) hae
  have hdiff : Tendsto (fun n => |∫ c, Bn n c ∂(πn n) - ∫ c, Bn n c ∂π|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) (fun n => abs_integral_sub_le_probabilityTV (πn n) π (hBn n) (h0 n) (h1 n)) hTV
  have h2 : Tendsto (fun n => ∫ c, Bn n c ∂(πn n) - ∫ c, Bn n c ∂π) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 hdiff
  simpa using h2.add hdct

/-! ### measurability with a collar-dependent observable, and joint continuity in `(θ, v)` -/

theorem measurable_twoSample_dep {C W : Type*} [MeasurableSpace C] [MeasurableSpace W] (κ : Kernel C W)
    [IsMarkovKernel κ] {F : C → W → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable fun c => twoSample (κ c) (F c) := by
  have hFc : ∀ c, Measurable (F c) := fun c => hF.comp measurable_prodMk_left
  have hG : Measurable (fun q : C × (W × W) => min 1 ((F q.1 q.2.1 - F q.1 q.2.2) ^ 2)) :=
    measurable_const.min (((hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))).pow_const 2)
  have h : ∀ c, twoSample (κ c) (F c) = ∫ p, min 1 ((F c p.1 - F c p.2) ^ 2) ∂((Kernel.prod κ κ) c) := fun c => by
    rw [Kernel.prod_apply]
    exact twoSample_eq_prod (κ c) (hFc c)
  have h' : (fun c => twoSample (κ c) (F c)) =
      fun c => ∫ p, min 1 ((F c p.1 - F c p.2) ^ 2) ∂((Kernel.prod κ κ) c) := funext h
  rw [h']
  exact (hG.stronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.prod κ κ)).measurable

theorem twoSample_family_continuousAt {Θ V W : Type*} [TopologicalSpace Θ] [TopologicalSpace V]
    [FirstCountableTopology V] [MeasurableSpace W] (κ : Θ → Measure W) [∀ θ, IsProbabilityMeasure (κ θ)]
    (f : V → W → ℝ) (hf : ∀ v, Measurable (f v)) (hfc : ∀ w, Continuous fun v => f v w) (θ₀ : Θ) (v₀ : V)
    (hTV : Tendsto (fun θ => probabilityTV (κ θ) (κ θ₀)) (𝓝 θ₀) (𝓝 0)) :
    ContinuousAt (fun x : Θ × V => twoSample (κ x.1) (f x.2)) (θ₀, v₀) := by
  have h2 : ContinuousAt (fun v => twoSample (κ θ₀) (f v)) v₀ := by
    rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro vs hvs
    exact twoSample_tendsto_of_pointwise (κ θ₀) (fun n => hf (vs n)) (hf v₀)
      (fun w => ((hfc w).continuousAt.tendsto).comp hvs)
  rw [ContinuousAt, nhds_prod_eq, tendsto_iff_dist_tendsto_zero]
  have hsq : Tendsto (fun x : Θ × V => 2 * probabilityTV (κ x.1) (κ θ₀) + dist (twoSample (κ θ₀) (f x.2))
      (twoSample (κ θ₀) (f v₀))) (𝓝 θ₀ ×ˢ 𝓝 v₀) (𝓝 0) := by
    have a1 : Tendsto (fun x : Θ × V => 2 * probabilityTV (κ x.1) (κ θ₀)) (𝓝 θ₀ ×ˢ 𝓝 v₀) (𝓝 (2 * 0)) :=
      (hTV.comp tendsto_fst).const_mul 2
    have a2 : Tendsto (fun x : Θ × V => dist (twoSample (κ θ₀) (f x.2)) (twoSample (κ θ₀) (f v₀)))
        (𝓝 θ₀ ×ˢ 𝓝 v₀) (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.1 h2).comp tendsto_snd
    simpa using a1.add a2
  refine squeeze_zero (fun x => dist_nonneg) (fun x => ?_) hsq
  calc dist (twoSample (κ x.1) (f x.2)) (twoSample (κ θ₀) (f v₀))
      ≤ dist (twoSample (κ x.1) (f x.2)) (twoSample (κ θ₀) (f x.2)) +
        dist (twoSample (κ θ₀) (f x.2)) (twoSample (κ θ₀) (f v₀)) := dist_triangle _ _ _
    _ ≤ 2 * probabilityTV (κ x.1) (κ θ₀) + dist (twoSample (κ θ₀) (f x.2)) (twoSample (κ θ₀) (f v₀)) := by
        gcongr
        rw [Real.dist_eq]
        exact abs_twoSample_sub_le (κ x.1) (κ θ₀) (hf x.2)

theorem tendsto_seq_of_continuousAt {Θ V : Type*} [TopologicalSpace Θ] [TopologicalSpace V] {f : Θ → V → ℝ}
    {θ : Θ} {v : V} (θs : ℕ → Θ) (vs : ℕ → V) (hθ : Tendsto θs atTop (𝓝 θ)) (hv : Tendsto vs atTop (𝓝 v))
    (h : ContinuousAt (fun x : Θ × V => f x.1 x.2) (θ, v)) :
    Tendsto (fun n => f (θs n) (vs n)) atTop (𝓝 (f θ v)) :=
  h.tendsto.comp (hθ.prodMk_nhds hv)

end NlsGge.Pressure.S10D



-- ===== S10E_body.lean =====

/-!
`Bfun` = B(θ,v,c) of eq. (pressure-two-sample) for the PR-08 joint kernel; Borel in `c`, in `[0,1]`, jointly continuous in `(θ,v)`
at good collars (PR-08 (3) + D1/D2); `bLine`, `bCirc` = `b`, `b_L` (line and circle collar marginals, PR-09 (2b)); continuity of `bLine`,
the diagonal limit, positivity, and the uniform bound (A5).  Environment: P15 base + R-4 copies + S7/S10 inlines. ===== -/

namespace NlsGge.Pressure.S10E

open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Specification NlsGge.Specification.PR08Support
open NlsGge.Specification.SonnetBR3
open NlsGge.Pressure NlsGge.Pressure.S7 NlsGge.Probability
open scoped ENNReal ContDiff

section Defs

variable (t : FiniteTiltParameters) (R : CollaredRegion) (χ : R.CutoffData (SonnetBR3.sigmaStar t.p))
  (cell : R.AuxiliaryCellData χ)

/-- `w ↦ Σ_ℓ v_ℓ H_{j_ℓ}(c,w)` (the observable of eq. pressure-two-sample). -/
def chargeObs (v : Fin t.d → ℝ) (c : SmoothField R.collarPatch) (w : SmoothField R.interiorPatch) : ℝ :=
  ∑ ℓ : Fin t.d, v ℓ * localChargeIncrement R χ cell (physicalWeight t.p_gt_two t.reference_convex)
    (t.indices ℓ) (c, w)

theorem measurable_chargeObs (v : Fin t.d → ℝ) :
    Measurable (Function.uncurry (chargeObs t R χ cell v)) := by
  have e : Function.uncurry (chargeObs t R χ cell v) = fun p : SmoothField R.collarPatch × SmoothField R.interiorPatch =>
      ∑ ℓ : Fin t.d, v ℓ * localChargeIncrement R χ cell (physicalWeight t.p_gt_two t.reference_convex)
        (t.indices ℓ) p := by
    funext p; rfl
  rw [e]
  exact Finset.measurable_sum _ fun ℓ _ => measurable_const.mul
    (measurable_localChargeIncrement R χ cell (physicalWeight t.p_gt_two t.reference_convex) (t.indices ℓ))

/-- `B(θ,v,c)`. -/
def Bfun (θ v : Fin t.d → ℝ) (c : SmoothField R.collarPatch) : ℝ :=
  twoSample (pr08Kernel t R χ cell (θ, c)) (chargeObs t R χ cell v c)

theorem measurable_Bfun (θ v : Fin t.d → ℝ) : Measurable (Bfun t R χ cell θ v) := by
  have h := S10D.measurable_twoSample_dep
    ((pr08Kernel t R χ cell).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id))
    (F := chargeObs t R χ cell v) (measurable_chargeObs t R χ cell v)
  have e : Bfun t R χ cell θ v = fun c => twoSample
      (((pr08Kernel t R χ cell).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id)) c)
      (chargeObs t R χ cell v c) := by
    funext c
    simp [Bfun, Kernel.comap_apply]
  rw [e]
  exact h

theorem Bfun_nonneg (θ v : Fin t.d → ℝ) (c : SmoothField R.collarPatch) : 0 ≤ Bfun t R χ cell θ v c :=
  twoSample_nonneg _ _

theorem Bfun_le_one (θ v : Fin t.d → ℝ) (c : SmoothField R.collarPatch) : Bfun t R χ cell θ v c ≤ 1 :=
  twoSample_le_one _ ((measurable_chargeObs t R χ cell v).comp measurable_prodMk_left)

theorem continuousAt_Bfun (c : SmoothField R.collarPatch) (hc : c ∈ pr08Good t R χ cell)
    (x₀ : (Fin t.d → ℝ) × (Fin t.d → ℝ)) :
    ContinuousAt (fun x : (Fin t.d → ℝ) × (Fin t.d → ℝ) => Bfun t R χ cell x.1 x.2 c) x₀ := by
  obtain ⟨θ₀, v₀⟩ := x₀
  exact S10D.twoSample_family_continuousAt (fun θ => pr08Kernel t R χ cell (θ, c))
    (fun v => chargeObs t R χ cell v c)
    (fun v => (measurable_chargeObs t R χ cell v).comp measurable_prodMk_left)
    (fun w => continuous_finsetSum _ fun ℓ _ => (continuous_apply ℓ).mul continuous_const)
    θ₀ v₀ (pr08Kernel_tv_continuous t R χ cell c hc θ₀)

/-- `b(θ,v)`: the line collar marginal average of `B`. -/
def bLine (x : (Fin t.d → ℝ) × (Fin t.d → ℝ)) : ℝ :=
  ∫ c, Bfun t R χ cell x.1 x.2 c ∂(patchMarginal (finiteTiltLineLaw t x.1) R.collarPatch : Measure (SmoothField R.collarPatch))

/-- `b_L(θ,v)`: the circle collar marginal average of `B` (`0` if `L ≤ 0`). -/
def bCirc (L : ℝ) (x : (Fin t.d → ℝ) × (Fin t.d → ℝ)) : ℝ :=
  if h : 0 < L then
    ∫ c, Bfun t R χ cell x.1 x.2 c ∂(patchMarginal (periodicTiltLineView t x.1 L h) R.collarPatch :
      Measure (SmoothField R.collarPatch))
  else 0

theorem collarPatch_bounded : Bornology.IsBounded (R.collarPatch : Set ℝ) :=
  (NlsGge.Specification.SP05M2.isBounded_padded R).subset
    (SetLike.coe_subset_coe.mpr R.collars_subset_padded)

theorem ae_good_line (θ : Fin t.d → ℝ) :
    ∀ᵐ c ∂(patchMarginal (finiteTiltLineLaw t θ) R.collarPatch : Measure (SmoothField R.collarPatch)),
      c ∈ pr08Good t R χ cell := by
  have h := pr08Good_full t R χ cell (finiteTiltLineLaw t θ) (PR09Concrete.lineLaw_commonClass t θ)
  rw [ae_iff]
  have hm := (measurableSet_pr08Good t R χ cell).compl
  show ((finiteTiltLineLaw t θ : Measure SmoothLocal).map
    (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤))) (pr08Good t R χ cell)ᶜ = 0
  rw [Measure.map_apply (SmoothField.continuous_restrict (le_top : R.collarPatch ≤ ⊤)).measurable hm]
  exact h

theorem tv_line (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ) (hθ : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n => probabilityTV
        (patchMarginal (finiteTiltLineLaw t (θs n)) R.collarPatch : Measure (SmoothField R.collarPatch))
        (patchMarginal (finiteTiltLineLaw t θ) R.collarPatch : Measure (SmoothField R.collarPatch)))
      atTop (𝓝 0) := by
  have h := varying_parameter_local_tv_limit t θs θ hθ (fun n => finiteTiltLineLaw t (θs n))
    (Or.inl fun n => rfl)
  exact (h.2.1 R.collarPatch (collarPatch_bounded R)).2

theorem tv_circ (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ) (hθ : Tendsto θs atTop (𝓝 θ)) (Ls : ℕ → ℝ)
    (hL : ∀ n, 0 < Ls n) (hLt : Tendsto Ls atTop atTop) :
    Tendsto (fun n => probabilityTV
        (patchMarginal (periodicTiltLineView t (θs n) (Ls n) (hL n)) R.collarPatch :
          Measure (SmoothField R.collarPatch))
        (patchMarginal (finiteTiltLineLaw t θ) R.collarPatch : Measure (SmoothField R.collarPatch)))
      atTop (𝓝 0) := by
  have h := varying_parameter_local_tv_limit t θs θ hθ (fun n => periodicTiltLineView t (θs n) (Ls n) (hL n))
    (Or.inr ⟨Ls, hL, hLt, fun n => rfl⟩)
  exact (h.2.1 R.collarPatch (collarPatch_bounded R)).2

theorem Bfun_ae_tendsto (θs vs : ℕ → Fin t.d → ℝ) (θ v : Fin t.d → ℝ) (hθ : Tendsto θs atTop (𝓝 θ))
    (hv : Tendsto vs atTop (𝓝 v)) :
    ∀ᵐ c ∂(patchMarginal (finiteTiltLineLaw t θ) R.collarPatch : Measure (SmoothField R.collarPatch)),
      Tendsto (fun n => Bfun t R χ cell (θs n) (vs n) c) atTop (𝓝 (Bfun t R χ cell θ v c)) := by
  refine (ae_good_line t R χ cell θ).mono fun c hc => ?_
  exact S10D.tendsto_seq_of_continuousAt (f := fun θ v => Bfun t R χ cell θ v c) θs vs hθ hv
    (continuousAt_Bfun t R χ cell c hc (θ, v))

theorem integral_Bfun_tendsto (θs vs : ℕ → Fin t.d → ℝ) (θ v : Fin t.d → ℝ) (hθ : Tendsto θs atTop (𝓝 θ))
    (hv : Tendsto vs atTop (𝓝 v))
    (πn : ℕ → Measure (SmoothField R.collarPatch)) [∀ n, IsProbabilityMeasure (πn n)]
    (hTV : Tendsto (fun n => probabilityTV (πn n)
        (patchMarginal (finiteTiltLineLaw t θ) R.collarPatch : Measure (SmoothField R.collarPatch)))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ c, Bfun t R χ cell (θs n) (vs n) c ∂(πn n)) atTop
      (𝓝 (bLine t R χ cell (θ, v))) := by
  have hBn : ∀ n, Measurable (fun c => Bfun t R χ cell (θs n) (vs n) c) := fun n => measurable_Bfun t R χ cell _ _
  have hB : Measurable (fun c => Bfun t R χ cell θ v c) := measurable_Bfun t R χ cell θ v
  have h0 : ∀ n c, 0 ≤ Bfun t R χ cell (θs n) (vs n) c := fun n c => Bfun_nonneg t R χ cell _ _ c
  have h1 : ∀ n c, Bfun t R χ cell (θs n) (vs n) c ≤ 1 := fun n c => Bfun_le_one t R χ cell _ _ c
  have hB0 : ∀ c, 0 ≤ Bfun t R χ cell θ v c := fun c => Bfun_nonneg t R χ cell _ _ c
  have hB1 : ∀ c, Bfun t R χ cell θ v c ≤ 1 := fun c => Bfun_le_one t R χ cell _ _ c
  exact S10D.integral_diag_tendsto hBn hB h0 h1 hB0 hB1 hTV (Bfun_ae_tendsto t R χ cell θs vs θ v hθ hv)

theorem bLine_tendsto (θs vs : ℕ → Fin t.d → ℝ) (θ v : Fin t.d → ℝ) (hθ : Tendsto θs atTop (𝓝 θ))
    (hv : Tendsto vs atTop (𝓝 v)) :
    Tendsto (fun n => bLine t R χ cell (θs n, vs n)) atTop (𝓝 (bLine t R χ cell (θ, v))) :=
  integral_Bfun_tendsto t R χ cell θs vs θ v hθ hv
    (fun n => (patchMarginal (finiteTiltLineLaw t (θs n)) R.collarPatch : Measure (SmoothField R.collarPatch)))
    (tv_line t R θs θ hθ)

theorem bLine_continuous : Continuous (bLine t R χ cell) := by
  refine continuous_iff_seqContinuous.2 fun xs x hx => ?_
  exact bLine_tendsto t R χ cell (fun n => (xs n).1) (fun n => (xs n).2) x.1 x.2
    ((continuous_fst.tendsto x).comp hx) ((continuous_snd.tendsto x).comp hx)

theorem bCirc_tendsto (θs vs : ℕ → Fin t.d → ℝ) (Ls : ℕ → ℝ) (θ v : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (hv : Tendsto vs atTop (𝓝 v)) (hL : Tendsto Ls atTop atTop) :
    Tendsto (fun n => bCirc t R χ cell (Ls n) (θs n, vs n)) atTop (𝓝 (bLine t R χ cell (θ, v))) := by
  obtain ⟨N, hN⟩ := (hL.eventually_gt_atTop 0).exists_forall_of_atTop
  have hL' : ∀ n, 0 < Ls (n + N) := fun n => hN _ (Nat.le_add_left N n)
  have hθ' : Tendsto (fun n => θs (n + N)) atTop (𝓝 θ) := hθ.comp (tendsto_add_atTop_nat N)
  have hv' : Tendsto (fun n => vs (n + N)) atTop (𝓝 v) := hv.comp (tendsto_add_atTop_nat N)
  have hLt : Tendsto (fun n => Ls (n + N)) atTop atTop := hL.comp (tendsto_add_atTop_nat N)
  have h := integral_Bfun_tendsto t R χ cell (fun n => θs (n + N)) (fun n => vs (n + N)) θ v hθ' hv'
    (fun n => (patchMarginal (periodicTiltLineView t (θs (n + N)) (Ls (n + N)) (hL' n)) R.collarPatch :
      Measure (SmoothField R.collarPatch)))
    (tv_circ t R (fun n => θs (n + N)) θ hθ' (fun n => Ls (n + N)) hL' hLt)
  rw [← tendsto_add_atTop_iff_nat N]
  refine h.congr fun n => ?_
  simp only [bCirc, dif_pos (hL' n)]

end Defs

end NlsGge.Pressure.S10E



-- ===== S10F_body.lean =====

/-!
`Bfun_pos_ae`: B(θ,v,c) > 0 for π_θ-a.e. collar (source 06:59-92 + 06:104-106); `bLine_pos`; `exists_uniform_b_lower`:
the uniform lower bound b_L ≥ δ on K × unit sphere for L ≥ L₁ (source 06:118-125, via A5). ===== -/

namespace NlsGge.Pressure.S10E

open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Specification NlsGge.Specification.PR08Support
open NlsGge.Specification.SonnetBR3
open NlsGge.Pressure NlsGge.Pressure.S7 NlsGge.Probability
open scoped ENNReal ContDiff

section Closing

variable (t : FiniteTiltParameters) (R : CollaredRegion) (χ : R.CutoffData (SonnetBR3.sigmaStar t.p))
  (cell : R.AuxiliaryCellData χ)

theorem Bfun_pos_ae (hint : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ R.interior) (θ v : Fin t.d → ℝ)
    (hv : ∃ ℓ, v ℓ ≠ 0) :
    ∀ᵐ c ∂(patchMarginal (finiteTiltLineLaw t θ) R.collarPatch : Measure (SmoothField R.collarPatch)),
      0 < Bfun t R χ cell θ v c := by
  obtain ⟨a, b, hab, hsub⟩ := hint
  obtain ⟨φ, hφd, hφc, hφs, ⟨x₀, hx₀, hφx₀⟩, hφE⟩ :=
    NlsGge.Pressure.S10B.exists_gevrey_test t.p_gt_two t.reference_convex a b hab
  have hφs' : tsupport φ ⊆ R.interior := hφs.trans hsub
  set f : ℚ → ℝ → ℂ := fun r x => (((r : ℚ) : ℝ) : ℂ) * φ x with hfdef
  have hf : ∀ r, ContDiff ℝ ∞ (f r) := fun r => contDiff_const.mul hφd
  have hfc : ∀ r, HasCompactSupport (f r) := fun r => hφc.mul_left
  have hfs : ∀ r, tsupport (f r) ⊆ R.interior := fun r =>
    (tsupport_mul_subset_right (f := fun _ => (((r : ℚ) : ℝ) : ℂ)) (g := φ)).trans hφs'
  have hE : ∀ r : ℚ, ∀ (T : ℝ), 0 < T → ∀ a' : ℝ, tsupport (f r) ⊆ Set.Ioo a' (a' + T) →
      NlsGge.Thermodynamic.GaussianLocalization.intrinsicEnergy (evenSeries (physicalCorrection t.physicalCoefficients t.a₀ t.a₂))
        (t.reference_convex.evenSeries_pos (lt_trans (by norm_num) t.p_gt_two)) T (f r) < ⊤ :=
    fun r T hT a' h => hφE ((r : ℚ) : ℝ) T hT a' h
  have hqm := NlsGge.Pressure.S10B.tilted_translate_qmp t.p_gt_two t.b_pos t.reference_convex R f hf hfc hfs hE
    (finiteTiltLineLaw t θ : Measure SmoothLocal) (PR09Concrete.lineLaw_commonClass t θ)
    ((pr08Kernel t R χ cell).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id))
    (pr08Good t R χ cell)
    (fun c hc => by simpa [Kernel.comap_apply] using pr08Kernel_equiv t R χ cell θ c hc)
  have hgood := ae_good_line t R χ cell θ
  filter_upwards [hqm, hgood] with c hc1 hc2
  have hqmp : ∀ r : ℚ, Measure.QuasiMeasurePreserving
      (fun w => interiorShift R hφd hφs' ((r : ℚ) : ℝ) w) (pr08Kernel t R χ cell (θ, c))
      (pr08Kernel t R χ cell (θ, c)) := by
    intro r
    have h := hc1 hc2 r
    simp only [Kernel.comap_apply] at h
    have hfun : (fun w : SmoothField R.interiorPatch => interiorShift R hφd hφs' ((r : ℚ) : ℝ) w) =
        (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v
          (NlsGge.Pressure.S10B.phiInt R (f r) (hf r))) := by
      funext w
      exact (NlsGge.Pressure.S10.addSmoothField_phiInt_eq R hφd hφs' ((r : ℚ) : ℝ) w).symm
    rw [hfun]
    exact h
  have hq1 : gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c
      {v | (c, v) ∈ R.admissibleCollarPairs χ cell (physicalWeight t.p_gt_two t.reference_convex)} = 1 :=
    (pr08Good_mem t R χ cell c hc2 θ).1
  have hmeas : MeasurableSet {v : SmoothField R.interiorPatch |
      (c, v) ∈ R.admissibleCollarPairs χ cell (physicalWeight t.p_gt_two t.reference_convex)} :=
    (R.measurableSet_admissibleCollarPairs χ cell (physicalWeight t.p_gt_two t.reference_convex)).preimage
      measurable_prodMk_left
  have hadmq : ∀ᵐ w ∂(gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c),
      (c, w) ∈ R.admissibleCollarPairs χ cell (physicalWeight t.p_gt_two t.reference_convex) := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hmeas).2 hq1
  have hadm : ∀ᵐ w ∂(pr08Kernel t R χ cell (θ, c)),
      (c, w) ∈ R.admissibleCollarPairs χ cell (physicalWeight t.p_gt_two t.reference_convex) :=
    (pr08Kernel_equiv t R χ cell θ c hc2).1.ae_le hadmq
  exact NlsGge.Pressure.S10.tilted_charge_twoSample_pos t.p_gt_two t.reference_convex R χ cell t.indices
    t.indices_injective v hv hφd hφs' ⟨x₀, hsub hx₀, hφx₀⟩ c (pr08Kernel t R χ cell (θ, c)) hadm hqmp

theorem bLine_pos (hint : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ R.interior) (θ v : Fin t.d → ℝ)
    (hv : ∃ ℓ, v ℓ ≠ 0) : 0 < bLine t R χ cell (θ, v) := by
  have hB := Bfun_pos_ae t R χ cell hint θ v hv
  set π := (patchMarginal (finiteTiltLineLaw t θ) R.collarPatch : Measure (SmoothField R.collarPatch)) with hπ
  refine lt_of_le_of_ne (integral_nonneg fun c => Bfun_nonneg t R χ cell θ v c) (fun h0 => ?_)
  have hint' : Integrable (Bfun t R χ cell θ v) π :=
    Integrable.of_bound (measurable_Bfun t R χ cell θ v).aestronglyMeasurable 1
      (Eventually.of_forall fun c => by
        rw [Real.norm_of_nonneg (Bfun_nonneg t R χ cell θ v c)]; exact Bfun_le_one t R χ cell θ v c)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun c => Bfun_nonneg t R χ cell θ v c) hint').1 h0.symm
  obtain ⟨c, hc1, hc2⟩ := (hB.and h1).exists
  exact absurd hc2 hc1.ne'

theorem isCompact_unitSphere (d : ℕ) : IsCompact {v : Fin d → ℝ | ∑ ℓ, v ℓ ^ 2 = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_finsetSum _ fun ℓ _ => (continuous_apply ℓ).pow 2) continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin d → ℝ)) (r := 1)).subset fun v hv => ?_
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun ℓ => ?_
  have h : v ℓ ^ 2 ≤ 1 := by
    calc v ℓ ^ 2 ≤ ∑ i, v i ^ 2 := Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ ℓ)
      _ = 1 := hv
  rw [Real.norm_eq_abs]
  exact sq_le_one_iff_abs_le_one _ |>.1 h

theorem exists_uniform_b_lower (hint : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ R.interior)
    (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∀ θ ∈ K, ∀ v : Fin t.d → ℝ, ∑ ℓ, v ℓ ^ 2 = 1 →
      δ ≤ bCirc t R χ cell L (θ, v) := by
  have hT : IsCompact (K ×ˢ {v : Fin t.d → ℝ | ∑ ℓ, v ℓ ^ 2 = 1}) := hK.prod (isCompact_unitSphere t.d)
  have hnz : ∀ v : Fin t.d → ℝ, ∑ ℓ, v ℓ ^ 2 = 1 → ∃ ℓ, v ℓ ≠ 0 := by
    intro v hv
    by_contra h
    push Not at h
    simp [h] at hv
  obtain ⟨δ, hδ, L₁, h⟩ := S7.exists_uniform_lower hT (bLine t R χ cell)
    (bLine_continuous t R χ cell).continuousOn
    (fun x hx => bLine_pos t R χ cell hint x.1 x.2 (hnz x.2 hx.2))
    (fun L x => bCirc t R χ cell L x)
    (fun xs Ls x₀ hx₀ hxs hL hlim => by
      have := bCirc_tendsto t R χ cell (fun n => (xs n).1) (fun n => (xs n).2) Ls x₀.1 x₀.2
        ((continuous_fst.tendsto x₀).comp hlim) ((continuous_snd.tendsto x₀).comp hlim) hL
      exact this)
  exact ⟨δ, hδ, L₁, fun L hL θ hθ v hv => h L hL (θ, v) ⟨hθ, hv⟩⟩

end Closing

end NlsGge.Pressure.S10E



-- ===== S10G_body.lean =====

/-!
uniform lower bound `b_L ≥ δ` (S10E.exists_uniform_b_lower) and the multi-cell bound `MultiCellBound` (source 06:136-175: the
steps S6-S9 -- union region, product factorization, charge decomposition, total variance, translation invariance -- NOT yet

9a11ed24).  Conditional theorem only: NOT a completion of PR-10. ===== -/

namespace NlsGge.Pressure.S10G

open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3
open scoped ENNReal ContDiff

section
variable (t : FiniteTiltParameters) (R : CollaredRegion) (χ : R.CutoffData (SonnetBR3.sigmaStar t.p))
  (cell : R.AuxiliaryCellData χ)

/-- The multi-cell lower bound `Var ≥ (⌊L/2⌋/2) b_L(θ,v)` for unit `v`, `L ≥ 4` (source 06:136-175). -/
def MultiCellBound : Prop :=
  ∀ (L : ℝ) (hL : 0 < L), 4 ≤ L → ∀ (θ v : Fin t.d → ℝ), ∑ ℓ, v ℓ ^ 2 = 1 →
    ((⌊L / 2⌋₊ : ℝ) / 2) * S10E.bCirc t R χ cell L (θ, v) ≤
      ProbabilityTheory.variance (fun u : SmoothPeriodic L =>
        ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) (finiteTiltLaw' t θ L hL)

theorem extensive_charge_variance_lower_bound_of_cells
    (hint : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ R.interior) (hcells : MultiCellBound t R χ cell)
    (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    ∃ LK : ℝ, ∃ cK : ℝ, 0 < cK ∧
      ∀ (L : ℝ) (hL : 0 < L), LK ≤ L → ∀ θ ∈ K, ∀ v : Fin t.d → ℝ,
        cK * L * ∑ ℓ : Fin t.d, v ℓ ^ 2 ≤
          ProbabilityTheory.variance (fun u : SmoothPeriodic L =>
            ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) (finiteTiltLaw' t θ L hL) := by
  obtain ⟨δ, hδ, L₁, hL₁⟩ := S10E.exists_uniform_b_lower t R χ cell hint K hK
  refine ⟨max L₁ 4, δ / 8, by positivity, fun L hL hLK θ hθ v => ?_⟩
  have hL4 : 4 ≤ L := le_trans (le_max_right _ _) hLK
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hLK
  set N : ℝ := ∑ ℓ : Fin t.d, v ℓ ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun ℓ _ => sq_nonneg _
  rcases hN0.eq_or_lt with hN00 | hNpos
  · rw [← hN00, mul_zero]
    exact ProbabilityTheory.variance_nonneg _ _
  · set s : ℝ := Real.sqrt N with hs
    have hspos : 0 < s := Real.sqrt_pos.2 hNpos
    have hs2 : s ^ 2 = N := Real.sq_sqrt hN0
    set v' : Fin t.d → ℝ := fun ℓ => v ℓ / s with hv'
    have hv'unit : ∑ ℓ, v' ℓ ^ 2 = 1 := by
      simp only [hv', div_pow]
      rw [← Finset.sum_div, ← hN, ← hs2]
      exact div_self (by positivity)
    have hZ : (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) =
        fun u => s * ∑ ℓ : Fin t.d, v' ℓ * periodCharge (t.indices ℓ) L u.val.toFun := by
      funext u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp only [hv']
      field_simp
    have hvar : ProbabilityTheory.variance (fun u : SmoothPeriodic L =>
        ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) (finiteTiltLaw' t θ L hL) =
        s ^ 2 * ProbabilityTheory.variance (fun u : SmoothPeriodic L =>
          ∑ ℓ : Fin t.d, v' ℓ * periodCharge (t.indices ℓ) L u.val.toFun) (finiteTiltLaw' t θ L hL) := by
      rw [hZ]
      exact ProbabilityTheory.variance_const_mul s _ _
    have hb := hL₁ L hL1 θ hθ v' hv'unit
    have hc := hcells L hL hL4 θ v' hv'unit
    have hfl : L / 4 ≤ (⌊L / 2⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (L / 2)
      linarith
    have hM : (L / 4) / 2 * δ ≤ ((⌊L / 2⌋₊ : ℝ) / 2) * S10E.bCirc t R χ cell L (θ, v') := by
      have h1 : (L / 4) / 2 ≤ (⌊L / 2⌋₊ : ℝ) / 2 := by linarith
      calc (L / 4) / 2 * δ ≤ (⌊L / 2⌋₊ : ℝ) / 2 * δ := by gcongr
        _ ≤ _ := by gcongr
    rw [hvar, ← hs2]
    have hs2pos : 0 ≤ s ^ 2 := sq_nonneg s
    calc δ / 8 * L * s ^ 2 = s ^ 2 * ((L / 4) / 2 * δ) := by ring
      _ ≤ s ^ 2 * ((⌊L / 2⌋₊ : ℝ) / 2 * S10E.bCirc t R χ cell L (θ, v')) := by gcongr
      _ ≤ _ := by gcongr
end

end NlsGge.Pressure.S10G


-- ===== R2Translate.lean 89151555 (verbatim) =====
/-!
review required.  Source 06_pressure_convexity.tex:165-185 ("translation invariance identifies their conditional
versions almost surely").  Route: the a.e. TRANSLATION IDENTITY (not the per-cell-bound alternative).
For a single rational component `d'` (padded length < L) which is the translate by `ξ` of a region `R` (`ShiftLE` both
ways), with cutoff and auxiliary cell translated (`hχ`, `hper`, `horig`), the PR-08 kernel of `d'` evaluated at the
collar of `u` equals, for `μ_{θ,L}`-a.e. `u`, the pushforward under the interior translation of the PR-08 kernel of `R`
at the translated collar.  Proof = PR-08's reviewed construction (`pr08Kernel` is `tiltedCollarKernel`, rfl, ruling
R-1 / D-43) + the reviewed D-29 support lemmas already in the environment:
`SP05CanonP4b.PR07C.tiltedCollarKernel_translate_ae` (pointwise translation of the construction, a.e. under the
Gaussian collar law, which rests on the Gaussian collar kernel's translation `gk_translate_ae` = version uniqueness +
Gaussian translation invariance) and `SP05CanonP3.PR07C.canonical_component_collar_ac` (the collar law of the
canonical periodic law `μ_{θ,L}` is ≪ the Gaussian collar law), with `PR07Asm.tiltLaw_finiteTiltLaw'`. ===== -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Specification.SP05CanonP4b

namespace P13R2

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Pressure

/-- `SP01R4.componentRegion` (PR-08's) and `SP05R1.componentRegion` (D-29's) are the same region. -/
theorem componentRegion_eq (d : RationalCollaredInterval) :
    SP01R4.componentRegion d = SP05R1.componentRegion d := rfl

/-- **R-2.** Translated cell kernels agree `μ_{θ,L}`-a.s. with the translate of one cell kernel. -/
theorem pr08Kernel_translate_ae (t : FiniteTiltParameters) {R : CollaredRegion} (d' : RationalCollaredInterval)
    {ξ : ℝ} (hs : ShiftLE R (SP01R4.componentRegion d') ξ) (hs' : ShiftLE (SP01R4.componentRegion d') R (-ξ))
    (χ : R.CutoffData (sigmaStar t.p)) (χ' : (SP01R4.componentRegion d').CutoffData (sigmaStar t.p))
    (hχ : ∀ x, χ'.toFun x = χ.toFun (x - ξ))
    (cell : R.AuxiliaryCellData χ) (cell' : (SP01R4.componentRegion d').AuxiliaryCellData χ')
    (hper : cell'.period = cell.period) (horig : cell'.origin = cell.origin + ξ)
    (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (hlen : ((d'.right + d'.rightWidth : ℚ) : ℝ) - ((d'.left - d'.leftWidth : ℚ) : ℝ) < L) :
    ∀ᵐ u ∂(finiteTiltLaw' t θ L hL),
      NlsGge.Pressure.pr08Kernel t (SP01R4.componentRegion d') χ' cell'
          (θ, SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val) =
        (NlsGge.Pressure.pr08Kernel t R χ cell
          (θ, translateSmoothField (V := R.collarPatch) (U := (SP01R4.componentRegion d').collarPatch) ξ hs.hC
            (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val))).map
          (translateSmoothField (V := (SP01R4.componentRegion d').interiorPatch) (U := R.interiorPatch) (-ξ)
            hs'.hA) := by
  have hμ := finiteTiltLaw'_isProbability t θ L hL
  have hcan := NlsGge.Pressure.PR07Asm.tiltLaw_finiteTiltLaw' t θ L hL
  have hac := SP05CanonP3.PR07C.canonical_component_collar_ac t.p_gt_two t.b_pos t.physicalCoefficients
    t.reference_convex t.indices θ L hL (finiteTiltLaw' t θ L hL) hμ hcan d' hlen
  have hK0 := SP05CanonP4b.PR07C.tiltedCollarKernel_translate_ae t.p_gt_two t.b_pos t.reference_convex t.indices θ
    hs hs' χ χ' hχ cell cell' hper horig
  exact ae_of_ae_map ((SmoothField.continuous_restrict _).measurable.comp measurable_subtype_coe).aemeasurable
    (hac.ae_le hK0)

end P13R2

end NlsGge.Specification.SP05CanonP4b


-- ===== S14A_body.lean =====
/-!
the exact multi-cell charge decomposition.  `charge_decompP_multi` is the several-component analogue of
`PR08Support.charge_decompP` (same statement shape, one auxiliary cell per component): the proof telescopes along
hybrid fields `M + (lifted sum of cell pieces of W - M)` and applies `charge_decompP` to the single component
`componentRegion i` at each step.  No statement of an existing declaration is changed. ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1 NlsGge.Specification.SP05C2
open NlsGge.Specification.PR08Support

/-- The components of a collared region, as a finite index type. -/
abbrev Cmp (U : CollaredRegion) : Type := {x // x ∈ U.components}

/-- The restriction of `D` to the open interior interval of `c` (zero elsewhere). -/
def cellPiece (c : RationalCollaredInterval) (D : ℝ → ℂ) : ℝ → ℂ :=
  fun x => if x ∈ Set.Ioo (c.left : ℝ) (c.right : ℝ) then D x else 0

/-- The charge `Q_{2j,T}` of the cutoff cell field `x ↦ χ(x+o) X(x+o)` of one component (right-hand side shape of
`charge_decompP`). -/
def auxCharge {σ : ℝ} (r : CollaredRegion) (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ) (j : ℕ) {L : ℝ}
    (X : SmoothPeriodic L) : ℝ :=
  periodCharge j cell.period (fun x => ((χ.toFun (x + cell.origin) : ℝ) : ℂ) * X.val.toFun (x + cell.origin))

theorem Icc_subset_padded (c : RationalCollaredInterval) {x : ℝ} (hx : x ∈ Set.Icc (c.left : ℝ) c.right) :
    x ∈ c.padded := by
  have hl : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
  have hr : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
  simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith [hx.1, hx.2]

theorem closure_component_interior (c : RationalCollaredInterval) :
    closure (SP01R4.componentRegion c).interior = Set.Icc (c.left : ℝ) c.right := by
  rw [CollaredRegion.closure_interior_eq]
  simp [SP01R4.componentRegion]

theorem component_padded_subset (U : CollaredRegion) {c : RationalCollaredInterval} (hc : c ∈ U.components) :
    (SP01R4.componentRegion c).padded ⊆ U.padded := by
  intro x hx
  have : x ∈ c.padded := by simpa [SP01R4.componentRegion, CollaredRegion.padded] using hx
  exact Set.mem_iUnion₂.mpr ⟨c, hc, this⟩

theorem Icc_subset_closure_interior (U : CollaredRegion) {c : RationalCollaredInterval} (hc : c ∈ U.components) :
    Set.Icc (c.left : ℝ) c.right ⊆ closure U.interior := by
  rw [U.closure_interior_eq]
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩

theorem not_mem_closure_interior_of_padded (U : CollaredRegion) {c : RationalCollaredInterval}
    (hc : c ∈ U.components) {x : ℝ} (hx : x ∈ c.padded) (hxI : x ∉ Set.Icc (c.left : ℝ) c.right) :
    x ∉ closure U.interior := by
  intro h
  rw [U.closure_interior_eq] at h
  obtain ⟨c', hc', hx'⟩ := Set.mem_iUnion₂.mp h
  by_cases hcc : c' = c
  · subst hcc
    exact hxI hx'
  · exact Set.disjoint_left.1 (U.disjoint_padded c' hc' c hc hcc) (Icc_subset_padded c' hx') hx

/-- `D` vanishes on the padded neighbourhood of `c` off the open interior interval, if it vanishes off the closure
of the interior of `U`, and is continuous. -/
theorem D_zero_of_padded (U : CollaredRegion) {c : RationalCollaredInterval} (hc : c ∈ U.components)
    (D : ℝ → ℂ) (hDc : Continuous D) (hD0 : ∀ x, x ∉ closure U.interior → D x = 0)
    {x : ℝ} (hx : x ∈ c.padded) (hxI : x ∉ Set.Ioo (c.left : ℝ) c.right) : D x = 0 := by
  by_cases hxI' : x ∈ Set.Icc (c.left : ℝ) c.right
  · have hl : (0 : ℝ) < c.leftWidth := by exact_mod_cast c.leftWidth_pos
    have hr : (0 : ℝ) < c.rightWidth := by exact_mod_cast c.rightWidth_pos
    have hlr : (c.left : ℝ) < c.right := by exact_mod_cast c.left_lt_right
    have hcl : IsClosed {y | D y = 0} := isClosed_eq hDc continuous_const
    have hends : x = c.left ∨ x = c.right := by
      by_contra hne
      push_neg at hne
      exact hxI ⟨lt_of_le_of_ne hxI'.1 (Ne.symm hne.1), lt_of_le_of_ne hxI'.2 hne.2⟩
    rcases hends with rfl | rfl
    · have hsub : Set.Ioo (((c.left - c.leftWidth : ℚ) : ℝ)) (c.left : ℝ) ⊆ {y | D y = 0} := by
        intro y hy
        refine hD0 y (not_mem_closure_interior_of_padded U hc ?_ ?_)
        · simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add] at hy ⊢
          constructor <;> linarith [hy.1, hy.2]
        · intro hy'
          exact absurd hy.2 (not_lt.2 hy'.1)
      have hne : (((c.left - c.leftWidth : ℚ) : ℝ)) ≠ (c.left : ℝ) := by
        simp only [Rat.cast_sub]; linarith
      have hmem : (c.left : ℝ) ∈ closure (Set.Ioo (((c.left - c.leftWidth : ℚ) : ℝ)) (c.left : ℝ)) := by
        rw [closure_Ioo hne]
        refine ⟨?_, le_rfl⟩
        simp only [Rat.cast_sub]; linarith
      exact closure_minimal hsub hcl hmem
    · have hsub : Set.Ioo (c.right : ℝ) (((c.right + c.rightWidth : ℚ) : ℝ)) ⊆ {y | D y = 0} := by
        intro y hy
        refine hD0 y (not_mem_closure_interior_of_padded U hc ?_ ?_)
        · simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add] at hy ⊢
          constructor <;> linarith [hy.1, hy.2]
        · intro hy'
          exact absurd hy.1 (not_lt.2 hy'.2)
      have hne : (c.right : ℝ) ≠ (((c.right + c.rightWidth : ℚ) : ℝ)) := by
        simp only [Rat.cast_add]; linarith
      have hmem : (c.right : ℝ) ∈ closure (Set.Ioo (c.right : ℝ) (((c.right + c.rightWidth : ℚ) : ℝ))) := by
        rw [closure_Ioo hne]
        refine ⟨le_rfl, ?_⟩
        simp only [Rat.cast_add]; linarith
      exact closure_minimal hsub hcl hmem
  · exact hD0 x (not_mem_closure_interior_of_padded U hc hx hxI')

theorem cellPiece_eq_of_padded (U : CollaredRegion) {c : RationalCollaredInterval} (hc : c ∈ U.components)
    (D : ℝ → ℂ) (hDc : Continuous D) (hD0 : ∀ x, x ∉ closure U.interior → D x = 0)
    {x : ℝ} (hx : x ∈ c.padded) : cellPiece c D x = D x := by
  unfold cellPiece
  split_ifs with h
  · rfl
  · exact (D_zero_of_padded U hc D hDc hD0 hx h).symm

theorem cellPiece_eq_zero_of_not_Icc (c : RationalCollaredInterval) (D : ℝ → ℂ) {x : ℝ}
    (hx : x ∉ Set.Icc (c.left : ℝ) c.right) : cellPiece c D x = 0 := by
  unfold cellPiece
  rw [if_neg]
  exact fun h => hx (Set.Ioo_subset_Icc_self h)

theorem cellPiece_contDiff (U : CollaredRegion) {c : RationalCollaredInterval} (hc : c ∈ U.components)
    (D : ℝ → ℂ) (hD : ContDiff ℝ ∞ D) (hD0 : ∀ x, x ∉ closure U.interior → D x = 0) :
    ContDiff ℝ ∞ (cellPiece c D) := by
  rw [contDiff_iff_contDiffAt]
  intro x0
  by_cases hx0 : x0 ∈ c.padded
  · have hopen : IsOpen (c.padded) := isOpen_Ioo
    have hev : cellPiece c D =ᶠ[𝓝 x0] D := by
      filter_upwards [hopen.mem_nhds hx0] with x hx
      exact cellPiece_eq_of_padded U hc D hD.continuous hD0 hx
    exact hD.contDiffAt.congr_of_eventuallyEq hev
  · have hx1 : x0 ∈ (Set.Icc (c.left : ℝ) c.right)ᶜ := fun h => hx0 (Icc_subset_padded c h)
    have hev : cellPiece c D =ᶠ[𝓝 x0] fun _ => (0 : ℂ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx1] with x hx
      exact cellPiece_eq_zero_of_not_Icc c D hx
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev

/-- A different component's piece vanishes on the padded neighbourhood of `c`. -/
theorem cellPiece_eq_zero_of_ne (U : CollaredRegion) {c c' : RationalCollaredInterval} (hc : c ∈ U.components)
    (hc' : c' ∈ U.components) (hne : c' ≠ c) (D : ℝ → ℂ) {x : ℝ} (hx : x ∈ c.padded) :
    cellPiece c' D x = 0 := by
  refine cellPiece_eq_zero_of_not_Icc c' D fun h => ?_
  exact Set.disjoint_left.1 (U.disjoint_padded c' hc' c hc hne) (Icc_subset_padded c' h) hx

section Hyb

variable (U : CollaredRegion) {L : ℝ} (a : ℝ) (hL : 0 < L) (W M : SmoothPeriodic L)

/-- the summed cell pieces over a set `S` of components -/
def pieceSum (S : Finset (Cmp U)) : ℝ → ℂ := fun y => ∑ i ∈ S, cellPiece i.1 (hcellO a L W M) y

variable (hAint : closure U.interior ⊆ Set.Ioo a (a + L))
  (hv : ∀ x ∈ (cellExtO U.interior a L : Set ℝ), M.val.toFun x = W.val.toFun x)

include hAint hv in
theorem pieceSum_contDiff (S : Finset (Cmp U)) : ContDiff ℝ ∞ (pieceSum U a W M S) := by
  have hD := hcellO_contDiff hAint W M hv
  have hD0 : ∀ x, x ∉ closure U.interior → hcellO a L W M x = 0 := fun x hx => hcellO_eq_zero_off hAint W M hv x hx
  have : pieceSum U a W M S = fun y => ∑ i ∈ S, cellPiece i.1 (hcellO a L W M) y := rfl
  rw [this]
  exact ContDiff.sum fun i _ => cellPiece_contDiff U i.2 _ hD hD0

include hAint hv in
theorem pieceSum_zero_off (S : Finset (Cmp U)) {x : ℝ} (hx : x ∉ closure U.interior) : pieceSum U a W M S x = 0 := by
  unfold pieceSum
  refine Finset.sum_eq_zero fun i _ => cellPiece_eq_zero_of_not_Icc _ _ fun h => hx (Icc_subset_closure_interior U i.2 h)

include hAint hv in
theorem pieceSum_tsupport (S : Finset (Cmp U)) : tsupport (pieceSum U a W M S) ⊆ Set.Ioo a (a + L) := by
  refine (closure_minimal ?_ isClosed_closure).trans hAint
  intro x hx
  by_contra h
  exact hx (pieceSum_zero_off U a W M hAint hv S h)

include hAint hv in
theorem hybFun_contDiff (S : Finset (Cmp U)) :
    ContDiff ℝ ∞ (fun x => M.val.toFun x + cellPeriodicLift L a hL (pieceSum U a W M S) x) :=
  (smoothPeriodic_contDiff L M).add
    (NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L a hL _ (pieceSum_contDiff U a W M hAint hv S)
      (pieceSum_tsupport U a W M hAint hv S))

include hAint hv in
/-- the hybrid field `M + lift (Σ_{i ∈ S} piece_i (W - M))` -/
def hyb (S : Finset (Cmp U)) : SmoothPeriodic L :=
  ⟨SmoothField.ofContDiff _ (hybFun_contDiff U a hL W M hAint hv S), by
    intro x
    show M.val.toFun (x + L) + cellPeriodicLift L a hL (pieceSum U a W M S) (x + L) =
      M.val.toFun x + cellPeriodicLift L a hL (pieceSum U a W M S) x
    rw [M.property x, cellPeriodicLift_periodic L a hL _ x]⟩

include hAint hv in
theorem hyb_apply (S : Finset (Cmp U)) (x : ℝ) :
    (hyb U a hL W M hAint hv S).val.toFun x =
      M.val.toFun x + cellPeriodicLift L a hL (pieceSum U a W M S) x := rfl

include hAint hv in
theorem hyb_empty : (hyb U a hL W M hAint hv ∅).val.toFun = M.val.toFun := by
  funext x
  rw [hyb_apply]
  have h0 := cellPeriodicLift_diffO L a hL (fun _ => (0 : ℂ)) (fun _ => rfl) rfl x
  have : pieceSum U a W M ∅ = fun y => if y ∈ Set.Ioo a (a + L) then (fun _ => (0 : ℂ)) y else 0 := by
    funext y
    simp [pieceSum]
  rw [this, h0, add_zero]

include hAint hv in
theorem hyb_of_mem_Ioo (S : Finset (Cmp U)) {x : ℝ} (hx : x ∈ Set.Ioo a (a + L)) :
    (hyb U a hL W M hAint hv S).val.toFun x = M.val.toFun x + pieceSum U a W M S x := by
  rw [hyb_apply, cellPeriodicLift_eq_of_mem_Ioo L a hL _ hx]

include hAint hv in
theorem sum_cellPiece_eq (y : ℝ) : pieceSum U a W M Finset.univ y = hcellO a L W M y := by
  classical
  have hD := hcellO_contDiff hAint W M hv
  have hD0 : ∀ x, x ∉ closure U.interior → hcellO a L W M x = 0 := fun x hx => hcellO_eq_zero_off hAint W M hv x hx
  unfold pieceSum
  by_cases hy : ∃ i : Cmp U, y ∈ Set.Ioo (i.1.left : ℝ) i.1.right
  · obtain ⟨i0, hi0⟩ := hy
    have hypad : y ∈ i0.1.padded := Icc_subset_padded _ (Set.Ioo_subset_Icc_self hi0)
    rw [Finset.sum_eq_single i0]
    · exact cellPiece_eq_of_padded U i0.2 _ hD.continuous hD0 hypad
    · intro i _ hne
      exact cellPiece_eq_zero_of_ne U i0.2 i.2 (fun h => hne (Subtype.ext h)) _ hypad
    · exact fun h => absurd (Finset.mem_univ _) h
  · push_neg at hy
    have h1 : ∀ i : Cmp U, cellPiece i.1 (hcellO a L W M) y = 0 := fun i => by
      unfold cellPiece; rw [if_neg (hy i)]
    simp only [h1, Finset.sum_const_zero]
    by_cases hcl : y ∈ closure U.interior
    · rw [U.closure_interior_eq] at hcl
      obtain ⟨c', hc', hyc⟩ := Set.mem_iUnion₂.mp hcl
      exact (D_zero_of_padded U hc' _ hD.continuous hD0 (Icc_subset_padded c' hyc) (hy ⟨c', hc'⟩)).symm
    · exact (hD0 y hcl).symm

include hAint hv in
theorem hyb_univ : (hyb U a hL W M hAint hv Finset.univ).val.toFun = W.val.toFun := by
  funext x
  rw [hyb_apply]
  have hpiece : pieceSum U a W M Finset.univ = fun y => if y ∈ Set.Ioo a (a + L) then
      (fun x => W.val.toFun x - M.val.toFun x) y else 0 := by
    funext y
    rw [sum_cellPiece_eq U a W M hAint hv y]
    rfl
  have hper : Function.Periodic (fun x => W.val.toFun x - M.val.toFun x) L := fun x => by
    show W.val.toFun (x + L) - M.val.toFun (x + L) = W.val.toFun x - M.val.toFun x
    rw [W.property x, M.property x]
  have hz := diff_zero_at_endpointO hAint W M hv hL
  rw [hpiece, cellPeriodicLift_diffO L a hL _ hper hz x]
  ring

open Classical in
include hAint hv in
/-- On the padded neighbourhood of component `i0`, the hybrid is `W` if `i0 ∈ S` and `M` otherwise. -/
theorem hyb_of_padded (S : Finset (Cmp U)) (i0 : Cmp U) (hP : U.padded ⊆ Set.Ioo a (a + L)) {x : ℝ}
    (hx : x ∈ i0.1.padded) :
    (hyb U a hL W M hAint hv S).val.toFun x = if i0 ∈ S then W.val.toFun x else M.val.toFun x := by
  have hxI : x ∈ Set.Ioo a (a + L) := hP (Set.mem_iUnion₂.mpr ⟨i0.1, i0.2, hx⟩)
  have hD := hcellO_contDiff hAint W M hv
  have hD0 : ∀ x, x ∉ closure U.interior → hcellO a L W M x = 0 := fun x hx => hcellO_eq_zero_off hAint W M hv x hx
  rw [hyb_of_mem_Ioo U a hL W M hAint hv S hxI]
  have hps : pieceSum U a W M S x = if i0 ∈ S then hcellO a L W M x else 0 := by
    unfold pieceSum
    by_cases hS : i0 ∈ S
    · rw [if_pos hS, Finset.sum_eq_single_of_mem i0 hS]
      · exact cellPiece_eq_of_padded U i0.2 _ hD.continuous hD0 hx
      · intro i _ hne
        exact cellPiece_eq_zero_of_ne U i0.2 i.2 (fun h => hne (Subtype.ext h)) _ hx
    · rw [if_neg hS]
      refine Finset.sum_eq_zero fun i hi => ?_
      exact cellPiece_eq_zero_of_ne U i0.2 i.2 (fun h => hS (by
        have : i = i0 := Subtype.ext h
        rw [← this]; exact hi)) _ hx
  rw [hps]
  by_cases hS : i0 ∈ S
  · simp only [if_pos hS, hcellO, if_pos hxI]
    ring
  · simp [hS]

end Hyb

section Main

variable {σ : ℝ} (U : CollaredRegion)
  (χ : ∀ i : Cmp U, (SP01R4.componentRegion i.1).CutoffData σ)
  (cell : ∀ i : Cmp U, (SP01R4.componentRegion i.1).AuxiliaryCellData (χ i))

/-- **Multi-cell charge decomposition** (several-component analogue of `charge_decompP`). -/
theorem charge_decompP_multi {L : ℝ} (a : ℝ) (hL : 0 < L) (hP : U.padded ⊆ Set.Ioo a (a + L))
    (W M : SmoothPeriodic L)
    (hv : ∀ x ∈ (cellExtO U.interior a L : Set ℝ), M.val.toFun x = W.val.toFun x) (j : ℕ) :
    periodCharge j L W.val.toFun - periodCharge j L M.val.toFun =
      ∑ i : Cmp U, (auxCharge _ (χ i) (cell i) j W - auxCharge _ (χ i) (cell i) j M) := by
  classical
  have hAint : closure U.interior ⊆ Set.Ioo a (a + L) := U.closure_interior_subset_padded.trans hP
  -- telescoping along the hybrids
  have key : ∀ S : Finset (Cmp U),
      periodCharge j L (hyb U a hL W M hAint hv S).val.toFun - periodCharge j L M.val.toFun =
        ∑ i ∈ S, (auxCharge _ (χ i) (cell i) j W - auxCharge _ (χ i) (cell i) j M) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [hyb_empty U a hL W M hAint hv]
      simp
    | insert i0 S hi0 ih =>
      rw [Finset.sum_insert hi0, ← ih]
      have hsub := component_padded_subset U i0.2
      have hP' : (SP01R4.componentRegion i0.1).padded ⊆ Set.Ioo a (a + L) := hsub.trans hP
      have hv' : ∀ x ∈ (cellExtO (SP01R4.componentRegion i0.1).interior a L : Set ℝ),
          (hyb U a hL W M hAint hv S).val.toFun x = (hyb U a hL W M hAint hv (insert i0 S)).val.toFun x := by
        intro x hx
        have hxI : x ∈ Set.Ioo a (a + L) := hx.1
        have hxn : x ∉ Set.Icc (i0.1.left : ℝ) i0.1.right := by
          have := hx.2
          rwa [closure_component_interior] at this
        rw [hyb_of_mem_Ioo U a hL W M hAint hv S hxI, hyb_of_mem_Ioo U a hL W M hAint hv _ hxI]
        have : pieceSum U a W M (insert i0 S) x = pieceSum U a W M S x := by
          unfold pieceSum
          rw [Finset.sum_insert hi0, cellPiece_eq_zero_of_not_Icc _ _ hxn, zero_add]
        rw [this]
      have hdec := charge_decompP (SP01R4.componentRegion i0.1) (χ i0) (cell i0) a hL hP'
        (hyb U a hL W M hAint hv (insert i0 S)) (hyb U a hL W M hAint hv S) hv' j
      -- identify the auxiliary charges
      have hA1 : auxCharge _ (χ i0) (cell i0) j (hyb U a hL W M hAint hv (insert i0 S)) =
          auxCharge _ (χ i0) (cell i0) j W := by
        unfold auxCharge
        congr 1
        funext x
        by_cases hx : x + (cell i0).origin ∈ i0.1.padded
        · rw [hyb_of_padded U a hL W M hAint hv _ i0 hP hx, if_pos (Finset.mem_insert_self i0 S)]
        · have : (χ i0).toFun (x + (cell i0).origin) = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h => hx (by
              have := (χ i0).support_subset h
              simpa [SP01R4.componentRegion, CollaredRegion.padded] using this))
          simp [this]
      have hA2 : auxCharge _ (χ i0) (cell i0) j (hyb U a hL W M hAint hv S) =
          auxCharge _ (χ i0) (cell i0) j M := by
        unfold auxCharge
        congr 1
        funext x
        by_cases hx : x + (cell i0).origin ∈ i0.1.padded
        · rw [hyb_of_padded U a hL W M hAint hv _ i0 hP hx, if_neg hi0]
        · have : (χ i0).toFun (x + (cell i0).origin) = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h => hx (by
              have := (χ i0).support_subset h
              simpa [SP01R4.componentRegion, CollaredRegion.padded] using this))
          simp [this]
      have hdec' : periodCharge j L (hyb U a hL W M hAint hv (insert i0 S)).val.toFun -
          periodCharge j L (hyb U a hL W M hAint hv S).val.toFun =
          auxCharge _ (χ i0) (cell i0) j (hyb U a hL W M hAint hv (insert i0 S)) -
            auxCharge _ (χ i0) (cell i0) j (hyb U a hL W M hAint hv S) := hdec
      rw [hA1, hA2] at hdec'
      linarith [hdec']
  have h := key Finset.univ
  rw [show (W.val.toFun) = (hyb U a hL W M hAint hv Finset.univ).val.toFun from (hyb_univ U a hL W M hAint hv).symm]
  exact h

end Main

end NlsGge.Pressure.S14


-- ===== S14B_body.lean =====
/-!
`RchargeU` = `Q_{2j,L}(M u) - sum_i Q_{2j,T_i}(F_i(M u))` for the level-`s` conditional mean `M` given the open exterior of the union;
its `circSig`-measurability (copy of `Rcharge_measurable`) and the gamma-a.s. decomposition (copy of `charge_decomp_ae` with
`charge_decompP_multi`). ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Pressure.S14

section RU
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Thermodynamic.GaussianLocalization NlsGge.Specification NlsGge.Specification.SonnetBR3
open NlsGge.Specification.SP05R1 NlsGge.Specification.SP05C2 NlsGge.Specification.PR08Support

local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
  (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (U : CollaredRegion)
  (χ : ∀ i : Cmp U, (SP01R4.componentRegion i.1).CutoffData (sigmaStar p))
  (cell : ∀ i : Cmp U, (SP01R4.componentRegion i.1).AuxiliaryCellData (χ i))

/-- exterior remainder of the union of cells -/
def RchargeU (L : ℝ) (hL : 0 < L) (s o : ℝ) (j : ℕ) (u : SmoothPeriodic L) : ℝ :=
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  periodCharge j L (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s
      (cellExtO U.interior o L) u).val.toFun -
    ∑ i : Cmp U, periodCharge j (cell i).period (FldC (χ i) (cell i) (condMeanS p b hp hb
      (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO U.interior o L) u))

theorem RchargeU_measurable (L : ℝ) (hL : 0 < L) (s o : ℝ) (j : ℕ)
    (hO : ∀ x ∈ ((cellExtO U.interior o L : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ U.interior) :
    @Measurable (SmoothPeriodic L) ℝ CS[U, L, o] _
      (RchargeU hp hb β a₀ a₂ hsc U χ cell L hL s o j) := by
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  have hle : smoothRestrictionSigma L (cellExtO U.interior o L) ≤ CS[U, L, o] :=
    (NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig U L o _ hO).comap_le
  have hM : @Measurable (SmoothPeriodic L) (SmoothPeriodic L) CS[U, L, o] (borel (SmoothPeriodic L))
      (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO U.interior o L)) :=
    (measurable_condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO U.interior o L)).mono hle le_rfl
  have hM' : @Measurable (SmoothPeriodic L) (SmoothPeriodic L) CS[U, L, o] Subtype.instMeasurableSpace
      (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO U.interior o L)) :=
    hM.mono le_rfl (BorelSpace.measurable_eq (α := SmoothPeriodic L)).le
  have h1 : @Measurable (SmoothPeriodic L) ℝ CS[U, L, o] _ (fun u => periodCharge j L
      (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO U.interior o L) u).val.toFun) :=
    ((NlsGge.Specification.measurable_periodCharge L j).comp (measurable_subtype_coe)).comp hM'
  have h2 : ∀ i : Cmp U, @Measurable (SmoothPeriodic L) ℝ CS[U, L, o] _ (fun u => periodCharge j (cell i).period
      (FldC (χ i) (cell i) (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL s (cellExtO U.interior o L) u))) :=
    fun i => (FldC_charge_measurable (χ i) (cell i) L (cell i).period j).comp hM'
  exact h1.sub (Finset.measurable_sum (m := CS[U, L, o]) _ fun i _ => h2 i)

/-- gamma-a.s. multi-cell charge decomposition `Q_{2j,L}(u) = sum_i Q_{2j,T_i}(F_i u) + RchargeU u`. -/
theorem charge_decomp_multi_ae (L : ℝ) (hL : 0 < L) (o : ℝ) (hpad : (U.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (j : ℕ) :
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      periodCharge j L (u : SmoothPeriodic L).val.toFun =
        ∑ i : Cmp U, periodCharge j (cell i).period (FldC (χ i) (cell i) u) +
          RchargeU hp hb β a₀ a₂ hsc U χ cell L hL (sStar p) o j u := by
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  obtain ⟨hs₁, -⟩ := sStar_bounds hp
  have hv := condMeanS_eq_on_open p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) hs₁
    (cellExtO U.interior o L)
  filter_upwards [hv] with u hvu
  have heq := charge_decompP_multi U χ cell o hL hpad u
    (condMeanS p b hp hb (physicalCorrection β a₀ a₂) hsc L hL (sStar p) (cellExtO U.interior o L) u) hvu j
  unfold RchargeU
  simp only [auxCharge, Finset.sum_sub_distrib] at heq
  unfold FldC
  linarith [heq]

end RU

end NlsGge.Pressure.S14


-- ===== S14C_body.lean =====
/-!
(source 06:165-168 "finitely many localized charges have finite second moments", via MO-02): the POINTWISE polynomial bound
`|Q_{2j,T}(chi u)| <= C (1 + sup-jet_{<= j, [-R,R]}(u))^d` for the cutoff cell field, from `density_eq_eval_rhoPoly`
(`rhoPoly j` is a real polynomial in the jets of order `<= j`) and the Leibniz rule.  The moment integration is in stage D. ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.Specification

theorem poly_eval_bound {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : ι → ℝ) (M : ℝ), 0 ≤ M → (∀ i, |y i| ≤ M) →
      |MvPolynomial.eval y P| ≤ C * (1 + M) ^ P.totalDegree := by
  classical
  refine ⟨∑ s ∈ P.support, |P.coeff s|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun y M hM hy => ?_⟩
  rw [MvPolynomial.eval_eq']
  calc |∑ s ∈ P.support, P.coeff s * ∏ i, y i ^ s i|
      ≤ ∑ s ∈ P.support, |P.coeff s * ∏ i, y i ^ s i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.support, |P.coeff s| * (1 + M) ^ P.totalDegree := by
        refine Finset.sum_le_sum fun s hs => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : |∏ i, y i ^ s i| ≤ ∏ i, M ^ s i := by
          rw [Finset.abs_prod]
          gcongr with i _
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
        have h2 : ∏ i, M ^ s i = M ^ (∑ i, s i) := Finset.prod_pow_eq_pow_sum _ _ _
        have h3 : (∑ i, s i) ≤ P.totalDegree := by
          have := MvPolynomial.le_totalDegree hs
          simpa [Finsupp.sum_fintype] using this
        calc |∏ i, y i ^ s i| ≤ M ^ (∑ i, s i) := h1.trans h2.le
          _ ≤ (1 + M) ^ (∑ i, s i) := pow_le_pow_left₀ hM (by linarith) _
          _ ≤ (1 + M) ^ P.totalDegree := pow_le_pow_right₀ (by linarith) h3
    _ = _ := by rw [← Finset.sum_mul]

/-- jets of order `≤ j` of the cutoff cell field are bounded by the sup-jet of `u` times a constant -/
theorem cutoff_jet_bound {σ : ℝ} {r : CollaredRegion} (χ : r.CutoffData σ) (j : ℕ) (R : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : SmoothLocal) (Jr : ℝ), 0 ≤ Jr →
      (∀ k ≤ j, ∀ y ∈ Set.Icc (-R) R, ‖iteratedDeriv k u.toFun y‖ ≤ Jr) →
      ∀ y ∈ Set.Icc (-R) R, ∀ k ≤ j,
        ‖iteratedDeriv k (fun z => ((χ.toFun z : ℝ) : ℂ) * u.toFun z) y‖ ≤ D * Jr := by
  have hf : ContDiff ℝ ∞ (fun z => ((χ.toFun z : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp χ.gevrey.1
  have hB : ∀ i : ℕ, ∃ B : ℝ, ∀ y ∈ Set.Icc (-R) R, ‖iteratedDeriv i (fun z => ((χ.toFun z : ℝ) : ℂ)) y‖ ≤ B := by
    intro i
    have hc : Continuous (iteratedDeriv i (fun z => ((χ.toFun z : ℝ) : ℂ))) :=
      hf.continuous_iteratedDeriv i (by exact_mod_cast le_top)
    exact isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  choose B hB using hB
  refine ⟨2 ^ j * ∑ i ∈ Finset.range (j + 1), |B i|, by positivity, fun u Jr hJ hJu y hy k hk => ?_⟩
  have hu : ContDiff ℝ ∞ u.toFun := contDiffOn_univ.mp (by simpa using u.contDiffOn)
  have hmul : iteratedDeriv k (fun z => ((χ.toFun z : ℝ) : ℂ) * u.toFun z) y =
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i (fun z => ((χ.toFun z : ℝ) : ℂ)) y *
        iteratedDeriv (k - i) u.toFun y :=
    iteratedDeriv_fun_mul (ContDiffAt.of_le hf.contDiffAt (by exact_mod_cast le_top))
      (ContDiffAt.of_le hu.contDiffAt (by exact_mod_cast le_top))
  rw [hmul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1), ‖(k.choose i : ℂ) * iteratedDeriv i (fun z => ((χ.toFun z : ℝ) : ℂ)) y *
        iteratedDeriv (k - i) u.toFun y‖ ≤ 2 ^ j * |B i| * Jr := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 : (k.choose i : ℝ) ≤ 2 ^ j :=
      (Nat.cast_le.2 (Nat.choose_le_two_pow k i)).trans (by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk)
    have h2 : ‖iteratedDeriv i (fun z => ((χ.toFun z : ℝ) : ℂ)) y‖ ≤ |B i| := (hB i y hy).trans (le_abs_self _)
    have h3 := hJu (k - i) (by omega) y hy
    have hh : (k.choose i : ℝ) * ‖iteratedDeriv i (fun z => ((χ.toFun z : ℝ) : ℂ)) y‖ *
        ‖iteratedDeriv (k - i) u.toFun y‖ ≤ 2 ^ j * |B i| * Jr := by gcongr
    exact hh
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsum : ∑ i ∈ Finset.range (k + 1), |B i| ≤ ∑ i ∈ Finset.range (j + 1), |B i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun _ _ _ => abs_nonneg _
  have hpos : (0 : ℝ) ≤ 2 ^ j := by positivity
  have e : ∑ i ∈ Finset.range (k + 1), 2 ^ j * |B i| * Jr = (2 ^ j * ∑ i ∈ Finset.range (k + 1), |B i|) * Jr := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hpos) hJ

end NlsGge.Pressure.S14


-- ===== S14D_body.lean =====
/-!
localized charge: `‖Q_{2j,T}(chi u)‖ <= C (1 + J_{j,R}(u))^(d+1)` with `J` the `ENNReal` sup-jet of `pr07_smooth_moments`. ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.Specification

theorem charge_aux_bound {σ : ℝ} {r : CollaredRegion} (χ : r.CutoffData σ) (cell : r.AuxiliaryCellData χ) (j : ℕ) :
    ∃ (R C : ℝ) (d : ℕ), 0 < C ∧ 1 ≤ d ∧ ∀ u : SmoothLocal,
      (‖periodCharge j cell.period (fun x => ((χ.toFun (x + cell.origin) : ℝ) : ℂ) * u.toFun (x + cell.origin))‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal C * (1 + ⨆ k ∈ Finset.range (j + 1), ⨆ x ∈ Set.Icc (-R) R,
          (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)) ^ d := by
  have hT : 0 < cell.period := by linarith [cell.period_ge_one]
  set R : ℝ := |cell.origin| + |cell.origin + cell.period| with hR
  obtain ⟨D, hD0, hD⟩ := cutoff_jet_bound χ j R
  obtain ⟨Cp, hCp0, hCp⟩ := poly_eval_bound (NlsGge.Hierarchy.Positive.rhoPoly j)
  set dp := (NlsGge.Hierarchy.Positive.rhoPoly j).totalDegree with hdp
  refine ⟨R, cell.period * Cp * (1 + D) ^ dp + 1, dp + 1, by positivity, by omega, fun u => ?_⟩
  set J : ℝ≥0∞ := ⨆ k ∈ Finset.range (j + 1), ⨆ x ∈ Set.Icc (-R) R, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞) with hJ
  by_cases hJt : J = ⊤
  · rw [hJt]
    have : (1 + (⊤ : ℝ≥0∞)) ^ (dp + 1) = ⊤ := by simp
    rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  · set Jr : ℝ := J.toReal with hJr
    have hJr0 : 0 ≤ Jr := ENNReal.toReal_nonneg
    have hJu : ∀ k ≤ j, ∀ y ∈ Set.Icc (-R) R, ‖iteratedDeriv k u.toFun y‖ ≤ Jr := by
      intro k hk y hy
      have h1 : (‖iteratedDeriv k u.toFun y‖₊ : ℝ≥0∞) ≤ J :=
        le_iSup₂_of_le k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) (le_iSup₂_of_le y hy le_rfl)
      have h2 := ENNReal.toReal_mono hJt h1
      simpa using h2
    have hu : ContDiff ℝ ∞ u.toFun := contDiffOn_univ.mp (by simpa using u.contDiffOn)
    have hf : ContDiff ℝ ∞ (fun z => ((χ.toFun z : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp χ.gevrey.1
    set g : ℝ → ℂ := fun x => ((χ.toFun (x + cell.origin) : ℝ) : ℂ) * u.toFun (x + cell.origin) with hg
    have hgsm : ContDiff ℝ ∞ g := (hf.mul hu).comp (contDiff_id.add contDiff_const)
    have hgshift : ∀ k, iteratedDeriv k g = fun x => iteratedDeriv k (fun z => ((χ.toFun z : ℝ) : ℂ) * u.toFun z)
        (x + cell.origin) := fun k => iteratedDeriv_comp_add_const (n := k) (f := fun z => ((χ.toFun z : ℝ) : ℂ) * u.toFun z)
        (s := cell.origin)
    -- pointwise density bound on [0, T]
    have hdens : ∀ x ∈ Set.uIoc 0 cell.period, ‖density j g x‖ ≤ Cp * (1 + D * Jr) ^ dp := by
      intro x hx
      have hx' : x ∈ Set.Ioc 0 cell.period := by rwa [Set.uIoc_of_le hT.le] at hx
      have hxR : x + cell.origin ∈ Set.Icc (-R) R := by
        constructor
        · have := neg_abs_le cell.origin
          have := abs_nonneg (cell.origin + cell.period)
          linarith [hx'.1]
        · have := le_abs_self (cell.origin + cell.period)
          have := abs_nonneg cell.origin
          linarith [hx'.2]
      have hjets : ∀ v : Fin (j + 1) × Bool, |realJet j g x v| ≤ D * Jr := by
        intro v
        have hk : (v.1 : ℕ) ≤ j := Nat.lt_succ_iff.mp v.1.2
        have hb := hD u Jr hJr0 hJu (x + cell.origin) hxR v.1 hk
        rw [← congrFun (hgshift (v.1 : ℕ)) x] at hb
        refine le_trans ?_ hb
        unfold realJet
        split_ifs
        · exact Complex.abs_im_le_norm _
        · exact Complex.abs_re_le_norm _
      rw [density_eq_eval_rhoPoly hgsm j x, Real.norm_eq_abs]
      exact hCp _ _ (mul_nonneg hD0 hJr0) hjets
    have hQ : |periodCharge j cell.period g| ≤ Cp * (1 + D * Jr) ^ dp * cell.period := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := cell.period) hdens
      rw [sub_zero, abs_of_pos hT] at this
      simpa [periodCharge, Real.norm_eq_abs] using this
    have hreal : |periodCharge j cell.period g| ≤ (cell.period * Cp * (1 + D) ^ dp + 1) * (1 + Jr) ^ (dp + 1) := by
      refine hQ.trans ?_
      have h1 : (1 + D * Jr) ^ dp ≤ ((1 + D) ^ dp) * (1 + Jr) ^ dp := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hD0 hJr0]) _
      have h3 : 0 ≤ cell.period * Cp := by positivity
      have h4 : 0 ≤ cell.period * Cp * (1 + D) ^ dp := by positivity
      have h5 : (1 + Jr) ^ dp ≤ (1 + Jr) ^ (dp + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have h6 := pow_nonneg (show (0 : ℝ) ≤ 1 + Jr by linarith) (dp + 1)
      calc Cp * (1 + D * Jr) ^ dp * cell.period = (cell.period * Cp) * (1 + D * Jr) ^ dp := by ring
        _ ≤ (cell.period * Cp) * (((1 + D) ^ dp) * (1 + Jr) ^ dp) := by gcongr
        _ = (cell.period * Cp * (1 + D) ^ dp) * (1 + Jr) ^ dp := by ring
        _ ≤ (cell.period * Cp * (1 + D) ^ dp) * (1 + Jr) ^ (dp + 1) := by gcongr
        _ ≤ (cell.period * Cp * (1 + D) ^ dp + 1) * (1 + Jr) ^ (dp + 1) := by nlinarith
    have hJe : 1 + J = ENNReal.ofReal (1 + Jr) := by
      rw [ENNReal.ofReal_add zero_le_one hJr0, ENNReal.ofReal_one, hJr, ENNReal.ofReal_toReal hJt]
    rw [hJe, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    show ‖periodCharge j cell.period g‖ₑ ≤ _
    rw [← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hreal)

end NlsGge.Pressure.S14


-- ===== S14E_body.lean =====
/-!
the circle conditional identity at explicit thresholds (real and ENNReal forms) and the product factorization of the union
region's PR-08 kernel, for any collared region `U` and any period `L > padThr`.  Explicit-threshold copies of
`pr08_circle_entry` (via `tilted_circle_identity_explicit`, R-4/D-45) and of conjunct 3 of `pr08_circle_all`
(via `SP01C3.kernel_product_of_cond`); the only changes: the threshold `padThr R < L` replaces `L₀ ≤ L`, and the ENNReal
form `CondKernelId` is returned together with the real form. ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Pressure NlsGge.Probability

local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

/-- COPY of `pr08_circle_entry` (explicit threshold `padThr R < L`), both the ENNReal `CondKernelId` and the real form. -/
theorem circle_entry_both (t : FiniteTiltParameters) (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p))
    (cell : R.AuxiliaryCellData χ) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (hthr : NlsGge.Specification.SP05S1.padThr R < L) (o : ℝ) (hpad : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L)) :
    NlsGge.Pressure.S7.CondKernelId (finiteTiltLaw' t θ L hL) CS[R, L, o]
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val)
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val)
      ((pr08Kernel t R χ cell).comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id)) ∧
    (∀ f : SmoothField R.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothPeriodic L → ℝ, Measurable[CS[R, L, o]] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val) ∂(finiteTiltLaw' t θ L hL) =
          ∫ u, g u * (∫ v, f v ∂(pr08Kernel t R χ cell (θ, SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val)))
            ∂(finiteTiltLaw' t θ L hL)) := by
  haveI := finiteTiltLaw'_isProbability t θ L hL
  have hid := PR08Support.tilted_circle_identity_explicit t.p_gt_two t.b_pos t.physicalCoefficients t.a₀ t.a₂
    t.reference_convex R χ cell t.indices θ L hL hthr o hpad (fixedReferencePartition_lt_top t θ L hL)
    (finiteTiltLaw' t θ L hL) (fixedReferencePartition t θ L hL)⁻¹ rfl
  have hcond : NlsGge.Pressure.S7.CondKernelId (finiteTiltLaw' t θ L hL) CS[R, L, o]
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val)
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val)
      ((pr08Kernel t R χ cell).comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id)) :=
    fun G hG T hT => hid G hG T hT
  refine ⟨hcond, ?_⟩
  obtain ⟨hcellL, -⟩ := NlsGge.Specification.SP05B5.gk_exterior_explicit t.p_gt_two t.b_pos t.reference_convex R L hL hthr
  have hpc : (R.paddedPatch : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (L / 2) := subset_closure.trans hcellL
  have hmle : CS[R, L, o] ≤ NlsGge.Specification.SP05B5.circExt R L :=
    NlsGge.Specification.SP05C2.circSig_le_circExt R L o hL hpad hpc
  have hmle' : CS[R, L, o] ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
    hmle.trans (NlsGge.Specification.SP05B5.circExt_le R L)
  have hX : Measurable fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val :=
    (measurable_restrict_collar R).comp measurable_subtype_coe
  have hY : Measurable fun u : SmoothPeriodic L => SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u.val :=
    (NlsGge.InfiniteVolume.smooth_structure_maps_measurable.1 (le_top : R.interiorPatch ≤ ⊤)).comp
      measurable_subtype_coe
  intro f hf hfb g hg hgb
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  exact NlsGge.Specification.SP05C2P7b.real_of_enn CS[R, L, o] hmle' (finiteTiltLaw' t θ L hL) _ hX _ hY _ hcond g hg Cg
    (fun u => by rw [← Real.norm_eq_abs]; exact hCg u) f hf Cf (fun v => by rw [← Real.norm_eq_abs]; exact hCf v)

/-- COPY of conjunct 3 of `pr08_circle_all` (explicit thresholds): the finite-union factorization of the PR-08 kernel. -/
theorem product_factorization (t : FiniteTiltParameters) (U : CollaredRegion) (χU : U.CutoffData (sigmaStar t.p))
    (cellU : U.AuxiliaryCellData χU)
    (χc : ∀ i : {x // x ∈ U.components}, (SP01R4.componentRegion i.1).CutoffData (sigmaStar t.p))
    (cellc : ∀ i : {x // x ∈ U.components}, (SP01R4.componentRegion i.1).AuxiliaryCellData (χc i))
    (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) (o : ℝ) (hpad : (U.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (hthrU : NlsGge.Specification.SP05S1.padThr U < L)
    (hthrc : ∀ i : {x // x ∈ U.components}, NlsGge.Specification.SP05S1.padThr (SP01R4.componentRegion i.1) < L) :
    ∀ᵐ u ∂(finiteTiltLaw' t θ L hL),
      Measure.map (SP01R4.componentInteriorTuple U)
          (pr08Kernel t U χU cellU (θ, SmoothField.restrict (le_top : U.collarPatch ≤ ⊤) u.val)) =
        Measure.pi (fun i : {x // x ∈ U.components} => pr08Kernel t (SP01R4.componentRegion i.1) (χc i) (cellc i)
          (θ, SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val)) := by
  haveI := finiteTiltLaw'_isProbability t θ L hL
  have hpadi : ∀ i : {x // x ∈ U.components},
      ((SP01R4.componentRegion i.1).paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) :=
    fun i x hx => hpad (SP01C3.componentRegion_padded_le U i.2 hx)
  have HR := (circle_entry_both t U χU cellU θ L hL hthrU o hpad).2
  have Hi := fun i : {x // x ∈ U.components} =>
    (circle_entry_both t (SP01R4.componentRegion i.1) (χc i) (cellc i) θ L hL (hthrc i) o (hpadi i)).2
  have hm : ∀ i : {x // x ∈ U.components}, CS[U, L, o] ≤ CS[SP01R4.componentRegion i.1, L, o] :=
    fun i => NlsGge.Specification.SP05C2CircCopy.circSig_mono
      (fun x hx => SP01R4.componentRegion_interior_le U i.2 hx) L o
  have hmle : CS[U, L, o] ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
    iSup_le fun x => ((measurable_patch_eval (⊤ : TopologicalSpace.Opens ℝ) x.1).comp
      measurable_subtype_coe).comap_le
  have hcol := NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig U L o U.collarPatch fun x hx =>
      ⟨Set.Ioo_subset_Ico_self (hpad (SetLike.coe_subset_coe.mpr U.collars_subset_padded hx)),
        fun hi => (NlsGge.Specification.SP05G4.collarPatch_le_exteriorPatch U hx) (subset_closure hi)⟩
  have hXm : ∀ i j : {x // x ∈ U.components}, j ≠ i → Measurable[CS[SP01R4.componentRegion i.1, L, o]]
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : (SP01R4.componentRegion j.1).interiorPatch ≤ ⊤) u.1) := by
    intro i j hij
    refine NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig (SP01R4.componentRegion i.1) L o _ fun x hx => ?_
    have hxj : x ∈ j.1.interior := by
      have h : x ∈ (SP01R4.componentRegion j.1).interior := hx
      rwa [SP01C3.componentRegion_interior_eq] at h
    refine ⟨Set.Ioo_subset_Ico_self (hpadi j ((SP01R4.componentRegion j.1).interior_subset_padded hx)), ?_⟩
    rw [SP01C3.componentRegion_interior_eq]
    exact SP01C3.component_interiors_disjoint U i j hij hxj
  have hae := SP01C3.kernel_product_of_cond (finiteTiltLaw' t θ L hL) U o hm hmle
    ((pr08Kernel t U χU cellU).comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id))
    (fun i => (pr08Kernel t (SP01R4.componentRegion i.1) (χc i) (cellc i)).comap (fun x => (θ, x))
      (measurable_const.prodMk measurable_id))
    hcol hXm (fun f hf hfb g hg hgb => HR f hf hfb g hg hgb) (fun i f hf hfb g hg hgb => Hi i f hf hfb g hg hgb)
  have hae' := ae_of_ae_map ((SmoothField.continuous_restrict _).measurable.comp measurable_subtype_coe).aemeasurable hae
  filter_upwards [hae'] with u hu
  refine hu.trans ?_
  congr 1
  funext i
  simp only [Function.comp_apply, Kernel.comap_apply]
  rw [NlsGge.SP03.T27.restrict_restrict (le_top : U.collarPatch ≤ ⊤) (SP01R4.componentRegion_collar_le U i.2) u.val]

end NlsGge.Pressure.S14


-- ===== S14F_body.lean =====
/-!
localized charges (source 06:165-168): `Q_{2j,T}(F_chi u)` is in `L^2(mu_{theta,L})`, `L >= 1`.  Pointwise polynomial bound
(stage D) + `PR07.pr07_smooth_moments` (sup-jet moments uniform in `L >= 1`, here at the single parameter `theta`). ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05C2 NlsGge.Pressure NlsGge.Probability

/-- the `ENNReal` sup-jet functional of `pr07_smooth_moments` -/
def supJet (m : ℕ) (R : ℝ) (u : SmoothLocal) : ℝ≥0∞ :=
  ⨆ k ∈ Finset.range (m + 1), ⨆ x ∈ Set.Icc (-R) R, (‖iteratedDeriv k u.toFun x‖₊ : ℝ≥0∞)

theorem measurable_supJet (m : ℕ) (R : ℝ) : Measurable (supJet m R) := by
  have h : LowerSemicontinuous (supJet m R) := by
    unfold supJet
    refine lowerSemicontinuous_iSup fun k => lowerSemicontinuous_iSup fun _ => lowerSemicontinuous_iSup fun x =>
      lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous ?_
    exact ENNReal.continuous_coe.comp (continuous_nnnorm.comp (NlsGge.InfiniteVolume.continuous_jetEval k x))
  exact h.measurable

theorem localCharge_memLp (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) (hL1 : 1 ≤ L)
    {r : CollaredRegion} (χ : r.CutoffData (sigmaStar t.p)) (cell : r.AuxiliaryCellData χ) (j : ℕ) :
    MemLp (fun u : SmoothPeriodic L => periodCharge j cell.period (FldC χ cell u)) 2 (finiteTiltLaw' t θ L hL) := by
  haveI := finiteTiltLaw'_isProbability t θ L hL
  obtain ⟨R, C, d, hC, hd, hb⟩ := charge_aux_bound χ cell j
  obtain ⟨Cm, hCm, hM⟩ := PR07.pr07_smooth_moments t {θ} isCompact_singleton j R (2 * (d : ℝ))
    (by have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)
  have hmom := (hM θ rfl).1 L hL hL1
  have hQm : Measurable (fun u : SmoothPeriodic L => periodCharge j cell.period (FldC χ cell u)) :=
    NlsGge.Specification.PR08Support.FldC_charge_measurable χ cell L cell.period j
  rw [memLp_two_iff_integrable_sq hQm.aestronglyMeasurable]
  refine ⟨(hQm.pow_const 2).aestronglyMeasurable, ?_⟩
  -- the moment in terms of `μ`
  have hJm : Measurable (fun u : SmoothLocal => (supJet j R u) ^ (2 * (d : ℝ))) :=
    (measurable_supJet j R).pow_const _
  have hmom' : ∫⁻ u : SmoothPeriodic L, (supJet j R u.val) ^ (2 * (d : ℝ)) ∂(finiteTiltLaw' t θ L hL) ≤ Cm := by
    have := lintegral_map (μ := finiteTiltLaw' t θ L hL) hJm
      (measurable_subtype_coe (p := fun u : SmoothLocal => Function.Periodic u.toFun L))
    rw [← this]
    exact hmom
  have hpt : ∀ u : SmoothPeriodic L, ‖(periodCharge j cell.period (FldC χ cell u)) ^ 2‖ₑ ≤
      ENNReal.ofReal C ^ 2 * 2 ^ (2 * (d : ℝ)) * (1 + (supJet j R u.val) ^ (2 * (d : ℝ))) := by
    intro u
    have h1 := hb u.val
    have h2 : ‖(periodCharge j cell.period (FldC χ cell u)) ^ 2‖ₑ =
        ‖periodCharge j cell.period (FldC χ cell u)‖ₑ ^ 2 := by simp [enorm_pow]
    rw [h2]
    have h3 : (‖periodCharge j cell.period (FldC χ cell u)‖ₑ) ≤
        ENNReal.ofReal C * (1 + supJet j R u.val) ^ d := h1
    calc ‖periodCharge j cell.period (FldC χ cell u)‖ₑ ^ 2 ≤ (ENNReal.ofReal C * (1 + supJet j R u.val) ^ d) ^ 2 := by
          gcongr
      _ = ENNReal.ofReal C ^ 2 * (1 + supJet j R u.val) ^ (2 * (d : ℝ)) := by
          rw [mul_pow, ← pow_mul, mul_comm d 2]
          congr 1
          rw [← ENNReal.rpow_natCast]
          push_cast
          rfl
      _ ≤ ENNReal.ofReal C ^ 2 * (2 ^ (2 * (d : ℝ)) * (1 + (supJet j R u.val) ^ (2 * (d : ℝ)))) := by
          gcongr
          exact NlsGge.InfiniteVolume.Moments.P1MO02.rpow_one_add_le _ (by positivity)
      _ = _ := by ring
  have hK : ENNReal.ofReal C ^ 2 * 2 ^ (2 * (d : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
  have hint : ∫⁻ u : SmoothPeriodic L, ‖(periodCharge j cell.period (FldC χ cell u)) ^ 2‖ₑ ∂(finiteTiltLaw' t θ L hL) ≤
      ENNReal.ofReal C ^ 2 * 2 ^ (2 * (d : ℝ)) * (1 + Cm) := by
    calc _ ≤ ∫⁻ u : SmoothPeriodic L, ENNReal.ofReal C ^ 2 * 2 ^ (2 * (d : ℝ)) *
          (1 + (supJet j R u.val) ^ (2 * (d : ℝ))) ∂(finiteTiltLaw' t θ L hL) := lintegral_mono hpt
      _ = ENNReal.ofReal C ^ 2 * 2 ^ (2 * (d : ℝ)) *
          (1 + ∫⁻ u : SmoothPeriodic L, (supJet j R u.val) ^ (2 * (d : ℝ)) ∂(finiteTiltLaw' t θ L hL)) := by
          rw [lintegral_const_mul' _ _ hK, lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
      _ ≤ _ := by gcongr
  show ∫⁻ u, ‖(periodCharge j cell.period (FldC χ cell u)) ^ 2‖ₑ ∂(finiteTiltLaw' t θ L hL) < ⊤
  exact lt_of_le_of_lt hint (ENNReal.mul_lt_top hK.lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCm⟩))

end NlsGge.Pressure.S14


-- ===== S14G_body.lean =====
/-!
region `U` with explicit component data (no translation yet): conditional two-sample lower bound
`(1/2) sum_i E B_i(theta,v,c_i) <= Var (sum_l v_l Q_l)` under `mu_{theta,L}`, from `variance_ge_half_sum_twoSample_dep`
(S10A), `product_factorization`/`circle_entry_both` (S14E), `charge_decomp_multi_ae`/`RchargeU` (S14B), `localCharge_memLp` (S14F).
`chargeObs`/`Bfun` are verbatim copies of `S10E.chargeObs`/`S10E.Bfun` (the S10E text is not in this development environment). ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.PR08Support NlsGge.Pressure NlsGge.Pressure.S7 NlsGge.Probability
open NlsGge.Specification.SP05C2

local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

section Defs

variable (t : FiniteTiltParameters) (R : CollaredRegion) (χ : R.CutoffData (SonnetBR3.sigmaStar t.p))
  (cell : R.AuxiliaryCellData χ)

/-- COPY of `S10E.chargeObs`. -/
def chargeObs (v : Fin t.d → ℝ) (c : SmoothField R.collarPatch) (w : SmoothField R.interiorPatch) : ℝ :=
  ∑ ℓ : Fin t.d, v ℓ * localChargeIncrement R χ cell (physicalWeight t.p_gt_two t.reference_convex)
    (t.indices ℓ) (c, w)

theorem measurable_chargeObs (v : Fin t.d → ℝ) :
    Measurable (Function.uncurry (chargeObs t R χ cell v)) := by
  have e : Function.uncurry (chargeObs t R χ cell v) = fun p : SmoothField R.collarPatch × SmoothField R.interiorPatch =>
      ∑ ℓ : Fin t.d, v ℓ * localChargeIncrement R χ cell (physicalWeight t.p_gt_two t.reference_convex)
        (t.indices ℓ) p := by
    funext p; rfl
  rw [e]
  exact Finset.measurable_sum _ fun ℓ _ => measurable_const.mul
    (measurable_localChargeIncrement R χ cell (physicalWeight t.p_gt_two t.reference_convex) (t.indices ℓ))

/-- COPY of `S10E.Bfun`. -/
def Bfun (θ v : Fin t.d → ℝ) (c : SmoothField R.collarPatch) : ℝ :=
  twoSample (pr08Kernel t R χ cell (θ, c)) (chargeObs t R χ cell v c)

end Defs

theorem core_ge (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (hL1 : 1 ≤ L) (θ v : Fin t.d → ℝ)
    (U : CollaredRegion) (o : ℝ) (hpad : (U.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L))
    (hthrU : NlsGge.Specification.SP05S1.padThr U < L)
    (χU : U.CutoffData (sigmaStar t.p)) (cellU : U.AuxiliaryCellData χU)
    (χc : ∀ i : Cmp U, (SP01R4.componentRegion i.1).CutoffData (sigmaStar t.p))
    (cellc : ∀ i : Cmp U, (SP01R4.componentRegion i.1).AuxiliaryCellData (χc i))
    (hthrc : ∀ i : Cmp U, NlsGge.Specification.SP05S1.padThr (SP01R4.componentRegion i.1) < L)
    (hX : MemLp (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) 2
      (finiteTiltLaw' t θ L hL)) :
    (1 / 2) * ∑ i : Cmp U, ∫ u : SmoothPeriodic L, Bfun t (SP01R4.componentRegion i.1) (χc i) (cellc i) θ v
        (SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val) ∂(finiteTiltLaw' t θ L hL) ≤
      variance (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun)
        (finiteTiltLaw' t θ L hL) := by
  classical
  haveI hμ := finiteTiltLaw'_isProbability t θ L hL
  have hpadi : ∀ i : Cmp U, ((SP01R4.componentRegion i.1).paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) :=
    fun i x hx => hpad (SP01C3.componentRegion_padded_le U i.2 hx)
  -- geometry
  have hmleU : CS[U, L, o] ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
    iSup_le fun x => ((measurable_patch_eval (⊤ : TopologicalSpace.Opens ℝ) x.1).comp
      measurable_subtype_coe).comap_le
  have hcol := NlsGge.Specification.SP05C2CircCopy.measurable_restrict_circSig U L o U.collarPatch fun x hx =>
      ⟨Set.Ioo_subset_Ico_self (hpad (SetLike.coe_subset_coe.mpr U.collars_subset_padded hx)),
        fun hi => (NlsGge.Specification.SP05G4.collarPatch_le_exteriorPatch U hx) (subset_closure hi)⟩
  have hw : Measurable (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val) :=
    (NlsGge.InfiniteVolume.smooth_structure_maps_measurable.1 (le_top : U.interiorPatch ≤ ⊤)).comp
      measurable_subtype_coe
  have hci : ∀ i : Cmp U, Measurable[CS[U, L, o]]
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val) := by
    intro i
    have h : (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val) =
        (SmoothField.restrict (SP01R4.componentRegion_collar_le U i.2)) ∘
          (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : U.collarPatch ≤ ⊤) u.val) := by
      funext u
      exact (NlsGge.SP03.T27.restrict_restrict (le_top : U.collarPatch ≤ ⊤) (SP01R4.componentRegion_collar_le U i.2)
        u.val).symm
    rw [h]
    exact @Measurable.comp _ _ _ CS[U, L, o] _ _ _ _ (SmoothField.continuous_restrict _).measurable hcol
  have hτ : Measurable (SP01R4.componentInteriorTuple U) := SP01C3.measurable_componentInteriorTuple U
  -- the conditional-law identity and the product factorization
  obtain ⟨hcondU, -⟩ := circle_entry_both t U χU cellU θ L hL hthrU o hpad
  have hprod := product_factorization t U χU cellU χc cellc θ L hL o hpad hthrU hthrc
  -- absolute continuity and a.e. facts under `μ`
  have hac : finiteTiltLaw' t θ L hL ≪ physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos
      (physicalCorrection t.physicalCoefficients t.a₀ t.a₂) t.reference_convex L hL :=
    (withDensity_absolutelyContinuous _ _).smul_left _
  have hdec : ∀ᵐ u ∂(finiteTiltLaw' t θ L hL), ∀ ℓ : Fin t.d,
      periodCharge (t.indices ℓ) L u.val.toFun =
        ∑ i : Cmp U, periodCharge (t.indices ℓ) (cellc i).period (FldC (χc i) (cellc i) u) +
          RchargeU t.p_gt_two t.b_pos t.physicalCoefficients t.a₀ t.a₂ t.reference_convex U χc cellc L hL
            (sStar t.p) o (t.indices ℓ) u :=
    hac.ae_le (ae_all_iff.2 fun ℓ => charge_decomp_multi_ae t.p_gt_two t.b_pos t.physicalCoefficients t.a₀ t.a₂
      t.reference_convex U χc cellc L hL o hpad (t.indices ℓ))
  have hadm : ∀ i : Cmp U, ∀ᵐ u ∂(finiteTiltLaw' t θ L hL),
      NlsGge.Specification.SP05G1as.pairOf (SP01R4.componentRegion i.1) u.val ∈
        (SP01R4.componentRegion i.1).admissibleCollarPairs (χc i) (cellc i) (physicalWeight t.p_gt_two t.reference_convex) :=
    fun i => hac.ae_le (admissible_ae t.p_gt_two t.b_pos t.reference_convex (SP01R4.componentRegion i.1) (χc i) (cellc i)
      L hL (NlsGge.Specification.SP05B5.gk_exterior_explicit t.p_gt_two t.b_pos t.reference_convex _ L hL (hthrc i)).1)
  have hτi : ∀ (i : Cmp U) (u : SmoothPeriodic L), (SP01R4.componentInteriorTuple U
      (SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val)) i =
      SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).interiorPatch ≤ ⊤) u.val := fun i u =>
    NlsGge.SP03.T27.restrict_restrict (le_top : U.interiorPatch ≤ ⊤) (SP01R4.componentRegion_interior_le U i.2) u.val
  have hYae : ∀ i : Cmp U, ∀ᵐ u ∂(finiteTiltLaw' t θ L hL),
      chargeObs t (SP01R4.componentRegion i.1) (χc i) (cellc i) v
        (SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val)
        ((SP01R4.componentInteriorTuple U (SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val)) i) =
      ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) (cellc i).period (FldC (χc i) (cellc i) u) := by
    intro i
    filter_upwards [hadm i] with u hu
    unfold chargeObs
    rw [hτi i u]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    exact congrArg (fun x => v ℓ * x)
      (localChargeIncrement_eq_aux (SP01R4.componentRegion i.1) (χc i) (cellc i) _ (t.indices ℓ) u hu)
  have hYL2 : ∀ i : Cmp U, MemLp (fun u : SmoothPeriodic L => chargeObs t (SP01R4.componentRegion i.1) (χc i) (cellc i) v
        (SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val)
        ((SP01R4.componentInteriorTuple U (SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val)) i)) 2
      (finiteTiltLaw' t θ L hL) := by
    intro i
    have hsym : (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) (cellc i).period (FldC (χc i) (cellc i) u))
        =ᵐ[finiteTiltLaw' t θ L hL] (fun u : SmoothPeriodic L => chargeObs t (SP01R4.componentRegion i.1) (χc i) (cellc i) v
        (SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val)
        ((SP01R4.componentInteriorTuple U (SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val)) i)) := by
      filter_upwards [hYae i] with u hu using hu.symm
    refine MemLp.ae_eq hsym ?_
    exact memLp_finsetSum _ fun ℓ _ => (localCharge_memLp t θ L hL hL1 (χc i) (cellc i) (t.indices ℓ)).const_mul (v ℓ)
  -- the exterior term
  have hOcell : ∀ x ∈ ((NlsGge.Specification.SP05C2.cellExtO U.interior o L : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Ico o (o + L) ∧ x ∉ U.interior := fun x hx =>
    ⟨Set.Ioo_subset_Ico_self hx.1, fun hi => hx.2 (subset_closure hi)⟩
  have hC₀ : Measurable[CS[U, L, o]] (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ *
      RchargeU t.p_gt_two t.b_pos t.physicalCoefficients t.a₀ t.a₂ t.reference_convex U χc cellc L hL
        (sStar t.p) o (t.indices ℓ) u) :=
    Finset.measurable_sum (m := CS[U, L, o]) _ fun ℓ _ => measurable_const.mul
      (RchargeU_measurable t.p_gt_two t.b_pos t.physicalCoefficients t.a₀ t.a₂ t.reference_convex U χc cellc L hL
        (sStar t.p) o (t.indices ℓ) hOcell)
  have hF : (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) =ᵐ[finiteTiltLaw' t θ L hL]
      fun u => (∑ ℓ : Fin t.d, v ℓ * RchargeU t.p_gt_two t.b_pos t.physicalCoefficients t.a₀ t.a₂ t.reference_convex U χc
        cellc L hL (sStar t.p) o (t.indices ℓ) u) +
        ∑ i : Cmp U, chargeObs t (SP01R4.componentRegion i.1) (χc i) (cellc i) v
          (SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val)
          ((SP01R4.componentInteriorTuple U (SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val)) i) := by
    have hall : ∀ᵐ u ∂(finiteTiltLaw' t θ L hL), ∀ i : Cmp U,
        chargeObs t (SP01R4.componentRegion i.1) (χc i) (cellc i) v
          (SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val)
          ((SP01R4.componentInteriorTuple U (SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val)) i) =
        ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) (cellc i).period (FldC (χc i) (cellc i) u) :=
      ae_all_iff.2 hYae
    filter_upwards [hdec, hall] with u h1 h2
    simp only [h2]
    simp only [h1, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm, Finset.sum_comm]
  have hX' : MemLp (fun u : SmoothPeriodic L => (∑ ℓ : Fin t.d, v ℓ * RchargeU t.p_gt_two t.b_pos t.physicalCoefficients
        t.a₀ t.a₂ t.reference_convex U χc cellc L hL (sStar t.p) o (t.indices ℓ) u) +
        ∑ i : Cmp U, chargeObs t (SP01R4.componentRegion i.1) (χc i) (cellc i) v
          (SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val)
          ((SP01R4.componentInteriorTuple U (SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val)) i)) 2
      (finiteTiltLaw' t θ L hL) := MemLp.ae_eq hF hX
  have hmain := NlsGge.Pressure.S10.variance_ge_half_sum_twoSample_dep (CS[U, L, o]) (finiteTiltLaw' t θ L hL) hmleU
    (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : U.collarPatch ≤ ⊤) u.val) hcol
    (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : U.interiorPatch ≤ ⊤) u.val) hw
    ((pr08Kernel t U χU cellU).comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id)) hcondU
    (fun i u => SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val) hci
    (fun i => (pr08Kernel t (SP01R4.componentRegion i.1) (χc i) (cellc i)).comap (fun x => (θ, x))
      (measurable_const.prodMk measurable_id))
    (SP01R4.componentInteriorTuple U) hτ hprod
    (fun i => chargeObs t (SP01R4.componentRegion i.1) (χc i) (cellc i) v)
    (fun i => measurable_chargeObs t (SP01R4.componentRegion i.1) (χc i) (cellc i) v) hYL2
    _ hC₀ hX'
  rw [variance_congr hF]
  exact hmain

end NlsGge.Pressure.S14


-- ===== S14H_body.lean =====
/-!
identification of the translated kernels (source 06:178-182): for a single component `d'` that is the translate by `xi` of the
region `R` (data-matching hypotheses of R-2), `E_{mu_{theta,L}} B_{d'}(theta,v,c_{d'}) = b_L(theta,v)` where `b_L` is the integral of
`B_R` against the circle collar marginal (the definition of `S10E.bCirc`).  Inputs: R-2 (`P13R2.pr08Kernel_translate_ae`), the
charge covariance `chargeIncrement_translate`, and the FP-08 shift invariance `canonical_shift_invariant`. ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.PR08Support NlsGge.Pressure NlsGge.Pressure.S7 NlsGge.Probability
open NlsGge.Specification.SP05R1 NlsGge.Specification.SP05CanonP4b NlsGge.Specification.SP05CanonP4a
open NlsGge.Specification.SP05CanonP4c

theorem measurable_Bfun (t : FiniteTiltParameters) (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p))
    (cell : R.AuxiliaryCellData χ) (θ v : Fin t.d → ℝ) : Measurable (Bfun t R χ cell θ v) := by
  have h := S10D.measurable_twoSample_dep
    ((pr08Kernel t R χ cell).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id))
    (F := chargeObs t R χ cell v) (measurable_chargeObs t R χ cell v)
  have e : Bfun t R χ cell θ v = fun c => twoSample
      (((pr08Kernel t R χ cell).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id)) c)
      (chargeObs t R χ cell v c) := by
    funext c
    simp [Bfun, Kernel.comap_apply]
  rw [e]
  exact h

theorem twoSample_map {W W' : Type*} [MeasurableSpace W] [MeasurableSpace W'] (κ : Measure W) [IsProbabilityMeasure κ]
    (f : W → W') (hf : Measurable f) (g : W' → ℝ) (hg : Measurable g) :
    twoSample (κ.map f) g = twoSample κ (g ∘ f) := by
  unfold twoSample
  have step1 : ∀ x : W', ∫ x', min 1 ((g x - g x') ^ 2) ∂(κ.map f) = ∫ v', min 1 ((g x - g (f v')) ^ 2) ∂κ := fun x => by
    refine integral_map hf.aemeasurable ?_
    exact (measurable_const.min ((measurable_const.sub hg).pow_const 2)).aestronglyMeasurable
  simp_rw [step1]
  have hF : Measurable (fun x : W' => ∫ v', min 1 ((g x - g (f v')) ^ 2) ∂κ) := by
    have hΨ : Measurable (fun p : W' × W => min 1 ((g p.1 - g (f p.2)) ^ 2)) :=
      measurable_const.min (((hg.comp measurable_fst).sub (hg.comp (hf.comp measurable_snd))).pow_const 2)
    exact (hΨ.stronglyMeasurable.integral_prod_right' (ν := κ)).measurable
  rw [integral_map hf.aemeasurable hF.aestronglyMeasurable]
  rfl

theorem integral_Bfun_component (t : FiniteTiltParameters) (R : CollaredRegion) (d' : RationalCollaredInterval) {ξ : ℝ}
    (hs : ShiftLE R (SP01R4.componentRegion d') ξ) (hs' : ShiftLE (SP01R4.componentRegion d') R (-ξ))
    (χ : R.CutoffData (sigmaStar t.p)) (χ' : (SP01R4.componentRegion d').CutoffData (sigmaStar t.p))
    (hχ : ∀ x, χ'.toFun x = χ.toFun (x - ξ))
    (cell : R.AuxiliaryCellData χ) (cell' : (SP01R4.componentRegion d').AuxiliaryCellData χ')
    (hper : cell'.period = cell.period) (horig : cell'.origin = cell.origin + ξ)
    (θ v : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (hlen : ((d'.right + d'.rightWidth : ℚ) : ℝ) - ((d'.left - d'.leftWidth : ℚ) : ℝ) < L) :
    ∫ u : SmoothPeriodic L, Bfun t (SP01R4.componentRegion d') χ' cell' θ v
        (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val) ∂(finiteTiltLaw' t θ L hL) =
      ∫ c, Bfun t R χ cell θ v c ∂(patchMarginal (periodicTiltLineView t θ L hL) R.collarPatch :
        Measure (SmoothField R.collarPatch)) := by
  haveI hμ := finiteTiltLaw'_isProbability t θ L hL
  have hR2 := P13R2.pr08Kernel_translate_ae t d' hs hs' χ χ' hχ cell cell' hper horig θ L hL hlen
  have mσA : Measurable (translateSmoothField (V := (SP01R4.componentRegion d').interiorPatch) (U := R.interiorPatch)
      (-ξ) hs'.hA) := measurable_translateSmoothField (-ξ) hs'.hA
  have hae : ∀ᵐ u ∂(finiteTiltLaw' t θ L hL),
      Bfun t (SP01R4.componentRegion d') χ' cell' θ v
        (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val) =
      Bfun t R χ cell θ v (translateSmoothField (V := R.collarPatch) (U := (SP01R4.componentRegion d').collarPatch) ξ hs.hC
        (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val)) := by
    filter_upwards [hR2] with u hu
    set c' := SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val with hc'
    unfold Bfun
    rw [hu, twoSample_map _ _ mσA (chargeObs t (SP01R4.componentRegion d') χ' cell' v c')
      (by exact (measurable_chargeObs t _ χ' cell' v).comp measurable_prodMk_left)]
    congr 1
    funext w
    show chargeObs t (SP01R4.componentRegion d') χ' cell' v c'
        (translateSmoothField (V := (SP01R4.componentRegion d').interiorPatch) (U := R.interiorPatch) (-ξ) hs'.hA w) =
      chargeObs t R χ cell v (translateSmoothField (V := R.collarPatch) (U := (SP01R4.componentRegion d').collarPatch) ξ
        hs.hC c') w
    unfold chargeObs
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [(PR07C.chargeIncrement_translate hs hs' χ χ' hχ cell cell' hper horig (physicalWeight t.p_gt_two t.reference_convex)
      (t.indices ℓ) c' _).1]
    rw [translate_inv (-ξ) ξ (by ring) hs'.hA hs.hA w]
  have he : (finiteTiltLaw' t θ L hL).map (SP05M3C.shiftP L (-ξ)) = finiteTiltLaw' t θ L hL :=
    canonical_shift_invariant (finiteTiltCoefficients t θ) L hL (finiteTiltLaw' t θ L hL)
      (finiteTiltLaw'_isFourierCanonicalLimit t θ L hL) (-ξ)
  set e := shiftEquiv L (-ξ) with hedef
  have hcol : ∀ u : SmoothPeriodic L,
      translateSmoothField (V := R.collarPatch) (U := (SP01R4.componentRegion d').collarPatch) ξ hs.hC
        (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) (e u).val) =
      SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val := by
    intro u
    rw [show (e u) = SP05M3C.shiftP L (-ξ) u from rfl, translate_restrict L (-ξ) hs'.hC u]
    exact translate_inv (-ξ) ξ (by ring) hs'.hC hs.hC _
  have hBm : Measurable (Bfun t R χ cell θ v) := measurable_Bfun t R χ cell θ v
  have hTm : Measurable (fun u : SmoothPeriodic L => translateSmoothField (V := R.collarPatch)
      (U := (SP01R4.componentRegion d').collarPatch) ξ hs.hC
        (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val)) :=
    (measurable_translateSmoothField ξ hs.hC).comp
      ((SmoothField.continuous_restrict _).measurable.comp measurable_subtype_coe)
  calc ∫ u : SmoothPeriodic L, Bfun t (SP01R4.componentRegion d') χ' cell' θ v
          (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val) ∂(finiteTiltLaw' t θ L hL)
      = ∫ u : SmoothPeriodic L, Bfun t R χ cell θ v (translateSmoothField (V := R.collarPatch)
          (U := (SP01R4.componentRegion d').collarPatch) ξ hs.hC
            (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) u.val)) ∂(finiteTiltLaw' t θ L hL) :=
        integral_congr_ae hae
    _ = ∫ u : SmoothPeriodic L, Bfun t R χ cell θ v (translateSmoothField (V := R.collarPatch)
          (U := (SP01R4.componentRegion d').collarPatch) ξ hs.hC
            (SmoothField.restrict (le_top : (SP01R4.componentRegion d').collarPatch ≤ ⊤) (e u).val))
          ∂(finiteTiltLaw' t θ L hL) := by
        conv_lhs => rw [← he]
        exact e.measurableEmbedding.integral_map _
    _ = ∫ u : SmoothPeriodic L, Bfun t R χ cell θ v (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u.val)
          ∂(finiteTiltLaw' t θ L hL) := by
        simp only [hcol]
    _ = _ := by
        have hper : ((periodicTiltLineView t θ L hL : ProbabilityMeasure SmoothLocal) : Measure SmoothLocal) =
            (finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val) := rfl
        have hpm : ((patchMarginal (periodicTiltLineView t θ L hL) R.collarPatch : ProbabilityMeasure (SmoothField R.collarPatch)) :
            Measure (SmoothField R.collarPatch)) =
            ((periodicTiltLineView t θ L hL : ProbabilityMeasure SmoothLocal) : Measure SmoothLocal).map
              (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤)) := rfl
        rw [hpm, hper,
          integral_map (SmoothField.continuous_restrict _).measurable.aemeasurable hBm.aestronglyMeasurable]
        exact (integral_map (μ := finiteTiltLaw' t θ L hL) (φ := fun u : SmoothPeriodic L => u.val)
          (f := fun x : SmoothLocal => Bfun t R χ cell θ v (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) x))
          measurable_subtype_coe.aemeasurable
          (hBm.comp (SmoothField.continuous_restrict _).measurable).aestronglyMeasurable).symm

end NlsGge.Pressure.S14


-- ===== S14I_body.lean =====
/-!
instantiation at the source region: the centred union region `U_L` of `M = floor(L/2)` unit cells `(2k - M + 1/2, 2k - M + 3/2)`
with collars `1/4` (padded `(2k-M+1/4, 2k-M+7/4)`, all inside `(-L/2, L/2)`, `padThr < L` for `L >= 4`), each a rational translate of
the source cell `R0 = (0,1)`, collars `1/4`; then `core_R0`: `(M/2) b_L(theta,v) <= Var` for unit-independent `v`, given the PR-04
`L^2` hypothesis `hX` (supplied in the final assembly from `finite_period_pressure_derivatives`). ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.PR08Support NlsGge.Pressure NlsGge.Pressure.S7 NlsGge.Probability
open NlsGge.Specification.SP05R1
open Classical

/-- left endpoint of the `j`-th cell (centred placement) -/
def ξq (M : ℕ) (j : Fin M) : ℚ := 2 * (j : ℕ) - M + 1 / 2

theorem ξq_real (M : ℕ) (j : Fin M) : ((ξq M j : ℚ) : ℝ) = 2 * (j : ℕ) - M + 1 / 2 := by
  simp [ξq]

/-- the union of the `M` centred unit cells with collars `1/4` -/
def unionRegion (M : ℕ) : CollaredRegion where
  components := Finset.univ.image (fun j : Fin M => shapeInterval (ξq M j) 1 (1 / 4))
  disjoint_padded := by
    intro c hc d hd hcd
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hd
    have hjj : j ≠ j' := fun h => hcd (by rw [h])
    rw [NlsGge.Specification.SP05R2Geom.shape_padded _ _ _ (by norm_num) (by norm_num),
      NlsGge.Specification.SP05R2Geom.shape_padded _ _ _ (by norm_num) (by norm_num), ξq_real, ξq_real]
    rcases lt_or_gt_of_ne (fun h => hjj (Fin.ext h) : (j : ℕ) ≠ j') with h | h
    · have : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast h
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      simp only [Set.mem_Ioo] at hx hx'
      linarith [hx.2, hx'.1]
    · have : ((j' : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      simp only [Set.mem_Ioo] at hx hx'
      linarith [hx.1, hx'.2]

theorem unionRegion_hasShape (M : ℕ) : HasShape (unionRegion M) M (fun _ => 1) (1 / 4) :=
  ⟨ξq M, rfl⟩

theorem unionRegion_card (M : ℕ) : (unionRegion M).components.card = M := by
  have hinj : Function.Injective (fun j : Fin M => shapeInterval (ξq M j) 1 (1 / 4)) := by
    intro j j' h
    have h1 := congrArg (fun c : RationalCollaredInterval => c.interior) h
    simp only [NlsGge.Specification.SP05R2Geom.shape_interior _ _ _ (by norm_num : (0 : ℚ) < 1)
      (by norm_num : (0 : ℚ) < 1 / 4)] at h1
    have h2 := congrArg (fun s : Set ℝ => sInf s) h1
    simp only [csInf_Ioo (by rw [ξq_real]; push_cast; linarith : ((ξq M j : ℚ) : ℝ) < ((ξq M j : ℚ) : ℝ) + ((1 : ℚ) : ℝ)),
      csInf_Ioo (by rw [ξq_real]; push_cast; linarith : ((ξq M j' : ℚ) : ℝ) < ((ξq M j' : ℚ) : ℝ) + ((1 : ℚ) : ℝ))] at h2
    rw [ξq_real, ξq_real] at h2
    apply Fin.ext
    have : ((j : ℕ) : ℝ) = (j' : ℕ) := by linarith
    exact_mod_cast this
  show (Finset.univ.image _).card = M
  rw [Finset.card_image_of_injective _ hinj]
  simp

/-- a region whose padded patch lies in `|x| ≤ K` has `padThr ≤ max (2K) 1` -/
theorem padThr_lt_of_bound (B : CollaredRegion) (K L : ℝ) (hK : 0 ≤ K)
    (hB : ∀ x ∈ (B.paddedPatch : Set ℝ), |x| ≤ K) (h2K : 2 * K < L) (h1 : 1 < L) :
    NlsGge.Specification.SP05S1.padThr B < L := by
  unfold NlsGge.Specification.SP05S1.padThr
  refine max_lt ?_ h1
  have : sSup ((fun y : ℝ => |y|) '' (B.paddedPatch : Set ℝ)) ≤ K :=
    Real.sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hB y hy) hK
  linarith

theorem unionRegion_padded_bound (M : ℕ) (hM : 1 ≤ M) {B : CollaredRegion}
    (hB : (B.paddedPatch : Set ℝ) ⊆ ((unionRegion M).paddedPatch : Set ℝ)) :
    ∀ x ∈ (B.paddedPatch : Set ℝ), |x| ≤ (M : ℝ) - 1 / 4 := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hB hx)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
  rw [NlsGge.Specification.SP05R2Geom.shape_padded _ _ _ (by norm_num) (by norm_num), ξq_real] at hxc
  have hj : ((j : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast j.2
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  simp only [Set.mem_Ioo] at hxc
  push_cast at hxc
  rw [abs_le]
  constructor <;> linarith [hxc.1, hxc.2]

end NlsGge.Pressure.S14

-- ===== S14J_body.lean =====
/-!
region `R0` (cell `(0,1)`, collars `1/4`) for arbitrary cutoff and auxiliary-cell data of `R0`, `L >= 4`, in terms of the
circle collar marginal integral (= `S10E.bCirc` unfolded).  `hX` is the PR-04 `L^2` fact for the full charge. ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Specification.PR08Support NlsGge.Pressure NlsGge.Pressure.S7 NlsGge.Probability
open NlsGge.Specification.SP05R1 NlsGge.Specification.SP05CanonP4b

/-- the source region: interior `(0,1)`, collars of width `1/4` -/
def R0 : CollaredRegion := SP01R4.componentRegion (shapeInterval 0 1 (1 / 4))

theorem R0_interior : Set.Ioo (0 : ℝ) 1 ⊆ R0.interior := by
  intro x hx
  show x ∈ (SP01R4.componentRegion (shapeInterval 0 1 (1 / 4))).interior
  rw [show (SP01R4.componentRegion (shapeInterval 0 1 (1 / 4))).interior =
      (shapeInterval 0 1 (1 / 4)).interior from by simp [SP01R4.componentRegion, CollaredRegion.interior],
    NlsGge.Specification.SP05R2Geom.shape_interior _ _ _ (by norm_num) (by norm_num)]
  simpa using hx

theorem core_R0 (t : FiniteTiltParameters) (χ : R0.CutoffData (sigmaStar t.p)) (cell : R0.AuxiliaryCellData χ)
    (L : ℝ) (hL : 0 < L) (hL4 : 4 ≤ L) (θ v : Fin t.d → ℝ)
    (hX : MemLp (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) 2
      (finiteTiltLaw' t θ L hL)) :
    (((⌊L / 2⌋₊ : ℕ) : ℝ) / 2) * ∫ c, Bfun t R0 χ cell θ v c ∂(patchMarginal (periodicTiltLineView t θ L hL) R0.collarPatch :
        Measure (SmoothField R0.collarPatch)) ≤
      variance (fun u : SmoothPeriodic L => ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun)
        (finiteTiltLaw' t θ L hL) := by
  classical
  set M : ℕ := ⌊L / 2⌋₊ with hMdef
  have hM2 : 2 ≤ M := by
    rw [hMdef]
    exact Nat.le_floor (by norm_num; linarith)
  have hMle : (M : ℝ) ≤ L / 2 := Nat.floor_le (by linarith)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  set U := unionRegion M with hU
  obtain ⟨hσ1, -⟩ := sigmaStar_bounds t.p_gt_two
  have hσ : 0 ≤ sigmaStar t.p := by linarith
  -- component data: translated copies of `(χ, cell)`
  obtain ⟨χc, cellc, -, hdata⟩ := NlsGge.Specification.SP05M1o.exists_region_data (p := t.p) (n := M) (fun _ => (1 : ℚ))
    (1 / 4) (fun _ => by norm_num) (by norm_num) hσ (fun _ => χ) (fun _ => cell) U (unionRegion_hasShape M)
  -- data for the union itself
  let χU : U.CutoffData (sigmaStar t.p) := Classical.choice (U.nonempty_cutoffData hσ1)
  let cellU : U.AuxiliaryCellData χU := Classical.choice (U.nonempty_auxiliaryCellData χU)
  -- geometry: padded patches in `(-L/2, L/2)`, thresholds
  have hbdU := unionRegion_padded_bound M (by omega) (B := U) (subset_rfl)
  have hpad : (U.paddedPatch : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (-(L / 2) + L) := by
    intro x hx
    have := abs_le.1 (hbdU x hx)
    constructor <;> linarith [this.1, this.2]
  have hthrU := padThr_lt_of_bound U ((M : ℝ) - 1 / 4) L (by linarith) hbdU (by linarith) (by linarith)
  have hthrc : ∀ i : Cmp U, NlsGge.Specification.SP05S1.padThr (SP01R4.componentRegion i.1) < L := by
    intro i
    refine padThr_lt_of_bound _ ((M : ℝ) - 1 / 4) L (by linarith)
      (unionRegion_padded_bound M (by omega) (B := SP01R4.componentRegion i.1) ?_) (by linarith) (by linarith)
    exact fun x hx => Set.mem_iUnion₂.2 ⟨i.1, i.2, by
      simpa [SP01R4.componentRegion, CollaredRegion.paddedPatch, CollaredRegion.padded] using hx⟩
  have hcore := core_ge t L hL (by linarith) θ v U (-(L / 2)) hpad hthrU χU cellU χc cellc hthrc hX
  -- identify each component integral with `b_L`
  have hcomp : ∀ i : Cmp U, ∫ u : SmoothPeriodic L, Bfun t (SP01R4.componentRegion i.1) (χc i) (cellc i) θ v
        (SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u.val) ∂(finiteTiltLaw' t θ L hL) =
      ∫ c, Bfun t R0 χ cell θ v c ∂(patchMarginal (periodicTiltLineView t θ L hL) R0.collarPatch :
        Measure (SmoothField R0.collarPatch)) := by
    intro i
    obtain ⟨j, ξ', hd, hχ, hper, horig⟩ := hdata i
    have hs : ShiftLE R0 (SP01R4.componentRegion i.1) (ξ' : ℝ) := by
      rw [hd]
      exact NlsGge.Specification.SP05CanonP4c.shape_shiftLE 1 (1 / 4) 0 ξ' (by norm_num) (by norm_num) _ (by simp)
    have hs' : ShiftLE (SP01R4.componentRegion i.1) R0 (-(ξ' : ℝ)) := by
      rw [hd]
      exact NlsGge.Specification.SP05CanonP4c.shape_shiftLE 1 (1 / 4) ξ' 0 (by norm_num) (by norm_num) _ (by simp)
    refine integral_Bfun_component t R0 i.1 hs hs' χ (χc i) (fun x => congrFun hχ x) cell (cellc i) hper horig θ v L hL ?_
    rw [hd, NlsGge.Specification.SP05CanonP4c.shapeInterval_eq _ _ _ (by norm_num) (by norm_num)]
    simp only [Rat.cast_sub, Rat.cast_add]
    norm_num
    linarith
  rw [Finset.sum_congr rfl fun i _ => hcomp i, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    unionRegion_card, nsmul_eq_mul] at hcore
  linarith [hcore]

end NlsGge.Pressure.S14


-- ===== S14K_body.lean =====
/-!
`MultiCellBound` PROVED at the source region `R0` (cell `(0,1)`, collars `1/4`) for every cutoff / auxiliary-cell data of `R0`
(the Prop is not claimed for arbitrary regions, coordinator relay 998f66c1). ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section

namespace NlsGge.Pressure.S14

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Specification
open NlsGge.Specification.SonnetBR3 NlsGge.Pressure

theorem multiCellBound_R0 (t : FiniteTiltParameters) (χ : R0.CutoffData (sigmaStar t.p)) (cell : R0.AuxiliaryCellData χ) :
    NlsGge.Pressure.S10G.MultiCellBound t R0 χ cell := by
  intro L hL hL4 θ v _hv
  have hX := ((finite_period_pressure_derivatives t L hL).2 θ).2.1 v
  have h := core_R0 t χ cell L hL hL4 θ v hX
  have hb : NlsGge.Pressure.S10E.bCirc t R0 χ cell L (θ, v) =
      ∫ c, Bfun t R0 χ cell θ v c ∂(patchMarginal (periodicTiltLineView t θ L hL) R0.collarPatch :
        Measure (SmoothField R0.collarPatch)) := by
    unfold NlsGge.Pressure.S10E.bCirc
    rw [dif_pos hL]
    rfl
  rw [hb]
  exact h

end NlsGge.Pressure.S14


-- ===== PR10Statement.lean 9a11ed24 (import dropped, sorry replaced by the proof) =====

/-!

`NlsGge.Pressure.extensive_charge_variance_lower_bound`.  Drafted against the DEF-FINITE-TILT draft (FiniteTiltLaws.lean

Σ_ℓ v_ℓ² (Lean's norm on `Fin d → ℝ` is the sup norm, so it is written out). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

theorem extensive_charge_variance_lower_bound (t : FiniteTiltParameters)
    (K : Set (Fin t.d → ℝ)) (hK : IsCompact K) :
    ∃ LK : ℝ, ∃ cK : ℝ, 0 < cK ∧
      ∀ (L : ℝ) (hL : 0 < L), LK ≤ L → ∀ θ ∈ K, ∀ v : Fin t.d → ℝ,
        cK * L * ∑ ℓ : Fin t.d, v ℓ ^ 2 ≤
          ProbabilityTheory.variance (fun u : SmoothPeriodic L =>
            ∑ ℓ : Fin t.d, v ℓ * periodCharge (t.indices ℓ) L u.val.toFun) (finiteTiltLaw' t θ L hL) := by
  obtain ⟨hσ1, -⟩ := NlsGge.Specification.SonnetBR3.sigmaStar_bounds t.p_gt_two
  let χ : S14.R0.CutoffData (NlsGge.Specification.SonnetBR3.sigmaStar t.p) :=
    Classical.choice (S14.R0.nonempty_cutoffData hσ1)
  let cell : S14.R0.AuxiliaryCellData χ := Classical.choice (S14.R0.nonempty_auxiliaryCellData χ)
  exact S10G.extensive_charge_variance_lower_bound_of_cells t S14.R0 χ cell
    ⟨0, 1, by norm_num, S14.R0_interior⟩ (S14.multiCellBound_R0 t χ cell) K hK

end NlsGge.Pressure


--
section S17PR03Wrap
set_option autoImplicit false

set_option autoImplicit false

namespace S17G

open Set
open scoped ContDiff

/-- generic: a smooth function on `ℝ^d` whose second directional derivatives along `K` are `≥ c ‖v‖²` satisfies the
strong-convexity chord inequality on a convex `K`. -/
theorem strong_convex_chord {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set (Fin d → ℝ)) (hK : Convex ℝ K) (c : ℝ)
    (h2 : ∀ θ ∈ K, ∀ v : Fin d → ℝ,
      c * ∑ ℓ : Fin d, v ℓ ^ 2 ≤ iteratedDeriv 2 (fun s : ℝ => f (θ + s • v)) 0)
    (α β : Fin d → ℝ) (hα : α ∈ K) (hβ : β ∈ K) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    f ((1 - s) • α + s • β) ≤ (1 - s) * f α + s * f β - c / 2 * s * (1 - s) * ∑ ℓ : Fin d, (α ℓ - β ℓ) ^ 2 := by
  set v : Fin d → ℝ := β - α with hv
  set C : ℝ := c * ∑ ℓ : Fin d, v ℓ ^ 2 with hC
  set φ : ℝ → ℝ := fun r => f (α + r • v) with hφ
  have hφs : ContDiff ℝ ∞ φ := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  set g : ℝ → ℝ := fun r => φ r - C / 2 * r ^ 2 with hg
  have hgs : ContDiff ℝ ∞ g := hφs.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hgd : ∀ r, HasDerivAt g (deriv φ r - C * r) r := by
    intro r
    have h1 : HasDerivAt φ (deriv φ r) r := (hφs.differentiable (by simp) r).hasDerivAt
    have h2' : HasDerivAt (fun r : ℝ => C / 2 * r ^ 2) (C / 2 * (2 * r)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul (C / 2))
    convert h1.sub h2' using 1
    ring
  have hgd' : deriv g = fun r => deriv φ r - C * r := funext fun r => (hgd r).deriv
  have hφd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφs).2
  have hg2 : ∀ r, HasDerivAt (deriv g) (deriv (deriv φ) r - C) r := by
    intro r
    rw [hgd']
    have h1 : HasDerivAt (deriv φ) (deriv (deriv φ) r) r := (hφd.differentiable (by simp) r).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => C * y) C r := by simpa using (hasDerivAt_id r).const_mul C
    exact h1.sub h2
  have hKseg : ∀ r ∈ Icc (0 : ℝ) 1, α + r • v ∈ K := by
    intro r hr
    have : α + r • v = (1 - r) • α + r • β := by
      rw [hv]; ext i; simp; ring
    rw [this]
    exact hK hα hβ (by linarith [hr.2]) hr.1 (by ring)
  have hsec : ∀ r ∈ Icc (0 : ℝ) 1, C ≤ deriv (deriv φ) r := by
    intro r hr
    have h := h2 _ (hKseg r hr) v
    have hshift : iteratedDeriv 2 (fun z : ℝ => φ (r + z)) 0 = iteratedDeriv 2 φ r := by
      rw [iteratedDeriv_comp_const_add 2 φ r]; simp
    have hform : (fun z : ℝ => φ (r + z)) = fun z : ℝ => f ((α + r • v) + z • v) := by
      funext z; simp only [hφ]; congr 1; rw [add_smul, add_assoc]
    rw [← hform, hshift] at h
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) g := by
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) hgs.continuous.continuousOn
      (hgs.differentiable (by simp)).differentiableOn ?_ ?_
    · exact fun x _ => (hg2 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have := hsec x (Ioo_subset_Icc_self hx)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [(hg2 x).deriv]
      linarith
  have hc := hconv.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show 0 ≤ 1 - s by linarith) hs0 (show (1 - s) + s = 1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hc
  have e1 : α + s • v = (1 - s) • α + s • β := by
    rw [hv]; ext i; simp; ring
  have e2 : (∑ ℓ : Fin d, (α ℓ - β ℓ) ^ 2) = ∑ ℓ : Fin d, v ℓ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv]; simp; ring
  have e3 : α + v = β := by rw [hv]; ext i; simp
  simp only [hg, hφ, zero_smul, add_zero, one_smul] at hc
  rw [e1, e3] at hc
  rw [e2]
  simp only [hC] at hc
  nlinarith [hc]

end S17G


set_option autoImplicit false

namespace S17Z

open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.Signed.Periodic

theorem complexGaussian_singleton_zero (a : ℝ) (ha : 0 < a) :
    NlsGge.Measure.complexGaussian a {0} = 0 := by
  rw [NlsGge.Measure.complexGaussian_density a ha]
  exact (withDensity_absolutelyContinuous _ _) (by simp)

/-- flip the sign of the zero Fourier coordinate -/
def flip0 (z : ℤ → ℂ) : ℤ → ℂ := fun i => if i = 0 then -z i else z i

theorem measurable_flip0 : Measurable flip0 := by
  unfold flip0
  refine measurable_pi_iff.2 fun i => ?_
  by_cases hi : i = 0
  · simp only [hi, ite_true]; exact (measurable_pi_apply 0).neg
  · simp only [hi, ite_false]; exact measurable_pi_apply i

theorem map_flip0 (q : ℤ → ℝ) :
    (NlsGge.Measure.countableComplexGaussian q).map flip0 = NlsGge.Measure.countableComplexGaussian q := by
  have h := Measure.infinitePi_map_pi (μ := fun n : ℤ => NlsGge.Measure.complexGaussian (q n))
    (Y := fun _ : ℤ => ℂ) (f := fun i (z : ℂ) => if i = 0 then -z else z)
    (fun i => by by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false] <;> fun_prop)
  unfold NlsGge.Measure.countableComplexGaussian
  have e : flip0 = fun (x : ℤ → ℂ) (i : ℤ) => (fun i (z : ℂ) => if i = 0 then -z else z) i (x i) := rfl
  rw [e, h]
  congr 1
  funext i
  by_cases hi : i = 0
  · simp only [hi, ite_true]; exact NlsGge.Measure.complexGaussian_map_neg _
  · simp only [hi, ite_false]; exact Measure.map_id

theorem fourierPartial_flip0_zero (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    fourierPartial L N (flip0 z) 0 = fourierPartial L N z 0 - 2 * ((Real.sqrt L : ℂ)⁻¹ * z 0) := by
  have h0 : (0 : ℤ) ∈ NlsGge.Pilot.symmetricModes N := by
    simp [NlsGge.Pilot.symmetricModes]
  unfold fourierPartial
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  have : ∑ n ∈ NlsGge.Pilot.symmetricModes N, flip0 z n =
      ∑ n ∈ NlsGge.Pilot.symmetricModes N, z n - 2 * z 0 := by
    have e : ∀ n, flip0 z n = z n - if n = 0 then 2 * z 0 else 0 := by
      intro n; unfold flip0; by_cases hn : n = 0
      · subst hn; simp; ring
      · simp [hn]
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (NlsGge.Pilot.symmetricModes N) 0 (fun _ => 2 * z 0)]
    simp [h0]
  rw [this]; ring

theorem gaussian_eval_zero_ne (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    physicalGaussianLaw p b hp hb σ hσ L hL {u : SmoothPeriodic L | u.val.toFun 0 ≠ 0} ≠ 0 := by
  intro h
  obtain ⟨_, _, U, hU, hmapU, hae⟩ := physicalGaussianLaw_characterization p b hp hb σ hσ L hL
  set ν := fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L with hν
  have hcont : Continuous (fun u : SmoothPeriodic L => u.val.toFun 0) :=
    (smoothPeriodic_continuous_eval L).comp (continuous_id.prodMk continuous_const)
  have hE : MeasurableSet {u : SmoothPeriodic L | u.val.toFun 0 ≠ 0} :=
    (hcont.measurable (measurableSet_singleton (0 : ℂ))).compl
  have hν0 : ∀ᵐ z ∂ν, (U z).val.toFun 0 = 0 := by
    have h1 : ν (U ⁻¹' {u : SmoothPeriodic L | u.val.toFun 0 ≠ 0}) = 0 := by
      rw [← Measure.map_apply hU hE, hmapU]; exact h
    have := measure_eq_zero_iff_ae_notMem.1 h1
    filter_upwards [this] with z hz
    simpa using hz
  have hconv : ∀ᵐ z ∂ν, Tendsto (fun N : ℕ => fourierPartial L N z 0) atTop (𝓝 ((U z).val.toFun 0)) := by
    filter_upwards [hae] with z hz
    have := (hz.2 0).tendsto_at (x := 0) (by simp [hL.le])
    simpa using this
  have hmp := map_flip0 (fun n => NlsGge.Signed.evenSeries σ (physicalFrequency L n))
  have hmp' : ν.map flip0 = ν := hmp
  have hshift : ∀ P : (ℤ → ℂ) → Prop, (∀ᵐ z ∂ν, P z) → ∀ᵐ z ∂ν, P (flip0 z) := by
    intro P hP
    refine ae_of_ae_map measurable_flip0.aemeasurable ?_
    rw [hmp']; exact hP
  have h2 := hshift _ hν0
  have h3 := hshift _ hconv
  have hzero : ∀ᵐ z ∂ν, z 0 = 0 := by
    filter_upwards [hν0, hconv, h2, h3] with z a1 a2 a3 a4
    have e1 : Tendsto (fun N : ℕ => fourierPartial L N z 0 - 2 * ((Real.sqrt L : ℂ)⁻¹ * z 0)) atTop
        (𝓝 (0 - 2 * ((Real.sqrt L : ℂ)⁻¹ * z 0))) := by
      rw [a1] at a2; exact a2.sub tendsto_const_nhds
    have e2 : Tendsto (fun N : ℕ => fourierPartial L N z 0 - 2 * ((Real.sqrt L : ℂ)⁻¹ * z 0)) atTop (𝓝 0) := by
      rw [a3] at a4
      simpa only [fourierPartial_flip0_zero] using a4
    have := tendsto_nhds_unique e1 e2
    have hs : ((Real.sqrt L : ℂ)⁻¹) ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.2 hL
      exact inv_ne_zero (by exact_mod_cast this.ne')
    have h4 : 2 * ((Real.sqrt L : ℂ)⁻¹ * z 0) = 0 := by linear_combination -this
    rcases mul_eq_zero.1 h4 with h5 | h5
    · norm_num at h5
    · exact (mul_eq_zero.1 h5).resolve_left hs
  have hq0 : 0 < NlsGge.Signed.evenSeries σ (physicalFrequency L 0) :=
    NlsGge.Signed.IsConvexReference.evenSeries_pos (lt_trans (by norm_num) hp) hσ _
  have hmeval := NlsGge.Measure.countableComplexGaussian_map_eval
    (fun n => NlsGge.Signed.evenSeries σ (physicalFrequency L n)) 0
  have h5 : (NlsGge.Measure.complexGaussian (NlsGge.Signed.evenSeries σ (physicalFrequency L 0))) {0}ᶜ = 0 := by
    rw [← hmeval, Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0).compl]
    exact measure_eq_zero_iff_ae_notMem.2 (hzero.mono fun z hz => by simp [hz])
  have h6 := complexGaussian_singleton_zero _ hq0
  have h7 : (NlsGge.Measure.complexGaussian (NlsGge.Signed.evenSeries σ (physicalFrequency L 0))) Set.univ = 0 := by
    rw [← Set.union_compl_self {(0 : ℂ)}]
    exact measure_union_null h6 h5
  simp at h7

end S17Z


namespace NlsGge.Pressure.S17PR03

open MeasureTheory Filter Topology Set NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive

/-- the sign of the charge mean: `ρ_{2j}(u;0) ≥ |u(0)|^{2j+2}` (IN-TOP-GRADES), the fixed local `S`-Gaussian is `≪` the
patch marginal of the line law (PR-07 (5)), and under that Gaussian `u(0) ≠ 0` with positive probability. -/
theorem lineLaw_eval_zero_ne (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) :
    (finiteTiltLineLaw t θ : Measure SmoothLocal) {u : SmoothLocal | u.toFun 0 ≠ 0} ≠ 0 := by
  let U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩
  have hU : Bornology.IsBounded (U : Set ℝ) := Metric.isBounded_Ioo (-1) 1
  have h0 : (0 : ℝ) ∈ (U : Set ℝ) := ⟨by norm_num, by norm_num⟩
  have hAC := NlsGge.Pressure.PR09Concrete.gaussRef_ac_lineLaw t θ U hU
  have hcont : Continuous (fun w : SmoothField U => w.toFun 0) := by
    have h := (continuous_eval_const (⟨0, h0⟩ : (U : Set ℝ))).comp
      (SmoothField.continuous_jet (U := U) 0)
    simp only [SmoothField.jet, iteratedDeriv_zero] at h
    exact h
  have hD : MeasurableSet {w : SmoothField U | w.toFun 0 ≠ 0} :=
    (hcont.measurable (measurableSet_singleton (0 : ℂ))).compl
  have hrest : Measurable (SmoothField.restrict (le_top : U ≤ ⊤)) :=
    (SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable
  have hm : Measurable (fun u : NlsGge.Signed.Periodic.SmoothPeriodic (NlsGge.Specification.canonicalPatchPeriod U) =>
      SmoothField.restrict (le_top : U ≤ ⊤) u.1) := hrest.comp measurable_subtype_coe
  have key : NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
      t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
      (NlsGge.Specification.canonicalPatchPeriod_pos U) {w : SmoothField U | w.toFun 0 ≠ 0} =
      NlsGge.Signed.Periodic.physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
        t.reference_convex (NlsGge.Specification.canonicalPatchPeriod U)
        (NlsGge.Specification.canonicalPatchPeriod_pos U)
        ((fun u : NlsGge.Signed.Periodic.SmoothPeriodic (NlsGge.Specification.canonicalPatchPeriod U) =>
          SmoothField.restrict (le_top : U ≤ ⊤) u.1) ⁻¹' {w : SmoothField U | w.toFun 0 ≠ 0}) :=
    Measure.map_apply hm hD
  have hpre : ((fun u : NlsGge.Signed.Periodic.SmoothPeriodic (NlsGge.Specification.canonicalPatchPeriod U) =>
      SmoothField.restrict (le_top : U ≤ ⊤) u.1) ⁻¹' {w : SmoothField U | w.toFun 0 ≠ 0}) =
      {u : NlsGge.Signed.Periodic.SmoothPeriodic (NlsGge.Specification.canonicalPatchPeriod U) |
        u.val.toFun 0 ≠ 0} := by
    ext u
    simp [SmoothField.restrict, Set.indicator_of_mem h0]
  have hG : NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
      t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
      (NlsGge.Specification.canonicalPatchPeriod_pos U) {w : SmoothField U | w.toFun 0 ≠ 0} ≠ 0 := by
    rw [key, hpre]
    exact S17Z.gaussian_eval_zero_ne t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex _
      (NlsGge.Specification.canonicalPatchPeriod_pos U)
  have hpre2 : (SmoothField.restrict (le_top : U ≤ ⊤)) ⁻¹' {w : SmoothField U | w.toFun 0 ≠ 0} =
      {u : SmoothLocal | u.toFun 0 ≠ 0} := by
    ext u
    simp [SmoothField.restrict, Set.indicator_of_mem h0]
  intro hline
  apply hG
  apply hAC
  rw [patchMarginal_eq_patchRestriction]
  unfold NlsGge.Specification.patchRestriction
  rw [Measure.map_apply hrest hD, hpre2]
  exact hline

theorem chargeDensityMean_pos (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (ℓ : Fin t.d)
    (hI : Integrable (fun u : SmoothLocal => density (t.indices ℓ) u.toFun 0) (finiteTiltLineLaw t θ : Measure SmoothLocal)) :
    0 < chargeDensityMean (finiteTiltLineLaw t θ : Measure SmoothLocal) (t.indices ℓ) hI := by
  unfold chargeDensityMean
  rw [integral_pos_iff_support_of_nonneg (fun u => density_nonneg _ _ _) hI]
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 (lineLaw_eval_zero_ne t θ)) (measure_mono fun u hu => ?_)
  have hsm : ContDiff ℝ ∞ u.toFun :=
    contDiffOn_univ.mp (by simpa only [TopologicalSpace.Opens.coe_top] using u.contDiffOn)
  have hge := NlsGge.Hierarchy.Positive.top_two_grades.2.2.1 u.toFun hsm (t.indices ℓ) 0
  have hpos : 0 < ‖u.toFun 0‖ ^ (2 * t.indices ℓ + 2) := pow_pos (norm_pos_iff.2 hu) _
  exact (Function.mem_support).2 (lt_of_lt_of_le hpos hge).ne'

end NlsGge.Pressure.S17PR03

namespace NlsGge.Pressure

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-- Formal statement. -/
theorem strict_convexity_negative_gradient (t : FiniteTiltParameters) :
    ∃ (pS : (Fin t.d → ℝ) → ℝ)
      (hI : ∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
        Integrable (fun u : SmoothLocal => density (t.indices ℓ) u.toFun 0) (finiteTiltLineLaw t θ : Measure SmoothLocal)),
    (∀ θ : Fin t.d → ℝ, Tendsto (fun L : {L : ℝ // 0 < L} => finitePeriodPressure' t θ L.val L.property) atTop
      (𝓝 (pS θ))) ∧
    -- local uniform strict convexity on compact convex sets
    (∀ K : Set (Fin t.d → ℝ), IsCompact K → Convex ℝ K → ∃ cK : ℝ, 0 < cK ∧
      ∀ α ∈ K, ∀ β ∈ K, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        pS ((1 - s) • α + s • β) ≤
          (1 - s) * pS α + s * pS β - cK / 2 * s * (1 - s) * ∑ ℓ : Fin t.d, (α ℓ - β ℓ) ^ 2) ∧
    StrictConvexOn ℝ Set.univ pS ∧
    -- every coordinate derivative is −∫ ρ_{2j_ℓ}(u;0) dμ^∞_{W_θ} < 0
    (∀ (θ : Fin t.d → ℝ) (ℓ : Fin t.d),
      HasDerivAt (fun s : ℝ => pS (θ + s • Pi.single ℓ 1))
        (-(chargeDensityMean (finiteTiltLineLaw t θ : Measure SmoothLocal) (t.indices ℓ) (hI θ ℓ))) 0 ∧
      0 < chargeDensityMean (finiteTiltLineLaw t θ : Measure SmoothLocal) (t.indices ℓ) (hI θ ℓ)) := by
  obtain ⟨pS, hI, hlim, -, hder, -, -, -⟩ := finite_parameter_response t
  haveI : Nonempty {L : ℝ // 0 < L} := ⟨⟨1, one_pos⟩⟩
  haveI : (atTop : Filter {L : ℝ // 0 < L}).NeBot := atTop_neBot
  have hconvK : ∀ K : Set (Fin t.d → ℝ), IsCompact K → Convex ℝ K → ∃ cK : ℝ, 0 < cK ∧
      ∀ α ∈ K, ∀ β ∈ K, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        pS ((1 - s) • α + s • β) ≤
          (1 - s) * pS α + s * pS β - cK / 2 * s * (1 - s) * ∑ ℓ : Fin t.d, (α ℓ - β ℓ) ^ 2 := by
    intro K hK hKc
    obtain ⟨LK, cK, hcK, hvar⟩ := extensive_charge_variance_lower_bound t K hK
    refine ⟨cK, hcK, fun α hα β hβ s hs0 hs1 => ?_⟩
    have hfin : ∀ (L : ℝ) (hL : 0 < L), LK ≤ L →
        finitePeriodPressure' t ((1 - s) • α + s • β) L hL ≤
          (1 - s) * finitePeriodPressure' t α L hL + s * finitePeriodPressure' t β L hL
            - cK / 2 * s * (1 - s) * ∑ ℓ : Fin t.d, (α ℓ - β ℓ) ^ 2 := by
      intro L hL hLK
      refine S17G.strong_convex_chord (fun θ => finitePeriodPressure' t θ L hL)
        (finite_period_pressure_derivatives t L hL).1 K hKc cK ?_ α β hα hβ s hs0 hs1
      intro θ hθ v
      rw [((finite_period_pressure_derivatives t L hL).2 θ).2.2.2 v]
      have h := hvar L hL hLK θ hθ v
      calc cK * ∑ ℓ : Fin t.d, v ℓ ^ 2 = L⁻¹ * (cK * L * ∑ ℓ : Fin t.d, v ℓ ^ 2) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hL.le)
    have hev : ∀ᶠ L : {L : ℝ // 0 < L} in atTop, LK ≤ L.val :=
      eventually_atTop.2 ⟨⟨max LK 1, lt_of_lt_of_le one_pos (le_max_right _ _)⟩,
        fun L hL => (le_max_left _ _).trans hL⟩
    refine le_of_tendsto_of_tendsto (hlim _)
      (((tendsto_const_nhds.mul (hlim α)).add (tendsto_const_nhds.mul (hlim β))).sub tendsto_const_nhds)
      (hev.mono fun L hL => hfin L.val L.property hL)
  refine ⟨pS, hI, hlim, hconvK, ?_, fun θ ℓ => ⟨hder θ ℓ, NlsGge.Pressure.S17PR03.chargeDensityMean_pos t θ ℓ (hI θ ℓ)⟩⟩
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hcomp : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image ℝ x y]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨cK, hcK, hK⟩ := hconvK (segment ℝ x y) hcomp (convex_segment x y)
  have hb1 : b ≤ 1 := by linarith
  have hmem := hK x (left_mem_segment ℝ x y) y (right_mem_segment ℝ x y) b hb.le hb1
  have ha' : a = 1 - b := by linarith
  have hsum : 0 < ∑ ℓ : Fin t.d, (x ℓ - y ℓ) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon
      push_neg at hcon
      exact hxy (funext hcon)
    have hi2 : 0 < (x i - y i) ^ 2 := by have := sub_ne_zero.2 hi; positivity
    exact lt_of_lt_of_le hi2
      (Finset.single_le_sum (f := fun ℓ => (x ℓ - y ℓ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  subst ha'
  have hpos : 0 < cK / 2 * b * (1 - b) * ∑ ℓ : Fin t.d, (x ℓ - y ℓ) ^ 2 :=
    mul_pos (mul_pos (mul_pos (div_pos hcK two_pos) hb) ha) hsum
  simp only [smul_eq_mul]
  linarith

end NlsGge.Pressure

end S17PR03Wrap
