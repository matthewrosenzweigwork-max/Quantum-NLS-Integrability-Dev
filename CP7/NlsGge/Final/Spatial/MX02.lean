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
import NlsGge.Probability.TotalVariationDefinitions
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftObserved
import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.InfiniteVolume.Fields.Smooth
import NlsGge.InfiniteVolume.Fields.SmoothTopology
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
import NlsGge.Probability.UniqueWeakLimit
import NlsGge.Signed.PeriodicInvarianceFiniteGap
import NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness
import NlsGge.Final.Spine
import NlsGge.Final.CanonicalStaticLaw
import NlsGge.Final.Moments.MO02
import NlsGge.Final.Spatial.MX01
import NlsGge.Final.Spatial.MX03Support

open scoped ContDiff
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
open scoped ContDiff
open NlsGge.InfiniteVolume
-- ===== p4-mx02 INLINE p4-mx02/MX02Stage1.lean =====

/-!

translation/phase invariant (FP-08 helpers `Invariance.canonical_translate_invariant` / `canonical_phase_invariant`);
pass to the ST-02 limit by testing against bounded continuous functions (translation and phase rotation are continuous
on Ω) and conclude by the uniqueness half of `canonicalStaticLaw_spec`. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Spatial.MX02

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ENNReal

theorem integral_eq_of_map_eq {X : Type*} [MeasurableSpace X] (ν : Measure X) (T : X → X) (hT : Measurable T)
    (hinv : ν.map T = ν) (g : X → ℝ) (hg : Measurable g) :
    ∫ u, g u ∂ν = ∫ u, g (T u) ∂ν := by
  conv_lhs => rw [← hinv]
  exact integral_map hT.aemeasurable hg.aestronglyMeasurable

/-- If a continuous self-map `S` of Ω is intertwined, at every period, with a self-map of the periodic fields that
preserves every FP-01 law, then `S` preserves the canonical static law. -/
theorem canonicalStaticLaw_map_eq_of_periodic (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) (S : SmoothLocal → SmoothLocal) (hS : Continuous S)
    (Tper : (L : ℝ) → SmoothPeriodic L → SmoothPeriodic L)
    (hcomm : ∀ (L : ℝ) (u : SmoothPeriodic L), (Tper L u).val = S u.val)
    (hinv : ∀ (L : ℝ) (hL : 0 < L) (ν : Measure (SmoothPeriodic L)), IsProbabilityMeasure ν →
      IsFourierCanonicalLimit β L hL ν → Measurable (Tper L) ∧ ν.map (Tper L) = ν) :
    ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)).map S =
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) := by
  set μ := NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ with hμdef
  have hspec := NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ
  have heq : μ.map S = μ := by
    rw [hμdef]
    refine hspec.2 _ (fun ν hν f => ?_)
    have hf2 := hspec.1 ν hν (f.compContinuous ⟨S, hS⟩)
    have hL : (fun L : {L : ℝ // 0 < L} =>
        ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val))) =
        fun L : {L : ℝ // 0 < L} =>
          ∫ u : SmoothPeriodic L.val, (f.compContinuous ⟨S, hS⟩) u.val ∂(ν L : Measure (SmoothPeriodic L.val)) := by
      funext L
      obtain ⟨hTm, hTinv⟩ := hinv L.val L.property (ν L : Measure (SmoothPeriodic L.val)) inferInstance (hν L)
      rw [integral_eq_of_map_eq _ (Tper L.val) hTm hTinv (fun u => f u.val)
        (f.continuous.measurable.comp measurable_subtype_coe)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      show f (Tper L.val u).val = f (S u.val)
      rw [hcomm]
    have hR : ∫ v, f v ∂((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ).map S : Measure SmoothLocal) =
        ∫ v, (f.compContinuous ⟨S, hS⟩) v
          ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) := by
      rw [ProbabilityMeasure.toMeasure_map, integral_map hS.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      rfl
    rw [hL, hR]
    exact hf2
  have h := congrArg (fun m : ProbabilityMeasure SmoothLocal => (m : Measure SmoothLocal)) heq
  simpa only [ProbabilityMeasure.toMeasure_map] using h

/-- MX-02 clause 1: invariance under every spatial translation. -/
theorem canonicalStaticLaw_translate_invariant (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) (h : ℝ) :
    ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)).map (SmoothField.translate h) =
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) :=
  canonicalStaticLaw_map_eq_of_periodic p b hp hb β hβ (SmoothField.translate h)
    (by exact SmoothField.continuous_translate.comp (Continuous.prodMk_right h))
    (fun L u => CP7FP08Probe.periodTranslate L h u) (fun L u => SmoothField.ext rfl)
    (fun L hL ν hν hlim => by
      haveI := hν
      exact Invariance.canonical_translate_invariant β L hL ν hlim h)

/-- MX-02 clause 2: invariance under every phase rotation. -/
theorem canonicalStaticLaw_phaseRotate_invariant (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) (θ : ℝ) :
    ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)).map (SmoothField.phaseRotate θ) =
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) :=
  canonicalStaticLaw_map_eq_of_periodic p b hp hb β hβ (SmoothField.phaseRotate θ)
    (by exact SmoothField.continuous_phaseRotate.comp (Continuous.prodMk_right θ))
    (fun L u => CP7FP08Probe.phaseRotate L θ u) (fun L u => SmoothField.ext rfl)
    (fun L hL ν hν hlim => by
      haveI := hν
      exact Invariance.canonical_phase_invariant β L hL ν hlim θ)

end NlsGge.Spatial.MX02

-- ===== p4-mx02 INLINE p4-mx02/MX02Stage4a.lean =====

/-!
Source route (05_tail_mixing_boundary.tex:146 "MO-02 supplies finite local second moments"): MO-02 clause (1)
(`local_polynomial_moments`, p1-mo02/MO02Root.lean 304026ac) at m = 0, q = 2, I = [-1, 1], applied to the weak limit
μ_W^∞ of the periodic extensions of FP-01 laws along L_k = k + 1 (ST-02, `canonicalStaticLaw_spec`). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Spatial.MX02

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open scoped ENNReal NNReal

/-- μ_W^∞ is the weak limit of the periodic extensions of FP-01 laws along `L_k = k + 1`. -/
theorem canonicalStaticLaw_tendsto_seq (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    let ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val) :=
      fun L => ((NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1 L).exists.choose
    let sub : ℕ → {L : ℝ // 0 < L} := fun k => ⟨(k : ℝ) + 1, by positivity⟩
    Tendsto (fun k => (ν (sub k)).map (fun u : SmoothPeriodic (sub k).val => u.val)) atTop
      (𝓝 (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ)) := by
  intro ν sub
  have hν : ∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val)) :=
    fun L => ((NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1 L).exists.choose_spec
  have hsubT : Tendsto sub atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨⌈B.val⌉₊, fun k hk => ?_⟩
    show B.val ≤ (k : ℝ) + 1
    have h1 := Nat.le_ceil B.val
    have h2 : (⌈B.val⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h1 := ((NlsGge.Thermodynamic.canonicalStaticLaw_spec p b hp hb β hβ).1 ν hν f).comp hsubT
  refine h1.congr (fun k => ?_)
  show ∫ u : SmoothPeriodic (sub k).val, f u.val ∂(ν (sub k) : Measure _) =
    ∫ x, f x ∂((ν (sub k) : Measure (SmoothPeriodic (sub k).val)).map (fun u => u.val))
  rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]

/-- MX-02 clause 5a: finite second moment of the point evaluation (via MO-02). -/
theorem canonicalStaticLaw_integrable_sq_eval (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2)
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) := by
  have hlimT := canonicalStaticLaw_tendsto_seq p b hp hb β hβ
  dsimp only at hlimT
  set ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val) :=
    fun L => ((NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1 L).exists.choose with hνdef
  have hν : ∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val)) :=
    fun L => ((NlsGge.Thermodynamic.canonical_smooth_weak_convergence p b hp hb β hβ).1 L).exists.choose_spec
  obtain ⟨M, hMtop, -, hlim⟩ :=
    ((NlsGge.InfiniteVolume.Moments.local_polynomial_moments).1 p b hp hb β hβ).1 (-1) 1 (by norm_num) 0 2
      (by norm_num)
  have hbound := hlim (fun k => (k : ℝ) + 1) (fun k => by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (fun k => (ν ⟨(k : ℝ) + 1, by positivity⟩ : Measure (SmoothPeriodic ((k : ℝ) + 1))))
    (fun k => hν ⟨(k : ℝ) + 1, by positivity⟩)
    (fun k => (ν ⟨(k : ℝ) + 1, by positivity⟩).map (fun u : SmoothPeriodic ((k : ℝ) + 1) => u.val))
    (fun k => rfl) _ hlimT
  have hcont : Continuous (fun u : SmoothLocal => u.toFun 0) := by
    have h := (NlsGge.Thermodynamic.LocalizedTightness.continuous_derivative_eval 0).comp
      (Continuous.prodMk_left (0 : ℝ))
    simpa only [Function.comp_def, iteratedDeriv_zero] using h
  refine ⟨((hcont.norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (le_trans (lintegral_mono fun u => ?_) hbound) hMtop
  have hle : ‖u.toFun 0‖ₑ ≤ NlsGge.Signed.Periodic.CP7MO02Probe.cmNorm 0 (-1) 1 u := by
    refine le_iSup_of_le 0 (le_iSup_of_le le_rfl (le_iSup_of_le 0 (le_iSup_of_le ⟨by norm_num, by norm_num⟩ ?_)))
    rw [iteratedDeriv_zero]
    exact le_rfl
  rw [enorm_pow, enorm_norm, ENNReal.rpow_two]
  exact pow_le_pow_left' hle 2

end NlsGge.Spatial.MX02

-- ===== p4-mx02 INLINE p4-mx02/nd/MX02NonDegenerate.lean =====

/-!
# MX-02 stage 4b: Gaussian non-degeneracy (p4-mx02-nd)

The periodic physical Gaussian, and hence every `LocalGaussianReference`, gives
probability zero to `{u(x₀) = 0}`.  Rotation argument: rotating ONLY the zero Fourier
coordinate by `e^{iθ}` preserves the coordinate law, shifts `u(y)` by
`(e^{iθ}-1) z₀ / √T` (a.e., from the uniform Fourier reconstruction), and the resulting
events for countably many distinct `e^{iθ}` are disjoint off the null set `{z₀ = 0}`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section
namespace NlsGge.Spatial.MX02

open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification

/-- angle profile rotating only the zero mode -/
def nd_theta0 (θ : ℝ) : ℤ → ℝ := fun n => if n = 0 then θ else 0

/-- rotation of only the zero Fourier coordinate -/
def nd_rot0 (θ : ℝ) (z : ℤ → ℂ) : ℤ → ℂ :=
  fun n => Complex.exp (nd_theta0 θ n * Complex.I) * z n

theorem nd_measurable_rot0 (θ : ℝ) : Measurable (nd_rot0 θ) :=
  measurable_pi_iff.mpr fun n => (measurable_pi_apply n).const_mul _

/-- single-coordinate invariance of the countable complex Gaussian -/
theorem nd_rot0_invariant (q : ℤ → ℝ) (hq : ∀ n, 0 < q n) (θ : ℝ) :
    (NlsGge.Measure.countableComplexGaussian q).map (nd_rot0 θ) =
      NlsGge.Measure.countableComplexGaussian q :=
  NlsGge.Specification.SP05M3C.coordRotate_countableComplexGaussian q hq (nd_theta0 θ)

/-- no atom at zero of the complex Gaussian -/
theorem nd_complexGaussian_singleton_zero (a : ℝ) (ha : 0 < a) :
    NlsGge.Measure.complexGaussian a {0} = 0 := by
  have hv := NlsGge.Measure.componentVariance_ne_zero a ha
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  unfold NlsGge.Measure.complexGaussian
  rw [Measure.map_apply Complex.measurableEquivRealProd.symm.measurable
    (measurableSet_singleton 0)]
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' {(0 : ℂ)} =
      ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, MeasurableEquiv.symm_apply_eq,
      Complex.measurableEquivRealProd_apply]
    simp [Prod.ext_iff, eq_comm]
  rw [hpre, Measure.prod_prod, measure_singleton, zero_mul]

/-- the zero coordinate vanishes with probability zero -/
theorem nd_coord_zero_null (q : ℤ → ℝ) (hq : ∀ n, 0 < q n) :
    NlsGge.Measure.countableComplexGaussian q {z | z 0 = 0} = 0 := by
  have hset : {z : ℤ → ℂ | z 0 = 0} = (fun z : ℤ → ℂ => z 0) ⁻¹' {0} := rfl
  rw [hset]
  unfold NlsGge.Measure.countableComplexGaussian
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
    Measure.infinitePi_map_eval]
  exact nd_complexGaussian_singleton_zero (q 0) (hq 0)

/-- linearity of the partial Fourier reconstruction in the zero coordinate -/
theorem nd_fourierPartial_rot0 (L : ℝ) (N : ℕ) (θ : ℝ) (z : ℤ → ℂ) (x : ℝ) :
    fourierPartial L N (nd_rot0 θ z) x =
      fourierPartial L N z x +
        (Real.sqrt L : ℂ)⁻¹ * ((Complex.exp (θ * Complex.I) - 1) * z 0) := by
  unfold fourierPartial
  have h0 : (0 : ℤ) ∈ NlsGge.Pilot.symmetricModes N := by
    simp [NlsGge.Pilot.symmetricModes]
  have hsplit : ∀ n : ℤ,
      nd_rot0 θ z n * Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) =
        z n * Complex.exp (((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) +
          (if n = 0 then (Complex.exp (θ * Complex.I) - 1) * z 0 else 0) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp [nd_rot0, nd_theta0, physicalFrequency]
      try ring
    · simp [nd_rot0, nd_theta0, hn]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos h0, mul_add]

/-- point evaluation is continuous on `C^∞(U)` at points of `U` -/
theorem nd_continuous_eval {U : TopologicalSpace.Opens ℝ} (x : ℝ) (hx : x ∈ (U : Set ℝ)) :
    Continuous (fun v : SmoothField U => v.toFun x) := by
  have h : Continuous (fun v : SmoothField U => (v.jet 0) ⟨x, hx⟩) :=
    (continuous_eval_const (⟨x, hx⟩ : (U : Set ℝ))).comp
      (SmoothField.continuous_jet 0)
  simpa [SmoothField.jet] using h

/-- **Gaussian non-degeneracy (periodic form).** The physical periodic Gaussian gives
probability zero to the vanishing of the field at any fixed point. -/
theorem nd_physicalGaussian_eval_null (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ)
    (hsc : IsConvexReference p b sc) (T : ℝ) (hT : 0 < T) (x₀ : ℝ) :
    physicalGaussianLaw p b hp hb sc hsc T hT {u | u.val.toFun x₀ = 0} = 0 := by
  obtain ⟨-, -, Φ, hΦ, hmapΦ, hsample⟩ :=
    physicalGaussianLaw_characterization p b hp hb sc hsc T hT
  have hq : ∀ n : ℤ, 0 < evenSeries sc (physicalFrequency T n) := fun n =>
    hsc.evenSeries_pos (lt_trans (by norm_num) hp) _
  have hinv : ∀ θ, (fourierCoordinateLaw (evenSeries sc) T).map (nd_rot0 θ) =
      fourierCoordinateLaw (evenSeries sc) T := fun θ => by
    unfold fourierCoordinateLaw; exact nd_rot0_invariant _ hq θ
  have hnull0 : fourierCoordinateLaw (evenSeries sc) T {z | z 0 = 0} = 0 := by
    unfold fourierCoordinateLaw; exact nd_coord_zero_null _ hq
  haveI hprob : IsProbabilityMeasure (fourierCoordinateLaw (evenSeries sc) T) := by
    unfold fourierCoordinateLaw; infer_instance
  set μ := fourierCoordinateLaw (evenSeries sc) T with hμ
  -- reduce the evaluation point to the fundamental cell
  set y : ℝ := x₀ - (⌊x₀ / T⌋ : ℝ) * T with hy
  have hxT : x₀ / T * T = x₀ := div_mul_cancel₀ x₀ hT.ne'
  have hyI : y ∈ Set.Icc 0 T := by
    have h1 := Int.floor_le (x₀ / T)
    have h2 := Int.lt_floor_add_one (x₀ / T)
    have h1' := mul_le_mul_of_nonneg_right h1 hT.le
    have h2' := mul_lt_mul_of_pos_right h2 hT
    constructor <;> nlinarith
  have hval : ∀ u : SmoothPeriodic T, u.val.toFun x₀ = u.val.toFun y := fun u => by
    rw [hy]; exact (u.property.sub_int_mul_eq ⌊x₀ / T⌋).symm
  have hevT : ∀ x : ℝ, Continuous (fun u : SmoothLocal => u.toFun x) := fun x =>
    nd_continuous_eval x (by simp)
  have hA : MeasurableSet {u : SmoothPeriodic T | u.val.toFun x₀ = 0} :=
    measurableSet_eq_fun ((hevT x₀).measurable.comp measurable_subtype_coe) measurable_const
  have hf : Measurable (fun z : ℤ → ℂ => (Φ z).val.toFun y) :=
    (hevT y).measurable.comp (measurable_subtype_coe.comp hΦ)
  rw [← hmapΦ, Measure.map_apply hΦ hA]
  set E : Set (ℤ → ℂ) := Φ ⁻¹' {u : SmoothPeriodic T | u.val.toFun x₀ = 0} with hE
  have hEm : MeasurableSet E := hΦ hA
  -- pointwise convergence of the reconstruction on the cell
  have hpt : ∀ z, (∀ k : ℕ, TendstoUniformlyOn
      (fun N y => iteratedDeriv k (fourierPartial T N z) y)
      (iteratedDeriv k (Φ z).val.toFun) atTop (Set.Icc 0 T)) →
      Tendsto (fun N => fourierPartial T N z y) atTop (𝓝 ((Φ z).val.toFun y)) := by
    intro z hz
    have := (hz 0).tendsto_at hyI
    simpa only [iteratedDeriv_zero] using this
  -- a.e. linearity of the reconstruction in the zero coordinate
  have hae : ∀ θ : ℝ, ∀ᵐ z ∂μ, (Φ (nd_rot0 θ z)).val.toFun y =
      (Φ z).val.toFun y + (Real.sqrt T : ℂ)⁻¹ * ((Complex.exp (θ * Complex.I) - 1) * z 0) := by
    intro θ
    have h1 := hsample
    rw [← hinv θ] at h1
    have h2 := ae_of_ae_map (nd_measurable_rot0 θ).aemeasurable h1
    filter_upwards [hsample, h2] with z hz hz'
    have h3 : Tendsto (fun N => fourierPartial T N (nd_rot0 θ z) y) atTop
        (𝓝 ((Φ z).val.toFun y +
          (Real.sqrt T : ℂ)⁻¹ * ((Complex.exp (θ * Complex.I) - 1) * z 0))) := by
      simp_rw [nd_fourierPartial_rot0]
      exact (hpt z hz.2).add_const _
    exact tendsto_nhds_unique (hpt _ hz'.2) h3
  -- measurable representatives of the rotated events
  let E' : ℝ → Set (ℤ → ℂ) := fun θ => {z | (Φ z).val.toFun y +
      (Real.sqrt T : ℂ)⁻¹ * ((Complex.exp (θ * Complex.I) - 1) * z 0) = 0}
  have hE'm : ∀ θ, MeasurableSet (E' θ) := fun θ =>
    measurableSet_eq_fun (hf.add (measurable_const.mul
      (measurable_const.mul (measurable_pi_apply 0)))) measurable_const
  have hE' : ∀ θ, μ (E' θ) = μ E := by
    intro θ
    have hrot : μ (nd_rot0 θ ⁻¹' E) = μ E := by
      rw [← Measure.map_apply (nd_measurable_rot0 θ) hEm, hinv θ]
    rw [← hrot]
    refine measure_congr ?_
    filter_upwards [hae θ] with z hz
    refine propext ?_
    change (Φ z).val.toFun y +
      (Real.sqrt T : ℂ)⁻¹ * ((Complex.exp (θ * Complex.I) - 1) * z 0) = 0 ↔
        (Φ (nd_rot0 θ z)).val.toFun x₀ = 0
    rw [hval, hz]
  -- the countable family of distinct angles
  let θs : ℕ → ℝ := fun k => Real.pi / ((k : ℝ) + 2)
  have hθI : ∀ k, θs k ∈ Set.Icc 0 Real.pi := fun k => by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by have := k.cast_nonneg (α := ℝ); linarith
    exact ⟨div_nonneg Real.pi_pos.le (by linarith), div_le_self Real.pi_pos.le hk⟩
  have hθinj : ∀ k j, Complex.exp (θs k * Complex.I) = Complex.exp (θs j * Complex.I) →
      k = j := by
    intro k j h
    have hc := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at hc
    have hθ := Real.injOn_cos (hθI k) (hθI j) hc
    have hk0 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hj0 : (j : ℝ) + 2 ≠ 0 := by positivity
    simp only [θs] at hθ
    rw [div_eq_div_iff hk0 hj0] at hθ
    have h4 := mul_left_cancel₀ Real.pi_ne_zero hθ
    exact_mod_cast (by linarith : (k : ℝ) = j)
  let F : ℕ → Set (ℤ → ℂ) := fun k => E' (θs k) ∩ {z | z 0 ≠ 0}
  have hFm : ∀ k, MeasurableSet (F k) := fun k =>
    (hE'm _).inter (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).compl
  have hFk : ∀ k, μ (F k) = μ E := fun k => by
    rw [← hE' (θs k)]
    refine measure_inter_conull ?_
    have hc : ({z : ℤ → ℂ | z 0 ≠ 0})ᶜ = {z | z 0 = 0} := by ext z; simp
    rw [hc]; exact hnull0
  have ha0 : (Real.sqrt T : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hT).ne')
  have hdisj : Pairwise (Function.onFun Disjoint F) := by
    intro k j hkj
    refine Set.disjoint_left.mpr fun z hk hj => hkj ?_
    obtain ⟨hk1, hk2⟩ := hk
    obtain ⟨hj1, -⟩ := hj
    change (Φ z).val.toFun y +
      (Real.sqrt T : ℂ)⁻¹ * ((Complex.exp (θs k * Complex.I) - 1) * z 0) = 0 at hk1
    change (Φ z).val.toFun y +
      (Real.sqrt T : ℂ)⁻¹ * ((Complex.exp (θs j * Complex.I) - 1) * z 0) = 0 at hj1
    have hz0 : z 0 ≠ 0 := hk2
    have he : (Real.sqrt T : ℂ)⁻¹ * ((Complex.exp (θs k * Complex.I) - 1) * z 0) =
        (Real.sqrt T : ℂ)⁻¹ * ((Complex.exp (θs j * Complex.I) - 1) * z 0) := by
      linear_combination hk1 - hj1
    have he2 := mul_right_cancel₀ hz0 (mul_left_cancel₀ ha0 he)
    exact hθinj k j (sub_left_inj.mp he2)
  by_contra hne
  have hle : μ (⋃ k, F k) ≤ 1 := prob_le_one
  rw [measure_iUnion hdisj hFm, tsum_congr hFk,
    ENNReal.tsum_const_eq_top_of_ne_zero hne] at hle
  exact absurd hle (by simp)

/-- **Gaussian non-degeneracy (local reference form).** For `x₀ ∈ U`, the local Gaussian
reference gives probability zero to `{v(x₀) = 0}`. -/
theorem nd_localGaussianReference_eval_null (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc) (U : TopologicalSpace.Opens ℝ)
    (T : ℝ) (hT : 0 < T) (x₀ : ℝ) (hx₀ : x₀ ∈ (U : Set ℝ)) :
    LocalGaussianReference p b hp hb sc hsc U T hT {v | v.toFun x₀ = 0} = 0 := by
  unfold LocalGaussianReference
  have hm : Measurable (fun u : SmoothPeriodic T =>
      SmoothField.restrict (le_top : U ≤ ⊤) u.1) :=
    (SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe
  rw [Measure.map_apply hm (measurableSet_eq_fun (nd_continuous_eval x₀ hx₀).measurable
    measurable_const)]
  refine measure_mono_null (fun u hu => ?_) (nd_physicalGaussian_eval_null p b hp hb sc hsc T hT x₀)
  change (U : Set ℝ).indicator u.val.toFun x₀ = 0 at hu
  rw [Set.indicator_of_mem hx₀] at hu
  exact hu

/-- corollary: the local Gaussian reference gives probability zero to `u ≡ 0` on a
nonempty patch `U`. -/
theorem nd_localGaussianReference_vanish_null (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc) (U : TopologicalSpace.Opens ℝ)
    (T : ℝ) (hT : 0 < T) (hU : (U : Set ℝ).Nonempty) :
    LocalGaussianReference p b hp hb sc hsc U T hT
      {v | ∀ x ∈ (U : Set ℝ), v.toFun x = 0} = 0 := by
  obtain ⟨x₀, hx₀⟩ := hU
  exact measure_mono_null (fun v hv => hv x₀ hx₀)
    (nd_localGaussianReference_eval_null p b hp hb sc hsc U T hT x₀ hx₀)

end NlsGge.Spatial.MX02


-- ===== p4-mx02 INLINE p4-mx02/pos/MX02Positivity.lean =====

/-!
Environment: P1's p1-mx03b MX03B.lean (bridges `canonical_window_equiv`), MO-02 root, MX-02 stages 1/4a/4b.
Route: P1 (iv) window equivalence on I = (-1,1) at the canonical patch period, plus stage 4b non-degeneracy at the
single point 0 ∈ I, gives P{u(0) = 0} = 0; with stage-4a integrability, `integral_pos_iff_support_of_nonneg`.
ROUTE DEVIATION D-26 (recorded): the source integrates over I (Tonelli + translation invariance); here the
single-point Gaussian null set already gives positivity, so neither Tonelli nor invariance is needed. -/

noncomputable section
namespace NlsGge.Spatial.MX02

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Thermodynamic

theorem canonicalStaticLaw_pos_sq_eval (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    0 < ∫ u, ‖u.toFun 0‖ ^ 2 ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) := by
  have hadmiss := hβ
  obtain ⟨B, κ, R, hadm⟩ := hadmiss
  obtain ⟨a₀, a₂, η, ha₀, ha₂, -, hscWith, -⟩ := exists_convex_reference hp hb hadm
  have hsc : IsConvexReference p b (physicalCorrection β a₀ a₂) := ⟨_, η, hscWith⟩
  obtain ⟨hσ, -⟩ := NlsGge.Specification.SonnetBR3.sigmaStar_bounds hp
  obtain ⟨_, F, ⟨A⟩⟩ := NlsGge.Thermodynamic.ST02Conditional.exists_admissible_exteriorFamily hσ
  let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩
  have h0I : (0 : ℝ) ∈ (I : Set ℝ) := by
    show (0 : ℝ) ∈ Set.Ioo (-1) 1
    constructor <;> norm_num
  have hI : Bornology.IsBounded (I : Set ℝ) := Metric.isBounded_Ioo (-1) 1
  have hwin := (NlsGge.Spatial.MX03Support.canonical_window_equiv p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A
    I hI).1
  have hS : MeasurableSet {v : SmoothField I | v.toFun 0 = 0} :=
    measurableSet_eq_fun (nd_continuous_eval 0 h0I).measurable measurable_const
  have hnull := hwin (nd_localGaussianReference_eval_null p b hp hb _ hsc I _ _ 0 h0I)
  have hm : Measurable (SmoothField.restrict (le_top : I ≤ ⊤)) :=
    (SmoothField.continuous_restrict (le_top : I ≤ ⊤)).measurable
  rw [Measure.map_apply hm hS] at hnull
  have hpre : SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' {v : SmoothField I | v.toFun 0 = 0} =
      {u : SmoothLocal | u.toFun 0 = 0} := by
    ext u
    change (I : Set ℝ).indicator u.toFun 0 = 0 ↔ u.toFun 0 = 0
    rw [Set.indicator_of_mem h0I]
  rw [hpre] at hnull
  have hZ : MeasurableSet {u : SmoothLocal | u.toFun 0 = 0} :=
    measurableSet_eq_fun (nd_continuous_eval 0 (by simp)).measurable measurable_const
  have hint := canonicalStaticLaw_integrable_sq_eval p b hp hb β hβ
  rw [integral_pos_iff_support_of_nonneg (fun u => by positivity) hint]
  have hsupp : Function.support (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2) =
      {u : SmoothLocal | u.toFun 0 = 0}ᶜ := by
    ext u; simp
  rw [hsupp, prob_compl_eq_one_sub hZ, hnull, tsub_zero]
  exact one_pos

end NlsGge.Spatial.MX02


-- ===== p4-mx02 INLINE p4-mx02/mix/MX02Mixing.lean =====

/-!

Generic part: for a Borel probability law `P` on `Ω = C^∞(ℝ;ℂ)` which is invariant under every
translation and whose (uncompleted) exhaustion-exterior tail `⨅ₙ ℰ_{(-(n+1),n+1)}` is `P`-trivial,
* (local decoupling, source proof of MX-02, display) `|∫ f·G − ∫f ∫G| ≤ C ∫|E[f|ℰₙ] − ∫f|` for
  `ℰₙ`-measurable `|G| ≤ C`, and the right side → 0 by PB-07 (`reverse_limit_generic`, Lévy downward)
  plus tail triviality;
* for `g` measurable for the values on `[-k,k]`, `g∘τ_h` is `ℰₙ`-measurable once `|h| ≥ k+n+1`;
* (approximation) `𝓕_k` = σ(values on `[-k,k]`) increase to the Borel σ-field (T's
  `borel_smoothField_eq_iSup_eval`), and `E[g|𝓕_k] → g` in `L¹` (Lévy upward, Mathlib
  `Integrable.tendsto_eLpNorm_condExp`; source: PB-06), with the original a.e. bound;
* complex functions via real and imaginary parts; ergodicity from mixing with `f = g = 1_B`.
ROUTE NOTES (recorded): only `g` is localized (the source localizes both `f` and `g`; the decoupling
bound does not need `f` local); the L¹ approximation uses Mathlib's Lévy upward theorem directly
instead of the PB-06 export (same theorem content). -/

set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX02

open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Specification
open scoped ENNReal NNReal

theorem mx_continuous_eval (x : ℝ) : Continuous (fun u : SmoothLocal => u.toFun x) := by
  have h : Continuous (fun v : SmoothLocal => (v.jet 0) ⟨x, by simp⟩) :=
    (continuous_eval_const (⟨x, by simp⟩ : ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))).comp
      (SmoothField.continuous_jet 0)
  simpa [SmoothField.jet] using h

theorem mx_measurable_translate (h : ℝ) : Measurable (SmoothField.translate h) :=
  (SmoothField.continuous_translate.comp
    (Continuous.prodMk continuous_const continuous_id)).measurable

/-- `𝓕_k`: σ-field of the values on `[-k, k]`. -/
def mx_loc (k : ℕ) : MeasurableSpace SmoothLocal :=
  ⨆ x : {x : ℝ // |x| ≤ k}, MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)

/-- `ℰₙ`: exterior σ-field of the exhaustion entry `(-(n+1), n+1)`. -/
def mx_ext (n : ℕ) : MeasurableSpace SmoothLocal :=
  exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))

theorem mx_comap_eval_le (x : ℝ) :
    MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x) (borel ℂ) ≤
      (inferInstance : MeasurableSpace SmoothLocal) := by
  have h := (mx_continuous_eval x).measurable.comap_le
  rwa [BorelSpace.measurable_eq (α := ℂ)] at h

theorem mx_loc_le (k : ℕ) : mx_loc k ≤ (inferInstance : MeasurableSpace SmoothLocal) :=
  iSup_le fun x => mx_comap_eval_le x.1

theorem mx_loc_mono : Monotone mx_loc := by
  intro k l hkl
  refine iSup_le fun x => ?_
  have hx : |x.1| ≤ (l : ℝ) := x.2.trans (by exact_mod_cast hkl)
  exact le_iSup_of_le (⟨x.1, hx⟩ : {x : ℝ // |x| ≤ l}) le_rfl

theorem mx_loc_iSup : (⨆ k, mx_loc k) = (inferInstance : MeasurableSpace SmoothLocal) := by
  refine le_antisymm (iSup_le mx_loc_le) ?_
  refine (NlsGge.Probability.Lift.borel_smoothField_eq_iSup_eval ⊤).le.trans ?_
  refine iSup_le fun x => ?_
  obtain ⟨k, hk⟩ := exists_nat_ge |x.1|
  exact le_iSup_of_le k (le_iSup_of_le (⟨x.1, hk⟩ : {y : ℝ // |y| ≤ k}) le_rfl)

theorem mx_ext_le (n : ℕ) : mx_ext n ≤ (inferInstance : MeasurableSpace SmoothLocal) :=
  exteriorSigma_le_borel _

theorem mx_ext_anti (n : ℕ) : mx_ext (n + 1) ≤ mx_ext n := by
  unfold mx_ext exteriorSigma
  refine iSup_le fun x => ?_
  have hx : x.1 ∉ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
    intro hmem
    apply x.2
    obtain ⟨h1, h2⟩ := hmem
    push_cast
    constructor <;> linarith
  exact le_iSup_of_le
    (⟨x.1, hx⟩ : {y : ℝ // y ∉ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)}) le_rfl

/-- far translates of `𝓕_k`-observables are exterior observables -/
theorem mx_comap_translate_le (k n : ℕ) (h : ℝ) (hh : (k : ℝ) + n + 1 ≤ |h|) :
    MeasurableSpace.comap (SmoothField.translate h) (mx_loc k) ≤ mx_ext n := by
  unfold mx_loc mx_ext exteriorSigma
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun x => ?_
  rw [MeasurableSpace.comap_comp]
  have hx : x.1 + h ∉ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
    intro hmem
    have h1 : |x.1 + h| < (n + 1 : ℝ) := abs_lt.mpr hmem
    have h2 : |h| ≤ |x.1 + h| + |x.1| := by
      calc |h| = |(x.1 + h) + (-x.1)| := by congr 1; ring
        _ ≤ |x.1 + h| + |-x.1| := abs_add_le _ _
        _ = |x.1 + h| + |x.1| := by rw [abs_neg]
    have h3 := x.2
    linarith
  exact le_iSup_of_le
    (⟨x.1 + h, hx⟩ : {y : ℝ // y ∉ Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)}) le_rfl

/-- PB-07 (Lévy downward, generic form) + tail triviality: `E[f|ℰₙ] → ∫ f` in `L¹(P)`. -/
theorem mx_tail_L1 (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (htriv : ∀ A : Set SmoothLocal, MeasurableSet[⨅ n, mx_ext n] A → P A = 0 ∨ P A = 1)
    (f : SmoothLocal → ℝ) (hf : Integrable f P) :
    Tendsto (fun n => ∫ u, |(P[f | mx_ext n]) u - ∫ v, f v ∂P| ∂P) atTop (𝓝 0) := by
  obtain ⟨-, hL1, htr⟩ := NlsGge.Probability.reverse_limit_generic P mx_ext mx_ext_le mx_ext_anti
    f hf _ rfl
  have hc := htr htriv
  refine hL1.congr fun n => integral_congr_ae ?_
  filter_upwards [hc] with u hu
  rw [hu]

/-- the conditional-expectation decoupling bound of the source proof -/
theorem mx_decouple (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    {m : MeasurableSpace SmoothLocal}
    (hm : m ≤ (SmoothField.instMeasurableSpace : MeasurableSpace SmoothLocal))
    (f G : SmoothLocal → ℝ) (hf : Integrable f P) (hG : Measurable[m] G) (C : ℝ)
    (hGC : ∀ᵐ u ∂P, |G u| ≤ C) :
    |∫ u, f u * G u ∂P - (∫ u, f u ∂P) * ∫ u, G u ∂P| ≤
      C * ∫ u, |(P[f | m]) u - ∫ v, f v ∂P| ∂P := by
  have hGm : @Measurable SmoothLocal ℝ SmoothField.instMeasurableSpace _ G := hG.mono hm le_rfl
  have hGb : ∀ᵐ u ∂P, ‖G u‖ ≤ C := hGC.mono fun u hu => by rwa [Real.norm_eq_abs]
  have hGf : Integrable (fun u => G u * f u) P := hf.bdd_mul hGm.aestronglyMeasurable hGb
  have hGi : Integrable G P := (integrable_const C).mono' hGm.aestronglyMeasurable hGb
  have hce : Integrable (P[f | m]) P := integrable_condExp
  have h1 : P[G * f | m] =ᵐ[P] G * P[f | m] :=
    condExp_mul_of_stronglyMeasurable_left hG.stronglyMeasurable hGf hf
  have hEG : Integrable (fun u => (P[f | m]) u * G u) P :=
    hce.mul_bdd hGm.aestronglyMeasurable hGb
  have hpull : ∫ u, f u * G u ∂P = ∫ u, (P[f | m]) u * G u ∂P := by
    calc ∫ u, f u * G u ∂P = ∫ u, (G * f) u ∂P := by
          congr 1; funext u; simp only [Pi.mul_apply]; ring
      _ = ∫ u, (P[G * f | m]) u ∂P := (integral_condExp hm).symm
      _ = ∫ u, (G * P[f | m]) u ∂P := integral_congr_ae h1
      _ = ∫ u, (P[f | m]) u * G u ∂P := by
          congr 1; funext u; simp only [Pi.mul_apply]; ring
  have hprod : (∫ v, f v ∂P) * ∫ u, G u ∂P = ∫ u, (∫ v, f v ∂P) * G u ∂P :=
    (integral_const_mul _ _).symm
  have hsub : ∫ u, (P[f | m]) u * G u ∂P - ∫ u, (∫ v, f v ∂P) * G u ∂P =
      ∫ u, ((P[f | m]) u * G u - (∫ v, f v ∂P) * G u) ∂P :=
    (integral_sub hEG (hGi.const_mul _)).symm
  rw [hpull, hprod, hsub]
  calc |∫ u, ((P[f | m]) u * G u - (∫ v, f v ∂P) * G u) ∂P|
      ≤ ∫ u, |(P[f | m]) u * G u - (∫ v, f v ∂P) * G u| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ u, C * |(P[f | m]) u - ∫ v, f v ∂P| ∂P := by
        refine integral_mono_ae ((hEG.sub (hGi.const_mul _)).abs)
          (((hce.sub (integrable_const _)).abs).const_mul C) ?_
        filter_upwards [hGC] with u hu
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    _ = C * ∫ u, |(P[f | m]) u - ∫ v, f v ∂P| ∂P := integral_const_mul _ _

theorem mx_integral_translate (P : Measure SmoothLocal)
    (hinv : ∀ h : ℝ, P.map (SmoothField.translate h) = P) (h : ℝ) (φ : SmoothLocal → ℝ)
    (hφ : Measurable φ) :
    ∫ u, φ (SmoothField.translate h u) ∂P = ∫ u, φ u ∂P := by
  rw [← integral_map (mx_measurable_translate h).aemeasurable hφ.aestronglyMeasurable, hinv h]

/-- mixing for a local second function -/
theorem mx_mixing_local (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hinv : ∀ h : ℝ, P.map (SmoothField.translate h) = P)
    (htriv : ∀ A : Set SmoothLocal, MeasurableSet[⨅ n, mx_ext n] A → P A = 0 ∨ P A = 1)
    (f : SmoothLocal → ℝ) (hf : Integrable f P)
    (k : ℕ) (g : SmoothLocal → ℝ) (hg : Measurable[mx_loc k] g) (C : ℝ)
    (hgC : ∀ᵐ u ∂P, |g u| ≤ C) :
    Tendsto (fun h : ℝ => ∫ u, f u * g (SmoothField.translate h u) ∂P) (cocompact ℝ)
      (𝓝 ((∫ u, f u ∂P) * ∫ u, g u ∂P)) := by
  have hgm : Measurable g := hg.mono (mx_loc_le k) le_rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C' : ℝ := |C| + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hC'ne : C' ≠ 0 := hC'pos.ne'
  have hL := mx_tail_L1 P htriv f hf
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hL) (ε / C') (div_pos hε hC'pos)).exists
  have hball : (Metric.closedBall (0 : ℝ) ((k : ℝ) + n + 1))ᶜ ∈ cocompact ℝ :=
    (isCompact_closedBall _ _).compl_mem_cocompact
  filter_upwards [hball] with h hh
  have hh' : (k : ℝ) + n + 1 ≤ |h| := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      not_le] at hh
    exact hh.le
  have hτ : @Measurable _ _ (mx_ext n) (mx_loc k) (SmoothField.translate h) :=
    measurable_iff_comap_le.mpr (mx_comap_translate_le k n h hh')
  have hG : Measurable[mx_ext n] (fun u => g (SmoothField.translate h u)) := hg.comp hτ
  have hmT := mx_measurable_translate h
  have hGC : ∀ᵐ u ∂P, |g (SmoothField.translate h u)| ≤ C' := by
    have h0 : ∀ᵐ u ∂(P.map (SmoothField.translate h)), |g u| ≤ C' := by
      rw [hinv h]
      exact hgC.mono fun u hu => hu.trans (by rw [hC']; linarith [le_abs_self C])
    exact ae_of_ae_map hmT.aemeasurable h0
  have hb := mx_decouple P (mx_ext_le n) f _ hf hG C' hGC
  rw [mx_integral_translate P hinv h g hgm] at hb
  rw [Real.dist_eq]
  rw [Real.dist_eq, sub_zero] at hn
  have hnn : 0 ≤ ∫ u, |(P[f | mx_ext n]) u - ∫ v, f v ∂P| ∂P :=
    integral_nonneg fun _ => abs_nonneg _
  rw [abs_of_nonneg hnn] at hn
  calc _ ≤ C' * ∫ u, |(P[f | mx_ext n]) u - ∫ v, f v ∂P| ∂P := hb
    _ < C' * (ε / C') := mul_lt_mul_of_pos_left hn hC'pos
    _ = ε := by field_simp

/-- the local filtration `𝓕_k` -/
def mx_filt : Filtration ℕ (inferInstance : MeasurableSpace SmoothLocal) :=
  ⟨mx_loc, mx_loc_mono, mx_loc_le⟩

/-- L¹ local approximation (Lévy upward; source PB-06) -/
theorem mx_local_approx (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (g : SmoothLocal → ℝ) (hg : Measurable g) (hgi : Integrable g P) :
    Tendsto (fun k => ∫ u, |(P[g | mx_filt k]) u - g u| ∂P) atTop (𝓝 0) := by
  have hsm : StronglyMeasurable[⨆ n, mx_filt n] g := by
    have h : (⨆ n, mx_filt n) = (inferInstance : MeasurableSpace SmoothLocal) := mx_loc_iSup
    rw [h]
    exact hg.stronglyMeasurable
  have hL := hgi.tendsto_eLpNorm_condExp (ℱ := mx_filt) hsm
  have heq : ∀ k, ∫ u, |(P[g | mx_filt k]) u - g u| ∂P =
      (eLpNorm (P[g | mx_filt k] - g) 1 P).toReal := by
    intro k
    have hint : Integrable (P[g | mx_filt k] - g) P := integrable_condExp.sub hgi
    rw [eLpNorm_one_eq_lintegral_enorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hint,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  simp_rw [heq]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
  simpa [Function.comp_def] using this

theorem mx_abs_integral_le (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (f : SmoothLocal → ℝ) (C : ℝ) (hfC : ∀ u, |f u| ≤ C) : |∫ u, f u ∂P| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C)
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hfC u)
  simpa [Real.norm_eq_abs] using h

/-- real mixing for bounded Borel functions -/
theorem mx_mixing_real (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hinv : ∀ h : ℝ, P.map (SmoothField.translate h) = P)
    (htriv : ∀ A : Set SmoothLocal, MeasurableSet[⨅ n, mx_ext n] A → P A = 0 ∨ P A = 1)
    (f g : SmoothLocal → ℝ) (hf : Measurable f) (hg : Measurable g) (Cf Cg : ℝ≥0)
    (hfC : ∀ u, |f u| ≤ Cf) (hgC : ∀ u, |g u| ≤ Cg) :
    Tendsto (fun h : ℝ => ∫ u, f u * g (SmoothField.translate h u) ∂P) (cocompact ℝ)
      (𝓝 ((∫ u, f u ∂P) * ∫ u, g u ∂P)) := by
  have hfb : ∀ u, ‖f u‖ ≤ (Cf : ℝ) := fun u => by rw [Real.norm_eq_abs]; exact hfC u
  have hgb : ∀ u, ‖g u‖ ≤ (Cg : ℝ) := fun u => by rw [Real.norm_eq_abs]; exact hgC u
  have hfi : Integrable f P := (integrable_const (Cf : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ hfb)
  have hgi : Integrable g P := (integrable_const (Cg : ℝ)).mono' hg.aestronglyMeasurable
    (ae_of_all _ hgb)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D : ℝ := (Cf : ℝ) + 1 with hD
  have hDpos : 0 < D := by positivity
  have hD3 : 0 < 3 * D := by positivity
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp (mx_local_approx P g hg hgi)) (ε / (3 * D))
    (div_pos hε hD3)).exists
  rw [Real.dist_eq, sub_zero] at hk
  set gk : SmoothLocal → ℝ := P[g | mx_filt k] with hgk
  set δ : ℝ := ∫ u, |gk u - g u| ∂P with hδ
  have hδnn : 0 ≤ δ := integral_nonneg fun _ => abs_nonneg _
  rw [abs_of_nonneg hδnn] at hk
  have hgkL : Measurable[mx_loc k] gk := stronglyMeasurable_condExp.measurable
  have hgkM : Measurable gk := hgkL.mono (mx_loc_le k) le_rfl
  have hgki : Integrable gk P := integrable_condExp
  have hgkb : ∀ᵐ u ∂P, |gk u| ≤ (Cg : ℝ) :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (R := (Cg : ℝ)) (ae_of_all _ hgC)
  have hloc := mx_mixing_local P hinv htriv f hfi k gk hgkL Cg hgkb
  filter_upwards [(Metric.tendsto_nhds.mp hloc) (ε / 3) (by positivity)] with h hh
  rw [Real.dist_eq] at hh ⊢
  have hmT := mx_measurable_translate h
  have hGi : Integrable (fun u => g (SmoothField.translate h u)) P := by
    have : Integrable g (P.map (SmoothField.translate h)) := by rw [hinv h]; exact hgi
    exact this.comp_measurable hmT
  have hGki : Integrable (fun u => gk (SmoothField.translate h u)) P := by
    have : Integrable gk (P.map (SmoothField.translate h)) := by rw [hinv h]; exact hgki
    exact this.comp_measurable hmT
  have hfG : Integrable (fun u => f u * g (SmoothField.translate h u)) P :=
    hGi.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hfb)
  have hfGk : Integrable (fun u => f u * gk (SmoothField.translate h u)) P :=
    hGki.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hfb)
  -- e1: replacing `g` by `gk` inside the correlation
  have e1 : |∫ u, f u * g (SmoothField.translate h u) ∂P -
      ∫ u, f u * gk (SmoothField.translate h u) ∂P| ≤ (Cf : ℝ) * δ := by
    rw [← integral_sub hfG hfGk]
    calc |∫ u, (f u * g (SmoothField.translate h u) - f u * gk (SmoothField.translate h u)) ∂P|
        ≤ ∫ u, |f u * g (SmoothField.translate h u) - f u * gk (SmoothField.translate h u)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u, (Cf : ℝ) * |gk (SmoothField.translate h u) - g (SmoothField.translate h u)| ∂P := by
          refine integral_mono (hfG.sub hfGk).abs ((hGki.sub hGi).abs.const_mul _) fun u => ?_
          rw [← mul_sub, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hfC u) (abs_nonneg _)
      _ = (Cf : ℝ) * ∫ u, |gk (SmoothField.translate h u) - g (SmoothField.translate h u)| ∂P :=
          integral_const_mul _ _
      _ = (Cf : ℝ) * δ := by
          rw [mx_integral_translate P hinv h (fun u => |gk u - g u|) (hgkM.sub hg).abs]
  -- e2: replacing `g` by `gk` in the product of means
  have e2 : |(∫ u, f u ∂P) * ∫ u, gk u ∂P - (∫ u, f u ∂P) * ∫ u, g u ∂P| ≤ (Cf : ℝ) * δ := by
    rw [← mul_sub, abs_mul, ← integral_sub hgki hgi]
    exact mul_le_mul (mx_abs_integral_le P f Cf hfC) abs_integral_le_integral_abs
      (abs_nonneg _) (by positivity)
  have hCδ : (Cf : ℝ) * δ ≤ D * δ := mul_le_mul_of_nonneg_right (by rw [hD]; linarith) hδnn
  have hDδ : D * δ < ε / 3 := by
    calc D * δ < D * (ε / (3 * D)) := mul_lt_mul_of_pos_left hk hDpos
      _ = ε / 3 := by field_simp
  calc |∫ u, f u * g (SmoothField.translate h u) ∂P - (∫ u, f u ∂P) * ∫ u, g u ∂P|
      ≤ |∫ u, f u * g (SmoothField.translate h u) ∂P -
            ∫ u, f u * gk (SmoothField.translate h u) ∂P| +
          |∫ u, f u * gk (SmoothField.translate h u) ∂P - (∫ u, f u ∂P) * ∫ u, gk u ∂P| +
          |(∫ u, f u ∂P) * ∫ u, gk u ∂P - (∫ u, f u ∂P) * ∫ u, g u ∂P| := by
        have := abs_sub_le (∫ u, f u * g (SmoothField.translate h u) ∂P)
          (∫ u, f u * gk (SmoothField.translate h u) ∂P) ((∫ u, f u ∂P) * ∫ u, g u ∂P)
        have := abs_sub_le (∫ u, f u * gk (SmoothField.translate h u) ∂P)
          ((∫ u, f u ∂P) * ∫ u, gk u ∂P) ((∫ u, f u ∂P) * ∫ u, g u ∂P)
        linarith
    _ < ε := by linarith

/-- complex mixing for bounded Borel functions (real and imaginary parts) -/
theorem mx_mixing_complex (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hinv : ∀ h : ℝ, P.map (SmoothField.translate h) = P)
    (htriv : ∀ A : Set SmoothLocal, MeasurableSet[⨅ n, mx_ext n] A → P A = 0 ∨ P A = 1)
    (f g : SmoothLocal → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hfC : ∃ C : ℝ, ∀ u, ‖f u‖ ≤ C) (hgC : ∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) :
    Tendsto (fun h : ℝ => ∫ u, f u * g (SmoothField.translate h u) ∂P) (cocompact ℝ)
      (𝓝 ((∫ u, f u ∂P) * ∫ u, g u ∂P)) := by
  obtain ⟨Cf, hCf⟩ := hfC
  obtain ⟨Cg, hCg⟩ := hgC
  set Kf : ℝ≥0 := Cf.toNNReal
  set Kg : ℝ≥0 := Cg.toNNReal
  have hKf : ∀ u, ‖f u‖ ≤ (Kf : ℝ) := fun u => (hCf u).trans (Real.le_coe_toNNReal Cf)
  have hKg : ∀ u, ‖g u‖ ≤ (Kg : ℝ) := fun u => (hCg u).trans (Real.le_coe_toNNReal Cg)
  let fr : SmoothLocal → ℝ := fun u => (f u).re
  let fi : SmoothLocal → ℝ := fun u => (f u).im
  let gr : SmoothLocal → ℝ := fun u => (g u).re
  let gi : SmoothLocal → ℝ := fun u => (g u).im
  have hfr : Measurable fr := Complex.measurable_re.comp hf
  have hfi : Measurable fi := Complex.measurable_im.comp hf
  have hgr : Measurable gr := Complex.measurable_re.comp hg
  have hgi : Measurable gi := Complex.measurable_im.comp hg
  have bfr : ∀ u, |fr u| ≤ Kf := fun u => (Complex.abs_re_le_norm _).trans (hKf u)
  have bfi : ∀ u, |fi u| ≤ Kf := fun u => (Complex.abs_im_le_norm _).trans (hKf u)
  have bgr : ∀ u, |gr u| ≤ Kg := fun u => (Complex.abs_re_le_norm _).trans (hKg u)
  have bgi : ∀ u, |gi u| ≤ Kg := fun u => (Complex.abs_im_le_norm _).trans (hKg u)
  have t1 := mx_mixing_real P hinv htriv fr gr hfr hgr Kf Kg bfr bgr
  have t2 := mx_mixing_real P hinv htriv fi gi hfi hgi Kf Kg bfi bgi
  have t3 := mx_mixing_real P hinv htriv fr gi hfr hgi Kf Kg bfr bgi
  have t4 := mx_mixing_real P hinv htriv fi gr hfi hgr Kf Kg bfi bgr
  have hofR : Continuous (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal
  have hT : Tendsto (fun h : ℝ =>
      (((∫ u, fr u * gr (SmoothField.translate h u) ∂P) -
          ∫ u, fi u * gi (SmoothField.translate h u) ∂P : ℝ) : ℂ) +
        (((∫ u, fr u * gi (SmoothField.translate h u) ∂P) +
          ∫ u, fi u * gr (SmoothField.translate h u) ∂P : ℝ) : ℂ) * Complex.I) (cocompact ℝ)
      (𝓝 (((((∫ u, fr u ∂P) * ∫ u, gr u ∂P) - (∫ u, fi u ∂P) * ∫ u, gi u ∂P : ℝ) : ℂ) +
        ((((∫ u, fr u ∂P) * ∫ u, gi u ∂P) + (∫ u, fi u ∂P) * ∫ u, gr u ∂P : ℝ) : ℂ) *
          Complex.I)) :=
    ((hofR.tendsto _).comp (t1.sub t2)).add (((hofR.tendsto _).comp (t3.add t4)).mul_const _)
  -- integrability of every bounded product
  have hbint : ∀ φ : SmoothLocal → ℂ, Measurable φ → ∀ K : ℝ, (∀ u, ‖φ u‖ ≤ K) →
      Integrable φ P := fun φ hφ K hK =>
    (integrable_const K).mono' hφ.aestronglyMeasurable (ae_of_all _ hK)
  have hrint : ∀ φ : SmoothLocal → ℝ, Measurable φ → ∀ K : ℝ, (∀ u, |φ u| ≤ K) →
      Integrable φ P := fun φ hφ K hK =>
    (integrable_const K).mono' hφ.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hK u)
  have hsplit : ∀ φ : SmoothLocal → ℂ, Integrable φ P →
      ∫ u, φ u ∂P = ((∫ u, (φ u).re ∂P : ℝ) : ℂ) + ((∫ u, (φ u).im ∂P : ℝ) : ℂ) * Complex.I :=
    fun φ hφ => (integral_re_add_im hφ).symm
  have hprodint : ∀ (a b : SmoothLocal → ℝ), Measurable a → Measurable b → (∀ u, |a u| ≤ Kf) →
      (∀ u, |b u| ≤ Kg) → ∀ h : ℝ, Integrable (fun u => a u * b (SmoothField.translate h u)) P := by
    intro a b ha hb hab hbb h
    refine hrint _ (ha.mul (hb.comp (mx_measurable_translate h))) ((Kf : ℝ) * Kg) fun u => ?_
    rw [abs_mul]
    exact mul_le_mul (hab u) (hbb _) (abs_nonneg _) (by positivity)
  have hfun : ∀ h : ℝ,
      (((∫ u, fr u * gr (SmoothField.translate h u) ∂P) -
          ∫ u, fi u * gi (SmoothField.translate h u) ∂P : ℝ) : ℂ) +
        (((∫ u, fr u * gi (SmoothField.translate h u) ∂P) +
          ∫ u, fi u * gr (SmoothField.translate h u) ∂P : ℝ) : ℂ) * Complex.I =
      ∫ u, f u * g (SmoothField.translate h u) ∂P := by
    intro h
    have hm : Measurable (fun u => f u * g (SmoothField.translate h u)) :=
      hf.mul (hg.comp (mx_measurable_translate h))
    rw [hsplit _ (hbint _ hm ((Kf : ℝ) * Kg) fun u => by
      rw [norm_mul]; exact mul_le_mul (hKf u) (hKg _) (norm_nonneg _) (by positivity))]
    have hre : ∫ u, (f u * g (SmoothField.translate h u)).re ∂P =
        ∫ u, fr u * gr (SmoothField.translate h u) ∂P -
          ∫ u, fi u * gi (SmoothField.translate h u) ∂P := by
      rw [← integral_sub (hprodint fr gr hfr hgr bfr bgr h) (hprodint fi gi hfi hgi bfi bgi h)]
      congr 1
    have him : ∫ u, (f u * g (SmoothField.translate h u)).im ∂P =
        ∫ u, fr u * gi (SmoothField.translate h u) ∂P +
          ∫ u, fi u * gr (SmoothField.translate h u) ∂P := by
      rw [← integral_add (hprodint fr gi hfr hgi bfr bgi h) (hprodint fi gr hfi hgr bfi bgr h)]
      congr 1
    rw [hre, him]
  have hlimeq : (((((∫ u, fr u ∂P) * ∫ u, gr u ∂P) - (∫ u, fi u ∂P) * ∫ u, gi u ∂P : ℝ) : ℂ) +
        ((((∫ u, fr u ∂P) * ∫ u, gi u ∂P) + (∫ u, fi u ∂P) * ∫ u, gr u ∂P : ℝ) : ℂ) *
          Complex.I) = (∫ u, f u ∂P) * ∫ u, g u ∂P := by
    have hfI := hbint f hf Kf hKf
    have hgI := hbint g hg Kg hKg
    rw [hsplit f hfI, hsplit g hgI]
    apply Complex.ext <;> simp [fr, fi, gr, gi] <;> ring
  rw [← hlimeq]
  exact hT.congr hfun

/-- ergodicity from mixing -/
theorem mx_ergodic (P : Measure SmoothLocal) [IsProbabilityMeasure P]
    (hinv : ∀ h : ℝ, P.map (SmoothField.translate h) = P)
    (htriv : ∀ A : Set SmoothLocal, MeasurableSet[⨅ n, mx_ext n] A → P A = 0 ∨ P A = 1)
    (A : Set SmoothLocal) (hA : MeasurableSet A)
    (hA' : ∀ h : ℝ, P (symmDiff (SmoothField.translate h ⁻¹' A) A) = 0) :
    P A = 0 ∨ P A = 1 := by
  let f : SmoothLocal → ℝ := A.indicator 1
  have hf : Measurable f := measurable_one.indicator hA
  have hfC : ∀ u, |f u| ≤ ((1 : ℝ≥0) : ℝ) := fun u => by
    simp only [f, Set.indicator, NNReal.coe_one]
    split_ifs <;> simp
  have hmix := mx_mixing_real P hinv htriv f f hf hf 1 1 hfC hfC
  have hint1 : ∫ u, f u ∂P = P.real A := integral_indicator_one hA
  have hconst : ∀ h : ℝ, ∫ u, f u * f (SmoothField.translate h u) ∂P = P.real A := by
    intro h
    have hae : SmoothField.translate h ⁻¹' A =ᵐ[P] A := measure_symmDiff_eq_zero_iff.mp (hA' h)
    have h1 : ∀ᵐ u ∂P, f (SmoothField.translate h u) = f u := by
      have := indicator_ae_eq_of_ae_eq_set (f := (1 : SmoothLocal → ℝ)) hae
      filter_upwards [this] with u hu
      exact hu
    calc ∫ u, f u * f (SmoothField.translate h u) ∂P = ∫ u, f u * f u ∂P :=
          integral_congr_ae (h1.mono fun u hu => congrArg (fun t => f u * t) hu)
      _ = ∫ u, f u ∂P := by
          congr 1; funext u
          simp only [f, Set.indicator]
          split_ifs <;> simp
      _ = P.real A := hint1
  have hlim : Tendsto (fun _ : ℝ => P.real A) (cocompact ℝ)
      (𝓝 ((∫ u, f u ∂P) * ∫ u, f u ∂P)) := hmix.congr hconst
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [hint1] at heq
  have h2 : P.real A * (P.real A - 1) = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp h2 with h | h
  · left
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
    exact h.resolve_right (measure_ne_top P A)
  · right
    have h' : P.real A = 1 := by linarith
    rw [measureReal_def] at h'
    exact (ENNReal.toReal_eq_one_iff _).mp h'

end NlsGge.Spatial.MX02

-- ===== p4-mx02 INLINE p4-mx02/final/MX02TailBridge.lean =====

/-!
`⨅ₙ ℰ_{(-(n+1),n+1)}` of μ_W^∞ is trivial.  μ_W^∞ ∈ 𝒞_W by P1's `canonical_mem_class` (SP-06), with the
compensation constants of `exists_convex_reference` and the admissible exterior family of ST-02's
`exists_admissible_exteriorFamily`; MX-01 (`completed_tail_trivial`, clause 1) applies because every
`ℰₙ`-set is `completedExterior`-measurable (itself as representative). -/

noncomputable section
namespace NlsGge.Spatial.MX02

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Thermodynamic

theorem canonicalStaticLaw_tail_trivial (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    ∀ S : Set SmoothLocal, MeasurableSet[⨅ n, mx_ext n] S →
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) S = 0 ∨
        (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) S = 1 := by
  have hadmiss := hβ
  obtain ⟨B, κ, R, hadm⟩ := hadmiss
  obtain ⟨a₀, a₂, η, ha₀, ha₂, -, hscWith, -⟩ := exists_convex_reference hp hb hadm
  have hsc : IsConvexReference p b (physicalCorrection β a₀ a₂) := ⟨_, η, hscWith⟩
  obtain ⟨hσ, -⟩ := NlsGge.Specification.SonnetBR3.sigmaStar_bounds hp
  obtain ⟨_, F, ⟨A⟩⟩ := NlsGge.Thermodynamic.ST02Conditional.exists_admissible_exteriorFamily hσ
  have hP := (NlsGge.Spatial.MX03Support.canonical_mem_class p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A).1
  intro S hS
  refine (NlsGge.Spatial.completed_tail_trivial p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A _ hP).1 S ?_
  exact MeasurableSpace.measurableSet_iInf.mpr fun n =>
    ⟨S, MeasurableSpace.measurableSet_iInf.mp hS n, EventuallyEq.refl _ _⟩

end NlsGge.Spatial.MX02

-- ===== p4-mx02 INLINE p2-pr2/MX02Statement.lean (sorry -> final/MX02ProofBody.lean) =====

/-!

`NlsGge.Spatial.canonical_spatial_mixing`.  Environment: P1's p1-mx/v2/MX03DraftV2.lean (9129509b) EXACT bytes, which
contains the ST-02 constant `canonicalStaticLaw` (= μ_W^∞) and its spec.  Translation τ_h and phase rotation R_θ are the
admitted `SmoothField.translate` / `SmoothField.phaseRotate` (Fields/Smooth.lean); both are continuous
(`continuous_translate`, `continuous_phaseRotate`), so the pushforwards are genuine. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Spatial

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume
open scoped ENNReal

/-- `thm:MX-02`. -/
theorem canonical_spatial_mixing (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β) :
    -- invariance under every spatial translation and every phase rotation
    (∀ h : ℝ, ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)).map
        (SmoothField.translate h) = (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) ∧
    (∀ θ : ℝ, ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)).map
        (SmoothField.phaseRotate θ) = (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) ∧
    -- mixing: for bounded Borel f, g, ∫ f(u) g(τ_h u) dP → (∫ f dP)(∫ g dP) as |h| → ∞
    (∀ f g : SmoothLocal → ℂ, Measurable f → Measurable g → (∃ C : ℝ, ∀ u, ‖f u‖ ≤ C) → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
      Tendsto (fun h : ℝ => ∫ u, f u * g (SmoothField.translate h u)
          ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) (cocompact ℝ)
        (𝓝 ((∫ u, f u ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) *
          (∫ u, g u ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal))))) ∧
    -- ergodicity: every event invariant modulo P-null sets under all translations has probability 0 or 1
    (∀ A : Set SmoothLocal, MeasurableSet A →
      (∀ h : ℝ, (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)
        (symmDiff (SmoothField.translate h ⁻¹' A) A) = 0) →
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) A = 0 ∨
        (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) A = 1) ∧
    -- 0 < ∫ |u(0)|² dP < ∞ (finiteness stated as integrability, then positivity of the genuine integral)
    Integrable (fun u : SmoothLocal => ‖u.toFun 0‖ ^ 2)
      (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) ∧
    0 < ∫ u, ‖u.toFun 0‖ ^ 2 ∂(NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) := by
  have hinv : ∀ h : ℝ, ((NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)).map
      (SmoothField.translate h) = (NlsGge.Thermodynamic.canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) :=
    NlsGge.Spatial.MX02.canonicalStaticLaw_translate_invariant p b hp hb β hβ
  have htriv := NlsGge.Spatial.MX02.canonicalStaticLaw_tail_trivial p b hp hb β hβ
  refine ⟨hinv, NlsGge.Spatial.MX02.canonicalStaticLaw_phaseRotate_invariant p b hp hb β hβ, ?_, ?_,
    NlsGge.Spatial.MX02.canonicalStaticLaw_integrable_sq_eval p b hp hb β hβ,
    NlsGge.Spatial.MX02.canonicalStaticLaw_pos_sq_eval p b hp hb β hβ⟩
  · intro f g hf hg hfC hgC
    exact NlsGge.Spatial.MX02.mx_mixing_complex _ hinv htriv f g hf hg hfC hgC
  · intro S hS hS'
    exact NlsGge.Spatial.MX02.mx_ergodic _ hinv htriv S hS hS'

end NlsGge.Spatial
