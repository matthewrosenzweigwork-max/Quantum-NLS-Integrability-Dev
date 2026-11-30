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
import NlsGge.InfiniteVolume.Specification.CommonGaussianCollarKernels
import NlsGge.InfiniteVolume.Fields.SmoothTopology
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationMean
import NlsGge.Signed.GaussianSupport
import NlsGge.Probability.FourierCameronMartin
import NlsGge.InfiniteVolume.Fields.SmoothMetric
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs
import NlsGge.InfiniteVolume.Specification.RelativePotentialLocalIncrement
import NlsGge.InfiniteVolume.Fields.SupportedCMRealization
import NlsGge.InfiniteVolume.Fields.SupportedCameronMartin
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesFourierHelpers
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
import NlsGge.Final.Spatial.MX01
import NlsGge.Final.CanonicalStaticLaw

/-!
proof:MX-03 (05_tail_mixing_boundary.tex:185-254); no source theorem is restated here. ===== -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03Support
open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Thermodynamic

/-- (i) The canonical static law belongs to the class `𝒞_W` and is two-sidedly locally equivalent to the local
Gaussian references (SP-06 applied along the periods `L_k = k + 1`, with the FP-01 laws supplied by ST-02 conjunct 1
and the convergence supplied by `canonicalStaticLaw_spec`). -/
theorem canonical_mem_class (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F) :
    InSpecificationEnergyClass hp hb hsc F A (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) ∧
    ∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      patchRestriction (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) U ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc U
            (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
          patchRestriction (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) U := by
  have hex := (canonical_smooth_weak_convergence p b hp hb β hβ).1
  let ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val) :=
    fun L => (hex L).exists.choose
  have hν : ∀ L : {L : ℝ // 0 < L},
      IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val)) :=
    fun L => (hex L).exists.choose_spec
  let Lk : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hLk : ∀ k, 0 < Lk k := fun k => by
    show (0 : ℝ) < (k : ℝ) + 1
    positivity
  let sub : ℕ → {L : ℝ // 0 < L} := fun k => ⟨Lk k, hLk k⟩
  let νk : ℕ → ProbabilityMeasure SmoothLocal :=
    fun k => (ν (sub k)).map (fun u : SmoothPeriodic (sub k).val => u.val)
  have hsubT : Tendsto sub atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨⌈B.val⌉₊, fun k hk => ?_⟩
    show B.val ≤ (k : ℝ) + 1
    have h1 := Nat.le_ceil B.val
    have h2 : (⌈B.val⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hconv : PeriodicExtensionsConverge β Lk hLk νk (canonicalStaticLaw p b hp hb β hβ) := by
    refine ⟨?_, fun k => ?_, ?_⟩
    · exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    · exact ⟨(ν (sub k) : Measure (SmoothPeriodic (sub k).val)), inferInstance, hν (sub k), rfl⟩
    · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have h1 := ((canonicalStaticLaw_spec p b hp hb β hβ).1 ν hν f).comp hsubT
      refine h1.congr (fun k => ?_)
      show ∫ u : SmoothPeriodic (sub k).val, f u.val ∂(ν (sub k) : Measure _) =
        ∫ x, f x ∂((ν (sub k) : Measure (SmoothPeriodic (sub k).val)).map (fun u => u.val))
      rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  have h6 := NlsGge.Specification.P1SP06f.sp06_holds hp hb β hβ ha₀ ha₂ hsc F A Lk hLk νk
    (canonicalStaticLaw p b hp hb β hβ) hconv
  exact ⟨h6.2.1, h6.1⟩

/-- (iv) C5: the window law of the canonical law and the local Gaussian reference on a bounded window are
mutually absolutely continuous (SP-06 clause 1 at the canonical law; the reference is the one of C3). -/
theorem canonical_window_equiv (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (I : TopologicalSpace.Opens ℝ) (hI : Bornology.IsBounded (I : Set ℝ)) :
    (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map
        (SmoothField.restrict (le_top : I ≤ ⊤)) ≪
      LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
        (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I) ∧
    LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
        (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I) ≪
      (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map
        (SmoothField.restrict (le_top : I ≤ ⊤)) :=
  (canonical_mem_class p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A).2 I hI

/-- (ii) MX-01 in PB-20's completed-σ-field form.  `Y n` is the restriction to the open exterior of the n-th
exhaustion entry; (a) it generates exactly `exteriorSigma (A_{n+1})` (DEF-EXTERIOR open-exterior theorem);
(b) the completed σ-fields decrease; (c) their intersection, inside the completed ambient space, is `Pc`-trivial
(MX-01 `completed_tail_trivial`). -/
theorem tail_trivial_pb20 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P : Measure SmoothLocal) (hP : InSpecificationEnergyClass hp hb hsc F A P) :
    let O : ℕ → TopologicalSpace.Opens ℝ := fun n => (SP02Cond.chN F n).region.exteriorPatch
    let Y : (n : ℕ) → SmoothLocal → SmoothField (O n) :=
      fun n u => SmoothField.restrict (le_top : O n ≤ ⊤) u
    (∀ n : ℕ, MeasurableSpace.comap (Y n) inferInstance =
      exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))) ∧
    (∀ n : ℕ, NlsGge.Probability.completedSigmaIn (inferInstance : MeasurableSpace SmoothLocal) P
        (MeasurableSpace.comap (Y (n + 1)) inferInstance) ≤
      NlsGge.Probability.completedSigmaIn (inferInstance : MeasurableSpace SmoothLocal) P
        (MeasurableSpace.comap (Y n) inferInstance)) ∧
    (∀ S : Set (NlsGge.Probability.Ωc (inferInstance : MeasurableSpace SmoothLocal) P),
      @MeasurableSet (NlsGge.Probability.Ωc (inferInstance : MeasurableSpace SmoothLocal) P)
        (⨅ n, NlsGge.Probability.completedSigmaIn (inferInstance : MeasurableSpace SmoothLocal) P
          (MeasurableSpace.comap (Y n) inferInstance)) S →
      NlsGge.Probability.Pc (inferInstance : MeasurableSpace SmoothLocal) P S = 0 ∨
        NlsGge.Probability.Pc (inferInstance : MeasurableSpace SmoothLocal) P S = 1) := by
  intro O Y
  haveI : IsProbabilityMeasure P := hP.1
  have hcomap : ∀ n : ℕ, MeasurableSpace.comap (Y n) inferInstance =
      exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)) := fun n => by
    have h := NlsGge.Specification.OpenExterior.exteriorSigma_eq_comap_restrict_openExterior
      (SP02Cond.chN F n).region (O n) rfl
    rw [SP02Cond.chN_interior] at h
    exact h.symm
  refine ⟨hcomap, fun n => ?_, ?_⟩
  · rw [hcomap, hcomap]
    apply NlsGge.Probability.completedSigmaIn_anti P
    apply SP02Cond.exteriorSigma_anti
    intro x hx
    simp only [Set.mem_Ioo, Nat.cast_add, Nat.cast_one] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  · intro S hS
    have hrep : ∀ n : ℕ, ∃ B : Set SmoothLocal,
        MeasurableSet[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))] B ∧
          (S : Set SmoothLocal) =ᵐ[P] B := by
      intro n
      have hSn := (MeasurableSpace.measurableSet_iInf.mp hS) n
      obtain ⟨B, hB, hSB⟩ := NlsGge.Probability.completed_ae_sets _ P S hSn
      refine ⟨B, by rw [← hcomap n]; exact hB, ?_⟩
      exact hSB
    have htail : MeasurableSet[completedSpatialTail P] (S : Set SmoothLocal) := by
      have h0 : MeasurableSet[⨅ m : ℕ, completedExterior P (Set.Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ))]
          (S : Set SmoothLocal) :=
        MeasurableSpace.measurableSet_iInf.mpr fun n => by
          obtain ⟨B, hB, hSB⟩ := hrep n
          exact ⟨B, hB, hSB⟩
      exact h0
    have h01 := (NlsGge.Spatial.completed_tail_trivial p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A P hP).1 _ htail
    have hPc : NlsGge.Probability.Pc (inferInstance : MeasurableSpace SmoothLocal) P S = P S :=
      Measure.completion_apply P S
    rw [hPc]
    exact h01

/-- (v) generic countable-core measurability (PB-21 `probabilityTV_eq_ciSup_algebra`): on a standard Borel space,
`y ↦ d_TV(μ_y, Q)` is Borel whenever `y ↦ μ_y(s)` is Borel for every Borel `s`. -/
theorem measurable_probabilityTV {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E] [StandardBorelSpace E]
    (μ : Y → Measure E) [∀ y, IsProbabilityMeasure (μ y)]
    (hμ : ∀ s : Set E, MeasurableSet s → Measurable fun y => μ y s)
    (Q : Measure E) [IsProbabilityMeasure Q] :
    Measurable fun y => NlsGge.Probability.probabilityTV (μ y) Q := by
  obtain ⟨𝒜, h𝒜c, h𝒜, hgen⟩ := NlsGge.Probability.exists_countable_generating_algebra (E := E)
  haveI : Countable 𝒜 := h𝒜c.to_subtype
  have heq : (fun y => NlsGge.Probability.probabilityTV (μ y) Q) =
      fun y => ⨆ j : 𝒜, |(μ y).real j.1 - Q.real j.1| := by
    funext y
    exact NlsGge.Probability.probabilityTV_eq_ciSup_algebra h𝒜c h𝒜 hgen (μ y) Q
  rw [heq]
  refine Measurable.iSup fun j => ?_
  have hj : MeasurableSet j.1 := NlsGge.Probability.measurableSet_of_mem_algebra hgen j.2
  have hm : Measurable fun y => (μ y).real j.1 := by
    simp only [measureReal_def]
    exact (hμ j.1 hj).ennreal_toReal
  exact (hm.sub_const _).abs

/-- (v) MX-03's `d_n` is Borel, for any family entry and any window inside its interior (the exact function of
MX-03 conclusion (e)). -/
theorem measurable_dn (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F) (k : ℕ)
    (I : TopologicalSpace.Opens ℝ) (hIn : I ≤ (F.choice k).region.interiorPatch) :
    Measurable (fun c : SmoothField (F.choice k).region.collarPatch =>
      NlsGge.Probability.probabilityTV
        ((physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k) c).map
          (SmoothField.restrict hIn))
        ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map
          (SmoothField.restrict (le_top : I ≤ ⊤)))) := by
  haveI : StandardBorelSpace (SmoothField I) := SP02Cond.standardBorelSmoothField I
  have hr : Measurable (SmoothField.restrict hIn) := (SmoothField.continuous_restrict hIn).measurable
  refine measurable_probabilityTV _ (fun s hs => ?_) _
  have h := Kernel.measurable_coe
    (physicalCollarKernel hp hb hsc (F.choice k).region (A.cutoff k) (A.cell k)) (hr hs)
  convert h using 2 with c
  exact Measure.map_apply hr hs

/-- (iii) Identification of versions: under the exterior identity of the class at a family entry `j`, ANY
`ℰ_A`-measurable version `κ` of the conditional law of `r_I u` given `ℰ_A` (`A = (F.choice j).region.interior`,
`I ⊆ A`) agrees `P`-a.s. with the restricted common kernel `(r_I)_* K_{W,A}(r_{C_A} u, ·)`. -/
theorem version_eq_class_kernel {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P : Measure SmoothLocal) [IsProbabilityMeasure P] (j : ℕ)
    (hId : ExteriorIdentity P (F.choice j)
      (physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)))
    (I : TopologicalSpace.Opens ℝ) (hIn : I ≤ (F.choice j).region.interiorPatch)
    (κ : SmoothLocal → ProbabilityMeasure (SmoothField I))
    (hκm : ∀ B : Set (SmoothField I), MeasurableSet B →
      Measurable[exteriorSigma (F.choice j).region.interior] (fun u => (κ u : Measure (SmoothField I)) B))
    (hκv : ∀ B : Set (SmoothField I), MeasurableSet B →
      ∀ E : Set SmoothLocal, MeasurableSet[exteriorSigma (F.choice j).region.interior] E →
        P (E ∩ SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' B) =
          ∫⁻ u in E, (κ u : Measure (SmoothField I)) B ∂P) :
    ∀ᵐ u ∂P, (κ u : Measure (SmoothField I)) =
      (physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)
        (restrictCollar (F.choice j) u)).map (SmoothField.restrict hIn) := by
  set K := physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j) with hK
  have hm : exteriorSigma (F.choice j).region.interior ≤ borel SmoothLocal := exteriorSigma_le_borel _
  haveI : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  haveI : StandardBorelSpace (SmoothField I) := SP02Cond.standardBorelSmoothField I
  have hr : Measurable (SmoothField.restrict hIn) := (SmoothField.continuous_restrict hIn).measurable
  have hrI : Measurable (SmoothField.restrict (le_top : I ≤ ⊤) : SmoothLocal → SmoothField I) :=
    (SmoothField.continuous_restrict _).measurable
  have hrC : Measurable[exteriorSigma (F.choice j).region.interior] (restrictCollar (F.choice j)) :=
    SP02Cond.measurable_restrict_exteriorSigma (F.choice j).region.collarPatch
      (NlsGge.SP03.T14.interior_disjoint_collars (F.choice j).region).symm
  have hcomp : ∀ u : SmoothLocal, SmoothField.restrict hIn (restrictInterior (F.choice j) u) =
      SmoothField.restrict (le_top : I ≤ ⊤) u := fun u =>
    NlsGge.SP03.T27.restrict_restrict _ hIn u
  have hset : ∀ B : Set (SmoothField I), MeasurableSet B →
      ∀ᵐ u ∂P, (κ u : Measure (SmoothField I)) B =
        K (restrictCollar (F.choice j) u) (SmoothField.restrict hIn ⁻¹' B) := by
    intro B hB
    have hB' : MeasurableSet (SmoothField.restrict hIn ⁻¹' B) := hr hB
    set f2 : SmoothLocal → ENNReal := fun u =>
      K (restrictCollar (F.choice j) u) (SmoothField.restrict hIn ⁻¹' B) with hf2def
    have hf2m : Measurable[exteriorSigma (F.choice j).region.interior] f2 :=
      (Kernel.measurable_coe K hB').comp hrC
    have hf1m := hκm B hB
    have hf2 : ∀ E : Set SmoothLocal, MeasurableSet[exteriorSigma (F.choice j).region.interior] E →
        ∫⁻ u in E, f2 u ∂P = P (E ∩ SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' B) := by
      intro E hE
      have hEB : MeasurableSet E := hm E hE
      have key := hId ((SmoothField.restrict hIn ⁻¹' B).indicator (fun _ => (1 : ℝ)))
        (measurable_const.indicator hB')
        ⟨1, fun v => by
          by_cases hv : v ∈ SmoothField.restrict hIn ⁻¹' B <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hv]⟩
        (E.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hE)
        ⟨1, fun u => by
          by_cases hu : u ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]⟩
      have lhs : (fun u => E.indicator (fun _ => (1 : ℝ)) u *
          (SmoothField.restrict hIn ⁻¹' B).indicator (fun _ => (1 : ℝ)) (restrictInterior (F.choice j) u)) =
          (E ∩ SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' B).indicator 1 := by
        funext u
        by_cases hu : u ∈ E <;> by_cases hb : SmoothField.restrict (le_top : I ≤ ⊤) u ∈ B <;>
          simp [Set.indicator, Set.mem_preimage, Set.mem_inter_iff, hcomp, hu, hb]
      have rhs : (fun u => E.indicator (fun _ => (1 : ℝ)) u *
          ∫ v, (SmoothField.restrict hIn ⁻¹' B).indicator (fun _ => (1 : ℝ)) v
            ∂(K (restrictCollar (F.choice j) u))) = E.indicator (fun u => (f2 u).toReal) := by
        funext u
        by_cases hu : u ∈ E
        · have h1 := integral_indicator_one (μ := K (restrictCollar (F.choice j) u)) hB'
          simp only [Set.indicator_of_mem hu, one_mul]
          rw [show (fun _ : SmoothField (F.choice j).region.interiorPatch => (1 : ℝ)) = 1 from rfl, h1,
            measureReal_def]
        · simp [Set.indicator_of_notMem hu]
      rw [lhs, rhs, integral_indicator_one (hEB.inter (hrI hB)), integral_indicator hEB] at key
      have hint : Integrable (fun u => (f2 u).toReal) P :=
        Integrable.of_bound ((hf2m.mono hm le_rfl).ennreal_toReal.aestronglyMeasurable) 1
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))
      calc ∫⁻ u in E, f2 u ∂P = ∫⁻ u in E, ENNReal.ofReal (f2 u).toReal ∂P :=
            lintegral_congr fun u => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ = ENNReal.ofReal (∫ u in E, (f2 u).toReal ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal hint.integrableOn
              (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
        _ = ENNReal.ofReal (P.real (E ∩ SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' B)) := by rw [← key]
        _ = P (E ∩ SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' B) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have htrim : (fun u => (κ u : Measure (SmoothField I)) B) =ᵐ[P.trim hm] f2 :=
      ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (μ := P.trim hm) hf1m hf2m (fun s hs _ => by
        rw [setLIntegral_trim hm hf1m hs, setLIntegral_trim hm hf2m hs, hf2 s hs]
        exact (hκv B hB s hs).symm)
    exact ae_eq_of_ae_eq_trim htrim
  obtain ⟨𝒜, h𝒜c, h𝒜, hgen⟩ := NlsGge.Probability.exists_countable_generating_algebra (E := SmoothField I)
  have hall : ∀ᵐ u ∂P, ∀ B (hB : B ∈ 𝒜), (κ u : Measure (SmoothField I)) B =
      K (restrictCollar (F.choice j) u) (SmoothField.restrict hIn ⁻¹' B) :=
    (ae_ball_iff h𝒜c).2 fun B hB => hset B (NlsGge.Probability.measurableSet_of_mem_algebra hgen hB)
  filter_upwards [hall] with u hu
  refine MeasureTheory.ext_of_generate_finite 𝒜 hgen.symm (fun s hs t ht _ => h𝒜.inter_mem hs ht)
    (fun B hB => ?_) ?_
  · rw [Measure.map_apply hr (NlsGge.Probability.measurableSet_of_mem_algebra hgen hB)]
    exact hu B hB
  · rw [measure_univ, measure_univ]

end NlsGge.Spatial.MX03Support
end
