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
import NlsGge.Final.Spatial.MX03

/-!

ROUTE (source :184-245) and recorded deviations (rule 4):
 (a) For ε > 0: MX-03 conclusion (2) (`MX03P8.conclusion_two`) gives C and, for the FP-01 family ν, an N; take
     n ≥ N with I ⊆ A_n.  SP-01 clause (2) (finite-circle conditional identity, `sp01_holds`) at the entry `k n`
     gives, for every Borel D and every period L ≥ L₀(k n) whose cell contains the padded patch,
     (r_I)_*μ_{W,L}(D) = ∫ (r_I)_*K_{W,A_n}(r_C u, ·)(D) μ_{W,L}(du); hence
     |(r_I)_*μ_{W,L}(D) − (r_I)_*μ_W^∞(D)| ≤ ∫ d_n d(r_{C_n})_*μ_{W,L} ≤ ε/2 for L ≥ max(4(n+1)+C, L₀, 2R_pad).
     The mixture/TV inequality is proved directly (sup over events of |∫ (φ − c)| ≤ ∫ |φ − c|) instead of citing
     PB-02; same mathematical content (contraction of TV under mixtures).
 (b) Endpoint derivatives: e_I = Φ ∘ r_{I'} with I' = (x₀−1, x₁+1) and Φ Borel (restriction + jet evaluations at
     x₀, x₁ ∈ I'), so d_TV of the e_I-laws ≤ d_TV of the r_{I'}-laws (TV contraction under a measurable map), and (a)
     for I' applies.  The source's "endpoints can be included" is realized by this enlargement of the window.
 Fixed data: a₀, a₂, hsc from `exists_convex_reference` and F, A from `ST02Conditional.exists_admissible_exteriorFamily`
 (the same choices as the ST-02 proof); k n = `SP02Cond.kIdx F n` (unit-collar exhaustion entries).  The final
 statement does not depend on these choices. ===== -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Thermodynamic.ST04P8
open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Probability

/-- a uniform bound on events bounds the total variation -/
theorem tv_le_of_forall {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) (h : ∀ D : Set α, MeasurableSet D → |μ.real D - ν.real D| ≤ c) :
    probabilityTV μ ν ≤ c := by
  haveI : Nonempty {D : Set α // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  unfold probabilityTV
  exact ciSup_le fun D => h D.1 D.2

/-- total variation contracts under a measurable map (stated with explicit image laws) -/
theorem tv_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (Φ : α → β) (hΦ : Measurable Φ)
    (μ' ν' : Measure β) [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν']
    (h1 : μ' = μ.map Φ) (h2 : ν' = ν.map Φ) :
    probabilityTV μ' ν' ≤ probabilityTV μ ν := by
  refine tv_le_of_forall μ' ν' _ fun D hD => ?_
  rw [h1, h2, map_measureReal_apply hΦ hD, map_measureReal_apply hΦ hD]
  exact abs_real_sub_le_probabilityTV μ ν (hΦ hD)

/-- ST-04 (a), for one window `(x₀, x₁)` (conclusion (a) of the statement, text copied). -/
theorem part_a (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    ∀ (x₀ x₁ : ℝ), x₀ < x₁ →
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩
    let rI : SmoothLocal → SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤)
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        NlsGge.Probability.probabilityTV
          ((ν L).map (fun u : SmoothPeriodic L.val => rI u.val) : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ).map rI : Measure (SmoothField I)))
      atTop (𝓝 0) := by
  intro x₀ x₁ hx ν hν I rI
  have hβ' := hβ
  obtain ⟨B, κ0, R, hadm⟩ := hβ'
  obtain ⟨a₀, a₂, η, ha₀, ha₂, -, hscWith, -⟩ := NlsGge.Signed.exists_convex_reference hp hb hadm
  have hsc : IsConvexReference p b (physicalCorrection β a₀ a₂) := ⟨_, η, hscWith⟩
  obtain ⟨hσ, -⟩ := sigmaStar_bounds hp
  obtain ⟨_, F, ⟨A⟩⟩ := NlsGge.Thermodynamic.ST02Conditional.exists_admissible_exteriorFamily hσ
  let k : ℕ → ℕ := fun n => SP02Cond.kIdx F n
  have hk : ∀ n : ℕ, (F.choice (k n)).region.interior = Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) ∧
      (F.choice (k n)).region.collars =
        Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪ Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1) :=
    fun n => ⟨SP02Cond.chN_interior F n, SP02Cond.chN_collars F n⟩
  set P : Measure SmoothLocal := (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) with hPdef
  have hX : Measurable rI := (SmoothField.continuous_restrict (le_top : I ≤ ⊤)).measurable
  haveI hQ : IsProbabilityMeasure (P.map rI) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  obtain ⟨C, hC⟩ := (NlsGge.Spatial.MX03P8.conclusion_two p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A k hk x₀ x₁ hx).2
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, max |x₀| |x₁| ≤ N0 := ⟨⌈max |x₀| |x₁|⌉₊, Nat.le_ceil _⟩
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun L => lt_of_lt_of_le ha (probabilityTV_nonneg _ _),
    fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := hC ν hν (ε / 2) hε2
  obtain ⟨n, hnN, hnN0⟩ : ∃ n : ℕ, N ≤ n ∧ N0 ≤ n := ⟨max N N0, le_max_left _ _, le_max_right _ _⟩
  have hIn : I ≤ (F.choice (k n)).region.interiorPatch := by
    intro y hy
    have hy' : y ∈ Set.Ioo x₀ x₁ := hy
    have hn' : (N0 : ℝ) ≤ n := Nat.cast_le.mpr hnN0
    have h0 := le_max_left |x₀| |x₁|
    have h1 := le_max_right |x₀| |x₁|
    have h2 := neg_abs_le x₀
    have h3 := le_abs_self x₁
    show y ∈ (F.choice (k n)).region.interior
    rw [(hk n).1]
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  obtain ⟨L₁, hL₁⟩ := (NlsGge.Specification.SP05Grand.sp01_holds hp hb β hβ ha₀ ha₂ hsc F A).2.1 (k n)
  obtain ⟨Rb, hRb⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).1
    (NlsGge.Spatial.MX03P8.isBounded_padded (F.choice (k n)).region)
  set Lstar : ℝ := max (max (4 * (n + 1 : ℝ) + C) L₁) (max (2 * Rb) 1) with hLstar
  have hLpos : 0 < Lstar := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_right _ _))
  refine eventually_atTop.2 ⟨⟨Lstar, hLpos⟩, fun L hL => ?_⟩
  have hLv : Lstar ≤ L.val := hL
  have hL4 : 4 * (n + 1 : ℝ) + C ≤ L.val := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLv
  have hL1 : L₁ ≤ L.val := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLv
  have hLR : 2 * Rb ≤ L.val := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLv
  have hpad : ((F.choice (k n)).region.paddedPatch : Set ℝ) ⊆ Set.Ioo (-Rb) (-Rb + L.val) := by
    intro y hy
    have h := hRb hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at h
    rw [Set.mem_Ioo]
    constructor <;> linarith [h.1, h.2]
  -- the MX-03 collar error for this n and L
  have hbound := hN n hnN hIn L hL4
  set K := physicalCollarKernel hp hb hsc (F.choice (k n)).region (A.cutoff (k n)) (A.cell (k n)) with hKdef
  have hr : Measurable (SmoothField.restrict hIn) := (SmoothField.continuous_restrict hIn).measurable
  have hrC : Measurable (restrictCollar (F.choice (k n))) :=
    (SmoothField.continuous_restrict (le_top : (F.choice (k n)).region.collarPatch ≤ ⊤)).measurable
  have hrCv : Measurable (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val) :=
    hrC.comp measurable_subtype_coe
  let d : SmoothField (F.choice (k n)).region.collarPatch → ℝ := fun c =>
    probabilityTV ((K c).map (SmoothField.restrict hIn)) (P.map rI)
  have hdm : Measurable d := NlsGge.Spatial.MX03Support.measurable_dn p b hp hb β hβ a₀ a₂ hsc F A (k n) I hIn
  have hdi : Integrable (fun u : SmoothPeriodic L.val => d (restrictCollar (F.choice (k n)) u.val))
      (ν L : Measure (SmoothPeriodic L.val)) :=
    Integrable.of_bound (hdm.comp hrCv).aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      show ‖probabilityTV ((K (restrictCollar (F.choice (k n)) u.val)).map (SmoothField.restrict hIn))
        (P.map rI)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (probabilityTV_nonneg _ _)]
      exact probabilityTV_le_one _ _)
  have hint_d : ∫ u, d (restrictCollar (F.choice (k n)) u.val) ∂(ν L : Measure (SmoothPeriodic L.val)) ≤ ε / 2 := by
    have h1 : ∫ c, d c ∂((ν L : Measure (SmoothPeriodic L.val)).map
        (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val)) =
        ∫ u, d (restrictCollar (F.choice (k n)) u.val) ∂(ν L : Measure (SmoothPeriodic L.val)) :=
      integral_map hrCv.aemeasurable hdm.aestronglyMeasurable
    rw [← h1, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun c => probabilityTV_nonneg _ _)
      hdm.aestronglyMeasurable]
    calc (∫⁻ c, ENNReal.ofReal (d c) ∂((ν L : Measure (SmoothPeriodic L.val)).map
          (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val))).toReal
        ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
      _ = ε / 2 := ENNReal.toReal_ofReal hε2.le
  have hg : Measurable (fun u : SmoothPeriodic L.val => rI u.val) := hX.comp measurable_subtype_coe
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine tv_le_of_forall _ _ (ε / 2) fun D hD => ?_
  show |((ν L : Measure (SmoothPeriodic L.val)).map (fun u : SmoothPeriodic L.val => rI u.val)).real D -
    (P.map rI).real D| ≤ ε / 2
  have hrD : MeasurableSet (SmoothField.restrict hIn ⁻¹' D) := hr hD
  -- SP-01 clause (2): the finite-circle conditional identity, tested with g = 1 and f = 1_{r⁻¹D}
  have hid := hL₁ L.val L.property hL1 (-Rb) hpad (ν L : Measure (SmoothPeriodic L.val)) inferInstance (hν L)
    ((SmoothField.restrict hIn ⁻¹' D).indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hrD)
    ⟨1, fun v => by
      by_cases hv : v ∈ SmoothField.restrict hIn ⁻¹' D <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hv]⟩
    (fun _ => (1 : ℝ)) measurable_const ⟨1, fun _ => by simp⟩
  simp only [one_mul] at hid
  have hpt : ∀ u : SmoothPeriodic L.val,
      (SmoothField.restrict hIn ⁻¹' D).indicator (fun _ => (1 : ℝ)) (restrictInterior (F.choice (k n)) u.val) =
        ((fun u : SmoothPeriodic L.val => rI u.val) ⁻¹' D).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    have hc : SmoothField.restrict hIn (restrictInterior (F.choice (k n)) u.val) = rI u.val :=
      SP05G4.restrict_restrict hIn le_top u.val
    by_cases h : rI u.val ∈ D
    · rw [Set.indicator_of_mem (show restrictInterior (F.choice (k n)) u.val ∈ SmoothField.restrict hIn ⁻¹' D by
          rw [Set.mem_preimage, hc]; exact h),
        Set.indicator_of_mem (show u ∈ (fun u : SmoothPeriodic L.val => rI u.val) ⁻¹' D from h)]
    · rw [Set.indicator_of_notMem (show restrictInterior (F.choice (k n)) u.val ∉ SmoothField.restrict hIn ⁻¹' D by
          rw [Set.mem_preimage, hc]; exact h),
        Set.indicator_of_notMem (show u ∉ (fun u : SmoothPeriodic L.val => rI u.val) ⁻¹' D from h)]
  have e1 : ∫ u, (SmoothField.restrict hIn ⁻¹' D).indicator (fun _ => (1 : ℝ))
        (restrictInterior (F.choice (k n)) u.val) ∂(ν L : Measure (SmoothPeriodic L.val)) =
      ((ν L : Measure (SmoothPeriodic L.val)).map (fun u : SmoothPeriodic L.val => rI u.val)).real D := by
    calc _ = ∫ u, ((fun u : SmoothPeriodic L.val => rI u.val) ⁻¹' D).indicator (fun _ => (1 : ℝ)) u
          ∂(ν L : Measure (SmoothPeriodic L.val)) := integral_congr_ae (Eventually.of_forall hpt)
      _ = (ν L : Measure (SmoothPeriodic L.val)).real ((fun u : SmoothPeriodic L.val => rI u.val) ⁻¹' D) • (1 : ℝ) :=
          integral_indicator_const _ (hg hD)
      _ = _ := by rw [smul_eq_mul, mul_one, map_measureReal_apply hg hD]
  let φ : SmoothPeriodic L.val → ℝ := fun u =>
    (K (restrictCollar (F.choice (k n)) u.val)).real (SmoothField.restrict hIn ⁻¹' D)
  have e2 : ∀ u : SmoothPeriodic L.val,
      ∫ v, (SmoothField.restrict hIn ⁻¹' D).indicator (fun _ => (1 : ℝ)) v
        ∂(K (restrictCollar (F.choice (k n)) u.val)) = φ u := fun u => by
    rw [integral_indicator_const _ hrD, smul_eq_mul, mul_one]
  have hmix : ((ν L : Measure (SmoothPeriodic L.val)).map (fun u : SmoothPeriodic L.val => rI u.val)).real D =
      ∫ u, φ u ∂(ν L : Measure (SmoothPeriodic L.val)) :=
    e1.symm.trans (hid.trans (integral_congr_ae (Eventually.of_forall e2)))
  have hφm : Measurable φ := by
    show Measurable fun u : SmoothPeriodic L.val =>
      (K (restrictCollar (F.choice (k n)) u.val) (SmoothField.restrict hIn ⁻¹' D)).toReal
    exact ((Kernel.measurable_coe K hrD).comp hrCv).ennreal_toReal
  have hφi : Integrable φ (ν L : Measure (SmoothPeriodic L.val)) :=
    Integrable.of_bound hφm.aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hpt2 : ∀ u : SmoothPeriodic L.val, |φ u - (P.map rI).real D| ≤ d (restrictCollar (F.choice (k n)) u.val) := by
    intro u
    have h := abs_real_sub_le_probabilityTV ((K (restrictCollar (F.choice (k n)) u.val)).map
      (SmoothField.restrict hIn)) (P.map rI) hD
    rwa [map_measureReal_apply hr hD] at h
  have hconst : ∫ _u, (P.map rI).real D ∂(ν L : Measure (SmoothPeriodic L.val)) = (P.map rI).real D := by
    simp
  rw [hmix, ← hconst, ← integral_sub hφi (integrable_const _)]
  calc |∫ u, (φ u - (P.map rI).real D) ∂(ν L : Measure (SmoothPeriodic L.val))|
      ≤ ∫ u, |φ u - (P.map rI).real D| ∂(ν L : Measure (SmoothPeriodic L.val)) := abs_integral_le_integral_abs
    _ ≤ ∫ u, d (restrictCollar (F.choice (k n)) u.val) ∂(ν L : Measure (SmoothPeriodic L.val)) :=
        integral_mono (hφi.sub (integrable_const _)).abs hdi hpt2
    _ ≤ ε / 2 := hint_d

/-- ST-04 (b) (conclusion (b) of the statement, text copied), from (a) on the enlarged window. -/
theorem part_b (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    ∀ (x₀ x₁ : ℝ), x₀ < x₁ →
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩
    let rI : SmoothLocal → SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤)
    let eI : SmoothLocal → SmoothField I × (ℕ → ℂ × ℂ) := fun u =>
      (rI u, fun k : ℕ => (iteratedDeriv k u.toFun x₀, iteratedDeriv k u.toFun x₁))
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        NlsGge.Probability.probabilityTV
          ((ν L).map (fun u : SmoothPeriodic L.val => eI u.val) :
            Measure (SmoothField I × (ℕ → ℂ × ℂ)))
          ((canonicalStaticLaw p b hp hb β hβ).map eI : Measure (SmoothField I × (ℕ → ℂ × ℂ))))
      atTop (𝓝 0) := by
  intro x₀ x₁ hx ν hν I rI eI
  let I' : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (x₀ - 1) (x₁ + 1), isOpen_Ioo⟩
  have hII' : I ≤ I' := by
    intro y hy
    have hy' : y ∈ Set.Ioo x₀ x₁ := hy
    show y ∈ Set.Ioo (x₀ - 1) (x₁ + 1)
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  have hx0' : x₀ ∈ ((I' : TopologicalSpace.Opens ℝ) : Set ℝ) :=
    show x₀ ∈ Set.Ioo (x₀ - 1) (x₁ + 1) from ⟨by linarith, by linarith⟩
  have hx1' : x₁ ∈ ((I' : TopologicalSpace.Opens ℝ) : Set ℝ) :=
    show x₁ ∈ Set.Ioo (x₀ - 1) (x₁ + 1) from ⟨by linarith, by linarith⟩
  let rI' : SmoothLocal → SmoothField I' := SmoothField.restrict (le_top : I' ≤ ⊤)
  have hrI' : Measurable rI' := (SmoothField.continuous_restrict (le_top : I' ≤ ⊤)).measurable
  let Φ : SmoothField I' → SmoothField I × (ℕ → ℂ × ℂ) := fun v =>
    (SmoothField.restrict hII' v, fun k : ℕ => (v.jet k ⟨x₀, hx0'⟩, v.jet k ⟨x₁, hx1'⟩))
  have hΦ : Measurable Φ :=
    (SmoothField.continuous_restrict hII').measurable.prodMk (measurable_pi_iff.mpr fun k =>
      ((continuous_eval_const (⟨x₀, hx0'⟩ : ((I' : TopologicalSpace.Opens ℝ) : Set ℝ))).comp
        (SmoothField.continuous_jet k)).measurable.prodMk
      ((continuous_eval_const (⟨x₁, hx1'⟩ : ((I' : TopologicalSpace.Opens ℝ) : Set ℝ))).comp
        (SmoothField.continuous_jet k)).measurable)
  have heq : ∀ u : SmoothLocal, eI u = Φ (rI' u) := fun u =>
    Prod.ext (SP05G4.restrict_restrict hII' le_top u).symm (funext fun k => Prod.ext
      (DFunLike.congr_fun (SmoothField.jet_restrict (le_top : I' ≤ ⊤) u k) ⟨x₀, hx0'⟩).symm
      (DFunLike.congr_fun (SmoothField.jet_restrict (le_top : I' ≤ ⊤) u k) ⟨x₁, hx1'⟩).symm)
  set P : Measure SmoothLocal := (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) with hPdef
  have ha := part_a p b hp hb β hβ (x₀ - 1) (x₁ + 1) (by linarith) ν hν
  dsimp only at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun L => probabilityTV_nonneg _ _) (fun L => ?_)
  haveI : IsProbabilityMeasure ((ν L : Measure (SmoothPeriodic L.val)).map
      (fun u : SmoothPeriodic L.val => rI' u.val)) :=
    (Measure.isProbabilityMeasure_map_iff (hrI'.comp measurable_subtype_coe).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (P.map rI') :=
    (Measure.isProbabilityMeasure_map_iff hrI'.aemeasurable).2 inferInstance
  have hmapν : ((ν L).map (fun u : SmoothPeriodic L.val => eI u.val) : Measure (SmoothField I × (ℕ → ℂ × ℂ))) =
      ((ν L : Measure (SmoothPeriodic L.val)).map (fun u : SmoothPeriodic L.val => rI' u.val)).map Φ := by
    show (ν L : Measure (SmoothPeriodic L.val)).map (fun u : SmoothPeriodic L.val => eI u.val) = _
    rw [Measure.map_map hΦ (show Measurable (fun u : SmoothPeriodic L.val => rI' u.val) from
      hrI'.comp measurable_subtype_coe)]
    congr 1
    funext u
    exact heq u.val
  have hmapP : ((canonicalStaticLaw p b hp hb β hβ).map eI : Measure (SmoothField I × (ℕ → ℂ × ℂ))) =
      (P.map rI').map Φ := by
    show P.map eI = _
    rw [Measure.map_map hΦ hrI']
    congr 1
    funext u
    exact heq u
  exact tv_map_le _ _ Φ hΦ _ _ hmapν hmapP

end NlsGge.Thermodynamic.ST04P8
end


/-!

`d_TV` is the admitted DEF-TV `probabilityTV` (sup over measurable events, TotalVariationDefinitions.lean 166da2df);
`r_I`, `Ω_I` are DEF-SMOOTH `SmoothField.restrict`, `SmoothField I`; `μ_{W,L}` is any law satisfying the FP-01
characterization `IsFourierCanonicalLimit` at period L (unique by ST-02 conjunct 1), carried to `Ω` by periodic
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe

namespace NlsGge.Thermodynamic

/-- ST-04, fixed-window total variation.  For every bounded open interval `I = (x₀, x₁)`, and every family of
fixed-period canonical laws `μ_{W,L}`: (a) `sup_{A ∈ 𝓑(Ω_I)} |(r_I)_*μ_{W,L}(A) - (r_I)_*μ_W^∞(A)| → 0` as the
positive real period L → ∞; (b) the same holds for the restriction augmented by all endpoint derivatives
`(u^{(k)}(x₀), u^{(k)}(x₁))_{k ∈ ℕ}` (the source's "endpoints and their derivatives can be included"). -/
theorem canonical_local_tv_convergence
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissible p b β) :
    ∀ (x₀ x₁ : ℝ), x₀ < x₁ →
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩
    let rI : SmoothLocal → SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤)
    let eI : SmoothLocal → SmoothField I × (ℕ → ℂ × ℂ) := fun u =>
      (rI u, fun k : ℕ => (iteratedDeriv k u.toFun x₀, iteratedDeriv k u.toFun x₁))
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        NlsGge.Probability.probabilityTV
          ((ν L).map (fun u : SmoothPeriodic L.val => rI u.val) : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ).map rI : Measure (SmoothField I)))
      atTop (𝓝 0) ∧
    Tendsto (fun L : {L : ℝ // 0 < L} =>
        NlsGge.Probability.probabilityTV
          ((ν L).map (fun u : SmoothPeriodic L.val => eI u.val) :
            Measure (SmoothField I × (ℕ → ℂ × ℂ)))
          ((canonicalStaticLaw p b hp hb β hβ).map eI : Measure (SmoothField I × (ℕ → ℂ × ℂ))))
      atTop (𝓝 0) := by
  intro x₀ x₁ hx ν hν I rI eI
  exact ⟨ST04P8.part_a p b hp hb β hβ x₀ x₁ hx ν hν, ST04P8.part_b p b hp hb β hβ x₀ x₁ hx ν hν⟩

end NlsGge.Thermodynamic
