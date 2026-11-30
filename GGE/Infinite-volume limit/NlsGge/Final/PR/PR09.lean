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
import NlsGge.InfiniteVolume.Pressure.Definitions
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
import NlsGge.Final.Spatial.MX03
import NlsGge.Final.PR.PR08

-- ===== P9: PR09Generic.lean body =====
section P9WrapGen

/-!

explicitly and is applied later to the concrete PR-07 / PR-08 / MX-03 objects (see PLAN.md).
* `setwise_of_weak_of_modulus` (step 2; ROUTE DEVIATION D-P9-1, see PLAN.md): weak convergence + one mutual-AC modulus
  against a fixed `Γ` ⇒ setwise convergence of the whole sequence, and the limit is mutually AC with `Γ`.
* `tendsto_integral_of_setwise` (step 5): setwise convergence ⇒ convergence of bounded Borel tests (layer cake).
* `tendsto_integral_of_moment_real` / `tendsto_integral_of_moment` (step 6): truncation and
  `E[|H| 1_{|H|>R}] ≤ R^{1-q} E|H|^q`, `q > 1`.
* `probabilityTV_map_le`, `probabilityTV_le_bootstrap` (step 7, eq:pressure-local-tv-bootstrap),
  `tendsto_zero_of_collar_first` (step 7, collar-first double limit). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Generic

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-- small arguments of a mutual-AC modulus give small values -/
theorem modulus_small {ω : ℝ → ℝ} (hω : NlsGge.Probability.IsMutualACModulus ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ → ω s < ε := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ω s < ε := hω.tendsto_zero (Iio_mem_nhds hε)
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨δ, hδε, hδ⟩ := (h1.and h2).exists
  refine ⟨δ, hδ.1, hδ.2.le, fun s hs0 hsδ => lt_of_le_of_lt ?_ hδε⟩
  exact hω.mono ⟨hs0, hsδ.trans hδ.2.le⟩ ⟨hδ.1.le, hδ.2.le⟩ hsδ

/-- **Step 2 (route D-P9-1).** Weak convergence on a pseudo-metrizable Borel space together with one common
mutual-AC modulus against a fixed probability `Γ` gives setwise convergence of the whole sequence, and the weak
limit is mutually absolutely continuous with `Γ` (local Gaussian equivalence of the limit). -/
theorem setwise_of_weak_of_modulus {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (Γ : Measure X) [IsProbabilityMeasure Γ] (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (hlim : Tendsto μs atTop (𝓝 μ)) (ω : ℝ → ℝ) (hω : NlsGge.Probability.IsMutualACModulus ω)
    (hmod : ∀ (n : ℕ) (D : Set X), MeasurableSet D →
      (μs n : Measure X).real D ≤ ω (Γ.real D) ∧ Γ.real D ≤ ω ((μs n : Measure X).real D)) :
    (∀ D : Set X, MeasurableSet D →
      Tendsto (fun n => (μs n : Measure X).real D) atTop (𝓝 ((μ : Measure X).real D))) ∧
    (μ : Measure X) ≪ Γ ∧ Γ ≪ (μ : Measure X) := by
  -- Portmanteau for closed sets, in real form
  have hclosed : ∀ F : Set X, IsClosed F → ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, (μs n : Measure X).real F < (μ : Measure X).real F + η := by
    intro F hF η hη
    have hls := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF
    have hlt : atTop.limsup (fun n => (μs n : Measure X) F) < (μ : Measure X) F + ENNReal.ofReal η :=
      lt_of_le_of_lt hls (ENNReal.lt_add_right (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hη).ne')
    filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
    have h := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hn
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h
    simpa only [measureReal_def] using h
  -- sets of small `Γ`-mass have uniformly small prelimit mass
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set X, MeasurableSet E →
      Γ E < ENNReal.ofReal δ → ∀ n, (μs n : Measure X).real E < ε := by
    intro ε hε
    obtain ⟨δ, hδ, -, hωδ⟩ := modulus_small hω hε
    refine ⟨δ, hδ, fun E hE hΓE n => lt_of_le_of_lt (hmod n E hE).1 (hωδ _ measureReal_nonneg ?_)⟩
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hΓE.le
  have hset : ∀ D : Set X, MeasurableSet D →
      Tendsto (fun n => (μs n : Measure X).real D) atTop (𝓝 ((μ : Measure X).real D)) := by
    intro D hD
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hsm⟩ := hsmall (ε / 3) (by positivity)
    have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
    obtain ⟨F, hFD, hFc, hFΓ⟩ := hD.exists_isClosed_sdiff_lt (μ := Γ) (measure_ne_top Γ D) hδ'
    obtain ⟨F', hF'D, hF'c, hF'Γ⟩ := hD.compl.exists_isClosed_sdiff_lt (μ := Γ) (measure_ne_top Γ Dᶜ) hδ'
    have hDF := hsm (D \ F) (hD.diff hFc.measurableSet) hFΓ
    have hDF' := hsm (Dᶜ \ F') (hD.compl.diff hF'c.measurableSet) hF'Γ
    filter_upwards [hclosed F hFc (ε / 3) (by positivity), hclosed F' hF'c (ε / 3) (by positivity)]
      with n hn hn'
    have hup : (μs n : Measure X).real D ≤ (μs n : Measure X).real F + (μs n : Measure X).real (D \ F) :=
      (measureReal_mono (fun x hx => by
        by_cases h : x ∈ F
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩)).trans (measureReal_union_le _ _)
    have hup' : (μs n : Measure X).real Dᶜ ≤
        (μs n : Measure X).real F' + (μs n : Measure X).real (Dᶜ \ F') :=
      (measureReal_mono (fun x hx => by
        by_cases h : x ∈ F'
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩)).trans (measureReal_union_le _ _)
    have hμF : (μ : Measure X).real F ≤ (μ : Measure X).real D := measureReal_mono hFD
    have hμF' : (μ : Measure X).real F' ≤ (μ : Measure X).real Dᶜ := measureReal_mono hF'D
    have c1 : (μs n : Measure X).real Dᶜ = 1 - (μs n : Measure X).real D := probReal_compl_eq_one_sub hD
    have c2 : (μ : Measure X).real Dᶜ = 1 - (μ : Measure X).real D := probReal_compl_eq_one_sub hD
    have e1 := hDF n
    have e2 := hDF' n
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨hset, ?_, ?_⟩
  · refine Measure.AbsolutelyContinuous.mk fun D hD hΓD => ?_
    have h0 : ∀ n, (μs n : Measure X).real D = 0 := fun n => by
      have h1 := (hmod n D hD).1
      rw [measureReal_def Γ D, hΓD, ENNReal.toReal_zero, hω.zero] at h1
      exact le_antisymm h1 measureReal_nonneg
    have hlimD := hset D hD
    simp only [h0] at hlimD
    have h' : (μ : Measure X).real D = 0 := (tendsto_nhds_unique tendsto_const_nhds hlimD).symm
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h'
  · refine Measure.AbsolutelyContinuous.mk fun D hD hμD => ?_
    have hμD' : (μ : Measure X).real D = 0 := by rw [measureReal_def, hμD, ENNReal.toReal_zero]
    have hlimD := hset D hD
    rw [hμD'] at hlimD
    have hle : ∀ ε : ℝ, 0 < ε → Γ.real D < ε := by
      intro ε hε
      obtain ⟨δ, hδ, -, hωδ⟩ := modulus_small hω hε
      obtain ⟨n, hn⟩ := (hlimD.eventually (Iio_mem_nhds hδ)).exists
      exact lt_of_le_of_lt (hmod n D hD).2 (hωδ _ measureReal_nonneg (Set.mem_Iio.1 hn).le)
    have hz : Γ.real D = 0 := by
      by_contra hne
      have hpos : 0 < Γ.real D := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
      exact lt_irrefl _ (hle _ hpos)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hz

/-- **Step 5.** Setwise convergence of probabilities gives convergence of every bounded Borel test
(layer-cake formula and dominated convergence). -/
theorem tendsto_integral_of_setwise {X : Type*} [MeasurableSpace X]
    (μs : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μs n)] (μ : Measure X) [IsProbabilityMeasure μ]
    (hset : ∀ D : Set X, MeasurableSet D → Tendsto (fun n => (μs n).real D) atTop (𝓝 (μ.real D)))
    (g : X → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun n => ∫ x, g x ∂(μs n)) atTop (𝓝 (∫ x, g x ∂μ)) := by
  set f : X → ℝ := fun x => g x + C with hfdef
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    have := (abs_le.1 (hC x)).1
    simp only [hfdef]
    linarith
  have hfle : ∀ x, f x ≤ 2 * C := fun x => by
    have := (abs_le.1 (hC x)).2
    simp only [hfdef]
    linarith
  have hfm : Measurable f := hg.add measurable_const
  have hfint : ∀ (ν : Measure X) [IsProbabilityMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hfm.aestronglyMeasurable (2 * C) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
      exact hfle x)
  have hgint : ∀ (ν : Measure X) [IsProbabilityMeasure ν], Integrable g ν := fun ν _ =>
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hC x)
  have hshift : ∀ (ν : Measure X) [IsProbabilityMeasure ν], ∫ x, g x ∂ν = ∫ x, f x ∂ν - C := by
    intro ν _
    show ∫ x, g x ∂ν = ∫ x, (g x + C) ∂ν - C
    rw [integral_add (hgint ν) (integrable_const C), integral_const]
    simp
  have hlayer : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      ∫ x, f x ∂ν = ∫ t in Ioi 0, ν.real {a | t < f a} := fun ν _ =>
    (hfint ν).integral_eq_integral_meas_lt (Eventually.of_forall fun x => by simpa using hf0 x)
  have hconv : Tendsto (fun n => ∫ t in Ioi 0, (μs n).real {a | t < f a}) atTop
      (𝓝 (∫ t in Ioi 0, μ.real {a | t < f a})) := by
    refine tendsto_integral_of_dominated_convergence ((Iic (2 * C)).indicator (fun _ => (1 : ℝ)))
      (fun n => ?_) ?_ (fun n => ?_) ?_
    · exact (Antitone.measurable (fun s t hst =>
        measureReal_mono (fun a (ha : t < f a) => lt_of_le_of_lt hst ha))).aestronglyMeasurable
    · rw [integrable_indicator_iff measurableSet_Iic]
      refine integrableOn_const ?_
      rw [Measure.restrict_apply measurableSet_Iic]
      exact ((measure_mono (fun x hx => ⟨hx.2, hx.1⟩ : Iic (2 * C) ∩ Ioi 0 ⊆ Ioc 0 (2 * C))).trans_lt
        measure_Ioc_lt_top).ne
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : t ≤ 2 * C
      · rw [indicator_of_mem (show t ∈ Iic (2 * C) from ht), Real.norm_eq_abs,
          abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      · have he : {a | t < f a} = ∅ := by
          ext a
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (hfle a).trans (le_of_not_ge ht)
        rw [he, measureReal_empty, norm_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) t
    · exact Eventually.of_forall fun t => hset _ (measurableSet_lt measurable_const hfm)
  have e1 : (fun n => ∫ x, g x ∂(μs n)) = fun n => (∫ t in Ioi 0, (μs n).real {a | t < f a}) - C := by
    funext n
    rw [hshift (μs n), hlayer (μs n)]
  rw [e1, hshift μ, hlayer μ]
  exact hconv.sub_const C

/-- **Step 6, real form.** Weak convergence and a common moment of order `q > 1` give integrability and convergence
of the expectations of a continuous real test (truncation; `E[|H| 1_{|H|>R}] ≤ R^{1-q} E|H|^q`). -/
theorem tendsto_integral_of_moment_real {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X) (hlim : Tendsto μs atTop (𝓝 μ))
    (f : X → ℝ) (hf : Continuous f) (q : ℝ) (hq : 1 < q) (C : ℝ≥0∞) (hC : C < ⊤)
    (hbn : ∀ n, ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂(μs n : Measure X) ≤ C)
    (hb : ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂(μ : Measure X) ≤ C) :
    (∀ n, Integrable f (μs n : Measure X)) ∧ Integrable f (μ : Measure X) ∧
    Tendsto (fun n => ∫ x, f x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hpt : ∀ x, ENNReal.ofReal |f x| ≤ 1 + ENNReal.ofReal (|f x| ^ q) := fun x => by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)]
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 ≤ |f x| ^ q := Real.rpow_nonneg (abs_nonneg _) _
    rcases le_total (|f x|) 1 with h | h
    · linarith
    · have : |f x| ≤ |f x| ^ q := by
        calc |f x| = |f x| ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ |f x| ^ q := Real.rpow_le_rpow_of_exponent_le h hq.le
      linarith
  have hint : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν ≤ C → Integrable f ν := by
    intro ν _ hν
    refine ⟨hf.measurable.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ x, ‖f x‖ₑ ∂ν = ∫⁻ x, ENNReal.ofReal |f x| ∂ν := by
          congr 1
          funext x
          exact Real.enorm_eq_ofReal_abs (f x)
      _ ≤ ∫⁻ x, (1 + ENNReal.ofReal (|f x| ^ q)) ∂ν := lintegral_mono hpt
      _ = 1 + ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, lt_of_le_of_lt hν hC⟩
  have hqm : Measurable (fun x => |f x| ^ q) :=
    ((continuous_abs.comp hf).measurable).pow_const q
  have hqint : ∀ (ν : Measure X) [IsProbabilityMeasure ν], ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν ≤ C →
      Integrable (fun x => |f x| ^ q) ν ∧ ∫ x, |f x| ^ q ∂ν ≤ C.toReal := by
    intro ν _ hν
    refine ⟨⟨hqm.aestronglyMeasurable, ?_⟩, ?_⟩
    · unfold HasFiniteIntegral
      calc ∫⁻ x, ‖|f x| ^ q‖ₑ ∂ν = ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν := by
            congr 1
            funext x
            exact Real.enorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)
        _ < ⊤ := lt_of_le_of_lt hν hC
    · rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun x => by simpa using Real.rpow_nonneg (abs_nonneg (f x)) q)
        hqm.aestronglyMeasurable]
      exact ENNReal.toReal_mono hC.ne hν
  -- pointwise truncation error
  have herr : ∀ R : ℝ, 0 < R → ∀ x, |f x - max (-R) (min R (f x))| ≤ |f x| ^ q / R ^ (q - 1) := by
    intro R hR x
    have hK : 0 < R ^ (q - 1) := Real.rpow_pos_of_pos hR _
    rw [le_div_iff₀ hK]
    by_cases hx : |f x| ≤ R
    · have he : max (-R) (min R (f x)) = f x := by
        rw [abs_le] at hx
        rw [min_eq_right hx.2, max_eq_right hx.1]
      rw [he, sub_self, abs_zero, zero_mul]
      exact Real.rpow_nonneg (abs_nonneg _) _
    · push Not at hx
      have hfx : 0 < |f x| := hR.trans hx
      have h1 : |f x - max (-R) (min R (f x))| ≤ |f x| := by
        rcases le_or_gt 0 (f x) with h0 | h0
        · rw [abs_of_nonneg h0] at hx ⊢
          rw [min_eq_left hx.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_neg h0] at hx ⊢
          rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg (by linarith)]
          linarith
      have h2 : R ^ (q - 1) ≤ |f x| ^ (q - 1) := Real.rpow_le_rpow hR.le hx.le (by linarith)
      have h3 : |f x| ^ (q - 1) * |f x| = |f x| ^ q := by
        rw [Real.rpow_sub_one hfx.ne', div_mul_cancel₀ _ hfx.ne']
      calc |f x - max (-R) (min R (f x))| * R ^ (q - 1) ≤ |f x| * |f x| ^ (q - 1) :=
            mul_le_mul h1 h2 hK.le (abs_nonneg _)
        _ = |f x| ^ q := by rw [mul_comm, h3]
  -- integrated truncation error
  have hintE : ∀ (ν : Measure X) [IsProbabilityMeasure ν], ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂ν ≤ C →
      ∀ R : ℝ, 0 < R → |∫ x, f x ∂ν - ∫ x, max (-R) (min R (f x)) ∂ν| ≤ C.toReal / R ^ (q - 1) := by
    intro ν _ hν R hR
    have hfi := hint ν hν
    have hTi : Integrable (fun x => max (-R) (min R (f x))) ν :=
      Integrable.of_bound ((continuous_const.max (continuous_const.min hf)).measurable.aestronglyMeasurable) R
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    obtain ⟨hqi, hqle⟩ := hqint ν hν
    rw [← integral_sub hfi hTi]
    calc |∫ x, (f x - max (-R) (min R (f x))) ∂ν| ≤ ∫ x, |f x - max (-R) (min R (f x))| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, |f x| ^ q / R ^ (q - 1) ∂ν :=
          integral_mono (hfi.sub hTi).abs (hqi.div_const _) (fun x => herr R hR x)
      _ = (∫ x, |f x| ^ q ∂ν) / R ^ (q - 1) := integral_div _ _
      _ ≤ C.toReal / R ^ (q - 1) := div_le_div_of_nonneg_right hqle (Real.rpow_pos_of_pos hR _).le
  refine ⟨fun n => hint _ (hbn n), hint _ hb, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq1 : 0 < q - 1 := by linarith
  have hev : ∀ᶠ R in atTop, 0 < R ∧ C.toReal / R ^ (q - 1) ∈ Iio (ε / 3) := by
    have h1 : Tendsto (fun R : ℝ => C.toReal / R ^ (q - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hq1)
    exact (eventually_gt_atTop 0).and (h1.eventually (Iio_mem_nhds (by positivity)))
  obtain ⟨R, hR, hRε⟩ := hev.exists
  have hRε' : C.toReal / R ^ (q - 1) < ε / 3 := Set.mem_Iio.1 hRε
  let tR : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => max (-R) (min R (f x)), continuous_const.max (continuous_const.min hf)⟩ (2 * R)
    (fun x y => by
      have h1 := le_max_left (-R) (min R (f x))
      have h2 := le_max_left (-R) (min R (f y))
      have h3 : max (-R) (min R (f x)) ≤ R := max_le (by linarith) (min_le_left _ _)
      have h4 : max (-R) (min R (f y)) ≤ R := max_le (by linarith) (min_le_left _ _)
      show dist (max (-R) (min R (f x))) (max (-R) (min R (f y))) ≤ 2 * R
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith)
  have hT := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) tR
  rw [Metric.tendsto_nhds] at hT
  filter_upwards [hT (ε / 3) (by positivity)] with n hn
  have hn' : |(∫ x, max (-R) (min R (f x)) ∂(μs n : Measure X)) -
      ∫ x, max (-R) (min R (f x)) ∂(μ : Measure X)| < ε / 3 := by
    rw [Real.dist_eq] at hn
    exact hn
  have e1 := abs_le.1 (hintE _ (hbn n) R hR)
  have e2 := abs_le.1 (hintE _ hb R hR)
  have e3 := abs_lt.1 hn'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- **Step 6, complex form** (the local polynomial tests are complex valued). -/
theorem tendsto_integral_of_moment {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    (μs : ℕ → ProbabilityMeasure X) (μ : ProbabilityMeasure X) (hlim : Tendsto μs atTop (𝓝 μ))
    (h : X → ℂ) (hh : Continuous h) (q : ℝ) (hq : 1 < q) (C : ℝ≥0∞) (hC : C < ⊤)
    (hbn : ∀ n, ∫⁻ x, (‖h x‖₊ : ℝ≥0∞) ^ q ∂(μs n : Measure X) ≤ C)
    (hb : ∫⁻ x, (‖h x‖₊ : ℝ≥0∞) ^ q ∂(μ : Measure X) ≤ C) :
    (∀ n, Integrable h (μs n : Measure X)) ∧ Integrable h (μ : Measure X) ∧
    Tendsto (fun n => ∫ x, h x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, h x ∂(μ : Measure X))) := by
  have hq0 : 0 ≤ q := by linarith
  have hmom : ∀ (g : ℂ → ℝ), (∀ z, |g z| ≤ ‖z‖) → ∀ x,
      ENNReal.ofReal (|g (h x)| ^ q) ≤ (‖h x‖₊ : ℝ≥0∞) ^ q := by
    intro g hg x
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
    have : (‖h x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖h x‖ := (ofReal_norm (h x)).symm
    rw [this]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hg _)) hq0
  have hpt : ∀ x, ‖h x‖ₑ ≤ 1 + (‖h x‖₊ : ℝ≥0∞) ^ q := fun x => by
    rw [enorm_eq_nnnorm]
    rcases le_total (‖h x‖₊ : ℝ≥0∞) 1 with h1 | h1
    · exact h1.trans le_self_add
    · calc (‖h x‖₊ : ℝ≥0∞) = (‖h x‖₊ : ℝ≥0∞) ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ (‖h x‖₊ : ℝ≥0∞) ^ q := ENNReal.rpow_le_rpow_of_exponent_le h1 hq.le
        _ ≤ 1 + (‖h x‖₊ : ℝ≥0∞) ^ q := le_add_self
  have hint : ∀ (ν : Measure X) [IsProbabilityMeasure ν],
      ∫⁻ x, (‖h x‖₊ : ℝ≥0∞) ^ q ∂ν ≤ C → Integrable h ν := by
    intro ν _ hν
    refine ⟨hh.measurable.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ x, ‖h x‖ₑ ∂ν ≤ ∫⁻ x, (1 + (‖h x‖₊ : ℝ≥0∞) ^ q) ∂ν := lintegral_mono hpt
      _ = 1 + ∫⁻ x, (‖h x‖₊ : ℝ≥0∞) ^ q ∂ν := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, lt_of_le_of_lt hν hC⟩
  have hre := tendsto_integral_of_moment_real μs μ hlim (fun x => RCLike.re (h x))
    (RCLike.continuous_re.comp hh) q hq C hC
    (fun n => (lintegral_mono (hmom (fun z => RCLike.re z) RCLike.abs_re_le_norm)).trans (hbn n))
    ((lintegral_mono (hmom (fun z => RCLike.re z) RCLike.abs_re_le_norm)).trans hb)
  have him := tendsto_integral_of_moment_real μs μ hlim (fun x => RCLike.im (h x))
    (RCLike.continuous_im.comp hh) q hq C hC
    (fun n => (lintegral_mono (hmom (fun z => RCLike.im z) RCLike.abs_im_le_norm)).trans (hbn n))
    ((lintegral_mono (hmom (fun z => RCLike.im z) RCLike.abs_im_le_norm)).trans hb)
  have hintn : ∀ n, Integrable h (μs n : Measure X) := fun n => hint _ (hbn n)
  have hintμ : Integrable h (μ : Measure X) := hint _ hb
  refine ⟨hintn, hintμ, ?_⟩
  refine Tendsto.congr (fun n => integral_re_add_im (hintn n)) ?_
  rw [← integral_re_add_im hintμ]
  exact ((RCLike.continuous_ofReal.tendsto _).comp hre.2.2).add
    (((RCLike.continuous_ofReal.tendsto _).comp him.2.2).mul_const _)

/-- total variation does not increase under a measurable map (used to restrict PR-08 kernels to `I`) -/
theorem probabilityTV_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α → β} (hf : Measurable f) :
    NlsGge.Probability.probabilityTV (μ.map f) (ν.map f) ≤ NlsGge.Probability.probabilityTV μ ν := by
  refine Real.iSup_le (fun D => ?_) (NlsGge.Probability.probabilityTV_nonneg μ ν)
  obtain ⟨D, hD⟩ := D
  show |(μ.map f).real D - (ν.map f).real D| ≤ _
  rw [map_measureReal_apply hf hD, map_measureReal_apply hf hD]
  exact NlsGge.Probability.abs_real_sub_le_probabilityTV μ ν (hf hD)

/-- **Step 7, eq:pressure-local-tv-bootstrap (abstract form).**  If the target marginal of `μ` disintegrates through
the Markov kernel `κ` over the collar marginal, then for any comparison kernel `κ'` and any target law `ν`
`d_TV(rT_* μ, ν) ≤ ∫ d_TV(κ c, κ' c) d(rC_* μ) + ∫ d_TV(κ' c, ν) d(rC_* μ)`. Both integrands are assumed Borel
(the source's PB-01 remark; MX-03 (2) for the concrete second integrand). -/
theorem probabilityTV_le_bootstrap {Ω C T : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    [MeasurableSpace T] (μ : Measure Ω) [IsProbabilityMeasure μ] {rC : Ω → C} {rT : Ω → T}
    (κ κ' : Kernel C T) [IsMarkovKernel κ] [IsMarkovKernel κ'] (ν : Measure T) [IsProbabilityMeasure ν]
    (hdis : ∀ D : Set T, MeasurableSet D → μ.map rT D = ∫⁻ c, κ c D ∂(μ.map rC))
    (h1 : Measurable fun c => NlsGge.Probability.probabilityTV (κ c) (κ' c))
    (h2 : Measurable fun c => NlsGge.Probability.probabilityTV (κ' c) ν) :
    NlsGge.Probability.probabilityTV (μ.map rT) ν ≤
      ∫ c, NlsGge.Probability.probabilityTV (κ c) (κ' c) ∂(μ.map rC) +
        ∫ c, NlsGge.Probability.probabilityTV (κ' c) ν ∂(μ.map rC) := by
  have hTV1 : Integrable (fun c => NlsGge.Probability.probabilityTV (κ c) (κ' c)) (μ.map rC) :=
    Integrable.of_bound h1.aestronglyMeasurable 1 (Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (NlsGge.Probability.probabilityTV_nonneg _ _)]
      exact NlsGge.Probability.probabilityTV_le_one _ _)
  have hTV2 : Integrable (fun c => NlsGge.Probability.probabilityTV (κ' c) ν) (μ.map rC) :=
    Integrable.of_bound h2.aestronglyMeasurable 1 (Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (NlsGge.Probability.probabilityTV_nonneg _ _)]
      exact NlsGge.Probability.probabilityTV_le_one _ _)
  refine Real.iSup_le (fun D => ?_) (add_nonneg
    (integral_nonneg fun c => NlsGge.Probability.probabilityTV_nonneg _ _)
    (integral_nonneg fun c => NlsGge.Probability.probabilityTV_nonneg _ _))
  obtain ⟨D, hD⟩ := D
  show |(μ.map rT).real D - ν.real D| ≤ _
  have hmeas : Measurable fun c => (κ c).real D := (κ.measurable_coe hD).ennreal_toReal
  have hint : Integrable (fun c => (κ c).real D) (μ.map rC) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have e1 : (μ.map rT).real D = ∫ c, (κ c).real D ∂(μ.map rC) := by
    simp only [measureReal_def]
    rw [hdis D hD, integral_toReal (κ.measurable_coe hD).aemeasurable
      (Eventually.of_forall fun c => measure_lt_top _ _)]
  have e2 : (∫ c, (κ c).real D ∂(μ.map rC)) - ν.real D = ∫ c, ((κ c).real D - ν.real D) ∂(μ.map rC) := by
    rw [integral_sub hint (integrable_const _), integral_const]
    simp
  rw [e1, e2, ← integral_add hTV1 hTV2]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (hint.sub (integrable_const _)).abs (hTV1.add hTV2) fun c => ?_)
  calc |(κ c).real D - ν.real D| ≤ |(κ c).real D - (κ' c).real D| + |(κ' c).real D - ν.real D| :=
        abs_sub_le _ _ _
    _ ≤ NlsGge.Probability.probabilityTV (κ c) (κ' c) + NlsGge.Probability.probabilityTV (κ' c) ν :=
        add_le_add (NlsGge.Probability.abs_real_sub_le_probabilityTV _ _ hD)
          (NlsGge.Probability.abs_real_sub_le_probabilityTV _ _ hD)

/-- **Step 7, collar-first double limit:** `n → ∞` at fixed `m`, then `m → ∞`. -/
theorem tendsto_zero_of_collar_first (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (A B : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (hle : ∀ m, ∀ᶠ n in atTop, x n ≤ A m n + B m n)
    (hA : ∀ m, Tendsto (A m) atTop (𝓝 0)) (hB : ∀ m, Tendsto (B m) atTop (𝓝 (b m)))
    (hb : Tendsto b atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := (hb.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))).exists
  filter_upwards [hle m, (hA m).eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 3 by positivity)),
    (hB m).eventually (Iio_mem_nhds (show b m < b m + ε / 3 by linarith))] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx n)]
  linarith

end NlsGge.Pressure.PR09Generic

end

end P9WrapGen

-- ===== P9: PR09TiltRef.lean body (G1) =====
section P9WrapRef

/-!
In-route supporting lemma (coordinator ruling G1): MX-03 and SP-02 are stated with a reference
`physicalCorrection β a₀ a₂` with `0 ≤ a₀, a₂` and `IsConvexReference p b (physicalCorrection β a₀ a₂)`; at
`β = W_θ = W + Σ_ℓ θ_ℓ e_{j_ℓ}` such a pair is an existential choice, proved here for EVERY real `θ` (no restriction on
the parameters, the indices or the signs of the original `a₀, a₂`).

ROUTE NOTE (second-derivative comparison with the factorial symbol).  Start from the given convex reference `S`
(`η F'' ≤ S''`, `η ≤ S(0)`).  Add one tilt `θ e_k` at a time:
* `k = 0` does not change `S''`; `S(0)` is restored by adding `|θ|` at order 0;
* `k = m+1 ≥ 1` changes `S''` by `θ (2k)(2k-1) r^{2m}`.  With `x = r²`, `A = |θ|(2k)(2k-1)` and
  `D = (η/2) ω_{k+1} (2k+2)(2k+1) > 0`, the elementary bound `A x^m ≤ D x^{m+1} + A (A/D)^m` and the single-term
  bound `ω_{k+1}(2k+2)(2k+1) x^{m+1} ≤ F''(r)` (frozen `single_term_le_symbol_two`) give
  `S'' + θ(2k)(2k-1) r^{2m} + 2c₁ ≥ η F'' - (η/2) F''` with the order-1 addition `c₁ = A (A/D)^m / 2 ≥ 0`.
So each tilt halves `η` and adds nonnegative constants at orders 0 and 1 (frozen `decrementSeq` /
`evenSeriesDeriv_two_decrement` with a negative decrement).  Finally any LARGER nonnegative additions at orders
0 and 1 keep the reference convex (`S(0)` and `S''` only increase), which makes the total `a₀, a₂` nonnegative. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Ref

open NlsGge.Signed

theorem decrement_bound {p b : ℝ} {s : ℕ → ℝ} {B : ℝ} (hs : ∀ j, |s j| ≤ B * factorialWeight p b j)
    (k : ℕ) (ε : ℝ) : ∀ j, |decrementSeq p b s k ε j| ≤ (B + |ε|) * factorialWeight p b j := by
  intro j
  have hω := factorialWeight_nonneg p b j
  unfold decrementSeq
  by_cases hj : j = k
  · subst hj
    simp only [if_true]
    calc |s j - ε * factorialWeight p b j| ≤ |s j| + |ε * factorialWeight p b j| := abs_sub _ _
      _ = |s j| + |ε| * factorialWeight p b j := by rw [abs_mul, abs_of_nonneg hω]
      _ ≤ B * factorialWeight p b j + |ε| * factorialWeight p b j := by linarith [hs j]
      _ = (B + |ε|) * factorialWeight p b j := by ring
  · simp only [if_neg hj, sub_zero]
    calc |s j| ≤ B * factorialWeight p b j := hs j
      _ ≤ (B + |ε|) * factorialWeight p b j := by nlinarith [abs_nonneg ε]

theorem pow_aux (A D x : ℝ) (hA : 0 ≤ A) (hD : 0 < D) (hx : 0 ≤ x) (m : ℕ) :
    A * x ^ m ≤ D * x ^ (m + 1) + A * (A / D) ^ m := by
  have hAD : 0 ≤ A / D := div_nonneg hA hD.le
  have h1 : 0 ≤ D * x ^ (m + 1) := mul_nonneg hD.le (pow_nonneg hx _)
  have h2 : 0 ≤ A * (A / D) ^ m := mul_nonneg hA (pow_nonneg hAD _)
  by_cases h : x ≤ A / D
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h m) hA
    linarith
  · push Not at h
    have hlt : A < x * D := (div_lt_iff₀ hD).1 h
    have hxm : 0 ≤ x ^ m := pow_nonneg hx m
    have : A * x ^ m ≤ D * x ^ (m + 1) := by
      rw [pow_succ]
      nlinarith
    linarith

/-- the three-step decrement realizing `s + θ e_k + c₁ e_1 + c₀ e_0` -/
theorem seq_eq {p b : ℝ} (hb : 0 < b) (s : ℕ → ℝ) (k : ℕ) (θ c₀ c₁ : ℝ) :
    decrementSeq p b (decrementSeq p b (decrementSeq p b s k (-θ / factorialWeight p b k)) 1
        (-c₁ / factorialWeight p b 1)) 0 (-c₀) =
      fun j => s j + (if k = j then θ else 0) + (if j = 0 then c₀ else 0) + (if j = 1 then c₁ else 0) := by
  funext j
  have hk := (factorialWeight_pos (p := p) hb k).ne'
  have h1 := (factorialWeight_pos (p := p) hb 1).ne'
  have ek : -θ / factorialWeight p b k * factorialWeight p b k = -θ := by field_simp
  have e1 : -c₁ / factorialWeight p b 1 * factorialWeight p b 1 = -c₁ := by field_simp
  unfold decrementSeq
  rw [factorialWeight_zero, ek, e1, mul_one]
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- one tilt: `η` halves; nonnegative additions at orders 0 and 1 -/
theorem one_step {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (s : ℕ → ℝ) (B η : ℝ)
    (h : IsConvexReferenceWith p b s B η) (k : ℕ) (θ : ℝ) :
    ∃ c₀ c₁ B' : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ IsConvexReferenceWith p b
      (fun j => s j + (if k = j then θ else 0) + (if j = 0 then c₀ else 0) + (if j = 1 then c₁ else 0)) B'
      (η / 2) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hB, hη, hsabs, hS0, hcurv⟩ := h
  have hωk := factorialWeight_pos (p := p) hb k
  have hω1 := factorialWeight_pos (p := p) hb 1
  -- the order-1 constant
  set A : ℝ := |θ| * (((2 * k).descFactorial 2 : ℕ) : ℝ) with hAdef
  have hA : 0 ≤ A := mul_nonneg (abs_nonneg θ) (Nat.cast_nonneg _)
  set D : ℝ := η / 2 * (factorialWeight p b (k + 1) * (((2 * (k + 1)).descFactorial 2 : ℕ) : ℝ)) with hDdef
  have hdesc : (0 : ℝ) < (((2 * (k + 1)).descFactorial 2 : ℕ) : ℝ) := by
    have : 0 < (2 * (k + 1)).descFactorial 2 := Nat.descFactorial_pos.2 (by omega)
    exact_mod_cast this
  have hD : 0 < D := by
    have := factorialWeight_pos (p := p) hb (k + 1)
    positivity
  set c₁ : ℝ := A * (A / D) ^ (k - 1) / 2 with hc1
  have hc₁ : 0 ≤ c₁ := by
    have : 0 ≤ A / D := div_nonneg hA hD.le
    positivity
  refine ⟨abs θ, c₁, B + abs (-θ / factorialWeight p b k) + abs (-c₁ / factorialWeight p b 1) + abs (-(abs θ)),
    abs_nonneg θ, hc₁, ?_⟩
  have hb1 := decrement_bound hsabs k (-θ / factorialWeight p b k)
  have hb2 := decrement_bound hb1 1 (-c₁ / factorialWeight p b 1)
  have hb3 := decrement_bound hb2 0 (-(abs θ))
  rw [← seq_eq hb s k θ (|θ|) c₁]
  have hωb : ∀ j, |factorialWeight p b j| ≤ 1 * factorialWeight p b j := fun j => by
    rw [one_mul, abs_of_nonneg (factorialWeight_nonneg p b j)]
  have hsω := abs_summable_of_abs_bound (b := b) hp0 hωb
  have hsS := abs_summable_of_abs_bound (b := b) hp0 hsabs
  have hs3 := abs_summable_of_abs_bound (b := b) hp0 hb3
  have hFeq : factorialSymbol p b = evenSeries (factorialWeight p b) := rfl
  refine ⟨by positivity, by positivity, hb3, ?_, fun r => ?_⟩
  · rw [evenSeries_zero]
    have h0 : η ≤ s 0 := by rwa [evenSeries_zero] at hS0
    have heq := congrFun (seq_eq (p := p) hb s k θ (|θ|) c₁) 0
    rw [heq]
    have h00 : (if (0 : ℕ) = 0 then |θ| else 0) = |θ| := if_pos rfl
    have h01 : (if (0 : ℕ) = 1 then c₁ else 0) = 0 := if_neg (by norm_num)
    rw [h00, h01, add_zero]
    have : -|θ| ≤ (if k = 0 then θ else 0) := by
      split_ifs
      · exact neg_abs_le θ
      · simp
    linarith
  · rw [hFeq, iteratedDeriv_evenSeries _ hsω 2, iteratedDeriv_evenSeries _ hs3 2,
      evenSeriesDeriv_two_decrement hp0 hb2, evenSeriesDeriv_two_decrement hp0 hb1,
      evenSeriesDeriv_two_decrement hp0 hsabs]
    have h1 := hcurv r
    rw [hFeq, iteratedDeriv_evenSeries _ hsω 2, iteratedDeriv_evenSeries _ hsS 2] at h1
    have hd0 : (((2 * 0).descFactorial 2 : ℕ) : ℝ) = 0 := by norm_num
    have hd1 : (((2 * 1).descFactorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hd0, hd1]
    have e1 : -c₁ / factorialWeight p b 1 * (factorialWeight p b 1 * 2 * r ^ (2 * 1 - 2)) = -(2 * c₁) := by
      field_simp
      norm_num
    have e2 : -θ / factorialWeight p b k * (factorialWeight p b k * (((2 * k).descFactorial 2 : ℕ) : ℝ) *
        r ^ (2 * k - 2)) = -(θ * (((2 * k).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * k - 2)) := by
      field_simp
    rw [e1, e2]
    simp only [mul_zero, zero_mul, sub_zero]
    have hF2 := single_term_le_symbol_two (p := p) (b := b) hp0 (k + 1) r
    have hF2nn : 0 ≤ evenSeriesDeriv (factorialWeight p b) 2 r := by
      have := single_term_le_symbol_two (p := p) (b := b) hp0 1 r
      have hh : 0 ≤ factorialWeight p b 1 * (((2 * 1).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * 1 - 2) := by
        rw [hd1]; simp; exact hω1.le
      linarith
    -- the tilt term is bounded below by `-A x^m - stuff`
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      have : (((2 * 0).descFactorial 2 : ℕ) : ℝ) = 0 := hd0
      rw [this]
      have hc1nn := hc₁
      nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hx : 0 ≤ r ^ 2 := sq_nonneg r
      have hpow1 : r ^ (2 * (m + 1) - 2) = (r ^ 2) ^ m := by
        rw [← pow_mul]; congr 1 <;> omega
      have hpow2 : r ^ (2 * (m + 1 + 1) - 2) = (r ^ 2) ^ (m + 1) := by
        rw [← pow_mul]; congr 1 <;> omega
      rw [hpow2] at hF2
      rw [hpow1]
      have hm : m + 1 - 1 = m := by omega
      rw [hm] at hc1
      have key := pow_aux A D (r ^ 2) hA hD hx m
      have hterm : -(A * (r ^ 2) ^ m) ≤ θ * (((2 * (m + 1)).descFactorial 2 : ℕ) : ℝ) * (r ^ 2) ^ m := by
        have hpx : 0 ≤ (((2 * (m + 1)).descFactorial 2 : ℕ) : ℝ) * (r ^ 2) ^ m :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx m)
        have := neg_abs_le θ
        rw [hAdef]
        nlinarith
      have hDx : D * (r ^ 2) ^ (m + 1) ≤ η / 2 * evenSeriesDeriv (factorialWeight p b) 2 r := by
        rw [hDdef]
        have := mul_le_mul_of_nonneg_left hF2 (by positivity : (0 : ℝ) ≤ η / 2)
        linarith
      linarith [hc1, h1, hterm, key, hDx]

/-- larger nonnegative additions at orders 0 and 1 keep a convex reference (same `η`) -/
theorem add_low {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (s : ℕ → ℝ) (B η : ℝ)
    (h : IsConvexReferenceWith p b s B η) (e₀ e₁ : ℝ) (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) :
    ∃ B' : ℝ, IsConvexReferenceWith p b
      (fun j => s j + (if j = 0 then e₀ else 0) + (if j = 1 then e₁ else 0)) B' η := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hB, hη, hsabs, hS0, hcurv⟩ := h
  have hω1 := factorialWeight_pos (p := p) hb 1
  have hseq : decrementSeq p b (decrementSeq p b s 1 (-e₁ / factorialWeight p b 1)) 0 (-e₀) =
      fun j => s j + (if j = 0 then e₀ else 0) + (if j = 1 then e₁ else 0) := by
    funext j
    have e1 : -e₁ / factorialWeight p b 1 * factorialWeight p b 1 = -e₁ := by field_simp
    unfold decrementSeq
    rw [factorialWeight_zero, e1, mul_one]
    split_ifs <;> first | ring1 | (exfalso; omega)
  have hb1 := decrement_bound hsabs 1 (-e₁ / factorialWeight p b 1)
  have hb2 := decrement_bound hb1 0 (-e₀)
  refine ⟨B + abs (-e₁ / factorialWeight p b 1) + abs (-e₀), ?_⟩
  rw [← hseq]
  have hωb : ∀ j, |factorialWeight p b j| ≤ 1 * factorialWeight p b j := fun j => by
    rw [one_mul, abs_of_nonneg (factorialWeight_nonneg p b j)]
  have hsω := abs_summable_of_abs_bound (b := b) hp0 hωb
  have hsS := abs_summable_of_abs_bound (b := b) hp0 hsabs
  have hs2 := abs_summable_of_abs_bound (b := b) hp0 hb2
  have hFeq : factorialSymbol p b = evenSeries (factorialWeight p b) := rfl
  refine ⟨by positivity, hη, hb2, ?_, fun r => ?_⟩
  · rw [evenSeries_zero, congrFun hseq 0]
    have h0 : η ≤ s 0 := by rwa [evenSeries_zero] at hS0
    have h00 : (if (0 : ℕ) = 0 then e₀ else 0) = e₀ := if_pos rfl
    have h01 : (if (0 : ℕ) = 1 then e₁ else 0) = 0 := if_neg (by norm_num)
    rw [h00, h01, add_zero]
    linarith
  · rw [hFeq, iteratedDeriv_evenSeries _ hsω 2, iteratedDeriv_evenSeries _ hs2 2,
      evenSeriesDeriv_two_decrement hp0 hb1, evenSeriesDeriv_two_decrement hp0 hsabs]
    have h1 := hcurv r
    rw [hFeq, iteratedDeriv_evenSeries _ hsω 2, iteratedDeriv_evenSeries _ hsS 2] at h1
    have hd0 : (((2 * 0).descFactorial 2 : ℕ) : ℝ) = 0 := by norm_num
    have hd1 : (((2 * 1).descFactorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hd0, hd1]
    have e1 : -e₁ / factorialWeight p b 1 * (factorialWeight p b 1 * 2 * r ^ (2 * 1 - 2)) = -(2 * e₁) := by
      field_simp
      norm_num
    rw [e1]
    simp only [mul_zero, zero_mul, sub_zero]
    linarith

/-- all tilts in a finite set of directions -/
theorem finset_step {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (s : ℕ → ℝ) (hs : IsConvexReference p b s)
    {d : ℕ} (k : Fin d → ℕ) (θ : Fin d → ℝ) (F : Finset (Fin d)) :
    ∃ c₀ c₁ B η : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ IsConvexReferenceWith p b
      (fun j => s j + (∑ ℓ ∈ F, if k ℓ = j then θ ℓ else 0) + (if j = 0 then c₀ else 0) +
        (if j = 1 then c₁ else 0)) B η := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨B, η, h⟩ := hs
    refine ⟨0, 0, B, η, le_rfl, le_rfl, ?_⟩
    have : (fun j => s j + (∑ ℓ ∈ (∅ : Finset (Fin d)), if k ℓ = j then θ ℓ else 0) +
        (if j = 0 then (0 : ℝ) else 0) + (if j = 1 then (0 : ℝ) else 0)) = s := by
      funext j; simp
    rw [this]; exact h
  | insert a F ha ih =>
    obtain ⟨c₀, c₁, B, η, hc₀, hc₁, h⟩ := ih
    obtain ⟨c₀', c₁', B', hc₀', hc₁', h'⟩ := one_step hp hb _ B η h (k a) (θ a)
    refine ⟨c₀ + c₀', c₁ + c₁', B', η / 2, by linarith, by linarith, ?_⟩
    convert h' using 1
    funext j
    rw [Finset.sum_insert ha]
    split_ifs <;> first | ring1 | (exfalso; omega)

/-- **G1.** For every real tilt, nonnegative order-0/order-1 additions making the tilted sequence a convex
reference exist, and every larger pair works too. -/
theorem tilted_reference {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (s : ℕ → ℝ) (hs : IsConvexReference p b s)
    {d : ℕ} (k : Fin d → ℕ) (θ : Fin d → ℝ) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧ ∀ e₀ e₁ : ℝ, c₀ ≤ e₀ → c₁ ≤ e₁ →
      IsConvexReference p b (fun j => s j + (∑ ℓ, if k ℓ = j then θ ℓ else 0) + (if j = 0 then e₀ else 0) +
        (if j = 1 then e₁ else 0)) := by
  obtain ⟨c₀, c₁, B, η, hc₀, hc₁, h⟩ := finset_step hp hb s hs k θ Finset.univ
  refine ⟨c₀, c₁, hc₀, hc₁, fun e₀ e₁ he₀ he₁ => ?_⟩
  obtain ⟨B', h'⟩ := add_low hp hb _ B η h (e₀ - c₀) (e₁ - c₁) (by linarith) (by linarith)
  refine ⟨B', η, ?_⟩
  convert h' using 1
  funext j
  split_ifs <;> first | ring1 | (exfalso; omega)

end NlsGge.Pressure.PR09Ref

end

end P9WrapRef

-- ===== P9: PR09Versions.lean body (G3) =====
section P9WrapVer

/-!
In-route bridge lemma (coordinator ruling G3).  Two Markov kernels `κ, η : C → T` that both disintegrate the joint
law of `(rC, rT)` under `μ` over the collar marginal `rC_* μ` agree `rC_* μ`-a.e., when `C` is countable or `T` is
countably generated (Mathlib `Kernel.ae_eq_of_compProd_eq`; the joint laws agree on measurable rectangles, a
generating π-system).  Used in step 7 to identify the PR-08 kernel (restricted to `I`) with MX-03's conditional,
and in step 4 to identify it with the class kernel `physicalCollarKernel`. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Bridge

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem kernel_ae_eq_of_disint {Ω C T : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace T]
    [MeasurableSpace.CountableOrCountablyGenerated C T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {rC : Ω → C} {rT : Ω → T}
    (κ η : Kernel C T) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : ∀ (E : Set C) (D : Set T), MeasurableSet E → MeasurableSet D →
      μ (rC ⁻¹' E ∩ rT ⁻¹' D) = ∫⁻ c in E, κ c D ∂(μ.map rC))
    (hη : ∀ (E : Set C) (D : Set T), MeasurableSet E → MeasurableSet D →
      μ (rC ⁻¹' E ∩ rT ⁻¹' D) = ∫⁻ c in E, η c D ∂(μ.map rC)) :
    ∀ᵐ c ∂(μ.map rC), κ c = η c := by
  have hcp : (μ.map rC) ⊗ₘ κ = (μ.map rC) ⊗ₘ η := by
    refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨E, hE, D, hD, rfl⟩
      rw [Measure.compProd_apply_prod hE hD, Measure.compProd_apply_prod hE hD, ← hκ E D hE hD,
        ← hη E D hE hD]
    · rw [← Set.univ_prod_univ, Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.univ,
        Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.univ,
        ← hκ _ _ MeasurableSet.univ MeasurableSet.univ, ← hη _ _ MeasurableSet.univ MeasurableSet.univ]
  exact Kernel.ae_eq_of_compProd_eq hcp

end NlsGge.Pressure.PR09Bridge

end

end P9WrapVer

-- ===== P9: parts/pr09_bridges.lean.txt (G1 at W_θ, adapter, G4) =====
section P9WrapBrg
/-!
* `tilted_reference_t` (G1 at `W_θ`): for every real `θ` a pair `a₀, a₂ ≥ 0` with
  `IsConvexReference p b (physicalCorrection (finiteTiltCoefficients t θ) a₀ a₂)` (from `PR09Ref.tilted_reference`
  at the fixed reference `t.reference_convex`).
* `hmod_of_mutualAC`: a `MutualACModulus` (PR-07 clause (5)) in the form used by `setwise_of_weak_of_modulus`.
* `lineLaw_commonClass` / `gaussianRef_compl_good` (G4): `μ^∞_{W_θ}` is in the common local S-Gaussian class, so a
  collar set that is full for that class (PR-08 (1)) is full for the fixed local Gaussian reference of PR-07 (5). -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Concrete

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

theorem tilted_reference_t (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) :
    ∃ a₀ a₂ : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₂ ∧
      IsConvexReference t.p t.b (physicalCorrection (finiteTiltCoefficients t θ) a₀ a₂) := by
  obtain ⟨c₀, c₁, hc₀, hc₁, h⟩ := NlsGge.Pressure.PR09Ref.tilted_reference t.p_gt_two t.b_pos _
    t.reference_convex t.indices θ
  refine ⟨t.a₀ + max c₀ (-t.a₀), t.a₂ + max c₁ (-t.a₂), by linarith [le_max_right c₀ (-t.a₀)],
    by linarith [le_max_right c₁ (-t.a₂)], ?_⟩
  have h' := h (max c₀ (-t.a₀)) (max c₁ (-t.a₂)) (le_max_left _ _) (le_max_left _ _)
  convert h' using 1
  funext j
  simp only [physicalCorrection, finiteTiltCoefficients]
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- R40 N1 adapter (re-proved here): a single-pair `MutualACModulus` as two-sided real bounds. -/
theorem hmod_of_mutualAC {α : Type*} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (ω : ℝ → ℝ) (h : NlsGge.Probability.MutualACModulus P Q ω) :
    NlsGge.Probability.IsMutualACModulus ω ∧ ∀ D : Set α, MeasurableSet D →
      P.real D ≤ ω (Q.real D) ∧ Q.real D ≤ ω (P.real D) :=
  ⟨h.1, fun D hD => h.2 () D hD⟩

/-- the line law is in the common local `S`-Gaussian class (one-sided AC on every bounded patch, from the PR-07
modulus at `K = {θ}`) -/
theorem lineLaw_commonClass (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) :
    NlsGge.Specification.SP01R4.CommonLocalGaussianClass t.p_gt_two t.b_pos t.reference_convex
      (finiteTiltLineLaw t θ : Measure SmoothLocal) := by
  unfold NlsGge.Specification.SP01R4.CommonLocalGaussianClass NlsGge.Specification.LocallyGaussianAC
  refine ⟨inferInstance, fun U hU => ?_⟩
  obtain ⟨md, L₀, hmd, h⟩ := (compact_parameter_static_bounds t {θ} isCompact_singleton).2.2.2.2 U hU
  have hl := (h θ (Set.mem_singleton θ)).2
  refine Measure.AbsolutelyContinuous.mk fun D hD hΓ => ?_
  have h1 := (hl.2 () D hD).1
  have hΓr : (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
      t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
      (NlsGge.Specification.canonicalPatchPeriod_pos U)).real D = 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_eq_zero_iff _).2 (Or.inl hΓ)
  rw [hΓr, hmd.zero] at h1
  have h0 : (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U)).real D = 0 :=
    le_antisymm h1 measureReal_nonneg
  show (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U)) D = 0
  exact (measureReal_eq_zero_iff (measure_ne_top (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U)) D)).1 h0

/-- **G4.** A collar set that is full for the common local `S`-Gaussian class is full for the fixed local
Gaussian reference of PR-07 (5), on any bounded patch. -/
theorem gaussianRef_compl_good (t : FiniteTiltParameters) (U : TopologicalSpace.Opens ℝ)
    (hU : Bornology.IsBounded (U : Set ℝ)) (G : Set (SmoothField U)) (hG : MeasurableSet G)
    (hfull : ∀ Q : Measure SmoothLocal,
      NlsGge.Specification.SP01R4.CommonLocalGaussianClass t.p_gt_two t.b_pos t.reference_convex Q →
        Q (SmoothField.restrict (le_top : U ≤ ⊤) ⁻¹' Gᶜ) = 0) :
    NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
      t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
      (NlsGge.Specification.canonicalPatchPeriod_pos U) Gᶜ = 0 := by
  have θ : Fin t.d → ℝ := 0
  obtain ⟨md, L₀, hmd, h⟩ := (compact_parameter_static_bounds t {θ} isCompact_singleton).2.2.2.2 U hU
  have hl := (h θ (Set.mem_singleton θ)).2
  have hP := hfull _ (lineLaw_commonClass t θ)
  have hPU : (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U)).real Gᶜ = 0 := by
    rw [measureReal_def]
    refine (ENNReal.toReal_eq_zero_iff _).2 (Or.inl ?_)
    show ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : U ≤ ⊤))) Gᶜ = 0
    rw [Measure.map_apply (SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable hG.compl]
    exact hP
  have h2 := (hl.2 () Gᶜ hG.compl).2
  rw [hPU, hmd.zero] at h2
  have h0 := le_antisymm h2 measureReal_nonneg
  haveI : IsProbabilityMeasure (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos
      t.referenceCoefficients t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
      (NlsGge.Specification.canonicalPatchPeriod_pos U)) := by
    unfold NlsGge.Specification.LocalGaussianReference
    exact (Measure.isProbabilityMeasure_map_iff
      ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
      (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

end NlsGge.Pressure.PR09Concrete

end

end P9WrapBrg

-- ===== P9: parts/pr09_c12.lean.txt (C1, C2) =====
section P9WrapC12
/-!
* `c1_subseq` (source step 1, 06_pressure_parameters.tex:232-235): with `K = {θ} ∪ range θs` (compact), PR-07's
  tightness clause makes the laws (from some index on, `1 ≤ L_n` in the periodic case) tight; Prokhorov on the
  Polish space `SmoothLocal` (compact closure of a tight set; metrizable `ProbabilityMeasure`) gives a weakly
  convergent further subsequence of every subsequence.
* `c2_setwise` (source step 2, route D-36): along any weakly convergent subsequence, on every bounded patch, the
  patch marginals converge setwise and the limit's patch marginal is mutually AC with the fixed local Gaussian
  reference (PR-07 (5) modulus on the tail `L_n ≥ L₀`, R40 N1; `setwise_of_weak_of_modulus`). -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Concrete

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal

/-- the laws of the statement eventually lie in PR-07's tight family / modulus range -/
theorem eventually_laws (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (L₀ : ℝ)
    (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n)) :
    ∃ N : ℕ, ∀ n, N ≤ n → P n = finiteTiltLineLaw t (θs n) ∨
      ∃ (L : ℝ) (hL : 0 < L), max L₀ 1 ≤ L ∧ P n = periodicTiltLineView t (θs n) L hL := by
  rcases hP with h | ⟨L, hL, hLt, h⟩
  · exact ⟨0, fun n _ => Or.inl (h n)⟩
  · obtain ⟨N, hN⟩ := (hLt.eventually (eventually_ge_atTop (max L₀ 1))).exists_forall_of_atTop
    exact ⟨N, fun n hn => Or.inr ⟨L n, hL n, hN n hn, h n⟩⟩

/-- **C1.** Every subsequence has a weakly convergent further subsequence. -/
theorem c1_subseq (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Q : ProbabilityMeasure SmoothLocal,
      Tendsto (fun n => P (φ (ψ n))) atTop (𝓝 Q) := by
  set K : Set (Fin t.d → ℝ) := insert θ (Set.range θs) with hKdef
  have hK : IsCompact K := hθ.isCompact_insert_range
  have hθK : ∀ n, θs n ∈ K := fun n => Set.mem_insert_of_mem _ ⟨n, rfl⟩
  have htight := (compact_parameter_static_bounds t K hK).2.2.2.1
  obtain ⟨N, hN⟩ := eventually_laws t θs 1 P hP
  set pm : ℕ → ProbabilityMeasure SmoothLocal := fun k => P (φ (k + N)) with hpm
  have hmem : ∀ k, (pm k : Measure SmoothLocal) ∈
      ({ν : Measure SmoothLocal | ∃ θ ∈ K, ∃ (L : ℝ) (hL : 0 < L), 1 ≤ L ∧
          ν = (periodicTiltLineView t θ L hL : Measure SmoothLocal)} ∪
        {ν : Measure SmoothLocal | ∃ θ ∈ K, ν = (finiteTiltLineLaw t θ : Measure SmoothLocal)}) := by
    intro k
    have hk : N ≤ φ (k + N) := (Nat.le_add_left N k).trans (hφ.id_le _)
    rcases hN _ hk with h | ⟨L, hL, hL1, h⟩
    · exact Or.inr ⟨θs (φ (k + N)), hθK _, by simp only [hpm, h]⟩
    · exact Or.inl ⟨θs (φ (k + N)), hθK _, L, hL, (le_max_right _ _).trans hL1, by simp only [hpm, h]⟩
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure SmoothLocal) : Measure SmoothLocal) |
      μ ∈ Set.range pm} := by
    refine htight.subset ?_
    rintro _ ⟨μ, ⟨k, rfl⟩, rfl⟩
    exact hmem k
  have hcomp : IsCompact (closure (Set.range pm)) := isCompact_closure_of_isTightMeasureSet hT
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure SmoothLocal) :=
    instMetrizableSpaceProbabilityMeasure SmoothLocal
  obtain ⟨Q, -, χ, hχ, hlim⟩ := hcomp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨fun n => χ n + N, fun a b hab => Nat.add_lt_add_right (hχ hab) N, Q, ?_⟩
  exact hlim

/-- **C2.** Along a weakly convergent subsequence, on every bounded patch: setwise convergence of the patch
marginals, and two-sided local Gaussian equivalence of the limit's patch marginal. -/
theorem c2_setwise (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (ι : ℕ → ℕ) (hι : StrictMono ι) (Q : ProbabilityMeasure SmoothLocal)
    (hQ : Tendsto (fun n => P (ι n)) atTop (𝓝 Q))
    (U : TopologicalSpace.Opens ℝ) (hU : Bornology.IsBounded (U : Set ℝ)) :
    (∀ D : Set (SmoothField U), MeasurableSet D →
      Tendsto (fun n => (patchMarginal (P (ι n)) U : Measure (SmoothField U)).real D) atTop
        (𝓝 ((patchMarginal Q U : Measure (SmoothField U)).real D))) ∧
    (patchMarginal Q U : Measure (SmoothField U)) ≪
        NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
          t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
          (NlsGge.Specification.canonicalPatchPeriod_pos U) ∧
    NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
          t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
          (NlsGge.Specification.canonicalPatchPeriod_pos U) ≪
        (patchMarginal Q U : Measure (SmoothField U)) := by
  set K : Set (Fin t.d → ℝ) := insert θ (Set.range θs) with hKdef
  have hK : IsCompact K := hθ.isCompact_insert_range
  have hθK : ∀ n, θs n ∈ K := fun n => Set.mem_insert_of_mem _ ⟨n, rfl⟩
  obtain ⟨md, L₀, hmd, h⟩ := (compact_parameter_static_bounds t K hK).2.2.2.2 U hU
  obtain ⟨N, hN⟩ := eventually_laws t θs L₀ P hP
  haveI hΓ : IsProbabilityMeasure (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos
      t.referenceCoefficients t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
      (NlsGge.Specification.canonicalPatchPeriod_pos U)) := by
    unfold NlsGge.Specification.LocalGaussianReference
    exact (Measure.isProbabilityMeasure_map_iff
      ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
      (NlsGge.Specification.SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)
  -- the shifted patch-marginal sequence and its weak limit
  set μs : ℕ → ProbabilityMeasure (SmoothField U) := fun n => patchMarginal (P (ι (n + N))) U with hμs
  have hlim : Tendsto μs atTop (𝓝 (patchMarginal Q U)) := by
    have h1 : Tendsto (fun n => P (ι (n + N))) atTop (𝓝 Q) := (tendsto_add_atTop_iff_nat N).2 hQ
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1
      (SmoothField.continuous_restrict (le_top : U ≤ ⊤))
  have hmod : ∀ (n : ℕ) (D : Set (SmoothField U)), MeasurableSet D →
      (μs n : Measure (SmoothField U)).real D ≤ md ((NlsGge.Specification.LocalGaussianReference t.p t.b
        t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex U
        (NlsGge.Specification.canonicalPatchPeriod U) (NlsGge.Specification.canonicalPatchPeriod_pos U)).real D) ∧
      (NlsGge.Specification.LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
        t.reference_convex U (NlsGge.Specification.canonicalPatchPeriod U)
        (NlsGge.Specification.canonicalPatchPeriod_pos U)).real D ≤ md ((μs n : Measure (SmoothField U)).real D) := by
    intro n D hD
    have hk : N ≤ ι (n + N) := (Nat.le_add_left N n).trans (hι.id_le _)
    rcases hN _ hk with hl | ⟨L, hL, hLL, hl⟩
    · have hm := (h _ (hθK (ι (n + N)))).2
      simp only [hμs, hl]
      exact hm.2 () D hD
    · have hm := (h _ (hθK (ι (n + N)))).1 L hL ((le_max_left _ _).trans hLL)
      simp only [hμs, hl]
      exact hm.2 () D hD
  obtain ⟨hset, hac1, hac2⟩ := NlsGge.Pressure.PR09Generic.setwise_of_weak_of_modulus _ μs _ hlim md hmd hmod
  exact ⟨fun D hD => (tendsto_add_atTop_iff_nat N).1 (hset D hD), hac1, hac2⟩

end NlsGge.Pressure.PR09Concrete

end

end P9WrapC12

-- ===== P14: p14-pr09/parts/pr09_moment.lean.txt (sha256 bc8ca093afdfcd7da8c37688732893e5ddc7b6c34a12fb776b5e97fd147f50ea) =====
section P9WrapP14pr09_moment
/-!
Fixed-period moments of local polynomial tests under `μ_{θ,L}` for EVERY `L > 0` (no `1 ≤ L`):
* `tilt_add_single`: `tilt (P + e_j·(-1)) = tilt P + Q_j` (MO-13 interface `tilt`, literal definition).
* `chargeMean_finite`: `E_{μ_{θ,L}} Q_j < ∞` for every `j`, every `L > 0`.  Route: MO-13 (`mo13_holds`, whose tilt clause
  holds at every `L > 0`) gives `μ0(P) = M⁻¹ e^{tilt P} μ0(0)` and `e^{tilt P'} ∈ L¹(μ0(0))` for every finite `P'`; FP-01
  uniqueness (`fourierCanonicalLimit_unique`) identifies `μ_{θ,L}` with `μ0(P_θ)` (the coefficient identity is the verbatim
  `hcoefP` step of TiltB); then `Q_j e^{tilt P} ≤ e^{tilt P + Q_j} = e^{tilt (P - e_j)}`.
* `point_moment_fixed`: MO-14-type fixed-point moments at every `L > 0` (`p1mo02_point_moment`, which needs only `0 < L`).
* `pr09_window_fixed`, `pr09_cm_bound`, `pr09_obs_bound`: the MO-02 chain (`window_moment`, `cm_mu_bound`,
  `obs_mu_bound`, env c4375792) re-proved verbatim with the `MomentBound` (`1 ≤ L`) input replaced by a pointwise bound
  for the one fixed law.
* `integrable_eval_periodic`: `Integrable O.eval (periodicTiltLineView t θ L hL)` for every `L > 0`. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Moments.P1MO02
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal NNReal ContDiff Interval BoundedContinuousFunction

theorem pr09_window_fixed {L : ℝ} (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ] {k r : ℕ} {D : ℝ}
    (hD : ∀ y : ℝ, ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r)) ∂μ ≤ ENNReal.ofReal D)
    (a ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∫⁻ u, (∫⁻ y in Set.Ioc a (a + ℓ), ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r))) ∂μ ≤
      ENNReal.ofReal D * ENNReal.ofReal ℓ := by
  have hcont := P1MO14.continuous_deriv_eval L k
  have hjoint : Measurable (Function.uncurry fun (u : SmoothPeriodic L) (y : ℝ) =>
      ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r))) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.comp hcont).pow _).measurable
  rw [lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc a (a + ℓ)))
    (f := fun (u : SmoothPeriodic L) (y : ℝ) => ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r)))
    hjoint.aemeasurable]
  calc ∫⁻ y in Set.Ioc a (a + ℓ), ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * r)) ∂μ
      ≤ ∫⁻ y in Set.Ioc a (a + ℓ), ENNReal.ofReal D := lintegral_mono fun y => hD y
    _ = ENNReal.ofReal D * ENNReal.ofReal ℓ := by
      rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left]

theorem pr09_cm_bound {L : ℝ} (s t : ℝ) (m : ℕ) (q : ℝ) (hq : 1 ≤ q) (D : ℕ → ℝ)
    (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hD : ∀ (k : ℕ) (y : ℝ), ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈q⌉₊)) ∂μ ≤
      ENNReal.ofReal (D k)) :
    ∫⁻ u, CP7MO02Probe.cmNorm m s t u.val ^ q ∂μ ≤ cmConst s t m ⌈q⌉₊ D := by
  have hℓ := (winLen_pos s t).le
  have hm : ∀ k, Measurable (fun u : SmoothPeriodic L =>
      (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈q⌉₊)))) := by
    intro k
    have hcont := P1MO14.continuous_deriv_eval L k
    exact Measurable.lintegral_prod_right'
      (f := fun p : SmoothPeriodic L × ℝ => ENNReal.ofReal (‖iteratedDeriv k p.1.val.toFun p.2‖ ^ (2 * ⌈q⌉₊)))
      (ENNReal.measurable_ofReal.comp ((continuous_norm.comp hcont).pow _).measurable)
  calc ∫⁻ u, CP7MO02Probe.cmNorm m s t u.val ^ q ∂μ ≤ ∫⁻ u, cmMaj s t m ⌈q⌉₊ u.val ∂μ :=
        lintegral_mono fun u => cmNorm_rpow_le u.val s t m q hq
    _ = 1 + ∑ k ∈ Finset.range (m + 1),
        (ENNReal.ofReal ((winLen s t)⁻¹ + 2 * ⌈q⌉₊) *
            ∫⁻ u, (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈q⌉₊))) ∂μ +
          ENNReal.ofReal (2 * ⌈q⌉₊) *
            ∫⁻ u, (∫⁻ y in Set.Ioc s (s + winLen s t),
              ENNReal.ofReal (‖iteratedDeriv (k + 1) u.val.toFun y‖ ^ (2 * ⌈q⌉₊))) ∂μ) := by
      unfold cmMaj
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
        lintegral_finset_sum _ (f := fun k (u : SmoothPeriodic L) =>
          ENNReal.ofReal ((winLen s t)⁻¹ + 2 * ⌈q⌉₊) *
              (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈q⌉₊))) +
            ENNReal.ofReal (2 * ⌈q⌉₊) *
              (∫⁻ y in Set.Ioc s (s + winLen s t), ENNReal.ofReal (‖iteratedDeriv (k + 1) u.val.toFun y‖ ^ (2 * ⌈q⌉₊))))
          (fun k _ => ((hm k).const_mul _).add ((hm (k + 1)).const_mul _))]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_add_left ((hm k).const_mul _), lintegral_const_mul _ (hm k), lintegral_const_mul _ (hm (k + 1))]
    _ ≤ cmConst s t m ⌈q⌉₊ D := by
      unfold cmConst
      gcongr with k _
      · exact pr09_window_fixed μ (hD k) s (winLen s t) hℓ
      · exact pr09_window_fixed μ (hD (k + 1)) s (winLen s t) hℓ

theorem pr09_obs_bound (O : LocalPolynomialObservable) {m : ℕ} {R : ℝ} {d : ℕ} {C : ℝ}
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : ∀ u : SmoothLocal, ‖O.eval u‖ ≤ C * (1 + localJetSup m R u) ^ d)
    (q : ℝ) (hq : 1 ≤ q) (D : ℕ → ℝ) {L : ℝ} (μ : Measure (SmoothPeriodic L)) [IsProbabilityMeasure μ]
    (hD : ∀ (k : ℕ) (y : ℝ), ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈obsExp d q⌉₊)) ∂μ ≤
      ENNReal.ofReal (D k)) :
    ∫⁻ u, (‖O.eval u.val‖₊ : ℝ≥0∞) ^ q ∂μ ≤ obsConst C q R m d D := by
  have hq0 : 0 ≤ q := by linarith
  have hK : ENNReal.ofReal C ^ q * 2 ^ obsExp d q ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (le_trans zero_le_one (le_max_right _ _)) (by norm_num))
  calc ∫⁻ u, (‖O.eval u.val‖₊ : ℝ≥0∞) ^ q ∂μ
      ≤ ∫⁻ u, ENNReal.ofReal C ^ q * 2 ^ obsExp d q * (1 + CP7MO02Probe.cmNorm m (-R) R u.val ^ obsExp d q) ∂μ :=
        lintegral_mono fun u => obs_pointwise O hR hC hb q hq u.val
    _ = ENNReal.ofReal C ^ q * 2 ^ obsExp d q * (1 + ∫⁻ u, CP7MO02Probe.cmNorm m (-R) R u.val ^ obsExp d q ∂μ) := by
        rw [lintegral_const_mul' _ _ hK, lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul]
    _ ≤ obsConst C q R m d D := by
        unfold obsConst
        gcongr
        exact pr09_cm_bound (-R) R m (obsExp d q) (le_max_right _ _) D μ hD

end NlsGge.InfiniteVolume.Moments.P1MO02

namespace NlsGge.Pressure.PR09Concrete

open MeasureTheory Filter Topology Set NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Hierarchy.Positive
open scoped ENNReal

theorem tilt_add_single {L : ℝ} (P : ℕ →₀ ℝ) (j : ℕ) (u : SmoothPeriodic L) :
    CP7MO13Probe.tilt (P + Finsupp.single j (-1)) L u = CP7MO13Probe.tilt P L u + periodCharge j L u.val.toFun := by
  have h : ∀ Q : ℕ →₀ ℝ, CP7MO13Probe.tilt Q L u =
      -(Q.sum fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) := fun Q => rfl
  rw [h, h, Finsupp.sum_add_index' (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun)
      (fun i => zero_mul _) (fun i b₁ b₂ => add_mul _ _ _),
    Finsupp.sum_single_index (h := fun (i : ℕ) (c : ℝ) => c * periodCharge i L u.val.toFun) (zero_mul _)]
  ring

/-- **Lemma M, charge means.** Every charge `Q_j` has a finite mean under `μ_{θ,L}`, for every `L > 0`. -/
theorem chargeMean_finite (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) (j : ℕ) :
    ∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun) ∂(finiteTiltLaw' t θ L hL) < ⊤ := by
  obtain ⟨BS, η, hσW⟩ := t.reference_convex
  have hσW' : IsConvexReferenceWith t.p t.b t.referenceCoefficients BS η := hσW
  have h13 := NlsGge.Signed.Periodic.FP06ChainD1.mo13_holds t.p t.b t.p_gt_two t.b_pos
    t.referenceCoefficients BS η hσW'
  dsimp only at h13
  obtain ⟨B', hSj, hEF, hPF, hFF, hEG, hPG, hFG, μ0, Z, Zsub, hμ, hZs, hTilt, -⟩ := h13
  set P : ℕ →₀ ℝ := Finsupp.single 0 (-t.a₀) + Finsupp.single 1 (-t.a₂) +
    ∑ ℓ : Fin t.d, Finsupp.single (t.indices ℓ) (θ ℓ) with hPdef
  have hT := hTilt L hL P
  try dsimp only at hT
  obtain ⟨hFm, hFint, hMpos, hμP, -⟩ := hT
  have hT' := hTilt L hL (P + Finsupp.single j (-1))
  try dsimp only at hT'
  obtain ⟨-, hFint', -⟩ := hT'
  haveI hμp : IsProbabilityMeasure (μ0 L hL P) := (hμ L hL P).1
  have hcanP : CP7FP01Probe.IsFourierCanonicalLimit (CP7MO13Probe.coefficients t.referenceCoefficients P)
      L hL (μ0 L hL P) :=
    NlsGge.InfiniteVolume.Moments.MO13Bridge.isFourierCanonicalLimit_of_mo13 _ L hL (hEF L hL P)
      (hPF L hL P) (hFF L hL P) _ (fun m H => ((hμ L hL P).2.2.2.2.2.2 m H).1)
  have hcoefP : CP7MO13Probe.coefficients t.referenceCoefficients P = finiteTiltCoefficients t θ := by
    funext j
    simp only [CP7MO13Probe.coefficients, hPdef, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.single_apply, finiteTiltCoefficients, FiniteTiltParameters.referenceCoefficients,
      physicalCorrection]
    rcases j with _ | _ | j <;> norm_num <;> ring
  haveI : IsProbabilityMeasure (finiteTiltLaw' t θ L hL) := finiteTiltLaw'_isProbability t θ L hL
  have heq : finiteTiltLaw' t θ L hL = μ0 L hL P := by
    refine CP7FP01Probe.fourierCanonicalLimit_unique (finiteTiltCoefficients t θ) L hL
      (finiteTiltLaw'_isFourierCanonicalLimit t θ L hL) ?_
    rw [← hcoefP]
    exact hcanP
  have hQm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (periodCharge j L u.val.toFun)) :=
    ((NlsGge.Specification.measurable_periodCharge L j).comp measurable_subtype_coe).ennreal_ofReal
  have hEm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (Real.exp (CP7MO13Probe.tilt P L u))) :=
    (Real.measurable_exp.comp hFm).ennreal_ofReal
  rw [heq, hμP, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hEm hQm, smul_eq_mul]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hMpos)) ?_
  refine lt_of_le_of_lt (lintegral_mono fun u => ?_) hFint'.lintegral_lt_top
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, tilt_add_single, Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)) (Real.exp_pos _).le)

/-- **Lemma M, fixed-point moments** at every `L > 0`. -/
theorem point_moment_fixed (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (m q : ℕ) (hq : 1 ≤ q) : ∃ D : ℝ, ∀ x : ℝ,
    ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv m u.val.toFun x‖ ^ (2 * q)) ∂(finiteTiltLaw' t θ L hL) ≤
      ENNReal.ofReal D := by
  obtain ⟨C1, hC1, hdet⟩ := NlsGge.InfiniteVolume.Moments.integral_derivative_even_pow_le_periodCharge m q hq
  haveI : IsProbabilityMeasure (finiteTiltLaw' t θ L hL) := finiteTiltLaw'_isProbability t θ L hL
  have hfin : CP7MO01Probe.chargeMeanExt (q * (m + 1) - 1) L (finiteTiltLaw' t θ L hL) < ⊤ :=
    chargeMean_finite t θ L hL (q * (m + 1) - 1)
  refine ⟨C1 * ((CP7MO01Probe.chargeMeanExt (q * (m + 1) - 1) L (finiteTiltLaw' t θ L hL)).toReal / L),
    fun x => ?_⟩
  exact NlsGge.InfiniteVolume.Moments.P1MO02.p1mo02_point_moment hL _
    (finiteTiltLaw'_isFourierCanonicalLimit t θ L hL) m q C1 hC1 hdet _ hfin
    (by rw [div_mul_cancel₀ _ hL.ne']) x

/-- **Lemma M.** Every fixed local polynomial test is integrable under `μ_{θ,L}` extended periodically, for every
`L > 0`. -/
theorem integrable_eval_periodic (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L)
    (O : LocalPolynomialObservable) :
    Integrable O.eval (periodicTiltLineView t θ L hL : Measure SmoothLocal) := by
  obtain ⟨m, R, d, C, hR, hC, hbd⟩ := O.polynomial_bound_seminorm
  haveI : IsProbabilityMeasure (finiteTiltLaw' t θ L hL) := finiteTiltLaw'_isProbability t θ L hL
  have hpt : ∀ k : ℕ, ∃ D : ℝ, ∀ y : ℝ,
      ∫⁻ u, ENNReal.ofReal (‖iteratedDeriv k u.val.toFun y‖ ^ (2 * ⌈NlsGge.InfiniteVolume.Moments.P1MO02.obsExp d 1⌉₊))
        ∂(finiteTiltLaw' t θ L hL) ≤ ENNReal.ofReal D := fun k =>
    point_moment_fixed t θ L hL k _
      (NlsGge.InfiniteVolume.Moments.P1MO02.one_le_ceil_of (le_max_right _ _))
  choose D hD using hpt
  have hb := NlsGge.InfiniteVolume.Moments.P1MO02.pr09_obs_bound O hR hC hbd 1 le_rfl D
    (finiteTiltLaw' t θ L hL) hD
  have hcoe : ((periodicTiltLineView t θ L hL : ProbabilityMeasure SmoothLocal) : Measure SmoothLocal) =
      (finiteTiltLaw' t θ L hL).map (fun u : SmoothPeriodic L => u.val) := rfl
  rw [hcoe]
  refine ⟨O.continuous_eval.measurable.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_map O.continuous_eval.measurable.enorm measurable_subtype_coe]
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) hb)
    (NlsGge.InfiniteVolume.Moments.P1MO02.obsConst_lt_top C 1 R zero_le_one m d D)
  refine lintegral_congr fun u => ?_
  rw [ENNReal.rpow_one, enorm_eq_nnnorm]

end NlsGge.Pressure.PR09Concrete

end

end P9WrapP14pr09_moment

-- ===== P14: p14-pr09/parts/pb17_inline.lean.txt (sha256 08550bda922794f9e881489f55b617c8bf5d356155c2744650814df566ec29b4) =====
section P9WrapP14pb17_inline

end P9WrapP14pb17_inline

-- ===== P14: p14-pr09/parts/pr09_c3.lean.txt (sha256 494501a7a5878355b07c55daa1e25b65901401a08aef6e3e52dda474fd61f0b4) =====
section P9WrapP14pr09_c3
/-!

limiting parameter `θ`.
* `modulus_tendsto_Icc`: a `IsMutualACModulus` in the filter form of PB-17.
* `patch_test_tendsto`: bounded Borel patch tests converge along a weakly convergent subsequence (C2 + G-L2).
* `c3_replacement`: the kernel-replacement error `∫ |K_{θ_n} f - K_θ f|(r_C u) dP_n → 0` (PR-08 (1),(3) at one entry,
  G4, the PR-07 (5) modulus on the tail `L ≥ L₀` (R40 N1), PB-17).
* `c3_identity`: for one exterior choice `c` with a PR-08 kernel family `K`, the identity of `Q` with `K(θ,·)`.  The proof
  is the proof of `PR08Support.exteriorIdentity_of_circle_limit` (env, M3 part) with its step 1 changed: the prelimit
  identity is PR-08 (4) (line laws) or PR-08 (5) (periodic laws, `L ≥ max L₀ (2R)`), at the parameter `θ_n`, and the
  replacement `K(θ_n,·) → K(θ,·)` is `c3_replacement`; step 2 (π-λ over exterior cylinder events) is verbatim. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Concrete

open MeasureTheory ProbabilityTheory Filter Topology Set
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1
open scoped ENNReal

theorem modulus_tendsto_Icc {ω : ℝ → ℝ} (hω : NlsGge.Probability.IsMutualACModulus ω) :
    Tendsto ω (𝓝[Icc 0 1] 0) (𝓝 0) := by
  have h1 : Tendsto ω (𝓝[insert 0 (Ioi 0)] 0) (𝓝 0) := by
    rw [nhdsWithin_insert]
    refine Tendsto.sup ?_ hω.tendsto_zero
    rw [tendsto_pure_left]
    intro s hs
    rw [hω.zero]
    exact mem_of_mem_nhds hs
  refine h1.mono_left (nhdsWithin_mono _ fun x hx => ?_)
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

theorem gaussRef_isProb (t : FiniteTiltParameters) (U : TopologicalSpace.Opens ℝ) :
    IsProbabilityMeasure (LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
      t.reference_convex U (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U)) := by
  unfold LocalGaussianReference
  exact (Measure.isProbabilityMeasure_map_iff
    ((SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable.comp measurable_subtype_coe).aemeasurable).2
    (SonnetBR3.isProbabilityMeasure_physicalGaussianLaw _ _ _ _ _ _ _ _)

/-- bounded Borel patch tests converge along a weakly convergent subsequence (C2 + G-L2) -/
theorem patch_test_tendsto (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (ι : ℕ → ℕ) (hι : StrictMono ι) (Q : ProbabilityMeasure SmoothLocal)
    (hQ : Tendsto (fun n => P (ι n)) atTop (𝓝 Q))
    (U : TopologicalSpace.Opens ℝ) (hU : Bornology.IsBounded (U : Set ℝ))
    (ψ : SmoothField U → ℝ) (hψ : Measurable ψ) (C : ℝ) (hC : ∀ v, |ψ v| ≤ C) :
    Tendsto (fun k => ∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(P (ι k) : Measure SmoothLocal)) atTop
      (𝓝 (∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(Q : Measure SmoothLocal))) := by
  have h := NlsGge.Pressure.PR09Generic.tendsto_integral_of_setwise
    (fun k => (patchMarginal (P (ι k)) U : Measure (SmoothField U)))
    (patchMarginal Q U : Measure (SmoothField U)) (c2_setwise t θs θ hθ P hP ι hι Q hQ U hU).1 ψ hψ C hC
  have hr : Measurable (SmoothField.restrict (le_top : U ≤ ⊤) : SmoothLocal → SmoothField U) :=
    (SmoothField.continuous_restrict (le_top : U ≤ ⊤)).measurable
  have e : ∀ ν : ProbabilityMeasure SmoothLocal, ∫ x, ψ x ∂(patchMarginal ν U : Measure (SmoothField U)) =
      ∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(ν : Measure SmoothLocal) := fun ν => by
    have hm : (patchMarginal ν U : Measure (SmoothField U)) =
        (ν : Measure SmoothLocal).map (SmoothField.restrict (le_top : U ≤ ⊤)) := rfl
    rw [hm]
    exact integral_map hr.aemeasurable hψ.aestronglyMeasurable
  simpa only [e] using h

/-- **C3, kernel replacement.** -/
theorem c3_replacement (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (ι : ℕ → ℕ) (hι : StrictMono ι) (c : ExteriorChoice)
    (G : Set (SmoothField c.region.collarPatch)) (hGm : MeasurableSet G)
    (hGfull : ∀ Q' : Measure SmoothLocal, SP01R4.CommonLocalGaussianClass t.p_gt_two t.b_pos t.reference_convex Q' →
      Q' (restrictCollar c ⁻¹' Gᶜ) = 0)
    (K : Kernel ((Fin t.d → ℝ) × SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch))
    [IsMarkovKernel K]
    (hcont : ∀ x ∈ G, ∀ θ' : Fin t.d → ℝ,
      Tendsto (fun θ'' => NlsGge.Probability.probabilityTV (K (θ'', x)) (K (θ', x))) (𝓝 θ') (𝓝 0))
    (f : SmoothField c.region.interiorPatch → ℝ) (hf : Measurable f) (Cf : ℝ) (hCf : ∀ v, ‖f v‖ ≤ Cf) :
    Tendsto (fun k => ∫ u, |(∫ v, f v ∂(K (θs (ι k), restrictCollar c u))) -
        ∫ v, f v ∂(K (θ, restrictCollar c u))| ∂(P (ι k) : Measure SmoothLocal)) atTop (𝓝 0) := by
  have hU : Bornology.IsBounded (c.region.collarPatch : Set ℝ) :=
    (SP05M2.isBounded_padded c.region).subset (show (c.region.collarPatch : Set ℝ) ⊆ c.region.paddedPatch from
      c.region.collars_subset_padded)
  set Kc : Set (Fin t.d → ℝ) := insert θ (Set.range θs) with hKdef
  have hK : IsCompact Kc := hθ.isCompact_insert_range
  have hθK : ∀ n, θs n ∈ Kc := fun n => Set.mem_insert_of_mem _ ⟨n, rfl⟩
  obtain ⟨md, L₀, hmd, h⟩ := (compact_parameter_static_bounds t Kc hK).2.2.2.2 c.region.collarPatch hU
  obtain ⟨N, hN⟩ := eventually_laws t θs L₀ P hP
  haveI hΓ := gaussRef_isProb t c.region.collarPatch
  set Γ := LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
    t.reference_convex c.region.collarPatch (canonicalPatchPeriod c.region.collarPatch) (canonicalPatchPeriod_pos c.region.collarPatch) with hΓdef
  have hrC : Measurable (restrictCollar c) := (SmoothField.continuous_restrict (le_top : c.region.collarPatch ≤ ⊤)).measurable
  have hKf : Measurable (fun w => ∫ v, f v ∂(K w)) := (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hKb : ∀ w, |∫ v, f v ∂(K w)| ≤ Cf := fun w => by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := K w)
      (Eventually.of_forall fun v => hCf v)
  set g : ℕ → SmoothField c.region.collarPatch → ℝ := fun k x =>
    (∫ v, f v ∂(K (θs (ι (k + N)), x))) - ∫ v, f v ∂(K (θ, x)) with hgdef
  set π : ℕ → Measure (SmoothField c.region.collarPatch) := fun k => (patchMarginal (P (ι (k + N))) c.region.collarPatch : Measure (SmoothField c.region.collarPatch))
    with hπdef
  haveI : ∀ k, IsProbabilityMeasure (π k) := fun k => by simp only [hπdef]; infer_instance
  have hdom : ∀ k (D : Set (SmoothField c.region.collarPatch)), MeasurableSet D → (π k D).toReal ≤ md (Γ D).toReal := by
    intro k D hD
    have hk : N ≤ ι (k + N) := (Nat.le_add_left N k).trans (hι.id_le _)
    have hm : (π k).real D ≤ md (Γ.real D) := by
      rcases hN _ hk with hl | ⟨L, hL, hLL, hl⟩
      · have hm := (h _ (hθK (ι (k + N)))).2
        simp only [hπdef, hl]
        exact (hm.2 () D hD).1
      · have hm := (h _ (hθK (ι (k + N)))).1 L hL ((le_max_left _ _).trans hLL)
        simp only [hπdef, hl]
        exact (hm.2 () D hD).1
    simpa only [measureReal_def] using hm
  have hgm : ∀ k, Measurable (g k) := fun k =>
    (hKf.comp (measurable_const.prodMk measurable_id)).sub (hKf.comp (measurable_const.prodMk measurable_id))
  have hgb : ∀ k x, ‖g k x‖ ≤ 2 * Cf := fun k x => by
    rw [Real.norm_eq_abs]
    calc |g k x| ≤ |∫ v, f v ∂(K (θs (ι (k + N)), x))| + |∫ v, f v ∂(K (θ, x))| := abs_sub _ _
      _ ≤ Cf + Cf := add_le_add (hKb _) (hKb _)
      _ = 2 * Cf := by ring
  have hΓG : Γ Gᶜ = 0 := gaussianRef_compl_good t c.region.collarPatch hU G hGm (fun Q' hQ' => hGfull Q' hQ')
  have hGae : ∀ᵐ x ∂Γ, x ∈ G := by
    rw [ae_iff]
    exact hΓG
  have hθN : Tendsto (fun k => θs (ι (k + N))) atTop (𝓝 θ) :=
    hθ.comp (hι.tendsto_atTop.comp (tendsto_add_atTop_nat N))
  have hlim : ∀ᵐ x ∂Γ, Tendsto (fun k => g k x) atTop (𝓝 0) := by
    filter_upwards [hGae] with x hx
    have hTV : Tendsto (fun k => NlsGge.Probability.probabilityTV (K (θs (ι (k + N)), x)) (K (θ, x))) atTop
        (𝓝 0) := (hcont x hx θ).comp hθN
    have hset : ∀ D : Set (SmoothField c.region.interiorPatch), MeasurableSet D →
        Tendsto (fun k => (K (θs (ι (k + N)), x)).real D) atTop (𝓝 ((K (θ, x)).real D)) := by
      intro D hD
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hTV
      rw [Real.norm_eq_abs]
      exact NlsGge.Probability.abs_real_sub_le_probabilityTV _ _ hD
    have hint := NlsGge.Pressure.PR09Generic.tendsto_integral_of_setwise
      (fun k => K (θs (ι (k + N)), x)) (K (θ, x)) hset f hf Cf (fun v => by
        simpa [Real.norm_eq_abs] using hCf v)
    have h0 := hint.sub (tendsto_const_nhds (x := ∫ v, f v ∂(K (θ, x))))
    rw [sub_self] at h0
    exact h0
  have hPB := (NlsGge.Probability.bounded_varying_tests Γ π md hmd.mono hmd.mem (modulus_tendsto_Icc hmd)
    hdom ℝ g (2 * Cf) hgm hgb hlim).2
  refine (tendsto_add_atTop_iff_nat N).1 (hPB.congr fun k => ?_)
  have hm : π k = (P (ι (k + N)) : Measure SmoothLocal).map (restrictCollar c) := rfl
  rw [hm, integral_map hrC.aemeasurable ((hgm k).norm).aestronglyMeasurable]
  simp only [hgdef, Real.norm_eq_abs]

end NlsGge.Pressure.PR09Concrete

end

end P9WrapP14pr09_c3

-- ===== P14: p14-pr09/parts/pr09_c3b.lean.txt (sha256 503ef875328ee8e6d1991ba941d0471744bc43480cef1d61d7e2a8afaaa405c4) =====
section P9WrapP14pr09_c3b
/-!
parts/pr09_c3.lean.txt.  Step 2 below (the π-λ extension) is the text of `PR08Support.exteriorIdentity_of_circle_limit`
(env, M3 part) with `K` renamed `Kθ`; step 1 replaces that lemma's fixed-kernel circle identity by the prelimit identity
at `θ_n` plus `c3_replacement`. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Concrete

open MeasureTheory ProbabilityTheory Filter Topology Set
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1
open scoped ENNReal

/-- **C3.** The DLR identity of a subsequential weak limit at the limiting parameter, for one exterior choice. -/
theorem c3_identity (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (ι : ℕ → ℕ) (hι : StrictMono ι) (Q : ProbabilityMeasure SmoothLocal)
    (hQ : Tendsto (fun n => P (ι n)) atTop (𝓝 Q)) (c : ExteriorChoice)
    (G : Set (SmoothField c.region.collarPatch)) (hGm : MeasurableSet G)
    (hGfull : ∀ Q' : Measure SmoothLocal, SP01R4.CommonLocalGaussianClass t.p_gt_two t.b_pos t.reference_convex Q' →
      Q' (restrictCollar c ⁻¹' Gᶜ) = 0)
    (K : Kernel ((Fin t.d → ℝ) × SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch))
    [IsMarkovKernel K]
    (hcont : ∀ x ∈ G, ∀ θ' : Fin t.d → ℝ,
      Tendsto (fun θ'' => NlsGge.Probability.probabilityTV (K (θ'', x)) (K (θ', x))) (𝓝 θ') (𝓝 0))
    (hline : ∀ θ' : Fin t.d → ℝ, ExteriorIdentity (finiteTiltLineLaw t θ' : Measure SmoothLocal) c
      (K.comap (fun x => (θ', x)) (measurable_const.prodMk measurable_id)))
    (hcirc : ∃ L₀ : ℝ, ∀ θ' : Fin t.d → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      ∀ f : SmoothField c.region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
        ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma c L o] g →
          (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
          ∫ u, g u * f (restrictInterior c u.val) ∂(finiteTiltLaw' t θ' L hL) =
            ∫ u, g u * (∫ v, f v ∂(K (θ', restrictCollar c u.val))) ∂(finiteTiltLaw' t θ' L hL)) :
    ExteriorIdentity (Q : Measure SmoothLocal) c
      (K.comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id)) := by
  set Kθ := K.comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id) with hKθ
  unfold SonnetBR3.ExteriorIdentity
  intro f hf hfb g hg hgb
  obtain ⟨Cf, hCf⟩ := hfb
  obtain ⟨Cg, hCg⟩ := hgb
  have hC0 : 0 ≤ Cf := le_trans (norm_nonneg _) (hCf (zeroSmoothField _))
  have hCg0 : 0 ≤ Cg := le_trans (norm_nonneg _) (hCg (zeroSmoothField _))
  have hrI : Measurable (restrictInterior c) :=
    smooth_structure_maps_measurable.1 (le_top : c.region.interiorPatch ≤ ⊤)
  have hrC : Measurable (restrictCollar c) :=
    smooth_structure_maps_measurable.1 (le_top : c.region.collarPatch ≤ ⊤)
  have hKf0 : Measurable (fun w => ∫ v, f v ∂(K w)) :=
    (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hKf : Measurable (fun w => ∫ v, f v ∂(Kθ w)) :=
    (hf.stronglyMeasurable.integral_kernel (κ := Kθ)).measurable
  have hKb : ∀ w, |∫ v, f v ∂(Kθ w)| ≤ Cf := fun w => by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := Kθ w)
      (Eventually.of_forall fun v => hCf v)
  have hKb0 : ∀ w, |∫ v, f v ∂(K w)| ≤ Cf := fun w => by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := K w)
      (Eventually.of_forall fun v => hCf v)
  set F1 : SmoothLocal → ℝ := fun u => f (restrictInterior c u) with hF1
  set F2 : SmoothLocal → ℝ := fun u => ∫ v, f v ∂(Kθ (restrictCollar c u)) with hF2
  have hF1m : Measurable F1 := hf.comp hrI
  have hF2m : Measurable F2 := hKf.comp hrC
  have hF1b : ∀ u, |F1 u| ≤ Cf := fun u => by simpa [Real.norm_eq_abs] using hCf _
  have hF2b : ∀ u, |F2 u| ≤ Cf := fun u => hKb _
  -- the prelimit kernels `K(θ_{ι k}, ·)` and their tests
  set F3 : ℕ → SmoothLocal → ℝ := fun k u => ∫ v, f v ∂(K (θs (ι k), restrictCollar c u)) with hF3
  have hF3m : ∀ k, Measurable (F3 k) := fun k =>
    (hKf0.comp (measurable_const.prodMk measurable_id)).comp hrC
  have hF3b : ∀ k u, |F3 k u| ≤ Cf := fun k u => hKb0 _
  have hF2eq : ∀ u, F2 u = ∫ v, f v ∂(K (θ, restrictCollar c u)) := fun u => by
    simp only [hF2, hKθ, Kernel.comap_apply]
  have hrep := c3_replacement t θs θ hθ P hP ι hι c G hGm hGfull K hcont f hf Cf hCf
  have hm := exteriorSigma_le_borel c.region.interior
  have hgen : exteriorSigma c.region.interior = MeasurableSpace.generateFrom (piiUnionInter (fun x : {x : ℝ // x ∉ c.region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ) := by
    rw [generateFrom_piiUnionInter_measurableSet (fun x : {x : ℝ // x ∉ c.region.interior} =>
      MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)) Set.univ]
    unfold exteriorSigma
    exact le_antisymm (iSup_le fun i => le_iSup₂_of_le i (Set.mem_univ i) le_rfl)
      (iSup₂_le fun i _ => le_iSup (fun i : {x : ℝ // x ∉ c.region.interior} =>
        MeasurableSpace.comap (fun u : SmoothLocal => u.toFun i.1) (borel ℂ)) i)
  have hpi : IsPiSystem (piiUnionInter (fun x : {x : ℝ // x ∉ c.region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ) :=
    isPiSystem_piiUnionInter _ (fun x : {x : ℝ // x ∉ c.region.interior} => @MeasurableSpace.isPiSystem_measurableSet SmoothLocal
      (MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ))) _
  have hF1i : Integrable F1 (Q : Measure SmoothLocal) := (integrable_const Cf).mono' hF1m.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hF1b u)
  have hF2i : Integrable F2 (Q : Measure SmoothLocal) := (integrable_const Cf).mono' hF2m.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hF2b u)
  -- step 1: the identity on exterior cylinder events
  have hstep1 : ∀ E ∈ piiUnionInter (fun x : {x : ℝ // x ∉ c.region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ,
      ∫ u in E, F1 u ∂(Q : Measure SmoothLocal) = ∫ u in E, F2 u ∂(Q : Measure SmoothLocal) := by
    intro E hE
    have hEx : MeasurableSet[exteriorSigma c.region.interior] E := by
      rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hE
    obtain ⟨S, -, tE, ht, rfl⟩ := hE
    have ht' : ∀ x ∈ S, ∃ B : Set ℂ, MeasurableSet B ∧ (fun u : SmoothLocal => u.toFun x.1) ⁻¹' B = tE x :=
      fun x hx => ht x hx
    choose! B hB hBt using ht'
    have hEB : ∀ u : SmoothLocal, u ∈ (⋂ x ∈ S, tE x) ↔ ∀ x ∈ S, u.toFun x.1 ∈ B x := fun u => by
      simp only [Set.mem_iInter]
      constructor
      · intro h x hx
        have h1 := h x hx
        rw [← hBt x hx] at h1
        exact h1
      · intro h x hx
        rw [← hBt x hx]
        exact h x hx
    have hEm : MeasurableSet (⋂ x ∈ S, tE x) := Finset.measurableSet_biInter S fun x hx => by
      rw [← hBt x hx]
      exact measurable_patch_eval (⊤ : TopologicalSpace.Opens ℝ) x.1 (hB x hx)
    obtain ⟨R0, hR0⟩ := (isBounded_iff_forall_norm_le).1 (SP05M2.isBounded_padded c.region)
    set R : ℝ := |R0| + ∑ x ∈ S, |x.1| + 1 with hR
    have hsum0 : 0 ≤ ∑ x ∈ S, |x.1| := Finset.sum_nonneg fun x _ => abs_nonneg _
    have hxR : ∀ x ∈ S, |x.1| < R := fun x hx => by
      have h1 := Finset.single_le_sum (f := fun x : {x : ℝ // x ∉ c.region.interior} => |x.1|)
        (fun y _ => abs_nonneg _) hx
      have h2 := abs_nonneg R0
      simp only [hR]
      linarith
    have hpR : ∀ y ∈ (c.region.paddedPatch : Set ℝ), |y| < R := fun y hy => by
      have h1 := hR0 y hy
      rw [Real.norm_eq_abs] at h1
      have h2 := le_abs_self R0
      simp only [hR]
      linarith
    set U : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-R) R, isOpen_Ioo⟩ with hUdef
    have hUb : Bornology.IsBounded (U : Set ℝ) := Metric.isBounded_Ioo _ _
    have hPU : c.region.paddedPatch ≤ U := fun y hy => abs_lt.1 (hpR y hy)
    have hIU : c.region.interiorPatch ≤ U := le_trans c.region.interior_subset_padded hPU
    have hCU : c.region.collarPatch ≤ U := le_trans c.region.collars_subset_padded hPU
    have hrr : ∀ {V : TopologicalSpace.Opens ℝ} (hVU : V ≤ U) (u : SmoothLocal),
        SmoothField.restrict hVU (SmoothField.restrict (le_top : U ≤ ⊤) u) =
          SmoothField.restrict (le_top : V ≤ ⊤) u := by
      intro V hVU u
      ext y
      show (V : Set ℝ).indicator ((U : Set ℝ).indicator u.toFun) y = (V : Set ℝ).indicator u.toFun y
      by_cases hy : y ∈ (V : Set ℝ)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem (hVU hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    have hevx : ∀ x ∈ S, ∀ u : SmoothLocal,
        (SmoothField.restrict (le_top : U ≤ ⊤) u).toFun x.1 = u.toFun x.1 := fun x hx u => by
      show (U : Set ℝ).indicator u.toFun x.1 = u.toFun x.1
      exact Set.indicator_of_mem (show x.1 ∈ (U : Set ℝ) from abs_lt.1 (hxR x hx)) _
    set Et : Set (SmoothField U) := ⋂ x ∈ S, (fun v : SmoothField U => v.toFun x.1) ⁻¹' B x with hEt
    have hEtm : MeasurableSet Et :=
      Finset.measurableSet_biInter S fun x hx => measurable_patch_eval U x.1 (hB x hx)
    have hEtE : ∀ u : SmoothLocal, SmoothField.restrict (le_top : U ≤ ⊤) u ∈ Et ↔ u ∈ (⋂ x ∈ S, tE x) := fun u => by
      rw [hEB]
      simp only [hEt, Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h x hx
        rw [← hevx x hx u]
        exact h x hx
      · intro h x hx
        rw [hevx x hx u]
        exact h x hx
    set ψ1 : SmoothField U → ℝ := Et.indicator (fun v => f (SmoothField.restrict hIU v)) with hψ1
    set ψ2 : SmoothField U → ℝ := Et.indicator (fun v => ∫ w, f w ∂(Kθ (SmoothField.restrict hCU v))) with hψ2
    have hψ1m : Measurable ψ1 := (hf.comp (smooth_structure_maps_measurable.1 hIU)).indicator hEtm
    have hψ2m : Measurable ψ2 := (hKf.comp (smooth_structure_maps_measurable.1 hCU)).indicator hEtm
    have hψ1b : ∀ v, |ψ1 v| ≤ Cf := fun v => by
      by_cases hv : v ∈ Et
      · rw [hψ1, Set.indicator_of_mem hv]
        simpa [Real.norm_eq_abs] using hCf _
      · rw [hψ1, Set.indicator_of_notMem hv, abs_zero]
        exact hC0
    have hψ2b : ∀ v, |ψ2 v| ≤ Cf := fun v => by
      by_cases hv : v ∈ Et
      · rw [hψ2, Set.indicator_of_mem hv]
        exact hKb _
      · rw [hψ2, Set.indicator_of_notMem hv, abs_zero]
        exact hC0
    have hp1 : ∀ u, ψ1 (SmoothField.restrict (le_top : U ≤ ⊤) u) = (⋂ x ∈ S, tE x).indicator F1 u := fun u => by
      by_cases hu : u ∈ (⋂ x ∈ S, tE x)
      · rw [Set.indicator_of_mem hu, hψ1, Set.indicator_of_mem ((hEtE u).2 hu)]
        exact congrArg f (hrr hIU u)
      · rw [Set.indicator_of_notMem hu, hψ1, Set.indicator_of_notMem (fun h => hu ((hEtE u).1 h))]
    have hp2 : ∀ u, ψ2 (SmoothField.restrict (le_top : U ≤ ⊤) u) = (⋂ x ∈ S, tE x).indicator F2 u := fun u => by
      by_cases hu : u ∈ (⋂ x ∈ S, tE x)
      · rw [Set.indicator_of_mem hu, hψ2, Set.indicator_of_mem ((hEtE u).2 hu)]
        exact congrArg (fun w => ∫ v, f v ∂(Kθ w)) (hrr hCU u)
      · rw [Set.indicator_of_notMem hu, hψ2, Set.indicator_of_notMem (fun h => hu ((hEtE u).1 h))]
    have hl1 := patch_test_tendsto t θs θ hθ P hP ι hι Q hQ U hUb ψ1 hψ1m Cf hψ1b
    have hl2 := patch_test_tendsto t θs θ hθ P hP ι hι Q hQ U hUb ψ2 hψ2m Cf hψ2b
    simp only [hp1, hp2] at hl1 hl2
    -- the exterior cylinder test as a bounded exterior-measurable function
    set gE : SmoothLocal → ℝ := (⋂ x ∈ S, tE x).indicator (fun _ => (1 : ℝ)) with hgE
    have hgEm : Measurable[exteriorSigma c.region.interior] gE := measurable_const.indicator hEx
    have hgEb : ∃ C : ℝ, ∀ u, ‖gE u‖ ≤ C := ⟨1, fun u => by
      by_cases h : u ∈ (⋂ x ∈ S, tE x)
      · rw [hgE, Set.indicator_of_mem h]; simp
      · rw [hgE, Set.indicator_of_notMem h]; simp⟩
    have hcF : ∀ (H : SmoothLocal → ℝ) (u : SmoothLocal), (⋂ x ∈ S, tE x).indicator H u = gE u * H u :=
      fun H u => by
        by_cases hu : u ∈ (⋂ x ∈ S, tE x)
        · rw [Set.indicator_of_mem hu, hgE, Set.indicator_of_mem hu, one_mul]
        · rw [Set.indicator_of_notMem hu, hgE, Set.indicator_of_notMem hu, zero_mul]
    -- (i) the prelimit identity at the parameter `θ_{ι k}` (PR-08 (4) / (5))
    have heq : ∀ᶠ k in atTop, ∫ u, (⋂ x ∈ S, tE x).indicator F1 u ∂(P (ι k) : Measure SmoothLocal) =
        ∫ u, (⋂ x ∈ S, tE x).indicator (F3 k) u ∂(P (ι k) : Measure SmoothLocal) := by
      rcases hP with hPl | ⟨L, hL, hLt, hPp⟩
      · refine Eventually.of_forall fun k => ?_
        have hid := hline (θs (ι k)) f hf ⟨Cf, hCf⟩ gE hgEm hgEb
        rw [hPl (ι k)]
        simp only [hcF]
        refine hid.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
        simp only [hF3, Kernel.comap_apply]
      · obtain ⟨L₀, hL₀⟩ := hcirc
        have hLι : Tendsto (fun k => L (ι k)) atTop atTop := hLt.comp hι.tendsto_atTop
        filter_upwards [hLι.eventually_ge_atTop (max L₀ (2 * R))] with k hk
        have hk0 : L₀ ≤ L (ι k) := le_trans (le_max_left _ _) hk
        have hk1 : 2 * R ≤ L (ι k) := le_trans (le_max_right _ _) hk
        have hpad : (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo (-R) (-R + L (ι k)) := fun y hy => by
          have h1 := abs_lt.1 (hpR y hy)
          constructor <;> linarith [h1.1, h1.2]
        have hcm : ∀ x ∈ S, MeasurableSet[SP01R4.circleExteriorSigma c (L (ι k)) (-R)]
            {u : SmoothPeriodic (L (ι k)) | u.val.toFun x.1 ∈ B x} := by
          intro x hx
          have hxI : x.1 ∈ Set.Ico (-R) (-R + L (ι k)) ∧ x.1 ∉ c.region.interior := by
            have h1 := abs_lt.1 (hxR x hx)
            exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, x.2⟩
          unfold SP01R4.circleExteriorSigma
          exact (le_iSup (fun y : {y : ℝ // y ∈ Set.Ico (-R) (-R + L (ι k)) ∧ y ∉ c.region.interior} =>
            MeasurableSpace.comap (fun u : SmoothPeriodic (L (ι k)) => u.val.toFun y.1) (borel ℂ)) ⟨x.1, hxI⟩) _
            ⟨B x, hB x hx, rfl⟩
        have hEc : MeasurableSet[SP01R4.circleExteriorSigma c (L (ι k)) (-R)]
            {u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)} := by
          have hset : {u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)} =
              ⋂ x ∈ S, {u : SmoothPeriodic (L (ι k)) | u.val.toFun x.1 ∈ B x} := by
            ext u
            simp only [Set.mem_setOf_eq, Set.mem_iInter]
            rw [← Set.mem_iInter₂ (s := fun x (_ : x ∈ S) => tE x)]
            exact hEB u.val
          rw [hset]
          exact Finset.measurableSet_biInter S hcm
        have hgcm : Measurable[SP01R4.circleExteriorSigma c (L (ι k)) (-R)]
            (fun u : SmoothPeriodic (L (ι k)) =>
              ({u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)}).indicator (fun _ => (1 : ℝ)) u) :=
          measurable_const.indicator hEc
        have hid := hL₀ (θs (ι k)) (L (ι k)) (hL (ι k)) hk0 (-R) hpad f hf ⟨Cf, hCf⟩ _ hgcm ⟨1, fun u => by
          by_cases h : u ∈ {u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)}
          · rw [Set.indicator_of_mem h]; simp
          · rw [Set.indicator_of_notMem h]; simp⟩
        have hval : Measurable (fun u : SmoothPeriodic (L (ι k)) => u.val) := measurable_subtype_coe
        have hc1 : ∀ u : SmoothPeriodic (L (ι k)), (⋂ x ∈ S, tE x).indicator F1 u.val =
            ({u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)}).indicator (fun _ => (1 : ℝ)) u *
              f (restrictInterior c u.val) := fun u => by
          by_cases hu : u.val ∈ (⋂ x ∈ S, tE x)
          · rw [Set.indicator_of_mem hu,
              Set.indicator_of_mem (show u ∈ {u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)} from hu), one_mul]
          · rw [Set.indicator_of_notMem hu,
              Set.indicator_of_notMem (show u ∉ {u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)} from hu),
              zero_mul]
        have hc2 : ∀ u : SmoothPeriodic (L (ι k)), (⋂ x ∈ S, tE x).indicator (F3 k) u.val =
            ({u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)}).indicator (fun _ => (1 : ℝ)) u *
              (∫ v, f v ∂(K (θs (ι k), restrictCollar c u.val))) := fun u => by
          by_cases hu : u.val ∈ (⋂ x ∈ S, tE x)
          · rw [Set.indicator_of_mem hu,
              Set.indicator_of_mem (show u ∈ {u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)} from hu), one_mul]
          · rw [Set.indicator_of_notMem hu,
              Set.indicator_of_notMem (show u ∉ {u : SmoothPeriodic (L (ι k)) | u.val ∈ (⋂ x ∈ S, tE x)} from hu),
              zero_mul]
        have hνeq : (P (ι k) : Measure SmoothLocal) =
            (finiteTiltLaw' t (θs (ι k)) (L (ι k)) (hL (ι k))).map (fun u : SmoothPeriodic (L (ι k)) => u.val) := by
          rw [hPp (ι k)]
          rfl
        rw [hνeq, integral_map hval.aemeasurable (hF1m.indicator hEm).aestronglyMeasurable,
          integral_map hval.aemeasurable ((hF3m k).indicator hEm).aestronglyMeasurable]
        exact (integral_congr_ae (Eventually.of_forall hc1)).trans
          (hid.trans (integral_congr_ae (Eventually.of_forall hc2)).symm)
    -- (ii) the kernel replacement: the difference of the two sides tends to zero
    have hint : ∀ (ν : Measure SmoothLocal) [IsProbabilityMeasure ν] (H : SmoothLocal → ℝ), Measurable H →
        (∀ u, |H u| ≤ Cf) → Integrable ((⋂ x ∈ S, tE x).indicator H) ν := fun ν _ H hH hHb =>
      ((integrable_const Cf).mono' hH.aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hHb u)).indicator hEm
    have hdiff : Tendsto (fun k => ∫ u, (⋂ x ∈ S, tE x).indicator F1 u ∂(P (ι k) : Measure SmoothLocal) -
        ∫ u, (⋂ x ∈ S, tE x).indicator F2 u ∂(P (ι k) : Measure SmoothLocal)) atTop (𝓝 0) := by
      have hbd : ∀ k, |∫ u, (⋂ x ∈ S, tE x).indicator (F3 k) u ∂(P (ι k) : Measure SmoothLocal) -
          ∫ u, (⋂ x ∈ S, tE x).indicator F2 u ∂(P (ι k) : Measure SmoothLocal)| ≤
          ∫ u, |F3 k u - F2 u| ∂(P (ι k) : Measure SmoothLocal) := fun k => by
        rw [← integral_sub (hint (P (ι k) : Measure SmoothLocal) _ (hF3m k) (hF3b k))
          (hint (P (ι k) : Measure SmoothLocal) _ hF2m hF2b)]
        refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ fun u => ?_)
        · exact ((hint (P (ι k) : Measure SmoothLocal) _ (hF3m k) (hF3b k)).sub
            (hint (P (ι k) : Measure SmoothLocal) _ hF2m hF2b)).abs
        · exact (integrable_const (2 * Cf)).mono' ((hF3m k).sub hF2m).abs.aestronglyMeasurable
            (Eventually.of_forall fun u => by
              rw [Real.norm_eq_abs, abs_abs]
              calc |F3 k u - F2 u| ≤ |F3 k u| + |F2 u| := abs_sub _ _
                _ ≤ Cf + Cf := add_le_add (hF3b k u) (hF2b u)
                _ = 2 * Cf := by ring)
        · by_cases hu : u ∈ (⋂ x ∈ S, tE x)
          · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, sub_zero, abs_zero]
            exact abs_nonneg _
      have hrep' : Tendsto (fun k => ∫ u, |F3 k u - F2 u| ∂(P (ι k) : Measure SmoothLocal)) atTop (𝓝 0) := by
        refine hrep.congr fun k => integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only [hF2eq, hF3]
      have h0 : Tendsto (fun k => ∫ u, (⋂ x ∈ S, tE x).indicator (F3 k) u ∂(P (ι k) : Measure SmoothLocal) -
          ∫ u, (⋂ x ∈ S, tE x).indicator F2 u ∂(P (ι k) : Measure SmoothLocal)) atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        simp only [sub_zero, Real.norm_eq_abs]
        exact squeeze_zero (fun k => abs_nonneg _) hbd hrep'
      refine h0.congr' ?_
      filter_upwards [heq] with k hk
      rw [hk]
    have hlimeq : ∫ u, (⋂ x ∈ S, tE x).indicator F1 u ∂(Q : Measure SmoothLocal) =
        ∫ u, (⋂ x ∈ S, tE x).indicator F2 u ∂(Q : Measure SmoothLocal) := by
      have h := tendsto_nhds_unique (hl1.sub hl2) hdiff
      linarith
    rw [← integral_indicator hEm, ← integral_indicator hEm]
    exact hlimeq
  -- step 2: π-λ extension to every bounded exterior-measurable `g`
  have hG1 : ∀ u, 0 ≤ F1 u + Cf := fun u => by linarith [(abs_le.1 (hF1b u)).1]
  have hG2 : ∀ u, 0 ≤ F2 u + Cf := fun u => by linarith [(abs_le.1 (hF2b u)).1]
  have hint1 : Integrable (fun u => F1 u + Cf) (Q : Measure SmoothLocal) := hF1i.add (integrable_const Cf)
  have hint2 : Integrable (fun u => F2 u + Cf) (Q : Measure SmoothLocal) := hF2i.add (integrable_const Cf)
  set μ1 := (Q : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (F1 u + Cf)) with hμ1
  set μ2 := (Q : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (F2 u + Cf)) with hμ2
  haveI : IsFiniteMeasure μ1 := isFiniteMeasure_withDensity_ofReal hint1.2
  haveI : IsFiniteMeasure μ2 := isFiniteMeasure_withDensity_ofReal hint2.2
  have hμE : ∀ E ∈ piiUnionInter (fun x : {x : ℝ // x ∉ c.region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ, μ1 E = μ2 E := by
    intro E hE
    have hEx : MeasurableSet[exteriorSigma c.region.interior] E := by
      rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hE
    have hEm : MeasurableSet E := hm _ hEx
    rw [hμ1, hμ2, withDensity_apply _ hEm, withDensity_apply _ hEm,
      ← ofReal_integral_eq_lintegral_ofReal hint1.integrableOn (Eventually.of_forall fun u => hG1 u),
      ← ofReal_integral_eq_lintegral_ofReal hint2.integrableOn (Eventually.of_forall fun u => hG2 u),
      integral_add hF1i.integrableOn (integrable_const Cf), integral_add hF2i.integrableOn (integrable_const Cf),
      hstep1 E hE]
  have huniv : Set.univ ∈ piiUnionInter (fun x : {x : ℝ // x ∉ c.region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ :=
    ⟨∅, by simp, fun _ => Set.univ, by simp, by simp⟩
  haveI : IsFiniteMeasure (μ1.trim hm) := by infer_instance
  have htrim : μ1.trim hm = μ2.trim hm := by
    refine ext_of_generate_finite (piiUnionInter (fun x : {x : ℝ // x ∉ c.region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ) hgen hpi (fun E hE => ?_) ?_
    · have hEx : MeasurableSet[exteriorSigma c.region.interior] E := by
        rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hE
      rw [trim_measurableSet_eq hm hEx, trim_measurableSet_eq hm hEx]
      exact hμE E hE
    · rw [trim_measurableSet_eq hm MeasurableSet.univ, trim_measurableSet_eq hm MeasurableSet.univ]
      exact hμE _ huniv
  have hgB : Measurable g := hg.mono hm le_rfl
  have hgI : Integrable g (Q : Measure SmoothLocal) :=
    (integrable_const Cg).mono' hgB.aestronglyMeasurable (Eventually.of_forall fun u => hCg u)
  have hwd : ∀ (G' : SmoothLocal → ℝ), Measurable G' → (∀ u, 0 ≤ G' u) →
      ∫ u, g u * G' u ∂(Q : Measure SmoothLocal) =
        ∫ u, g u ∂((Q : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (G' u))) := by
    intro G' hGm' hG0
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun u => ENNReal.ofReal (G' u))
      (ENNReal.measurable_ofReal.comp hGm') (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hG0 u)]
    ring
  have hmain : ∫ u, g u * (F1 u + Cf) ∂(Q : Measure SmoothLocal) =
      ∫ u, g u * (F2 u + Cf) ∂(Q : Measure SmoothLocal) := by
    rw [hwd _ (hF1m.add_const Cf) hG1, hwd _ (hF2m.add_const Cf) hG2, ← hμ1, ← hμ2,
      integral_trim hm hg.stronglyMeasurable, integral_trim hm hg.stronglyMeasurable, htrim]
  have hb1 : Integrable (fun u => g u * F1 u) (Q : Measure SmoothLocal) :=
    (integrable_const (Cg * Cf)).mono' (hgB.mul hF1m).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCg u) (hF1b u) (abs_nonneg _) hCg0)
  have hb2 : Integrable (fun u => g u * F2 u) (Q : Measure SmoothLocal) :=
    (integrable_const (Cg * Cf)).mono' (hgB.mul hF2m).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCg u) (hF2b u) (abs_nonneg _) hCg0)
  have hsplit : ∀ G' : SmoothLocal → ℝ, Integrable (fun u => g u * G' u) (Q : Measure SmoothLocal) →
      ∫ u, g u * (G' u + Cf) ∂(Q : Measure SmoothLocal) =
        ∫ u, g u * G' u ∂(Q : Measure SmoothLocal) + ∫ u, g u * Cf ∂(Q : Measure SmoothLocal) := by
    intro G' hG'
    rw [← integral_add hG' (hgI.mul_const Cf)]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hsplit F1 hb1, hsplit F2 hb2] at hmain
  linarith

end NlsGge.Pressure.PR09Concrete

end

end P9WrapP14pr09_c3b

-- ===== P14: p14-pr09/parts/pr09_c45.lean.txt (sha256 f3922dbab25269ac7bced8e2ba18e1073129aad4ed8bbe4cc98dd87c1001d653) =====
section P9WrapP14pr09_c45
/-!
* `c4_cell` (source 06:273-283, first half): the expected-cell bound of a subsequential weak limit, by the P4 SP-06(d)
  truncation/portmanteau lemma `cellEnergy_le_of_tendsto` with PR-07 (3) on the tail `L ≥ 1`, and the absolute-coefficient
  comparison `absoluteEnergy_le` (pattern of `P4SP06e.sp06_clause2_energy`; J = 0, a = 3p/4 - 1/2).
* `identity_lintegral`: an exterior identity gives the conditional-law identity
  `∫⁻_E κ(r_C u)(D) dμ = μ(E ∩ r_A⁻¹ D)` for exterior-measurable `E` (the `hf2` step of MX-03's
  `version_eq_class_kernel`, at `I = A`).
* `kernel_ae_of_identities`: two kernels with the exterior identity of the same law agree a.e. under the collar marginal
  (G3 `kernel_ae_eq_of_disint`).
* `gaussRef_ac_lineLaw`: the fixed local `S`-Gaussian is `≪` the patch marginal of `μ^∞_{W_θ}` (PR-07 (5), `K = {θ}`).
* `c5_identify` (source 06:282-283): every subsequential weak limit is `μ^∞_{W_θ}` (SP-02 at the tilted reference of G1).
  ROUTE DEVIATION D-P14-1 (for review): `Q`'s local Gaussian AC at the tilted reference `S'` is obtained through `P`:
  `Q_U ≪ Γ_S ≪ P_U ≪ Γ_{S'}` (C2, PR-07 (5), MX-03 bridge `canonical_mem_class`), not by a reference transport. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Concrete

open MeasureTheory ProbabilityTheory Filter Topology Set
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3
open scoped ENNReal NNReal

/-- **C4.** -/
theorem c4_cell (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (ι : ℕ → ℕ) (hι : StrictMono ι) (Q : ProbabilityMeasure SmoothLocal)
    (hQ : Tendsto (fun n => P (ι n)) atTop (𝓝 Q)) :
    HasUniformExpectedCellEnergy t.p (finiteTiltCoefficients t θ) (Q : Measure SmoothLocal) := by
  set Kc : Set (Fin t.d → ℝ) := insert θ (Set.range θs) with hKdef
  have hK : IsCompact Kc := hθ.isCompact_insert_range
  have hθK : ∀ n, θs n ∈ Kc := fun n => Set.mem_insert_of_mem _ ⟨n, rfl⟩
  have hp := t.p_gt_two
  have ha1 : t.p / 2 < 3 * t.p / 4 - 1 / 2 := by linarith
  have ha2 : 3 * t.p / 4 - 1 / 2 < t.p - 1 := by linarith
  obtain ⟨M, hMtop, hM⟩ := (compact_parameter_static_bounds t Kc hK).2.2.1 (3 * t.p / 4 - 1 / 2) ha1
  obtain ⟨N, hN⟩ := eventually_laws t θs 1 P hP
  have hQM : ∀ n : ℤ, (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energy t.p (3 * t.p / 4 - 1 / 2) t.b u x)
      ∂(Q : Measure SmoothLocal)) ≤ M := by
    intro n
    refine NlsGge.Specification.P4SP06d.cellEnergy_le_of_tendsto t.b_pos t.p (3 * t.p / 4 - 1 / 2) n M
      (fun k => P (ι k)) Q hQ ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk' : N ≤ ι k := hk.trans (hι.id_le k)
    rcases hN _ hk' with hl | ⟨L, hL, hL1, hl⟩
    · rw [hl]
      exact (hM _ (hθK (ι k)) n).2
    · rw [hl]
      exact (hM _ (hθK (ι k)) n).1 L hL ((le_max_right _ _).trans hL1)
  obtain ⟨B, κ, R, hB, -, -, hβB, -⟩ := finiteTiltCoefficients_admissible t θ
  refine ⟨0, 3 * t.p / 4 - 1 / 2, (ENNReal.ofReal B * M).toNNReal, ha1, ha2, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMtop.ne)]
  calc (∫⁻ u, specificationCellEnergy (finiteTiltCoefficients t θ) (3 * t.p / 4 - 1 / 2) 0 n u
        ∂(Q : Measure SmoothLocal))
      ≤ ∫⁻ u, ENNReal.ofReal B * (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          energy t.p (3 * t.p / 4 - 1 / 2) t.b u x) ∂(Q : Measure SmoothLocal) := by
        refine lintegral_mono fun u => ?_
        unfold specificationCellEnergy
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun x =>
          NlsGge.Specification.P4SP06e.absoluteEnergy_le t.b_pos hB _ hβB _ u x
    _ = ENNReal.ofReal B * ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          energy t.p (3 * t.p / 4 - 1 / 2) t.b u x) ∂(Q : Measure SmoothLocal) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal B * M := mul_le_mul_right (hQM n) _

theorem restrictCollar_exterior (c : ExteriorChoice) :
    Measurable[exteriorSigma c.region.interior] (restrictCollar c) :=
  SP02Cond.measurable_restrict_exteriorSigma c.region.collarPatch
    (NlsGge.SP03.T14.interior_disjoint_collars c.region).symm

/-- the conditional-law identity from an exterior identity (MX-03 `version_eq_class_kernel`, step `hf2`, at `I = A`) -/
theorem identity_lintegral (μ : Measure SmoothLocal) [IsProbabilityMeasure μ] (c : ExteriorChoice)
    (κ : Kernel (SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch)) [IsMarkovKernel κ]
    (hId : ExteriorIdentity μ c κ) (B : Set (SmoothField c.region.interiorPatch)) (hB : MeasurableSet B)
    (E : Set SmoothLocal) (hE : MeasurableSet[exteriorSigma c.region.interior] E) :
    ∫⁻ u in E, κ (restrictCollar c u) B ∂μ = μ (E ∩ restrictInterior c ⁻¹' B) := by
  have hm : exteriorSigma c.region.interior ≤ borel SmoothLocal := exteriorSigma_le_borel _
  have hrI : Measurable (restrictInterior c) :=
    smooth_structure_maps_measurable.1 (le_top : c.region.interiorPatch ≤ ⊤)
  have hrC : Measurable[exteriorSigma c.region.interior] (restrictCollar c) := restrictCollar_exterior c
  set f2 : SmoothLocal → ENNReal := fun u => κ (restrictCollar c u) B with hf2def
  have hf2m : Measurable[exteriorSigma c.region.interior] f2 := (Kernel.measurable_coe κ hB).comp hrC
  have hEB : MeasurableSet E := hm E hE
  have key := hId (B.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hB)
    ⟨1, fun v => by
      by_cases hv : v ∈ B <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hv]⟩
    (E.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hE)
    ⟨1, fun u => by
      by_cases hu : u ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hu]⟩
  have lhs : (fun u => E.indicator (fun _ => (1 : ℝ)) u * B.indicator (fun _ => (1 : ℝ)) (restrictInterior c u)) =
      (E ∩ restrictInterior c ⁻¹' B).indicator 1 := by
    funext u
    by_cases hu : u ∈ E <;> by_cases hb : restrictInterior c u ∈ B <;>
      simp [Set.indicator, Set.mem_preimage, Set.mem_inter_iff, hu, hb]
  have rhs : (fun u => E.indicator (fun _ => (1 : ℝ)) u *
      ∫ v, B.indicator (fun _ => (1 : ℝ)) v ∂(κ (restrictCollar c u))) = E.indicator (fun u => (f2 u).toReal) := by
    funext u
    by_cases hu : u ∈ E
    · have h1 := integral_indicator_one (μ := κ (restrictCollar c u)) hB
      simp only [Set.indicator_of_mem hu, one_mul]
      rw [show (fun _ : SmoothField c.region.interiorPatch => (1 : ℝ)) = 1 from rfl, h1, measureReal_def]
    · simp [Set.indicator_of_notMem hu]
  rw [lhs, rhs, integral_indicator_one (hEB.inter (hrI hB)), integral_indicator hEB] at key
  have hint : Integrable (fun u => (f2 u).toReal) μ :=
    Integrable.of_bound ((hf2m.mono hm le_rfl).ennreal_toReal.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))
  calc ∫⁻ u in E, f2 u ∂μ = ∫⁻ u in E, ENNReal.ofReal (f2 u).toReal ∂μ :=
        lintegral_congr fun u => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (∫ u in E, (f2 u).toReal ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint.integrableOn
          (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
    _ = ENNReal.ofReal (μ.real (E ∩ restrictInterior c ⁻¹' B)) := by rw [← key]
    _ = μ (E ∩ restrictInterior c ⁻¹' B) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- two kernels with the exterior identity of the same law agree a.e. under its collar marginal (G3) -/
theorem kernel_ae_of_identities (μ : Measure SmoothLocal) [IsProbabilityMeasure μ] (c : ExteriorChoice)
    (κ η : Kernel (SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch))
    [IsMarkovKernel κ] [IsMarkovKernel η] (hκ : ExteriorIdentity μ c κ) (hη : ExteriorIdentity μ c η) :
    ∀ᵐ x ∂(μ.map (restrictCollar c)), κ x = η x := by
  have hrCb : Measurable (restrictCollar c) :=
    smooth_structure_maps_measurable.1 (le_top : c.region.collarPatch ≤ ⊤)
  have hdis : ∀ (ζ : Kernel (SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch))
      [IsMarkovKernel ζ], ExteriorIdentity μ c ζ →
      ∀ (E : Set (SmoothField c.region.collarPatch)) (D : Set (SmoothField c.region.interiorPatch)),
        MeasurableSet E → MeasurableSet D →
        μ (restrictCollar c ⁻¹' E ∩ restrictInterior c ⁻¹' D) =
          ∫⁻ x in E, ζ x D ∂(μ.map (restrictCollar c)) := by
    intro ζ _ hζ E D hE hD
    rw [setLIntegral_map hE (Kernel.measurable_coe ζ hD) hrCb]
    exact (identity_lintegral μ c ζ hζ D hD _ (restrictCollar_exterior c hE)).symm
  haveI : StandardBorelSpace (SmoothField c.region.interiorPatch) :=
    SP02Cond.standardBorelSmoothField c.region.interiorPatch
  exact NlsGge.Pressure.PR09Bridge.kernel_ae_eq_of_disint μ κ η (hdis κ hκ) (hdis η hη)

/-- the fixed local `S`-Gaussian is absolutely continuous w.r.t. the patch marginal of the line law -/
theorem gaussRef_ac_lineLaw (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (U : TopologicalSpace.Opens ℝ)
    (hU : Bornology.IsBounded (U : Set ℝ)) :
    LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients t.reference_convex U
        (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
      (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U)) := by
  obtain ⟨md, L₀, hmd, h⟩ := (compact_parameter_static_bounds t {θ} isCompact_singleton).2.2.2.2 U hU
  have hl := (h θ (Set.mem_singleton θ)).2
  haveI := gaussRef_isProb t U
  refine Measure.AbsolutelyContinuous.mk fun D hD hP0 => ?_
  have h2 := (hl.2 () D hD).2
  have hPr : (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U)).real D = 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_eq_zero_iff _).2 (Or.inl hP0)
  rw [hPr, hmd.zero] at h2
  have h0 := le_antisymm h2 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

/-- **C5.** Every subsequential weak limit is `μ^∞_{W_θ}`. -/
theorem c5_identify (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (ι : ℕ → ℕ) (hι : StrictMono ι) (Q : ProbabilityMeasure SmoothLocal)
    (hQ : Tendsto (fun n => P (ι n)) atTop (𝓝 Q)) :
    Q = finiteTiltLineLaw t θ := by
  obtain ⟨a₀', a₂', ha₀, ha₂, hsc'⟩ := tilted_reference_t t θ
  have hσ : 1 < sigmaStar t.p := (sigmaStar_bounds t.p_gt_two).1
  obtain ⟨additional, F, ⟨A⟩⟩ := NlsGge.Thermodynamic.ST02Conditional.exists_admissible_exteriorFamily hσ
  obtain ⟨G, K, hK, Kc, hKc, hspec⟩ := parameter_continuous_specification t F A
  have hPcls := NlsGge.Spatial.MX03Support.canonical_mem_class t.p t.b t.p_gt_two t.b_pos
    (finiteTiltCoefficients t θ) (finiteTiltCoefficients_admissible t θ) a₀' a₂' ha₀ ha₂ hsc' F A
  have hPc : InSpecificationEnergyClass t.p_gt_two t.b_pos hsc' F A
      (finiteTiltLineLaw t θ : Measure SmoothLocal) := hPcls.1
  -- local Gaussian AC of `Q` at the tilted reference, through `P` (D-P14-1)
  have hAC : LocallyGaussianAC t.p t.b t.p_gt_two t.b_pos
      (physicalCorrection (finiteTiltCoefficients t θ) a₀' a₂') hsc' (Q : Measure SmoothLocal) := by
    intro U hU
    have h1 := (c2_setwise t θs θ hθ P hP ι hι Q hQ U hU).2.1
    have h2 := gaussRef_ac_lineLaw t θ U hU
    have h3 := (hPcls.2 U hU).1
    exact (h1.trans h2).trans h3
  -- the exterior identities of `Q` with the class kernels
  have hId : ∀ k : ℕ, ExteriorIdentity (Q : Measure SmoothLocal) (F.choice k)
      (physicalCollarKernel t.p_gt_two t.b_pos hsc' (F.choice k).region (A.cutoff k) (A.cell k)) := by
    intro k
    haveI := hK k
    obtain ⟨hGm, hGfull, -, hcont, h4, h5⟩ := hspec k
    have hQK := c3_identity t θs θ hθ P hP ι hι Q hQ (F.choice k) (G k) hGm hGfull (K k) hcont
      (fun θ' => (h4 θ').1)
      (by
        obtain ⟨L₀, hL₀⟩ := h5
        exact ⟨L₀, fun θ' L hL hLL o ho => (hL₀ θ' L hL hLL o ho).1⟩)
    set Kθ := (K k).comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id) with hKθ
    set Kp := physicalCollarKernel t.p_gt_two t.b_pos hsc' (F.choice k).region (A.cutoff k) (A.cell k) with hKp
    have hPK : ExteriorIdentity (finiteTiltLineLaw t θ : Measure SmoothLocal) (F.choice k) Kθ := (h4 θ).1
    have hPp : ExteriorIdentity (finiteTiltLineLaw t θ : Measure SmoothLocal) (F.choice k) Kp := hPc.2.2.1 k
    have hae := kernel_ae_of_identities (finiteTiltLineLaw t θ : Measure SmoothLocal) (F.choice k) Kθ Kp hPK hPp
    -- `Q`'s collar marginal is `≪` that of `P`
    have hUb : Bornology.IsBounded ((F.choice k).region.collarPatch : Set ℝ) :=
      (SP05M2.isBounded_padded (F.choice k).region).subset
        (show ((F.choice k).region.collarPatch : Set ℝ) ⊆ (F.choice k).region.paddedPatch from
          (F.choice k).region.collars_subset_padded)
    have hQP : (Q : Measure SmoothLocal).map (restrictCollar (F.choice k)) ≪
        (finiteTiltLineLaw t θ : Measure SmoothLocal).map (restrictCollar (F.choice k)) :=
      ((c2_setwise t θs θ hθ P hP ι hι Q hQ _ hUb).2.1).trans (gaussRef_ac_lineLaw t θ _ hUb)
    have hrCb : Measurable (restrictCollar (F.choice k)) :=
      smooth_structure_maps_measurable.1 (le_top : (F.choice k).region.collarPatch ≤ ⊤)
    have haeQ : ∀ᵐ u ∂(Q : Measure SmoothLocal), Kθ (restrictCollar (F.choice k) u) =
        Kp (restrictCollar (F.choice k) u) := ae_of_ae_map hrCb.aemeasurable (hQP.ae_le hae)
    intro f hf hfb g hg hgb
    rw [hQK f hf hfb g hg hgb]
    refine integral_congr_ae ?_
    filter_upwards [haeQ] with u hu
    rw [hu]
  have hQc : InSpecificationEnergyClass t.p_gt_two t.b_pos hsc' F A (Q : Measure SmoothLocal) :=
    ⟨inferInstance, hAC, hId, c4_cell t θs θ hθ P hP ι hι Q hQ⟩
  exact Subtype.ext (NlsGge.Specification.SP02Grand.sp02_unconditional t.p_gt_two t.b_pos
    (finiteTiltCoefficients t θ) (finiteTiltCoefficients_admissible t θ) ha₀ ha₂ hsc' F A _ _ hQc hPc)

end NlsGge.Pressure.PR09Concrete

end

end P9WrapP14pr09_c45

-- ===== P14: p14-pr09/parts/pr09_c67.lean.txt (sha256 3cb3b6ae714bbc6d3eb224fbc9ec93dee4981c4bbcf96770d0884dff8e8dbfde) =====
section P9WrapP14pr09_c67
/-!
* `c6_weak` (source 06:285-287): full-sequence weak convergence by the subsequence criterion (C1 + C5).
* `prelimit_identity`, `marg_disint`: the prelimit conditional identity at `θ_n` (PR-08 (4), or PR-08 (5) for
  `L ≥ max L₀ (2R)`) with the constant exterior test, and the resulting disintegration of the target marginal.
* `measurable_TV2`: Borel TV integrand for two kernels (the countable-algebra argument of MX-03's
  `measurable_probabilityTV`, PB-01/PB-21 remark of the source, with both measures varying).
* `c7_fixed` (source 06:297-322 at one fixed `A_m`): the bootstrap inequality (eq:pressure-local-tv-bootstrap) with
  `K^I_{n,m}` and the restricted class kernel `K^I_m`; first integral → 0 (PB-17, PR-08 (3), G3, G4, PR-07 (5) on the tail);
  second integral → its `P`-version (setwise convergence of the collar marginals, C2 at `ι = id`).
* `c7_tv` (source 06:324-339): MX-03 (1) with `version_eq_class_kernel` (G3 for MX-03, R42 note), collar-first double
  limit; then `U ⊆ I` by `probabilityTV_map_le`. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure.PR09Concrete

open MeasureTheory ProbabilityTheory Filter Topology Set
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3
open scoped ENNReal NNReal

/-- **C6, clause (1) as convergence in `ProbabilityMeasure`.** -/
theorem c6_weak (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n)) :
    Tendsto P atTop (𝓝 (finiteTiltLineLaw t θ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, hφns⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, hψ, Q, hQ⟩ := c1_subseq t θs θ hθ P hP (ns ∘ φ) hφns
  have hid : Q = finiteTiltLineLaw t θ :=
    c5_identify t θs θ hθ P hP (fun n => (ns ∘ φ) (ψ n)) (hφns.comp hψ) Q hQ
  refine ⟨φ ∘ ψ, ?_⟩
  rw [← hid]
  exact hQ

theorem tv_congr_left {α : Type*} [MeasurableSpace α] {μ μ' ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] (h : μ = μ') :
    NlsGge.Probability.probabilityTV μ ν = NlsGge.Probability.probabilityTV μ' ν := by
  subst h
  rfl

theorem tv_congr_right {α : Type*} [MeasurableSpace α] {μ ν ν' : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (h : ν = ν') :
    NlsGge.Probability.probabilityTV μ ν = NlsGge.Probability.probabilityTV μ ν' := by
  subst h
  rfl

theorem measurable_TV2 {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E] [StandardBorelSpace E]
    (μ ν : Y → Measure E) [∀ y, IsProbabilityMeasure (μ y)] [∀ y, IsProbabilityMeasure (ν y)]
    (hμ : ∀ s : Set E, MeasurableSet s → Measurable fun y => μ y s)
    (hν : ∀ s : Set E, MeasurableSet s → Measurable fun y => ν y s) :
    Measurable fun y => NlsGge.Probability.probabilityTV (μ y) (ν y) := by
  obtain ⟨𝒜, h𝒜c, h𝒜, hgen⟩ := NlsGge.Probability.exists_countable_generating_algebra (E := E)
  haveI : Countable 𝒜 := h𝒜c.to_subtype
  have heq : (fun y => NlsGge.Probability.probabilityTV (μ y) (ν y)) =
      fun y => ⨆ j : 𝒜, |(μ y).real j.1 - (ν y).real j.1| := by
    funext y
    exact NlsGge.Probability.probabilityTV_eq_ciSup_algebra h𝒜c h𝒜 hgen (μ y) (ν y)
  rw [heq]
  refine Measurable.iSup fun j => ?_
  have hj : MeasurableSet j.1 := NlsGge.Probability.measurableSet_of_mem_algebra hgen j.2
  have hm1 : Measurable fun y => (μ y).real j.1 := by
    simp only [measureReal_def]
    exact (hμ j.1 hj).ennreal_toReal
  have hm2 : Measurable fun y => (ν y).real j.1 := by
    simp only [measureReal_def]
    exact (hν j.1 hj).ennreal_toReal
  exact (hm1.sub hm2).abs

/-- the prelimit identity at `θ_n` with the constant exterior test (PR-08 (4) / PR-08 (5)) -/
theorem prelimit_identity (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (c : ExteriorChoice)
    (K : Kernel ((Fin t.d → ℝ) × SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch))
    [IsMarkovKernel K]
    (hline : ∀ θ' : Fin t.d → ℝ, ExteriorIdentity (finiteTiltLineLaw t θ' : Measure SmoothLocal) c
      (K.comap (fun x => (θ', x)) (measurable_const.prodMk measurable_id)))
    (hcirc : ∃ L₀ : ℝ, ∀ θ' : Fin t.d → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      ∀ f : SmoothField c.region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
        ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma c L o] g →
          (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
          ∫ u, g u * f (restrictInterior c u.val) ∂(finiteTiltLaw' t θ' L hL) =
            ∫ u, g u * (∫ v, f v ∂(K (θ', restrictCollar c u.val))) ∂(finiteTiltLaw' t θ' L hL)) :
    ∀ᶠ n in atTop, ∀ f : SmoothField c.region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∫ u, f (restrictInterior c u) ∂(P n : Measure SmoothLocal) =
        ∫ u, (∫ v, f v ∂(K (θs n, restrictCollar c u))) ∂(P n : Measure SmoothLocal) := by
  have hrI : Measurable (restrictInterior c) :=
    smooth_structure_maps_measurable.1 (le_top : c.region.interiorPatch ≤ ⊤)
  have hrC : Measurable (restrictCollar c) :=
    smooth_structure_maps_measurable.1 (le_top : c.region.collarPatch ≤ ⊤)
  rcases hP with hPl | ⟨L, hL, hLt, hPp⟩
  · refine Eventually.of_forall fun n f hf hfb => ?_
    have h := hline (θs n) f hf hfb (fun _ => (1 : ℝ)) measurable_const ⟨1, fun _ => by simp⟩
    rw [hPl n]
    simpa only [one_mul, Kernel.comap_apply] using h
  · obtain ⟨R0, hR0⟩ := (isBounded_iff_forall_norm_le).1 (SP05M2.isBounded_padded c.region)
    obtain ⟨L₀, hL₀⟩ := hcirc
    filter_upwards [hLt.eventually_ge_atTop (max L₀ (2 * (|R0| + 1)))] with n hn f hf hfb
    have hn0 : L₀ ≤ L n := le_trans (le_max_left _ _) hn
    have hn1 : 2 * (|R0| + 1) ≤ L n := le_trans (le_max_right _ _) hn
    have hpad : (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo (-(|R0| + 1)) (-(|R0| + 1) + L n) := fun y hy => by
      have h1 := hR0 y hy
      rw [Real.norm_eq_abs] at h1
      have h2 := abs_le.1 (h1.trans (le_abs_self R0))
      constructor <;> linarith [h2.1, h2.2]
    have h := hL₀ (θs n) (L n) (hL n) hn0 (-(|R0| + 1)) hpad f hf hfb (fun _ => (1 : ℝ)) measurable_const
      ⟨1, fun _ => by simp⟩
    have hνeq : (P n : Measure SmoothLocal) =
        (finiteTiltLaw' t (θs n) (L n) (hL n)).map (fun u : SmoothPeriodic (L n) => u.val) := by
      rw [hPp n]
      rfl
    have hKf : Measurable (fun w => ∫ v, f v ∂(K w)) := (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
    have hval : Measurable (fun u : SmoothPeriodic (L n) => u.val) := measurable_subtype_coe
    have hm1 : Measurable (fun u : SmoothLocal => f (restrictInterior c u)) := hf.comp hrI
    have hm2 : Measurable (fun u : SmoothLocal => ∫ v, f v ∂(K (θs n, restrictCollar c u))) :=
      hKf.comp (measurable_const.prodMk hrC)
    rw [hνeq, integral_map hval.aemeasurable hm1.aestronglyMeasurable,
      integral_map hval.aemeasurable hm2.aestronglyMeasurable]
    simpa only [one_mul] using h

/-- the target marginal disintegrates through the restricted kernel -/
theorem marg_disint (μ : Measure SmoothLocal) [IsProbabilityMeasure μ] (c : ExteriorChoice)
    (κ : Kernel (SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch)) [IsMarkovKernel κ]
    (hid : ∀ f : SmoothField c.region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∫ u, f (restrictInterior c u) ∂μ = ∫ u, (∫ v, f v ∂(κ (restrictCollar c u))) ∂μ)
    (I : TopologicalSpace.Opens ℝ) (hIn : I ≤ c.region.interiorPatch) (D : Set (SmoothField I))
    (hD : MeasurableSet D) :
    μ.map (SmoothField.restrict (le_top : I ≤ ⊤)) D =
      ∫⁻ x, (Kernel.map κ (SmoothField.restrict hIn)) x D ∂(μ.map (restrictCollar c)) := by
  have hr : Measurable (SmoothField.restrict hIn) := (SmoothField.continuous_restrict hIn).measurable
  have hrT : Measurable (SmoothField.restrict (le_top : I ≤ ⊤) : SmoothLocal → SmoothField I) :=
    (SmoothField.continuous_restrict _).measurable
  have hrC : Measurable (restrictCollar c) :=
    smooth_structure_maps_measurable.1 (le_top : c.region.collarPatch ≤ ⊤)
  have hD' : MeasurableSet (SmoothField.restrict hIn ⁻¹' D) := hr hD
  rw [Measure.map_apply hrT hD, lintegral_map (Kernel.measurable_coe _ hD) hrC]
  simp only [Kernel.map_apply _ hr, Measure.map_apply hr hD]
  have h := hid ((SmoothField.restrict hIn ⁻¹' D).indicator 1) (measurable_one.indicator hD') ⟨1, fun v => by
    by_cases hv : v ∈ SmoothField.restrict hIn ⁻¹' D
    · rw [Set.indicator_of_mem hv]; simp
    · rw [Set.indicator_of_notMem hv]; simp⟩
  have hcomp : ∀ u, SmoothField.restrict hIn (restrictInterior c u) = SmoothField.restrict (le_top : I ≤ ⊤) u :=
    fun u => NlsGge.SP03.T27.restrict_restrict _ hIn u
  have lhs : (fun u => (SmoothField.restrict hIn ⁻¹' D).indicator (1 : SmoothField c.region.interiorPatch → ℝ)
      (restrictInterior c u)) = (SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' D).indicator 1 := by
    funext u
    have e : (restrictInterior c u ∈ SmoothField.restrict hIn ⁻¹' D) ↔
        (u ∈ SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' D) := by
      rw [Set.mem_preimage, Set.mem_preimage, hcomp]
    by_cases h : u ∈ SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' D
    · simp only [Set.indicator_of_mem (e.2 h), Set.indicator_of_mem h, Pi.one_apply]
    · simp only [Set.indicator_of_notMem (fun h' => h (e.1 h')), Set.indicator_of_notMem h]
  have rhs : (fun u => ∫ v, (SmoothField.restrict hIn ⁻¹' D).indicator (1 : SmoothField c.region.interiorPatch → ℝ) v
      ∂(κ (restrictCollar c u))) = fun u => (κ (restrictCollar c u) (SmoothField.restrict hIn ⁻¹' D)).toReal := by
    funext u
    rw [integral_indicator_one hD', measureReal_def]
  rw [lhs, rhs, integral_indicator_one (hrT hD)] at h
  have hm : Measurable fun u => κ (restrictCollar c u) (SmoothField.restrict hIn ⁻¹' D) :=
    (Kernel.measurable_coe κ hD').comp hrC
  have hfin : ∫⁻ u, κ (restrictCollar c u) (SmoothField.restrict hIn ⁻¹' D) ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _u, (1 : ℝ≥0∞) ∂μ) (by simp) (lintegral_mono fun u => prob_le_one)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def, h,
    integral_toReal hm.aemeasurable (Eventually.of_forall fun u => measure_lt_top _ _),
    ENNReal.ofReal_toReal hfin]

/-- **C7 at one fixed conditioning entry.** -/
theorem c7_fixed (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (hweak : Tendsto P atTop (𝓝 (finiteTiltLineLaw t θ)))
    (c : ExteriorChoice) (Kp : Kernel (SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch))
    [IsMarkovKernel Kp] (hPp : ExteriorIdentity (finiteTiltLineLaw t θ : Measure SmoothLocal) c Kp)
    (G : Set (SmoothField c.region.collarPatch)) (hGm : MeasurableSet G)
    (hGfull : ∀ Q' : Measure SmoothLocal, SP01R4.CommonLocalGaussianClass t.p_gt_two t.b_pos t.reference_convex Q' →
      Q' (restrictCollar c ⁻¹' Gᶜ) = 0)
    (K : Kernel ((Fin t.d → ℝ) × SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch))
    [IsMarkovKernel K]
    (hcont : ∀ x ∈ G, ∀ θ' : Fin t.d → ℝ,
      Tendsto (fun θ'' => NlsGge.Probability.probabilityTV (K (θ'', x)) (K (θ', x))) (𝓝 θ') (𝓝 0))
    (hline : ∀ θ' : Fin t.d → ℝ, ExteriorIdentity (finiteTiltLineLaw t θ' : Measure SmoothLocal) c
      (K.comap (fun x => (θ', x)) (measurable_const.prodMk measurable_id)))
    (hcirc : ∃ L₀ : ℝ, ∀ θ' : Fin t.d → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      ∀ f : SmoothField c.region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
        ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma c L o] g →
          (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
          ∫ u, g u * f (restrictInterior c u.val) ∂(finiteTiltLaw' t θ' L hL) =
            ∫ u, g u * (∫ v, f v ∂(K (θ', restrictCollar c u.val))) ∂(finiteTiltLaw' t θ' L hL))
    (I : TopologicalSpace.Opens ℝ) (hIn : I ≤ c.region.interiorPatch)
    (hdn : Measurable (fun x : SmoothField c.region.collarPatch => NlsGge.Probability.probabilityTV
      ((Kp x).map (SmoothField.restrict hIn))
      ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤))))) :
    (∀ᶠ n in atTop, NlsGge.Probability.probabilityTV
        ((P n : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))
        ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤))) ≤
      (∫ x, NlsGge.Probability.probabilityTV ((K (θs n, x)).map (SmoothField.restrict hIn))
          ((Kp x).map (SmoothField.restrict hIn)) ∂((P n : Measure SmoothLocal).map (restrictCollar c))) +
        ∫ x, NlsGge.Probability.probabilityTV ((Kp x).map (SmoothField.restrict hIn))
          ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))
          ∂((P n : Measure SmoothLocal).map (restrictCollar c))) ∧
    Tendsto (fun n => ∫ x, NlsGge.Probability.probabilityTV ((K (θs n, x)).map (SmoothField.restrict hIn))
          ((Kp x).map (SmoothField.restrict hIn)) ∂((P n : Measure SmoothLocal).map (restrictCollar c)))
      atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, NlsGge.Probability.probabilityTV ((Kp x).map (SmoothField.restrict hIn))
          ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))
          ∂((P n : Measure SmoothLocal).map (restrictCollar c))) atTop
      (𝓝 (∫ x, NlsGge.Probability.probabilityTV ((Kp x).map (SmoothField.restrict hIn))
          ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))
          ∂((finiteTiltLineLaw t θ : Measure SmoothLocal).map (restrictCollar c)))) := by
  have hr : Measurable (SmoothField.restrict hIn) := (SmoothField.continuous_restrict hIn).measurable
  have hrC : Measurable (restrictCollar c) :=
    smooth_structure_maps_measurable.1 (le_top : c.region.collarPatch ≤ ⊤)
  haveI : StandardBorelSpace (SmoothField I) := SP02Cond.standardBorelSmoothField I
  haveI : IsMarkovKernel (Kernel.map Kp (SmoothField.restrict hIn)) := Kernel.IsMarkovKernel.map Kp hr
  have hUb : Bornology.IsBounded (c.region.collarPatch : Set ℝ) :=
    (SP05M2.isBounded_padded c.region).subset (show (c.region.collarPatch : Set ℝ) ⊆ c.region.paddedPatch from
      c.region.collars_subset_padded)
  -- measurability of the kernel evaluations after restriction
  have hKev : ∀ θ' : Fin t.d → ℝ, ∀ s : Set (SmoothField I), MeasurableSet s →
      Measurable fun x => (K (θ', x)).map (SmoothField.restrict hIn) s := fun θ' s hs => by
    simp only [Measure.map_apply hr hs]
    exact (Kernel.measurable_coe K (hr hs)).comp (measurable_const.prodMk measurable_id)
  have hKpev : ∀ s : Set (SmoothField I), MeasurableSet s →
      Measurable fun x => (Kp x).map (SmoothField.restrict hIn) s := fun s hs => by
    simp only [Measure.map_apply hr hs]
    exact Kernel.measurable_coe Kp (hr hs)
  have hTV1m : ∀ θ' : Fin t.d → ℝ, Measurable fun x => NlsGge.Probability.probabilityTV
      ((K (θ', x)).map (SmoothField.restrict hIn)) ((Kp x).map (SmoothField.restrict hIn)) := fun θ' =>
    measurable_TV2 (fun x => (K (θ', x)).map (SmoothField.restrict hIn))
      (fun x => (Kp x).map (SmoothField.restrict hIn)) (hKev θ') hKpev
  refine ⟨?_, ?_, ?_⟩
  · -- the bootstrap inequality
    filter_upwards [prelimit_identity t θs P hP c K hline hcirc] with n hn
    set Kn := K.comap (fun x => (θs n, x)) (measurable_const.prodMk measurable_id) with hKn
    haveI : IsMarkovKernel (Kernel.map Kn (SmoothField.restrict hIn)) := Kernel.IsMarkovKernel.map Kn hr
    have hdis := marg_disint (P n : Measure SmoothLocal) c Kn (fun f hf hfb => hn f hf hfb) I hIn
    have hb := NlsGge.Pressure.PR09Generic.probabilityTV_le_bootstrap (P n : Measure SmoothLocal)
      (rC := restrictCollar c) (rT := SmoothField.restrict (le_top : I ≤ ⊤))
      (Kernel.map Kn (SmoothField.restrict hIn)) (Kernel.map Kp (SmoothField.restrict hIn))
      ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤))) hdis
      (by simpa only [Kernel.map_apply _ hr, hKn, Kernel.comap_apply] using hTV1m (θs n))
      (by simpa only [Kernel.map_apply _ hr] using hdn)
    simpa only [Kernel.map_apply _ hr, hKn, Kernel.comap_apply] using hb
  · -- the first integral tends to zero
    set Kc : Set (Fin t.d → ℝ) := insert θ (Set.range θs) with hKdef
    have hK : IsCompact Kc := hθ.isCompact_insert_range
    have hθK : ∀ n, θs n ∈ Kc := fun n => Set.mem_insert_of_mem _ ⟨n, rfl⟩
    obtain ⟨md, L₀, hmd, h⟩ := (compact_parameter_static_bounds t Kc hK).2.2.2.2 c.region.collarPatch hUb
    obtain ⟨N, hN⟩ := eventually_laws t θs L₀ P hP
    haveI hΓ := gaussRef_isProb t c.region.collarPatch
    set Γ := LocalGaussianReference t.p t.b t.p_gt_two t.b_pos t.referenceCoefficients
      t.reference_convex c.region.collarPatch (canonicalPatchPeriod c.region.collarPatch)
      (canonicalPatchPeriod_pos c.region.collarPatch) with hΓdef
    set g : ℕ → SmoothField c.region.collarPatch → ℝ := fun n x => NlsGge.Probability.probabilityTV
      ((K (θs (n + N), x)).map (SmoothField.restrict hIn)) ((Kp x).map (SmoothField.restrict hIn)) with hgdef
    set π : ℕ → Measure (SmoothField c.region.collarPatch) := fun n =>
      (patchMarginal (P (n + N)) c.region.collarPatch : Measure (SmoothField c.region.collarPatch)) with hπdef
    haveI : ∀ n, IsProbabilityMeasure (π n) := fun n => by simp only [hπdef]; infer_instance
    have hdom : ∀ n (D : Set (SmoothField c.region.collarPatch)), MeasurableSet D →
        (π n D).toReal ≤ md (Γ D).toReal := by
      intro n D hD
      have hk : N ≤ n + N := Nat.le_add_left N n
      have hm : (π n).real D ≤ md (Γ.real D) := by
        rcases hN _ hk with hl | ⟨L, hL, hLL, hl⟩
        · have hm := (h _ (hθK (n + N))).2
          simp only [hπdef, hl]
          exact (hm.2 () D hD).1
        · have hm := (h _ (hθK (n + N))).1 L hL ((le_max_left _ _).trans hLL)
          simp only [hπdef, hl]
          exact (hm.2 () D hD).1
      simpa only [measureReal_def] using hm
    have hgb : ∀ n x, ‖g n x‖ ≤ 1 := fun n x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (NlsGge.Probability.probabilityTV_nonneg _ _)]
      exact NlsGge.Probability.probabilityTV_le_one _ _
    have hΓG : Γ Gᶜ = 0 := gaussianRef_compl_good t c.region.collarPatch hUb G hGm (fun Q' hQ' => hGfull Q' hQ')
    have hGae : ∀ᵐ x ∂Γ, x ∈ G := by
      rw [ae_iff]
      exact hΓG
    have hae := kernel_ae_of_identities (finiteTiltLineLaw t θ : Measure SmoothLocal) c
      (K.comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id)) Kp (hline θ) hPp
    have haeΓ : ∀ᵐ x ∂Γ, (K.comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id)) x = Kp x :=
      (gaussRef_ac_lineLaw t θ c.region.collarPatch hUb).ae_le hae
    have hθN : Tendsto (fun n => θs (n + N)) atTop (𝓝 θ) := hθ.comp (tendsto_add_atTop_nat N)
    have hlim : ∀ᵐ x ∂Γ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
      filter_upwards [hGae, haeΓ] with x hx hx2
      have hx2' : K (θ, x) = Kp x := by simpa only [Kernel.comap_apply] using hx2
      have hTV : Tendsto (fun n => NlsGge.Probability.probabilityTV (K (θs (n + N), x)) (K (θ, x))) atTop
          (𝓝 0) := (hcont x hx θ).comp hθN
      refine squeeze_zero (fun n => NlsGge.Probability.probabilityTV_nonneg _ _) (fun n => ?_) hTV
      have e : (Kp x).map (SmoothField.restrict hIn) = (K (θ, x)).map (SmoothField.restrict hIn) := by
        rw [hx2']
      simp only [hgdef]
      rw [tv_congr_right e]
      exact NlsGge.Pressure.PR09Generic.probabilityTV_map_le _ _ hr
    have hPB := (NlsGge.Probability.bounded_varying_tests Γ π md hmd.mono hmd.mem (modulus_tendsto_Icc hmd)
      hdom ℝ g 1 (fun n => hTV1m (θs (n + N))) hgb hlim).2
    refine (tendsto_add_atTop_iff_nat N).1 (hPB.congr fun n => ?_)
    have hm : π n = (P (n + N) : Measure SmoothLocal).map (restrictCollar c) := rfl
    rw [hm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hgdef]
    exact Real.norm_of_nonneg (NlsGge.Probability.probabilityTV_nonneg _ _)
  · -- the second integral converges to its `P`-version (setwise convergence of the collar marginals)
    have hset := (c2_setwise t θs θ hθ P hP id strictMono_id (finiteTiltLineLaw t θ) hweak
      c.region.collarPatch hUb).1
    exact NlsGge.Pressure.PR09Generic.tendsto_integral_of_setwise
      (fun n => (patchMarginal (P (id n)) c.region.collarPatch : Measure (SmoothField c.region.collarPatch)))
      (patchMarginal (finiteTiltLineLaw t θ) c.region.collarPatch : Measure (SmoothField c.region.collarPatch))
      hset _ hdn 1 (fun x => by
        rw [abs_of_nonneg (NlsGge.Probability.probabilityTV_nonneg _ _)]
        exact NlsGge.Probability.probabilityTV_le_one _ _)

/-- **C7.** Local total-variation convergence on every bounded patch. -/
theorem c7_tv (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (hweak : Tendsto P atTop (𝓝 (finiteTiltLineLaw t θ)))
    (U : TopologicalSpace.Opens ℝ) (hU : Bornology.IsBounded (U : Set ℝ)) :
    Tendsto (fun n => NlsGge.Probability.probabilityTV (patchMarginal (P n) U : Measure (SmoothField U))
      (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).1 hU
  set R' : ℝ := max r 1 with hR'def
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-R') R', isOpen_Ioo⟩ with hIdef
  have hUI : U ≤ I := fun y hy => by
    have h1 := hr hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1
    have h2 := abs_lt.1 h1
    show -R' < y ∧ y < R'
    exact ⟨by linarith [le_max_left r 1, h2.1], by linarith [le_max_left r 1, h2.2]⟩
  suffices hI : Tendsto (fun n => NlsGge.Probability.probabilityTV
      ((P n : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))
      ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))) atTop (𝓝 0) by
    refine squeeze_zero (fun n => NlsGge.Probability.probabilityTV_nonneg _ _) (fun n => ?_) hI
    have hrU : Measurable (SmoothField.restrict hUI) := (SmoothField.continuous_restrict hUI).measurable
    have e : ∀ ν : ProbabilityMeasure SmoothLocal, (patchMarginal ν U : Measure (SmoothField U)) =
        ((ν : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤))).map (SmoothField.restrict hUI) :=
      fun ν => by
        show (ν : Measure SmoothLocal).map (SmoothField.restrict (le_top : U ≤ ⊤)) = _
        rw [Measure.map_map hrU (SmoothField.continuous_restrict _).measurable]
        congr 1
        funext u
        exact (NlsGge.SP03.T27.restrict_restrict _ hUI u).symm
    rw [tv_congr_left (e (P n)), tv_congr_right (e (finiteTiltLineLaw t θ))]
    exact NlsGge.Pressure.PR09Generic.probabilityTV_map_le _ _ hrU
  -- the data
  obtain ⟨a₀', a₂', ha₀, ha₂, hsc'⟩ := tilted_reference_t t θ
  have hσ : 1 < sigmaStar t.p := (sigmaStar_bounds t.p_gt_two).1
  obtain ⟨additional, F, ⟨A⟩⟩ := NlsGge.Thermodynamic.ST02Conditional.exists_admissible_exteriorFamily hσ
  obtain ⟨G, K, hK, Kc, hKc, hspec⟩ := parameter_continuous_specification t F A
  choose k hk using F.contains_exhaustion
  have hPcls := NlsGge.Spatial.MX03Support.canonical_mem_class t.p t.b t.p_gt_two t.b_pos
    (finiteTiltCoefficients t θ) (finiteTiltCoefficients_admissible t θ) a₀' a₂' ha₀ ha₂ hsc' F A
  have hPc : InSpecificationEnergyClass t.p_gt_two t.b_pos hsc' F A
      (finiteTiltLineLaw t θ : Measure SmoothLocal) := hPcls.1
  have hMX := NlsGge.Spatial.canonical_random_boundary_independence t.p t.b t.p_gt_two t.b_pos
    (finiteTiltCoefficients t θ) (finiteTiltCoefficients_admissible t θ) a₀' a₂' ha₀ ha₂ hsc' F A k hk
    (-R') R' (by linarith)
  dsimp only at hMX
  obtain ⟨⟨κ, hκm, hκv, hκTVm, -, hκlim⟩, hdn, -⟩ := hMX
  -- the windows `A_m` with `m ≥ M0` contain `I`
  set M0 : ℕ := ⌈R'⌉₊ with hM0
  have hIn : ∀ m : ℕ, I ≤ (F.choice (k (m + M0))).region.interiorPatch := fun m y hy => by
    show y ∈ (F.choice (k (m + M0))).region.interior
    rw [(hk (m + M0)).1, Set.mem_Ioo]
    have h1 : R' ≤ (M0 : ℝ) := Nat.le_ceil R'
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hy' : -R' < y ∧ y < R' := hy
    push_cast
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  have hrC : ∀ j : ℕ, Measurable (restrictCollar (F.choice j)) := fun j =>
    smooth_structure_maps_measurable.1 (le_top : (F.choice j).region.collarPatch ≤ ⊤)
  haveI : ∀ j, IsMarkovKernel (K j) := hK
  have hfix := fun m : ℕ => c7_fixed t θs θ hθ P hP hweak (F.choice (k (m + M0)))
    (physicalCollarKernel t.p_gt_two t.b_pos hsc' (F.choice (k (m + M0))).region (A.cutoff (k (m + M0)))
      (A.cell (k (m + M0)))) (hPc.2.2.1 (k (m + M0))) (G (k (m + M0))) (hspec (k (m + M0))).1
    (hspec (k (m + M0))).2.1 (K (k (m + M0))) (hspec (k (m + M0))).2.2.2.1
    (fun θ' => ((hspec (k (m + M0))).2.2.2.2.1 θ').1)
    (Exists.imp (fun L₀ hL₀ θ' L hL hLL o ho => (hL₀ θ' L hL hLL o ho).1) (hspec (k (m + M0))).2.2.2.2.2)
    I (hIn m) (hdn (m + M0) (hIn m))
  -- the `P`-version of the second integral tends to zero (MX-03 (1) and `version_eq_class_kernel`)
  have hb : Tendsto (fun m => ∫ x, NlsGge.Probability.probabilityTV
      ((physicalCollarKernel t.p_gt_two t.b_pos hsc' (F.choice (k (m + M0))).region (A.cutoff (k (m + M0)))
        (A.cell (k (m + M0))) x).map (SmoothField.restrict (hIn m)))
      ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))
      ∂((finiteTiltLineLaw t θ : Measure SmoothLocal).map (restrictCollar (F.choice (k (m + M0)))))) atTop
      (𝓝 0) := by
    have hint : ∀ n : ℕ, ∫ u, NlsGge.Probability.probabilityTV (κ n u : Measure (SmoothField I))
        ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))
        ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) =
        (∫⁻ u, ENNReal.ofReal (NlsGge.Probability.probabilityTV (κ n u : Measure (SmoothField I))
          ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤))))
          ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)).toReal := fun n =>
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun u => NlsGge.Probability.probabilityTV_nonneg _ _)
        ((hκTVm n).mono (exteriorSigma_le_borel _) le_rfl).aestronglyMeasurable
    have hlimR : Tendsto (fun n => ∫ u, NlsGge.Probability.probabilityTV (κ n u : Measure (SmoothField I))
        ((finiteTiltLineLaw t θ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)))
        ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)) atTop (𝓝 0) := by
      have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hκlim
      rw [ENNReal.toReal_zero] at h0
      simp only [hint]
      exact h0
    refine ((tendsto_add_atTop_iff_nat M0).2 hlimR).congr fun m => ?_
    have hκm' : ∀ B : Set (SmoothField I), MeasurableSet B →
        Measurable[exteriorSigma (F.choice (k (m + M0))).region.interior]
          (fun u => (κ (m + M0) u : Measure (SmoothField I)) B) := by
      rw [(hk (m + M0)).1]
      exact hκm (m + M0)
    have hκv' : ∀ B : Set (SmoothField I), MeasurableSet B →
        ∀ E : Set SmoothLocal, MeasurableSet[exteriorSigma (F.choice (k (m + M0))).region.interior] E →
          (finiteTiltLineLaw t θ : Measure SmoothLocal) (E ∩ SmoothField.restrict (le_top : I ≤ ⊤) ⁻¹' B) =
            ∫⁻ u in E, (κ (m + M0) u : Measure (SmoothField I)) B ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) := by
      rw [(hk (m + M0)).1]
      exact hκv (m + M0)
    have hver := NlsGge.Spatial.MX03Support.version_eq_class_kernel t.p_gt_two t.b_pos hsc' F A
      (finiteTiltLineLaw t θ : Measure SmoothLocal) (k (m + M0)) (hPc.2.2.1 (k (m + M0))) I (hIn m)
      (κ (m + M0)) hκm' hκv'
    rw [integral_map (hrC _).aemeasurable ?_]
    swap
    · exact (hdn (m + M0) (hIn m)).aestronglyMeasurable
    refine integral_congr_ae ?_
    filter_upwards [hver] with u hu
    exact tv_congr_left hu
  refine NlsGge.Pressure.PR09Generic.tendsto_zero_of_collar_first _
    (fun n => NlsGge.Probability.probabilityTV_nonneg _ _) _ _ _ (fun m => (hfix m).1) (fun m => (hfix m).2.1)
    (fun m => (hfix m).2.2) hb

/-- **C6, clause (3)** (source 06:291-295): integrability at every `n` (Lemma M for the periodic laws at any period,
PR-07 (2) at `K = {θ_n}` for the line laws), and convergence by `tendsto_integral_of_moment` with the common `q = 2`
moment of PR-07 (2) on the tail `L ≥ 1`. -/
theorem c6_poly (t : FiniteTiltParameters) (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ)
    (hθ : Tendsto θs atTop (𝓝 θ)) (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n))
    (hweak : Tendsto P atTop (𝓝 (finiteTiltLineLaw t θ))) (O : LocalPolynomialObservable) :
    (∀ n, Integrable O.eval (P n : Measure SmoothLocal)) ∧
      Integrable O.eval (finiteTiltLineLaw t θ : Measure SmoothLocal) ∧
      Tendsto (fun n => ∫ u, O.eval u ∂(P n : Measure SmoothLocal)) atTop
        (𝓝 (∫ u, O.eval u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal))) := by
  set Kc : Set (Fin t.d → ℝ) := insert θ (Set.range θs) with hKdef
  have hK : IsCompact Kc := hθ.isCompact_insert_range
  have hθK : ∀ n, θs n ∈ Kc := fun n => Set.mem_insert_of_mem _ ⟨n, rfl⟩
  obtain ⟨C, hCtop, hC⟩ := (compact_parameter_static_bounds t Kc hK).2.1 O 2 two_pos
  obtain ⟨N, hN⟩ := eventually_laws t θs 1 P hP
  have hbn : ∀ n, ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂(P (n + N) : Measure SmoothLocal) ≤ C := fun n => by
    rcases hN (n + N) (Nat.le_add_left N n) with hl | ⟨L, hL, hL1, hl⟩
    · rw [hl]
      exact (hC _ (hθK _)).2
    · rw [hl]
      exact (hC _ (hθK _)).1 L hL ((le_max_right _ _).trans hL1)
  have hb : ∫⁻ u, (‖O.eval u‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂(finiteTiltLineLaw t θ : Measure SmoothLocal) ≤ C :=
    (hC θ (Set.mem_insert θ _)).2
  have hm := NlsGge.Pressure.PR09Generic.tendsto_integral_of_moment (fun n => P (n + N)) (finiteTiltLineLaw t θ)
    ((tendsto_add_atTop_iff_nat N).2 hweak) O.eval O.continuous_eval 2 one_lt_two C hCtop hbn hb
  refine ⟨fun n => ?_, hm.2.1, (tendsto_add_atTop_iff_nat N).1 hm.2.2⟩
  rcases hP with hPl | ⟨L, hL, -, hPp⟩
  · rw [hPl n]
    obtain ⟨C1, hC1top, hC1⟩ := (compact_parameter_static_bounds t {θs n} isCompact_singleton).2.1 O 1 one_pos
    refine ⟨O.continuous_eval.measurable.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (hC1 (θs n) (Set.mem_singleton _)).2) hC1top
    refine lintegral_congr fun u => ?_
    rw [ENNReal.rpow_one, enorm_eq_nnnorm]
  · rw [hPp n]
    exact integrable_eval_periodic t (θs n) (L n) (hL n) O

end NlsGge.Pressure.PR09Concrete

end

end P9WrapP14pr09_c67

-- ===== P9: PR-09 statement p2-pr/v2/PR09Statement_v2.lean 194f3d9b after imports (EDITS E2) =====

/-!

`NlsGge.Pressure.varying_parameter_local_tv_limit` (NlsGge/InfiniteVolume/Pressure/ParameterLimits.lean).
Drafted in P4's PR environment (p4-pr/P4PRProbe.lean dd80023a: DEF-FINITE-TILT draft FiniteTiltLaws 8c458c61 +
witness-free TiltB c4d60c04) plus the DEF-LOCAL-POLYNOMIAL-TEST block (statement.lean b93b94ea, approved, NOT admitted).
`P_n = μ_{θ_n,L_n}` "extended periodically" is the pushforward by `u ↦ u.val` (a smooth L-periodic field IS a smooth
field on ℝ; `SmoothPeriodic L` is a subtype of `SmoothLocal`). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory Filter Topology NlsGge.Signed NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open scoped ENNReal
theorem varying_parameter_local_tv_limit (t : FiniteTiltParameters)
    (θs : ℕ → Fin t.d → ℝ) (θ : Fin t.d → ℝ) (hθ : Tendsto θs atTop (𝓝 θ))
    (P : ℕ → ProbabilityMeasure SmoothLocal)
    (hP : (∀ n, P n = finiteTiltLineLaw t (θs n)) ∨
      ∃ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop ∧
        ∀ n, P n = periodicTiltLineView t (θs n) (L n) (hL n)) :
    -- weak convergence on the local smooth field space
    (∀ f : BoundedContinuousFunction SmoothLocal ℝ,
      Tendsto (fun n => ∫ u, f u ∂(P n : Measure SmoothLocal)) atTop
        (𝓝 (∫ u, f u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)))) ∧
    -- every bounded patch: bounded Borel tests converge, and the marginals converge in total variation
    (∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      (∀ g : SmoothField U → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
        Tendsto (fun n => ∫ x, g x ∂(patchMarginal (P n) U : Measure (SmoothField U))) atTop
          (𝓝 (∫ x, g x ∂(patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))))) ∧
      Tendsto (fun n => NlsGge.Probability.probabilityTV (patchMarginal (P n) U : Measure (SmoothField U))
          (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))) atTop (𝓝 0)) ∧
    -- every fixed local differential-polynomial test: integrable under every law, and its expectations converge
    (∀ O : LocalPolynomialObservable,
      (∀ n, Integrable O.eval (P n : Measure SmoothLocal)) ∧
      Integrable O.eval (finiteTiltLineLaw t θ : Measure SmoothLocal) ∧
      Tendsto (fun n => ∫ u, O.eval u ∂(P n : Measure SmoothLocal)) atTop
        (𝓝 (∫ u, O.eval u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal)))) := by
  -- P14 (CP7, 2026-11-24): assembly of stages C1-C7 and Lemma M (p14-pr09/parts; PLAN in p9-pr09/PLAN.md).
  have hweak := NlsGge.Pressure.PR09Concrete.c6_weak t θs θ hθ P hP
  refine ⟨fun f => ?_, fun U hU => ⟨fun g hg hgb => ?_, ?_⟩, fun O => ?_⟩
  · exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) f
  · obtain ⟨C, hC⟩ := hgb
    exact NlsGge.Pressure.PR09Generic.tendsto_integral_of_setwise
      (fun n => (patchMarginal (P n) U : Measure (SmoothField U)))
      (patchMarginal (finiteTiltLineLaw t θ) U : Measure (SmoothField U))
      (NlsGge.Pressure.PR09Concrete.c2_setwise t θs θ hθ P hP id strictMono_id _ hweak U hU).1 g hg C hC
  · exact NlsGge.Pressure.PR09Concrete.c7_tv t θs θ hθ P hP hweak U hU
  · exact NlsGge.Pressure.PR09Concrete.c6_poly t θs θ hθ P hP hweak O

end NlsGge.Pressure
