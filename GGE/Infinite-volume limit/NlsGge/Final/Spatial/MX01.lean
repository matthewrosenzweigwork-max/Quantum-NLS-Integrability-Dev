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
import NlsGge.Final.Spine




/-! ===== MX-01 (p1-mx01 statement 085df7c8 + p1-mx01p proof 6e9615ca) ===== -/

/-!

04_specification_uniqueness.tex:41-46 (DEF-EXTERIOR).  Objects: DEF-SPEC-CLASS r3 `InSpecificationEnergyClass` (frozen
SP01FullAssembly block, byte-identical to 3bd4ea2b; APPROVED_WITH_RULING, NOT admitted), DEF-EXTERIOR `completedSpatialTail`
(frozen Exterior.lean), frozen `specificationCellEnergy` (EnergyClass.lean).  See DRAFTS.md. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Specification NlsGge.Specification.SonnetBR3

/-- `thm:MX-01` (completed spatial tail triviality). -/
theorem completed_tail_trivial
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P : Measure SmoothLocal) (hP : InSpecificationEnergyClass hp hb hsc F A P) :
    -- (1) every completed-tail event has probability 0 or 1
    (∀ B : Set SmoothLocal, MeasurableSet[completedSpatialTail P] B → P B = 0 ∨ P B = 1) ∧
    -- (2) closure under conditioning on a positive completed-tail event, and (3) the expected-cell bound
    (∀ B : Set SmoothLocal, MeasurableSet[completedSpatialTail P] B → 0 < P B →
      InSpecificationEnergyClass hp hb hsc F A (cond P B) ∧
      ∀ (J : ℕ) (a : ℝ), p / 2 < a → a < p - 1 → ∀ M : ℝ≥0∞,
        (∀ n : ℤ, ∫⁻ u, specificationCellEnergy β a J n u ∂P ≤ M) →
        ∀ n : ℤ, ∫⁻ u, specificationCellEnergy β a J n u ∂(cond P B) ≤ M / P B) := by
  -- route: PB-04 (`common_collar_uniqueness`, certified) applied to the class `𝒞_W`, exactly as in the reviewed SP-02
  -- application (SP02GrandT `sp02_of_modulus`); here its tail clause (second conclusion) is used.  Conditioning
  -- closure = SP02Cond.cond_mem_class; modulus = SP-05 (`sp05_unconditional`) through `sp05CollarReference`.
  haveI : IsProbabilityMeasure P := hP.1
  -- the n-th exhaustion exterior σ-algebra of PB-04's instantiation is that of `completedSpatialTail`
  have hEN : ∀ n : ℕ, NlsGge.Specification.SP02Cond.EN F n =
      exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ)) := fun n => by
    show exteriorSigma ((NlsGge.Specification.SP02Cond.chN F n).region.interior) = _
    rw [NlsGge.Specification.SP02Cond.chN_interior]
  -- completed-tail events have exterior representatives at every level (no completion/intersection interchange)
  have hrep : ∀ B : Set SmoothLocal, MeasurableSet[completedSpatialTail P] B →
      ∀ n : ℕ, ∃ A' : Set SmoothLocal,
        MeasurableSet[NlsGge.Specification.SP02Cond.EN F n] A' ∧ B =ᵐ[P] A' := by
    intro B hB n
    have h1 : MeasurableSet[completedExterior P (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))] B := by
      have h0 : MeasurableSet[⨅ m : ℕ, completedExterior P (Set.Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ))] B := hB
      exact (MeasurableSpace.measurableSet_iInf.mp h0) n
    obtain ⟨t, ht, hBt⟩ := h1
    exact ⟨t, by rw [hEN]; exact ht, hBt⟩
  -- the modulus of PB-04 from SP-05
  have hmod : NlsGge.Specification.SP02Cond.SP02ModulusInput hp hb hsc F A :=
    NlsGge.Specification.SP02Cond.sp02ModulusInput_of_reference hp hb hsc F A
      (NlsGge.Specification.SP02Cond.sp05CollarReference F
        (NlsGge.Specification.SP02Grand.sp05_pin.mpr @NlsGge.Specification.SP05Grand.sp05_unconditional)
        hp hb β hβ ha₀ ha₂ hsc A)
  have hPB04 := NlsGge.Probability.common_collar_uniqueness (Ω := SmoothLocal)
    {P | InSpecificationEnergyClass hp hb hsc F A P} (fun P hP => hP.1)
    (fun n => SmoothField (NlsGge.Specification.SP02Cond.intP F n))
    (fun n => SmoothField (NlsGge.Specification.SP02Cond.colP F n))
    (NlsGge.Specification.SP02Cond.Xn F) (NlsGge.Specification.SP02Cond.Yn F)
    (NlsGge.Specification.SP02Cond.measurable_Xn F) (NlsGge.Specification.SP02Cond.measurable_Yn F)
    ⟨NlsGge.Specification.SP02Cond.monotone_observationSigma F,
      NlsGge.Specification.SP02Cond.iSup_observationSigma F⟩
    (fun n => NlsGge.Specification.SP02Cond.EN F n) (fun n => exteriorSigma_le_borel _)
    (fun m n hmn => NlsGge.Specification.SP02Cond.exteriorSigma_anti (by
      rw [NlsGge.Specification.SP02Cond.chN_interior, NlsGge.Specification.SP02Cond.chN_interior]
      intro x hx
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
    (fun n => NlsGge.Specification.SP02Cond.measurable_Yn_EN F n n le_rfl)
    (fun m => Filter.eventually_atTop.mpr ⟨m, fun n hn => NlsGge.Specification.SP02Cond.measurable_Yn_EN F n m hn⟩)
    (NlsGge.Specification.SP02Cond.Kn hp hb hsc F A)
    (fun n P hP f hf hfb => by
      haveI : IsProbabilityMeasure P := hP.1
      exact NlsGge.Specification.SP02Cond.condExp_Xn_eq hp hb hsc F A P n
        (hP.2.2.1 (NlsGge.Specification.SP02Cond.kIdx F n)) f hf hfb)
    (fun P hP Q hQ => hmod P Q hP hQ)
    (fun P hP B hB hBn hPB => NlsGge.Specification.SP02Cond.cond_mem_class hp hb hsc F A P hP hB hBn hPB)
  refine ⟨fun B hB => hPB04.2.1 P hP B (hrep B hB), fun B hB hPB => ⟨?_, ?_⟩⟩
  · -- (2) a Borel exterior representative A0 of B gives the same conditioned law
    obtain ⟨A0, hA0, hBA0⟩ := hrep B hB 0
    have hA0m : MeasurableSet A0 := exteriorSigma_le_borel _ A0 hA0
    have hPeq : P B = P A0 := measure_congr hBA0
    have hcondeq : cond P B = cond P A0 := by
      simp only [ProbabilityTheory.cond, hPeq, Measure.restrict_congr_set hBA0]
    have hA0n : ∀ n : ℕ, ∃ A' : Set SmoothLocal,
        MeasurableSet[NlsGge.Specification.SP02Cond.EN F n] A' ∧ A0 =ᵐ[P] A' := fun n => by
      obtain ⟨A', h1, h2⟩ := hrep B hB n
      exact ⟨A', h1, hBA0.symm.trans h2⟩
    rw [hcondeq]
    exact NlsGge.Specification.SP02Cond.cond_mem_class hp hb hsc F A P hP hA0m hA0n (hPeq ▸ hPB)
  · -- (3) positivity: nonnegative extended integrals, no finiteness used
    intro J a _ _ M hM n
    calc ∫⁻ u, specificationCellEnergy β a J n u ∂(cond P B)
        = (P B)⁻¹ * ∫⁻ u, specificationCellEnergy β a J n u ∂(P.restrict B) := by
          simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
      _ ≤ (P B)⁻¹ * ∫⁻ u, specificationCellEnergy β a J n u ∂P := by
          gcongr
          exact Measure.restrict_le_self
      _ ≤ (P B)⁻¹ * M := by gcongr; exact hM n
      _ = M / P B := by rw [div_eq_mul_inv, mul_comm]

end NlsGge.Spatial
end

/-! p1-mx01 probe check (not part of the statement): the pretty-printer hides `MeasurableSet[completedSpatialTail P]`. -/
