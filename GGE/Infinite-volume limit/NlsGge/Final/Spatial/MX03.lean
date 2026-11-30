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
import NlsGge.Final.Spatial.MX03Support
import NlsGge.Final.Spatial.MX03C3
import NlsGge.Final.CanonicalStaticLaw

/-!

itself (`conclusion_one`, text copied from the approved MX-03 statement mx03_stmt_v2.lean 520f6395).
ROUTE DEVIATIONS (rule 4, recorded):
 (D1) C3 is used in its single-component v3 form `collar_gaussian_window_equiv` (coordinator ruling (a)); it applies to
      the exhaustion entries `F.choice (k n)` through `components_eq_singleton_of_interior_Ioo` (interior = Ioo).
 (D2) PB-20 is applied with `Y n` = restriction to the OPEN EXTERIOR of the n-th exhaustion entry (DEF-EXTERIOR
      open-exterior theorem, bridge (ii)(a): σ(Y n) = exteriorSigma A_n), instead of the source's pair of half-line
      restrictions; the σ-fields are equal.  PB-20 is started at the level N0 with closure I ⊆ A_{N0}; the versions are
      the regular conditional laws `condDistrib rI (Y n) P`, identified a.s. with PB-20's kernels by uniqueness of
      disintegration (Mathlib `condDistrib_ae_eq_of_measure_eq_compProd`).
 (D3) The SP-06 identification of the versions with the common kernels is replaced by bridge (iii)
      `version_eq_class_kernel` (class exterior identity + uniqueness on the trimmed measure).
The absolute-continuity input of PB-20 at level N0 is the chain: SP-01 (1) good collar set of full measure (R1: the
class conjuncts 0,1 are exactly `CommonLocalGaussianClass`) ; K_W(c) ≪ q_A(c) on the good set ; C3 v3 ;
R41-N3 transfer (P_C ≪ LGR(C, T_C) ≪ LGR(C, T_pad) = γ_T∘r_C⁻¹, K4Positive circle change) ; bridge (iv). ===== -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03P8
open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Thermodynamic NlsGge.Probability

/-- total variation only depends on the measures (instance arguments are propositions) -/
theorem tv_congr {α : Type*} [MeasurableSpace α] {μ ν Q : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure Q] (h : μ = ν) :
    probabilityTV μ Q = probabilityTV ν Q := by
  subst h; rfl

/-- the regular conditional law of `X` given `Yf`, evaluated along `Yf`, is a version of the conditional law given
any σ-field `m` equal to `σ(Yf)`: (a) `m`-measurability, (b) the defining set identity on `m`-sets. -/
theorem condDistrib_version {Ω E Y : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Yf : Ω → Y)
    (hX : Measurable X) (hY : Measurable Yf) (m : MeasurableSpace Ω)
    (hm : MeasurableSpace.comap Yf inferInstance = m) :
    (∀ B : Set E, MeasurableSet B → Measurable[m] (fun u => condDistrib X Yf P (Yf u) B)) ∧
    (∀ B : Set E, MeasurableSet B → ∀ S : Set Ω, MeasurableSet[m] S →
      P (S ∩ X ⁻¹' B) = ∫⁻ u in S, condDistrib X Yf P (Yf u) B ∂P) := by
  subst hm
  refine ⟨fun B hB => (Kernel.measurable_coe _ hB).comp (comap_measurable Yf), fun B hB S hS => ?_⟩
  obtain ⟨S', hS', rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
  have hpair : Measurable (fun ω => (Yf ω, X ω)) := hY.prodMk hX
  have hK : P.map (fun ω => (Yf ω, X ω)) = P.map Yf ⊗ₘ condDistrib X Yf P :=
    (compProd_map_condDistrib hY.aemeasurable hX.aemeasurable).symm
  calc P (Yf ⁻¹' S' ∩ X ⁻¹' B) = P.map (fun ω => (Yf ω, X ω)) (S' ×ˢ B) := by
        rw [Measure.map_apply hpair (hS'.prod hB), Set.mk_preimage_prod]
    _ = (P.map Yf ⊗ₘ condDistrib X Yf P) (S' ×ˢ B) := by rw [hK]
    _ = ∫⁻ y in S', condDistrib X Yf P y B ∂(P.map Yf) := Measure.compProd_apply_prod hS' hB
    _ = ∫⁻ u in Yf ⁻¹' S', condDistrib X Yf P (Yf u) B ∂P :=
        setLIntegral_map hS' (Kernel.measurable_coe _ hB) hY

/-- `u ↦ d_TV(condDistrib X Yf P (Yf u), Q)` is `σ(Yf)`-measurable (countable-core formula, bridge (v)). -/
theorem condDistrib_tv_measurable {Ω E Y : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    [Nonempty E] [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (Yf : Ω → Y)
    (m : MeasurableSpace Ω) (hm : MeasurableSpace.comap Yf inferInstance = m)
    (Q : Measure E) [IsProbabilityMeasure Q] :
    Measurable[m] (fun u => probabilityTV (condDistrib X Yf P (Yf u)) Q) := by
  subst hm
  exact (NlsGge.Spatial.MX03Support.measurable_probabilityTV (fun y => condDistrib X Yf P y)
    (fun s hs => Kernel.measurable_coe _ hs) Q).comp (comap_measurable Yf)

/-- the padded patch of a collared region is bounded -/
theorem isBounded_padded (r : CollaredRegion) : Bornology.IsBounded (r.paddedPatch : Set ℝ) := by
  show Bornology.IsBounded r.padded
  unfold CollaredRegion.padded
  exact (Bornology.isBounded_biUnion_finset _).2 fun d _ => Metric.isBounded_Ioo _ _

/-- AC input of PB-20 / step 2 of the handoff: for a single-component entry `j` and a window `I` with
`closure I ⊆ A_j`, for `P`-a.e. `u` (P = canonical static law) the restricted common kernel
`(r_I)_* K_{W,A_j}(r_{C_j} u)` is absolutely continuous w.r.t. the window law `P ∘ r_I⁻¹`. -/
theorem kernel_window_ac (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F) (j : ℕ) (c0 : RationalCollaredInterval)
    (hr : (F.choice j).region.components = {c0}) (I : TopologicalSpace.Opens ℝ)
    (hIA : closure (I : Set ℝ) ⊆ (F.choice j).region.interior)
    (hIn : I ≤ (F.choice j).region.interiorPatch) :
    ∀ᵐ u ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal),
      ((physicalCollarKernel hp hb hsc (F.choice j).region (A.cutoff j) (A.cell j)
          (restrictCollar (F.choice j) u)).map (SmoothField.restrict hIn)) ≪
        (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map (SmoothField.restrict (le_top : I ≤ ⊤)) := by
  set P : Measure SmoothLocal := (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) with hPdef
  set r := (F.choice j).region with hrdef
  have hcls := MX03Support.canonical_mem_class p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A
  have hP : InSpecificationEnergyClass hp hb hsc F A P := hcls.1
  haveI : IsProbabilityMeasure P := hP.1
  have hCL : SP01R4.CommonLocalGaussianClass hp hb hsc P := ⟨hP.1, hP.2.1⟩
  -- (a) SP-01 clause (1): the good collar set has full `P`-measure
  have hgood0 := ((NlsGge.Specification.SP05Grand.sp01_holds hp hb β hβ ha₀ ha₂ hsc F A).1 j).1 P hCL
  have hgood : ∀ᵐ u ∂P, restrictCollar (F.choice j) u ∈
      physicalGoodCollarSet hp hb hsc r (A.cutoff j) (A.cell j) := ae_iff.2 hgood0
  -- (b) C3 v3 on the canonical circle of the padded patch
  have hIb : Bornology.IsBounded (I : Set ℝ) := by
    refine Bornology.IsBounded.subset ?_ (subset_closure.trans hIA)
    unfold CollaredRegion.interior
    exact (Bornology.isBounded_biUnion_finset _).2 fun d _ => Metric.isBounded_Ioo _ _
  have hC3 : ∀ᵐ c ∂((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc
        (canonicalPatchPeriod r.paddedPatch) (canonicalPatchPeriod_pos r.paddedPatch)).map
        (fun u : SmoothPeriodic (canonicalPatchPeriod r.paddedPatch) =>
          SmoothField.restrict (le_top : r.collarPatch ≤ ⊤) u.1)),
      ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hIn)) ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
            (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
            (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I) ≪
          ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hIn)) :=
    MX03Support.collar_gaussian_window_equiv p b hp hb β a₀ a₂ hsc r c0 hr I hIA
  -- (c) R41-N3 transfer: P_C ≪ LGR(C, T_C) ≪ LGR(C, T_pad) = γ_{T_pad} ∘ r_C⁻¹
  have hpadb := isBounded_padded r
  have hcolsub : (r.collarPatch : Set ℝ) ⊆ (r.paddedPatch : Set ℝ) := fun x hx => r.collars_subset_padded hx
  have hcolb : Bornology.IsBounded (r.collarPatch : Set ℝ) := hpadb.subset hcolsub
  have hcolT : PatchInCell r.collarPatch (canonicalPatchPeriod r.paddedPatch) :=
    (closure_mono hcolsub).trans (patchInCell_canonicalPatchPeriod r.paddedPatch hpadb)
  have hW := MX03Support.C3.window_circle p b hp hb _ hsc r.collarPatch hcolb
    (canonicalPatchPeriod r.collarPatch) (canonicalPatchPeriod r.paddedPatch)
    (canonicalPatchPeriod_pos r.collarPatch) (canonicalPatchPeriod_pos r.paddedPatch)
    (patchInCell_canonicalPatchPeriod r.collarPatch hcolb) hcolT
  have hPC : P.map (restrictCollar (F.choice j)) ≪
      (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc
        (canonicalPatchPeriod r.paddedPatch) (canonicalPatchPeriod_pos r.paddedPatch)).map
        (fun u : SmoothPeriodic (canonicalPatchPeriod r.paddedPatch) =>
          SmoothField.restrict (le_top : r.collarPatch ≤ ⊤) u.1) :=
    (hP.2.1 r.collarPatch hcolb).trans hW.1
  have hrCm : Measurable (restrictCollar (F.choice j)) :=
    (SmoothField.continuous_restrict (le_top : r.collarPatch ≤ ⊤)).measurable
  have hC3u : ∀ᵐ u ∂P,
      ((gaussianCollarKernel hp hb hsc r (restrictCollar (F.choice j) u)).map (SmoothField.restrict hIn)) ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
            (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I) ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
            (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I) ≪
          ((gaussianCollarKernel hp hb hsc r (restrictCollar (F.choice j) u)).map (SmoothField.restrict hIn)) :=
    ae_of_ae_map hrCm.aemeasurable (hPC.ae_le hC3)
  -- (d) bridge (iv): the window reference is ≪ the window law of P
  have hWin := MX03Support.canonical_window_equiv p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A I hIb
  have hrIn : Measurable (SmoothField.restrict hIn) := (SmoothField.continuous_restrict hIn).measurable
  filter_upwards [hgood, hC3u] with u hg hc
  have hK : (physicalCollarKernel hp hb hsc r (A.cutoff j) (A.cell j) (restrictCollar (F.choice j) u)) ≪
      gaussianCollarKernel hp hb hsc r (restrictCollar (F.choice j) u) := by
    have h := normalizedCollarMeasure_of_good _ _ _ _ (zeroSmoothField r.interiorPatch) hg
    have he : (physicalCollarKernel hp hb hsc r (A.cutoff j) (A.cell j) (restrictCollar (F.choice j) u) :
        Measure (SmoothField r.interiorPatch)) = _ := h
    rw [he]
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  exact ((hK.map hrIn).trans hc.1).trans hWin.2

/-- MX-03 conclusion (1) (statement text verbatim from mx03_stmt_v2.lean). -/
theorem conclusion_one
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (k : ℕ → ℕ)
    (hk : ∀ n : ℕ, (F.choice (k n)).region.interior = Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) ∧
      (F.choice (k n)).region.collars =
        Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪ Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1))
    (x₀ x₁ : ℝ) (hx : x₀ < x₁) :
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩
    let rI : SmoothLocal → SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤)
    -- (1) conditional laws given the whole exterior `ℰ_{A_n}`, `A_n = (-(n+1), n+1)`
    (∃ κ : ℕ → SmoothLocal → ProbabilityMeasure (SmoothField I),
      (∀ (n : ℕ) (B : Set (SmoothField I)), MeasurableSet B →
        Measurable[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))]
          (fun u => (κ n u : Measure (SmoothField I)) B)) ∧
      (∀ (n : ℕ) (B : Set (SmoothField I)), MeasurableSet B →
        ∀ E : Set SmoothLocal, MeasurableSet[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))] E →
          (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) (E ∩ rI ⁻¹' B) =
            ∫⁻ u in E, (κ n u : Measure (SmoothField I)) B ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) ∧
      (∀ n : ℕ, Measurable[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))]
        (fun u => probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))) ∧
      (∀ᵐ u ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal),
        Tendsto (fun n => probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI)) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))
            ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) atTop (𝓝 0)) := by
  intro I rI
  set P : Measure SmoothLocal := (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) with hPdef
  have hcls := MX03Support.canonical_mem_class p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A
  have hP : InSpecificationEnergyClass hp hb hsc F A P := hcls.1
  haveI : IsProbabilityMeasure P := hP.1
  haveI : StandardBorelSpace (SmoothField I) := SP02Cond.standardBorelSmoothField I
  have hX : Measurable rI := (SmoothField.continuous_restrict (le_top : I ≤ ⊤)).measurable
  haveI hQ : IsProbabilityMeasure (P.map rI) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  -- PB-20 conditioning variables: restrictions to the open exteriors (route deviation D2)
  let O : ℕ → TopologicalSpace.Opens ℝ := fun n => (SP02Cond.chN F n).region.exteriorPatch
  let Y : (n : ℕ) → SmoothLocal → SmoothField (O n) :=
    fun n u => SmoothField.restrict (le_top : O n ≤ ⊤) u
  have hY : ∀ n, Measurable (Y n) := fun n => (SmoothField.continuous_restrict (le_top : O n ≤ ⊤)).measurable
  obtain ⟨hcomap, hdec, htriv⟩ := MX03Support.tail_trivial_pb20 p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A P hP
  -- the starting level N0: closure I ⊆ A_n for every n ≥ N0
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, max |x₀| |x₁| ≤ N0 := ⟨⌈max |x₀| |x₁|⌉₊, Nat.le_ceil _⟩
  have hclos : ∀ n : ℕ, N0 ≤ n → closure (I : Set ℝ) ⊆ (F.choice (k n)).region.interior := by
    intro n hn
    rw [(hk n).1]
    have hn' : (N0 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h0 := le_max_left |x₀| |x₁|
    have h1 := le_max_right |x₀| |x₁|
    have h2 := neg_abs_le x₀
    have h3 := le_abs_self x₁
    show closure (Set.Ioo x₀ x₁) ⊆ _
    rw [closure_Ioo hx.ne]
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  -- the versions: regular conditional laws given `Y n`
  let κ : ℕ → SmoothLocal → ProbabilityMeasure (SmoothField I) :=
    fun n u => ⟨condDistrib rI (Y n) P (Y n u), inferInstance⟩
  have hver := fun n : ℕ => condDistrib_version P rI (Y n) hX (hY n) _ (hcomap n)
  have hTVm := fun n : ℕ => condDistrib_tv_measurable P rI (Y n) _ (hcomap n) (P.map rI)
  -- PB-20's absolute-continuity input at level N0 (C3 chain + bridge (iii))
  have hkN0 := (hk N0).1
  obtain ⟨c0, hc0⟩ := MX03Support.components_eq_singleton_of_interior_Ioo _ (-((N0 : ℝ) + 1)) ((N0 : ℝ) + 1)
    (by have := (Nat.cast_nonneg N0 : (0 : ℝ) ≤ N0); linarith) hkN0
  have hIA := hclos N0 le_rfl
  have hIn : I ≤ (F.choice (k N0)).region.interiorPatch := fun x hx => hIA (subset_closure hx)
  have hv := MX03Support.version_eq_class_kernel hp hb hsc F A P (k N0) (hP.2.2.1 (k N0)) I hIn (κ N0)
    (fun B hB => by rw [hkN0]; exact (hver N0).1 B hB)
    (fun B hB E hE => by rw [hkN0] at hE; exact (hver N0).2 B hB E hE)
  have hac0 := kernel_window_ac p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A (k N0) c0 hc0 I hIA hIn
  have hac : ∀ᵐ u ∂P, condDistrib rI (Y N0) P (Y N0 u) ≪ P.map rI := by
    filter_upwards [hv, hac0] with u h1 h2
    rw [show condDistrib rI (Y N0) P (Y N0 u) = _ from h1]
    exact h2
  -- PB-20 along the shifted levels N0 + m
  have hanti : Antitone (fun n => completedSigmaIn (inferInstance : MeasurableSpace SmoothLocal) P
      (MeasurableSpace.comap (Y n) inferInstance)) := antitone_nat_of_succ_le hdec
  obtain ⟨𝒜, h𝒜c, h𝒜, hgen⟩ := exists_countable_generating_algebra (E := SmoothField I)
  have hPB := conditionalTotalVariation_of_trivialTail (E' := fun m => SmoothField (O (N0 + m)))
    𝒜 h𝒜c h𝒜 hgen P rI (fun m => Y (N0 + m)) hX (fun m => hY (N0 + m))
    (fun m => by have h := hdec (N0 + m); rw [add_assoc] at h; exact h)
    (fun S hS => htriv S (MeasurableSpace.measurableSet_iInf.mpr fun n =>
      hanti (Nat.le_add_left n N0) S (MeasurableSpace.measurableSet_iInf.mp hS n)))
    (condDistrib rI (Y N0) P)
    (compProd_map_condDistrib (hY N0).aemeasurable hX.aemeasurable).symm hac
  obtain ⟨K, hKmk, hKcp, ⟨_, hae, hL1⟩, -⟩ := hPB
  haveI : ∀ m, IsMarkovKernel (K m) := hKmk
  -- PB-20's kernels are a.e. the regular conditional laws (uniqueness of disintegration)
  have hid : ∀ᵐ u ∂P, ∀ m : ℕ,
      condDistrib rI (Y (N0 + m)) P (Y (N0 + m) u) = K m (Y (N0 + m) u) := by
    rw [ae_all_iff]
    intro m
    haveI := hKmk m
    exact ae_of_ae_map (hY (N0 + m)).aemeasurable
      (condDistrib_ae_eq_of_measure_eq_compProd (μ := P) (hY (N0 + m)).aemeasurable hX.aemeasurable (hKcp m))
  let g : ℕ → SmoothLocal → ℝ := fun n u => probabilityTV (condDistrib rI (Y n) P (Y n u)) (P.map rI)
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (MX03Support.measurable_probabilityTV (fun y => condDistrib rI (Y n) P y)
      (fun s hs => Kernel.measurable_coe _ hs) (P.map rI)).comp (hY n)
  refine ⟨κ, fun n B hB => (hver n).1 B hB, fun n B hB E hE => (hver n).2 B hB E hE, fun n => hTVm n, ?_, ?_⟩
  · -- a.s. convergence
    filter_upwards [hae, hid] with u h1 h2
    have h1' : Tendsto (fun m => g (N0 + m) u) atTop (𝓝 0) :=
      h1.congr' (Eventually.of_forall fun m => tv_congr (h2 m).symm)
    have h1'' : Tendsto (fun m => g (m + N0) u) atTop (𝓝 0) :=
      h1'.congr' (Eventually.of_forall fun m => congrArg (fun j => g j u) (Nat.add_comm N0 m))
    exact (tendsto_add_atTop_iff_nat N0).1 h1''
  · -- L¹ convergence
    have hgi : ∀ n, Integrable (g n) P := fun n =>
      Integrable.of_bound (hgm n).aestronglyMeasurable 1 (Eventually.of_forall fun u => by
        show ‖probabilityTV (condDistrib rI (Y n) P (Y n u)) (P.map rI)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (probabilityTV_nonneg _ _)]
        exact probabilityTV_le_one _ _)
    have hlin : ∀ n, ENNReal.ofReal (∫ u, g n u ∂P) = ∫⁻ u, ENNReal.ofReal (g n u) ∂P := fun n =>
      ofReal_integral_eq_lintegral_ofReal (hgi n) (Eventually.of_forall fun u => probabilityTV_nonneg _ _)
    have hint' : Tendsto (fun m => ∫ u, g (N0 + m) u ∂P) atTop (𝓝 0) := by
      refine hL1.congr' (Eventually.of_forall fun m => integral_congr_ae ?_)
      filter_upwards [hid] with u hu
      exact tv_congr (hu m).symm
    have hint'' : Tendsto (fun m => ∫ u, g (m + N0) u ∂P) atTop (𝓝 0) :=
      hint'.congr' (Eventually.of_forall fun m => congrArg (fun j => ∫ u, g j u ∂P) (Nat.add_comm N0 m))
    have hint := (tendsto_add_atTop_iff_nat (f := fun n => ∫ u, g n u ∂P) N0).1 hint''
    have hre := ENNReal.tendsto_ofReal hint
    rw [ENNReal.ofReal_zero] at hre
    exact hre.congr' (Eventually.of_forall fun n => hlin n)

end NlsGge.Spatial.MX03P8
end

/-!

restated here except conclusion (2) of MX-03 itself (`conclusion_two`, text copied from mx03_stmt_v2.lean 520f6395).
ROUTE NOTES (rule 4, recorded):
 (D3) p_n-part: d_n(r_C u) = d_TV(κ_n(u), P∘r_I⁻¹) P-a.s. by bridge (iii) `version_eq_class_kernel` (instead of the
      SP-06 identification), so ∫ d_n dp_n = ∫ d_TV(κ_n, ·) dP → 0 by conclusion (1).
 (D4) uniform AC transfer to the periodic collar laws (R2): SP-05 CANONICAL-LAWS clause (iii) (`sp05_unconditional`,
      s = s_*), two unit targets at the placements `SP02Cond.xn n` (= the two collars of A_n), thickening 1/4,
      cell origin o = -(n+3), modulus ω₂ independent of L ≥ L₀ and of o; paired with the LINE-LAWS clause (iii) for P,
      exactly as in SP02GrandT `sp05CollarReference`, through the common reference
      R_n = targetReference ∘ (collarEquiv n)⁻¹.  The collar space of the entry `k n` is identified with that of the
      exhaustion entry `chN F n` by restriction between the two (equal) collar patches.  Padding constant
      C = max L₀ 2 (both collars plus thickenings fit in one cell when L ≥ 4(n+1)+C).
 ε-argument (source :226-242): ∫ d_n dq ≤ ε/2 + q(d_n > ε/2), Markov under p_n, then the moduli. ===== -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03P8
open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Thermodynamic NlsGge.Probability
open NlsGge.Specification.SP05R1

/-- SP-05 LINE-LAWS clause (iii) for one class member `P` (as in `sp05CollarReference`, direction p → R):
uniformly in `n`, small `P`-collar probability forces small reference probability. -/
theorem line_modulus (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (P : Measure SmoothLocal) (hP : InSpecificationEnergyClass hp hb hsc F A P) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (S : Set (SmoothField (SP02Cond.colP F n))),
      MeasurableSet S → (P.map (SP02Cond.Yn F n)) S < ENNReal.ofReal δ →
        ((targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ))).map (SP02Cond.collarEquiv F n).symm) S <
          ENNReal.ofReal ε := by
  haveI : IsProbabilityMeasure P := hP.1
  have H : SP02Cond.SP05Statement :=
    NlsGge.Specification.SP02Grand.sp05_pin.mpr @NlsGge.Specification.SP05Grand.sp05_unconditional
  intro ε hε
  obtain ⟨J, a, M, h1, h2, hM⟩ := hP.2.2.2
  obtain ⟨ω₁, ω₂, K, hK⟩ := (H hp hb β hβ ha₀ ha₂ hsc F A 0 (fun j => j.elim0) (fun j => j.elim0) 1 one_pos
    (fun j => j.elim0) (fun j => j.elim0) 2 (fun _ => (1 : ℝ)) (fun _ => one_pos) (1 / 4)
    (by norm_num)).1 J a M h1 h2
  have hc := hK {P} (by
    intro Q hQ
    rw [Set.mem_singleton_iff] at hQ
    subst hQ
    exact ⟨hP.1, hP.2.1, hP.2.2.1, hM⟩)
  obtain ⟨hO, hR, hU⟩ := hc.2.2
  unfold NlsGge.Specification.SP05R1.uniformMutualACWithProbabilityProofs at hU
  obtain ⟨hmod, hbound⟩ := hU
  obtain ⟨u, hu, hω⟩ := SP02Cond.exists_modulus_delta hmod hε
  refine ⟨u, hu, fun n S hS hPS => ?_⟩
  set e := SP02Cond.collarEquiv F n with he
  set ref := targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ)) with href
  haveI : IsProbabilityMeasure ref := SP02Cond.isProbabilityMeasure_targetReference hp hb hsc _
  have hD : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  have hspec := hbound ⟨(SP02Cond.xn n, P), fun j k hjk => SP02Cond.thick_disjoint n j k hjk, trivial,
    Set.mem_singleton P⟩ (e.symm ⁻¹' S) hD
  have htt : Measurable (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n)) :=
    SP02Cond.measurable_targetTuple_xn F n
  have hpre : (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n)) ⁻¹' (e.symm ⁻¹' S) =
      (SP02Cond.Yn F n) ⁻¹' S := by
    ext w
    simp only [Set.mem_preimage]
    rw [← SP02Cond.collarEquiv_comp F n w]
    simp [he]
  have hPD : (P.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n))) (e.symm ⁻¹' S) =
      (P.map (SP02Cond.Yn F n)) S := by
    rw [Measure.map_apply htt hD, hpre, Measure.map_apply (SP02Cond.measurable_Yn F n) hS]
  have hRD : ((targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ))).map (SP02Cond.collarEquiv F n).symm) S =
      ref (e.symm ⁻¹' S) := Measure.map_apply e.symm.measurable hS
  rw [hRD]
  haveI : IsProbabilityMeasure (P.map (SP02Cond.Yn F n)) :=
    (Measure.isProbabilityMeasure_map_iff (SP02Cond.measurable_Yn F n).aemeasurable).2 inferInstance
  have hPr : (P.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n))).real (e.symm ⁻¹' S) =
      ((P.map (SP02Cond.Yn F n)) S).toReal := by
    rw [Measure.real, hPD]
  have hrefreal : ref.real (e.symm ⁻¹' S) = (ref (e.symm ⁻¹' S)).toReal := rfl
  have ht : (P.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n))).real (e.symm ⁻¹' S) < u := by
    rw [hPr]; exact ENNReal.toReal_lt_of_lt_ofReal hPS
  have h3 : ω₂ ((P.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n))).real (e.symm ⁻¹' S)) < ε :=
    hω _ measureReal_nonneg ht
  have h4 : ref.real (e.symm ⁻¹' S) < ε := lt_of_le_of_lt hspec.2 h3
  rw [hrefreal] at h4
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h4

/-- the two thickened unit collars at `xn n` lie in the cell `(-(n+3), -(n+3)+L)` once `2n+6 ≤ L` -/
theorem thick_subset_cell (n : ℕ) (L : ℝ) (hL : 2 * (n : ℝ) + 6 ≤ L) :
    (⋃ j, Metric.thickening (1 / 4 : ℝ)
        (Set.Ioo (SP02Cond.xn n j) (SP02Cond.xn n j + (fun _ : Fin 2 => (1 : ℝ)) j))) ⊆
      Set.Ioo (-((n : ℝ) + 3)) (-((n : ℝ) + 3) + L) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hxn : ∀ j : Fin 2, -((n : ℝ) + 2) ≤ SP02Cond.xn n j ∧ SP02Cond.xn n j ≤ (n : ℝ) + 1 := by
    intro j
    fin_cases j <;> simp [SP02Cond.xn] <;> linarith
  intro x hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  rw [Metric.mem_thickening_iff] at hj
  obtain ⟨y, hy, hd⟩ := hj
  rw [Real.dist_eq, abs_lt] at hd
  simp only [Set.mem_Ioo] at hy
  obtain ⟨h1, h2⟩ := hxn j
  rw [Set.mem_Ioo]
  constructor <;> linarith [hy.1, hy.2, hd.1, hd.2]

/-- SP-05 CANONICAL-LAWS clause (iii) (R2 bridge; direction R → q): one `L₀` and, for every ε, one δ, uniform in
`n`, in the period `L ≥ max(L₀, 2n+6)` and in the FP-01 law `μ` at period `L`. -/
theorem canon_modulus (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F) :
    ∃ L₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (L : ℝ) (hL : 0 < L), L₀ ≤ L →
      2 * (n : ℝ) + 6 ≤ L → ∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ →
        IsFourierCanonicalLimit β L hL μ →
        ∀ S : Set (SmoothField (SP02Cond.colP F n)), MeasurableSet S →
          ((targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ))).map (SP02Cond.collarEquiv F n).symm) S <
              ENNReal.ofReal δ →
            ((μ.map (fun u : SmoothPeriodic L => u.val)).map (SP02Cond.Yn F n)) S < ENNReal.ofReal ε := by
  have H : SP02Cond.SP05Statement :=
    NlsGge.Specification.SP02Grand.sp05_pin.mpr @NlsGge.Specification.SP05Grand.sp05_unconditional
  obtain ⟨L₀, ω₁, ω₂, K, hK⟩ := (H hp hb β hβ ha₀ ha₂ hsc F A 0 (fun j => j.elim0) (fun j => j.elim0) 1 one_pos
    (fun j => j.elim0) (fun j => j.elim0) 2 (fun _ => (1 : ℝ)) (fun _ => one_pos) (1 / 4)
    (by norm_num)).2 (sStar p) (sStar_bounds hp).1 (sStar_bounds hp).2
  refine ⟨L₀, fun ε hε => ?_⟩
  -- the modulus ω₂ (fixed before L): its shape, read off at one period
  have hc1 := hK (max L₀ 1) (lt_of_lt_of_le one_pos (le_max_right _ _)) (le_max_left _ _) 0
  obtain ⟨hO1, hR1, hU1⟩ := hc1.2.2
  unfold NlsGge.Specification.SP05R1.uniformMutualACWithProbabilityProofs at hU1
  obtain ⟨hmod, -⟩ := hU1
  obtain ⟨u, hu, hω⟩ := SP02Cond.exists_modulus_delta hmod hε
  refine ⟨u, hu, fun n L hL hL0 hLn μ hμ hFC S hS hRS => ?_⟩
  have hc := hK L hL hL0 (-((n : ℝ) + 3))
  obtain ⟨hO, hR, hU⟩ := hc.2.2
  unfold NlsGge.Specification.SP05R1.uniformMutualACWithProbabilityProofs at hU
  obtain ⟨-, hbound⟩ := hU
  set e := SP02Cond.collarEquiv F n with he
  set ref := targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ)) with href
  haveI : IsProbabilityMeasure ref := SP02Cond.isProbabilityMeasure_targetReference hp hb hsc _
  set Q : Measure SmoothLocal := μ.map (fun u : SmoothPeriodic L => u.val) with hQdef
  haveI : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have hD : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  have hspec := hbound ⟨(SP02Cond.xn n, Q), fun j k hjk => SP02Cond.thick_disjoint n j k hjk,
    thick_subset_cell n L hLn, ⟨μ, hμ, hFC, rfl⟩⟩ (e.symm ⁻¹' S) hD
  have htt : Measurable (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n)) :=
    SP02Cond.measurable_targetTuple_xn F n
  have hpre : (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n)) ⁻¹' (e.symm ⁻¹' S) =
      (SP02Cond.Yn F n) ⁻¹' S := by
    ext w
    simp only [Set.mem_preimage]
    rw [← SP02Cond.collarEquiv_comp F n w]
    simp [he]
  have hPD : (Q.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n))) (e.symm ⁻¹' S) =
      (Q.map (SP02Cond.Yn F n)) S := by
    rw [Measure.map_apply htt hD, hpre, Measure.map_apply (SP02Cond.measurable_Yn F n) hS]
  have hRD : ((targetReference hp hb hsc (fun _ : Fin 2 => (1 : ℝ))).map (SP02Cond.collarEquiv F n).symm) S =
      ref (e.symm ⁻¹' S) := Measure.map_apply e.symm.measurable hS
  rw [hRD] at hRS
  haveI : IsProbabilityMeasure (Q.map (SP02Cond.Yn F n)) :=
    (Measure.isProbabilityMeasure_map_iff (SP02Cond.measurable_Yn F n).aemeasurable).2 inferInstance
  have hPr : (Q.map (targetTuple (fun _ : Fin 2 => (1 : ℝ)) (SP02Cond.xn n))).real (e.symm ⁻¹' S) =
      ((Q.map (SP02Cond.Yn F n)) S).toReal := by
    rw [Measure.real, hPD]
  have hrefreal : ref.real (e.symm ⁻¹' S) = (ref (e.symm ⁻¹' S)).toReal := rfl
  have ht : ref.real (e.symm ⁻¹' S) < u := by
    rw [hrefreal]; exact ENNReal.toReal_lt_of_lt_ofReal hRS
  have h3 : ω₂ (ref.real (e.symm ⁻¹' S)) < ε := hω _ measureReal_nonneg ht
  have h4 : ((Q.map (SP02Cond.Yn F n)) S).toReal < ε := by
    rw [← hPr]; exact lt_of_le_of_lt hspec.1 h3
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h4

/-- MX-03 conclusion (2) (statement text verbatim from mx03_stmt_v2.lean). -/
theorem conclusion_two
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (k : ℕ → ℕ)
    (hk : ∀ n : ℕ, (F.choice (k n)).region.interior = Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) ∧
      (F.choice (k n)).region.collars =
        Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪ Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1))
    (x₀ x₁ : ℝ) (hx : x₀ < x₁) :
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩
    let rI : SmoothLocal → SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤)
    -- (2) `d_n` Borel, and the finite-period collar error with one padding constant `C`
    (∀ (n : ℕ) (hIn : I ≤ (F.choice (k n)).region.interiorPatch),
      Measurable (fun c : SmoothField (F.choice (k n)).region.collarPatch =>
        probabilityTV
          ((physicalCollarKernel hp hb hsc (F.choice (k n)).region (A.cutoff (k n)) (A.cell (k n)) c).map
            (SmoothField.restrict hIn))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))) ∧
    ∃ C : ℝ, ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ hIn : I ≤ (F.choice (k n)).region.interiorPatch,
        ∀ L : {L : ℝ // 0 < L}, 4 * (n + 1 : ℝ) + C ≤ L.val →
          ∫⁻ c, ENNReal.ofReal (probabilityTV
              ((physicalCollarKernel hp hb hsc (F.choice (k n)).region (A.cutoff (k n)) (A.cell (k n)) c).map
                (SmoothField.restrict hIn))
              ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))
            ∂((ν L : Measure (SmoothPeriodic L.val)).map
                (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val))
            ≤ ENNReal.ofReal ε := by
  intro I rI
  set P : Measure SmoothLocal := (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) with hPdef
  refine ⟨fun n hIn => MX03Support.measurable_dn p b hp hb β hβ a₀ a₂ hsc F A (k n) I hIn, ?_⟩
  have hcls := MX03Support.canonical_mem_class p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A
  have hP : InSpecificationEnergyClass hp hb hsc F A P := hcls.1
  haveI : IsProbabilityMeasure P := hP.1
  have hX : Measurable rI := (SmoothField.continuous_restrict (le_top : I ≤ ⊤)).measurable
  haveI hQ : IsProbabilityMeasure (P.map rI) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  obtain ⟨κ, hκm, hκv, -, -, hL1⟩ := conclusion_one p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A k hk x₀ x₁ hx
  obtain ⟨L₀, hcanon⟩ := canon_modulus p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A
  refine ⟨max L₀ 2, fun ν hν ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ1, hδ1, hcan⟩ := hcanon (ε / 2) hε2
  obtain ⟨δ2, hδ2, hline⟩ := line_modulus p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A P hP δ1 hδ1
  have hpos : 0 < ENNReal.ofReal (ε / 2 * δ2) := ENNReal.ofReal_pos.2 (mul_pos hε2 hδ2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL1.eventually (gt_mem_nhds hpos))
  refine ⟨N, fun n hn hIn L hL => ?_⟩
  have hrC : Measurable (restrictCollar (F.choice (k n))) :=
    (SmoothField.continuous_restrict (le_top : (F.choice (k n)).region.collarPatch ≤ ⊤)).measurable
  let d : SmoothField (F.choice (k n)).region.collarPatch → ℝ := fun c =>
    probabilityTV ((physicalCollarKernel hp hb hsc (F.choice (k n)).region (A.cutoff (k n)) (A.cell (k n)) c).map
      (SmoothField.restrict hIn)) (P.map rI)
  have hdm : Measurable d := MX03Support.measurable_dn p b hp hb β hβ a₀ a₂ hsc F A (k n) I hIn
  have hd1 : ∀ c, d c ≤ 1 := fun c => probabilityTV_le_one _ _
  let D : Set (SmoothField (F.choice (k n)).region.collarPatch) := {c | ε / 2 < d c}
  have hDm : MeasurableSet D := measurableSet_lt measurable_const hdm
  -- (i) p_n-part: ∫ d_n dp_n = ∫ d_TV(κ_n, ·) dP (bridge (iii))
  have hv := MX03Support.version_eq_class_kernel hp hb hsc F A P (k n) (hP.2.2.1 (k n)) I hIn (κ n)
    (fun B hB => by rw [(hk n).1]; exact hκm n B hB)
    (fun B hB E hE => by rw [(hk n).1] at hE; exact hκv n B hB E hE)
  have hint_eq : ∫⁻ c, ENNReal.ofReal (d c) ∂(P.map (restrictCollar (F.choice (k n)))) =
      ∫⁻ u, ENNReal.ofReal (probabilityTV (κ n u : Measure (SmoothField I)) (P.map rI)) ∂P := by
    rw [lintegral_map hdm.ennreal_ofReal hrC]
    refine lintegral_congr_ae ?_
    filter_upwards [hv] with u hu
    exact congrArg ENNReal.ofReal (tv_congr hu).symm
  -- (ii) Markov under p_n
  have hmk := mul_meas_ge_le_lintegral₀ (μ := P.map (restrictCollar (F.choice (k n))))
    hdm.ennreal_ofReal.aemeasurable (ENNReal.ofReal (ε / 2))
  have hDD : (P.map (restrictCollar (F.choice (k n)))) D ≤
      (P.map (restrictCollar (F.choice (k n)))) {c | ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal (d c)} :=
    measure_mono fun c hc => ENNReal.ofReal_le_ofReal (le_of_lt hc)
  have hpD : (P.map (restrictCollar (F.choice (k n)))) D < ENNReal.ofReal δ2 := by
    by_contra hcon
    push_neg at hcon
    have h1 : ENNReal.ofReal (ε / 2 * δ2) ≤
        ∫⁻ c, ENNReal.ofReal (d c) ∂(P.map (restrictCollar (F.choice (k n)))) := by
      rw [ENNReal.ofReal_mul hε2.le]
      exact (mul_le_mul_right (hcon.trans hDD) _).trans hmk
    rw [hint_eq] at h1
    exact absurd (hN n hn) (not_lt.2 h1)
  -- (iii) the collar space of `k n` is that of the exhaustion entry `chN F n`
  have hle : (F.choice (k n)).region.collarPatch ≤ SP02Cond.colP F n := by
    intro x hx
    have hx' : x ∈ (F.choice (k n)).region.collars := hx
    rw [(hk n).2] at hx'
    show x ∈ ((SP02Cond.colP F n : TopologicalSpace.Opens ℝ) : Set ℝ)
    rw [SP02Cond.colP_coe]
    exact hx'
  have hρ : Measurable (SmoothField.restrict hle) := (SmoothField.continuous_restrict hle).measurable
  have hcomp : ∀ u : SmoothLocal, SmoothField.restrict hle (SP02Cond.Yn F n u) =
      restrictCollar (F.choice (k n)) u := fun u => SP05G4.restrict_restrict hle le_top u
  have hS : MeasurableSet (SmoothField.restrict hle ⁻¹' D) := hρ hDm
  have hpre : ∀ μ : Measure SmoothLocal, μ.map (restrictCollar (F.choice (k n))) D =
      μ.map (SP02Cond.Yn F n) (SmoothField.restrict hle ⁻¹' D) := fun μ => by
    rw [Measure.map_apply hrC hDm, Measure.map_apply (SP02Cond.measurable_Yn F n) hS]
    congr 1
    ext u
    show restrictCollar (F.choice (k n)) u ∈ D ↔ SmoothField.restrict hle (SP02Cond.Yn F n u) ∈ D
    rw [hcomp u]
  have hPS : (P.map (SP02Cond.Yn F n)) (SmoothField.restrict hle ⁻¹' D) < ENNReal.ofReal δ2 := by
    rw [← hpre P]; exact hpD
  have hRS := hline n _ hS hPS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL0 : L₀ ≤ L.val := by have := le_max_left L₀ 2; linarith
  have hLn : 2 * (n : ℝ) + 6 ≤ L.val := by have := le_max_right L₀ 2; linarith
  have hqS := hcan n L.val L.property hL0 hLn (ν L : Measure (SmoothPeriodic L.val)) inferInstance (hν L) _ hS hRS
  have hqD : ((ν L : Measure (SmoothPeriodic L.val)).map
      (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val)) D < ENNReal.ofReal (ε / 2) := by
    have heq : ((ν L : Measure (SmoothPeriodic L.val)).map
        (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val)) D =
        (((ν L : Measure (SmoothPeriodic L.val)).map (fun u : SmoothPeriodic L.val => u.val)).map
          (SP02Cond.Yn F n)) (SmoothField.restrict hle ⁻¹' D) := by
      rw [← hpre, Measure.map_map hrC measurable_subtype_coe]
      try rfl
    rw [heq]; exact hqS
  -- (iv) the ε-argument
  haveI : IsProbabilityMeasure ((ν L : Measure (SmoothPeriodic L.val)).map
      (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val)) :=
    (Measure.isProbabilityMeasure_map_iff (hrC.comp measurable_subtype_coe).aemeasurable).2 inferInstance
  show ∫⁻ c, ENNReal.ofReal (d c) ∂((ν L : Measure (SmoothPeriodic L.val)).map
      (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val)) ≤ ENNReal.ofReal ε
  calc ∫⁻ c, ENNReal.ofReal (d c) ∂((ν L : Measure (SmoothPeriodic L.val)).map
        (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val))
      ≤ ∫⁻ c, (ENNReal.ofReal (ε / 2) + D.indicator 1 c) ∂((ν L : Measure (SmoothPeriodic L.val)).map
        (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val)) := by
        refine lintegral_mono fun c => ?_
        by_cases hc : c ∈ D
        · rw [Set.indicator_of_mem hc, Pi.one_apply]
          exact (ENNReal.ofReal_le_one.2 (hd1 c)).trans le_add_self
        · rw [Set.indicator_of_notMem hc, add_zero]
          exact ENNReal.ofReal_le_ofReal (not_lt.1 hc)
    _ = ENNReal.ofReal (ε / 2) + ((ν L : Measure (SmoothPeriodic L.val)).map
        (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val)) D := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hDm]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add_right hqD.le _
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

end NlsGge.Spatial.MX03P8
end


/-!


(`physicalCollarKernel`, `AdmissibleExteriorFamily`, `restrictCollar`; APPROVED_WITH_RULING, NOT admitted), DEF-EXTERIOR
(frozen `ExteriorFamily`, `exteriorSigma`; scoped approval), DEF-TV (`probabilityTV`, admitted). -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial
open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Thermodynamic NlsGge.Probability

/-- `thm:MX-03` (canonical random-boundary independence). -/
theorem canonical_random_boundary_independence
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂) (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (k : ℕ → ℕ)
    (hk : ∀ n : ℕ, (F.choice (k n)).region.interior = Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) ∧
      (F.choice (k n)).region.collars =
        Set.Ioo (-(n + 1 : ℝ) - 1) (-(n + 1 : ℝ)) ∪ Set.Ioo (n + 1 : ℝ) ((n + 1 : ℝ) + 1))
    (x₀ x₁ : ℝ) (hx : x₀ < x₁) :
    let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo x₀ x₁, isOpen_Ioo⟩
    let rI : SmoothLocal → SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤)
    -- (1) conditional laws given the whole exterior `ℰ_{A_n}`, `A_n = (-(n+1), n+1)`
    (∃ κ : ℕ → SmoothLocal → ProbabilityMeasure (SmoothField I),
      (∀ (n : ℕ) (B : Set (SmoothField I)), MeasurableSet B →
        Measurable[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))]
          (fun u => (κ n u : Measure (SmoothField I)) B)) ∧
      (∀ (n : ℕ) (B : Set (SmoothField I)), MeasurableSet B →
        ∀ E : Set SmoothLocal, MeasurableSet[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))] E →
          (canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal) (E ∩ rI ⁻¹' B) =
            ∫⁻ u in E, (κ n u : Measure (SmoothField I)) B ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) ∧
      (∀ n : ℕ, Measurable[exteriorSigma (Set.Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))]
        (fun u => probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))) ∧
      (∀ᵐ u ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal),
        Tendsto (fun n => probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI)) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∫⁻ u, ENNReal.ofReal (probabilityTV (κ n u : Measure (SmoothField I))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))
            ∂(canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal)) atTop (𝓝 0)) ∧
    -- (2) `d_n` Borel, and the finite-period collar error with one padding constant `C`
    (∀ (n : ℕ) (hIn : I ≤ (F.choice (k n)).region.interiorPatch),
      Measurable (fun c : SmoothField (F.choice (k n)).region.collarPatch =>
        probabilityTV
          ((physicalCollarKernel hp hb hsc (F.choice (k n)).region (A.cutoff (k n)) (A.cell (k n)) c).map
            (SmoothField.restrict hIn))
          ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))) ∧
    ∃ C : ℝ, ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ hIn : I ≤ (F.choice (k n)).region.interiorPatch,
        ∀ L : {L : ℝ // 0 < L}, 4 * (n + 1 : ℝ) + C ≤ L.val →
          ∫⁻ c, ENNReal.ofReal (probabilityTV
              ((physicalCollarKernel hp hb hsc (F.choice (k n)).region (A.cutoff (k n)) (A.cell (k n)) c).map
                (SmoothField.restrict hIn))
              ((canonicalStaticLaw p b hp hb β hβ : Measure SmoothLocal).map rI))
            ∂((ν L : Measure (SmoothPeriodic L.val)).map
                (fun u : SmoothPeriodic L.val => restrictCollar (F.choice (k n)) u.val))
            ≤ ENNReal.ofReal ε := by
  intro I rI
  exact ⟨MX03P8.conclusion_one p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A k hk x₀ x₁ hx,
    MX03P8.conclusion_two p b hp hb β hβ a₀ a₂ ha₀ ha₂ hsc F A k hk x₀ x₁ hx⟩

end NlsGge.Spatial
end
