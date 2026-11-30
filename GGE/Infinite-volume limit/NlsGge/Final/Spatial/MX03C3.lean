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

-- ===== p8-mx03 INLINE p1-c3p/stage5/C3Final.lean =====
section

/-!
Target: `NlsGge.Spatial.MX03Support.collar_gaussian_window_equiv` (statement v2, p1-c3p/C3StatementV2.lean f56b8e54).
Contents: S0 `kernel_rect_large` (from frozen `SP05B5.gk_exterior_large`), S1 `kernel_window_shift` (from frozen
`T31B.conditional_law_condMeanM`), S4 `window_circle` / `collar_circle` (from frozen `K4Positive.localAC_all_V_eps`),
the two remaining sub-lemma STATEMENTS `S3Statement`, `S5Statement` (as `Prop`s, not assumed anywhere as facts), and S6
`collar_gaussian_window_equiv_of`: the C3 conclusion from S3 and S5 (explicit hypotheses, conditional assembly). -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03Support.C3
open MeasureTheory ProbabilityTheory
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3

/-- restriction of an interior shift to a smaller window is the window shift of the restrictions -/
theorem restrict_shiftInt (r : CollaredRegion) (I : TopologicalSpace.Opens ℝ) (hI : I ≤ r.interiorPatch)
    (w : SmoothField r.interiorPatch) (z : SmoothLocal) :
    SmoothField.restrict hI (NlsGge.SP03.K3Inputs.T31B.shiftInt r (w, z)) =
      NlsGge.SP03.K3Inputs.T31B.addSmoothField (SmoothField.restrict hI w)
        (SmoothField.restrict (le_top : I ≤ ⊤) z) := by
  apply SmoothField.ext
  funext x
  by_cases hx : x ∈ (I : Set ℝ)
  · have hxA : x ∈ (r.interiorPatch : Set ℝ) := hI hx
    simp [SmoothField.restrict, NlsGge.SP03.K3Inputs.T31B.shiftInt,
      NlsGge.SP03.K3Inputs.T31B.addSmoothField, Set.indicator_of_mem hx, Set.indicator_of_mem hxA]
  · simp [SmoothField.restrict, NlsGge.SP03.K3Inputs.T31B.addSmoothField, Set.indicator_of_notMem hx]

/-- translation by a fixed field is continuous (hence Borel) on `SmoothField V` -/
theorem continuous_addSmoothField_right {V : TopologicalSpace.Opens ℝ} (w : SmoothField V) :
    Continuous (fun v : SmoothField V => NlsGge.SP03.K3Inputs.T31B.addSmoothField v w) := by
  refine (SmoothField.continuous_iff_jet _).2 fun k => ?_
  simp only [NlsGge.SP03.K3Inputs.T31B.jet_add]
  exact (SmoothField.continuous_jet k).add continuous_const

/-- S0: for all large periods `L`, the canonical-circle kernel `q_A` satisfies the collar/interior rectangle identity
of the period-`L` Gaussian (frozen `SP05B5.gk_exterior_large` restricted to collar events). -/
theorem kernel_rect_large (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (L : ℝ) (hL : 0 < L), T₀ < L → PatchInCell r.paddedPatch L ∧
      ∀ Bc : Set (SmoothField r.collarPatch), MeasurableSet Bc →
        ∀ B : Set (SmoothField r.interiorPatch), MeasurableSet B →
          physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
              (NlsGge.SP03.K3Inputs.T31B.collarObs r L ⁻¹' Bc ∩
                NlsGge.SP03.K3Inputs.T31B.interiorObs r L ⁻¹' B) =
            ∫⁻ c in Bc, gaussianCollarKernel hp hb hsc r c B
              ∂((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
                (NlsGge.SP03.K3Inputs.T31B.collarObs r L)) := by
  obtain ⟨T₀, hT₀, h⟩ := NlsGge.Specification.SP05B5.gk_exterior_large hp hb hsc r
  refine ⟨T₀, hT₀, fun L hL hTL => ⟨(h L hL hTL).1, fun Bc hBc B hB => ?_⟩⟩
  have hcell := (h L hL hTL).1
  have hO : ∀ x ∈ ((r.collarPatch : TopologicalSpace.Opens ℝ) : Set ℝ),
      x ∈ Set.Icc (-(L / 2)) (L / 2) ∧ x ∉ r.interior := fun x hx =>
    ⟨Set.Ioo_subset_Icc_self (hcell (subset_closure (r.collars_subset_padded hx))),
      fun hi => Set.disjoint_left.mp (NlsGge.SP03.T14.interior_disjoint_collars r) hi hx⟩
  have hE : MeasurableSet[NlsGge.Specification.SP05B5.circExt r L]
      (NlsGge.SP03.K3Inputs.T31B.collarObs r L ⁻¹' Bc) :=
    (NlsGge.Specification.SP05B5.measurable_restrict_circExt r L r.collarPatch hO) hBc
  have key := (h L hL hTL).2 _ hE B hB
  calc physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
        (NlsGge.SP03.K3Inputs.T31B.collarObs r L ⁻¹' Bc ∩ NlsGge.SP03.K3Inputs.T31B.interiorObs r L ⁻¹' B)
      = ∫⁻ u in NlsGge.SP03.K3Inputs.T31B.collarObs r L ⁻¹' Bc,
          gaussianCollarKernel hp hb hsc r (NlsGge.SP03.K3Inputs.T31B.collarObs r L u) B
            ∂physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL := key
    _ = _ := (setLIntegral_map hBc (Kernel.measurable_coe _ hB)
          (NlsGge.SP03.K3Inputs.T31B.measurable_collarObs r L)).symm

/-- S1: at any period with the rectangle identity, for a.e. collar datum the window restriction of `q_A(c)` is the
window residual law translated by the window restriction of the lift `g(c)`, where `g ∘ r_C` is the conditional mean. -/
theorem kernel_window_shift (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion)
    (I : TopologicalSpace.Opens ℝ) (hIA : closure (I : Set ℝ) ⊆ r.interior) (L : ℝ) (hL : 0 < L)
    (hrect : ∀ Bc : Set (SmoothField r.collarPatch), MeasurableSet Bc →
        ∀ B : Set (SmoothField r.interiorPatch), MeasurableSet B →
          physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
              (NlsGge.SP03.K3Inputs.T31B.collarObs r L ⁻¹' Bc ∩
                NlsGge.SP03.K3Inputs.T31B.interiorObs r L ⁻¹' B) =
            ∫⁻ c in Bc, gaussianCollarKernel hp hb hsc r c B
              ∂((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
                (NlsGge.SP03.K3Inputs.T31B.collarObs r L))) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
      ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
    let hI : I ≤ r.interiorPatch := fun x hx => hIA (subset_closure hx)
    let γ := physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
    let M := NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL r.collarPatch
    ∃ g : SmoothField r.collarPatch → SmoothLocal, Measurable g ∧
      (∀ u : SmoothPeriodic L, (M u).val = g (NlsGge.SP03.K3Inputs.T31B.collarObs r L u)) ∧
      ∀ᵐ c ∂(γ.map (NlsGge.SP03.K3Inputs.T31B.collarObs r L)),
        (gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI) =
          ((γ.map (NlsGge.SP03.K3Inputs.T30.resField r L M)).map (SmoothField.restrict hI)).map
            (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v
              (SmoothField.restrict (le_top : I ≤ ⊤) (g c))) := by
  intro hI γ M
  obtain ⟨g, hg, hgM, hae⟩ := NlsGge.SP03.K3Inputs.T31B.conditional_law_condMeanM p b hp hb _ hsc r L hL
    (gaussianCollarKernel hp hb hsc r) hrect
  refine ⟨g, hg, hgM, ?_⟩
  filter_upwards [hae] with c hc
  have hr : Measurable (SmoothField.restrict hI) := (SmoothField.continuous_restrict hI).measurable
  have hs : Measurable (fun w => NlsGge.SP03.K3Inputs.T31B.shiftInt r (w, g c)) :=
    (NlsGge.SP03.K3Inputs.T31B.measurable_shiftInt r).comp (measurable_id.prodMk measurable_const)
  have ha : Measurable (fun v : SmoothField I => NlsGge.SP03.K3Inputs.T31B.addSmoothField v
      (SmoothField.restrict (le_top : I ≤ ⊤) (g c))) := (continuous_addSmoothField_right _).measurable
  rw [hc, Measure.map_map hr hs, Measure.map_map ha hr]
  congr 1
  funext w
  exact restrict_shiftInt r I hI w (g c)

/-- S4 (window): circle independence of the local Gaussian reference on a bounded window. -/
theorem window_circle (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (V : TopologicalSpace.Opens ℝ) (hV : Bornology.IsBounded (V : Set ℝ))
    (L₁ L₂ : ℝ) (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hc₁ : PatchInCell V L₁) (hc₂ : PatchInCell V L₂) :
    LocalGaussianReference p b hp hb sc hsc V L₁ h₁ ≪ LocalGaussianReference p b hp hb sc hsc V L₂ h₂ ∧
    LocalGaussianReference p b hp hb sc hsc V L₂ h₂ ≪ LocalGaussianReference p b hp hb sc hsc V L₁ h₁ :=
  NlsGge.SP03.K4Positive.localAC_all_V_eps (min L₁ L₂) (lt_min h₁ h₂) p b hp hb sc hsc V hV
    L₁ L₂ h₁ h₂ (min_le_left _ _) (min_le_right _ _) hc₁ hc₂

/-- S3 (sub-lemma STATEMENT, to be proved in stage 2): for all large periods, the window residual law of the
collar-conditioned S-Gaussian and the local Gaussian reference on the window are mutually absolutely continuous. -/
def S3Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion)
    (I : TopologicalSpace.Opens ℝ) (hIA : closure (I : Set ℝ) ⊆ r.interior),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
      ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
    let hI : I ≤ r.interiorPatch := fun x hx => hIA (subset_closure hx)
    ∃ T₁ : ℝ, ∀ (L : ℝ) (hL : 0 < L), T₁ < L →
      let F := ((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
        (NlsGge.SP03.K3Inputs.T30.resField r L
          (NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
            r.collarPatch))).map (SmoothField.restrict hI)
      F ≪ LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL ≪ F

/-- S5 (sub-lemma STATEMENT, offloaded; self-contained): on a period cell containing the padded region, for a.e.
collar datum `c`, translating the local Gaussian reference on the window by the window restriction of `g(c)` — for ANY
measurable `g` with `g ∘ r_C = condMeanM` (the conditional mean of the field given the collars) — gives a mutually
absolutely continuous law (Cameron–Martin, PB-18 via ST-07 clause 3 with a Gevrey cutoff). -/
def S5Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion)
    (I : TopologicalSpace.Opens ℝ) (hIA : closure (I : Set ℝ) ⊆ r.interior) (L : ℝ) (hL : 0 < L),
    PatchInCell r.paddedPatch L →
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
      ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
    ∀ g : SmoothField r.collarPatch → SmoothLocal, Measurable g →
      (∀ u : SmoothPeriodic L,
        (NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL r.collarPatch u).val =
          g (NlsGge.SP03.K3Inputs.T31B.collarObs r L u)) →
      ∀ᵐ c ∂((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
          (NlsGge.SP03.K3Inputs.T31B.collarObs r L)),
        (LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL).map
            (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (SmoothField.restrict (le_top : I ≤ ⊤) (g c))) ≪
          LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL ≪
          (LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL).map
            (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (SmoothField.restrict (le_top : I ≤ ⊤) (g c)))

/-- S6: the C3 conclusion (v2 statement, verbatim binders and conclusion) from the two sub-lemma statements. -/
theorem collar_gaussian_window_equiv_of (h3 : S3Statement) (h5 : S5Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (r : CollaredRegion) (I : TopologicalSpace.Opens ℝ)
    (hIA : closure (I : Set ℝ) ⊆ r.interior) :
    let hI : I ≤ r.interiorPatch := fun x hx => hIA (subset_closure hx)
    let γ := physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc
      (canonicalPatchPeriod r.paddedPatch) (canonicalPatchPeriod_pos r.paddedPatch)
    let rC : SmoothPeriodic (canonicalPatchPeriod r.paddedPatch) → SmoothField r.collarPatch :=
      fun u => SmoothField.restrict (le_top : r.collarPatch ≤ ⊤) u.1
    let ref := LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
      (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I)
    ∀ᵐ c ∂(γ.map rC),
      ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) ≪ ref ∧
      ref ≪ ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) := by
  intro hI γ rC ref
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  have hIb : Bornology.IsBounded (I : Set ℝ) := by
    refine Bornology.IsBounded.subset ?_ (subset_closure.trans hIA)
    unfold CollaredRegion.interior
    exact (Bornology.isBounded_biUnion_finset _).2 fun c _ => Metric.isBounded_Ioo _ _
  obtain ⟨T₀, hT₀, hk⟩ := kernel_rect_large p b hp hb β a₀ a₂ hsc r
  obtain ⟨T₁, h3L⟩ := h3 p b hp hb β a₀ a₂ hsc r I hIA
  set L : ℝ := max T₀ T₁ + 1 with hLdef
  have hTL : T₀ < L := by have := le_max_left T₀ T₁; linarith
  have hT1L : T₁ < L := by have := le_max_right T₀ T₁; linarith
  have hL : 0 < L := lt_trans hT₀ hTL
  obtain ⟨hcell, hrect⟩ := hk L hL hTL
  obtain ⟨g, hg, hgM, hae1⟩ := kernel_window_shift p b hp hb β a₀ a₂ hsc r I hIA L hL hrect
  have h3' := h3L L hL hT1L
  have h5' := h5 p b hp hb β a₀ a₂ hsc r I hIA L hL hcell g hg hgM
  -- window circle change
  have hIpad : (I : Set ℝ) ⊆ (r.paddedPatch : Set ℝ) := fun x hx => r.interior_subset_padded (hI hx)
  have hcI : PatchInCell I L := (closure_mono hIpad).trans hcell
  have hW := window_circle p b hp hb _ hsc I hIb L (canonicalPatchPeriod I) hL (canonicalPatchPeriod_pos I) hcI
    (patchInCell_canonicalPatchPeriod I hIb)
  -- collar circle change
  have hpadb : Bornology.IsBounded (r.paddedPatch : Set ℝ) :=
    (Metric.isBounded_Ioo (-(L / 2)) (L / 2)).subset (subset_closure.trans hcell)
  have hcolsub : (r.collarPatch : Set ℝ) ⊆ (r.paddedPatch : Set ℝ) := fun x hx => r.collars_subset_padded hx
  have hcolT : PatchInCell r.collarPatch (canonicalPatchPeriod r.paddedPatch) :=
    (closure_mono hcolsub).trans (patchInCell_canonicalPatchPeriod r.paddedPatch hpadb)
  have hcolL : PatchInCell r.collarPatch L := (closure_mono hcolsub).trans hcell
  have hcolb : Bornology.IsBounded (r.collarPatch : Set ℝ) := hpadb.subset hcolsub
  have hC := window_circle p b hp hb _ hsc r.collarPatch hcolb (canonicalPatchPeriod r.paddedPatch) L
    (canonicalPatchPeriod_pos r.paddedPatch) hL hcolT hcolL
  have hall : ∀ᵐ c ∂((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
      (NlsGge.SP03.K3Inputs.T31B.collarObs r L)),
      ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) ≪ ref ∧
      ref ≪ ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) := by
    filter_upwards [hae1, h5'] with c h1 h5c
    rw [h1]
    have hadd : Measurable (fun v : SmoothField I => NlsGge.SP03.K3Inputs.T31B.addSmoothField v
        (SmoothField.restrict (le_top : I ≤ ⊤) (g c))) := (continuous_addSmoothField_right _).measurable
    exact ⟨((h3'.1.map hadd).trans h5c.1).trans hW.1, (hW.2.trans h5c.2).trans (h3'.2.map hadd)⟩
  exact hC.1.ae_le hall

end NlsGge.Spatial.MX03Support.C3
end

/-!
and the v3 assembly conditional only on `S5Statement`.  Zero sorry. ===== -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03Support.C3
open MeasureTheory ProbabilityTheory
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3

/-- a region with the single component `c` is `singleRegion c` -/
theorem eq_singleRegion (r : CollaredRegion) (c : RationalCollaredInterval) (hr : r.components = {c}) :
    r = NlsGge.SP03.HC37.singleRegion c := by
  cases r with
  | mk comps hd =>
    simp only at hr
    subst hr
    rfl

/-- on an empty window every law is absolutely continuous w.r.t. every probability (one-point space) -/
theorem ac_of_window_empty (I : TopologicalSpace.Opens ℝ) (h : ¬ (I : Set ℝ).Nonempty)
    (μ ν : Measure (SmoothField I)) [IsProbabilityMeasure ν] : μ ≪ ν := by
  have hsub : ∀ u v : SmoothField I, u = v := fun u v => SmoothField.ext (funext fun x =>
    (u.zero_off x (fun hx => h ⟨x, hx⟩)).trans (v.zero_off x (fun hx => h ⟨x, hx⟩)).symm)
  intro s hs
  rcases s.eq_empty_or_nonempty with hse | ⟨u, hu⟩
  · rw [hse]; exact measure_empty
  · have hsu : s = Set.univ := Set.eq_univ_of_forall fun v => hsub u v ▸ hu
    rw [hsu, measure_univ] at hs
    exact absurd hs one_ne_zero

/-- S3, single-component form (statement): as `S3Statement` with `r.components = {c}`. -/
def S3StatementV3 : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion)
    (c : RationalCollaredInterval) (hr : r.components = {c})
    (I : TopologicalSpace.Opens ℝ) (hIA : closure (I : Set ℝ) ⊆ r.interior),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
      ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
    let hI : I ≤ r.interiorPatch := fun x hx => hIA (subset_closure hx)
    ∃ T₁ : ℝ, ∀ (L : ℝ) (hL : 0 < L), T₁ < L →
      let F := ((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
        (NlsGge.SP03.K3Inputs.T30.resField r L
          (NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
            r.collarPatch))).map (SmoothField.restrict hI)
      F ≪ LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL ∧
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL ≪ F

/-- **S3 (single component)**, from frozen `K4Positive.localRef_equiv_resField_eps`. -/
theorem s3_single : S3StatementV3 := by
  intro p b hp hb β a₀ a₂ hsc r c hr I hIA
  obtain rfl := eq_singleRegion r c hr
  intro hI
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  have hpadb : Bornology.IsBounded ((NlsGge.SP03.HC37.singleRegion c).paddedPatch : Set ℝ) := by
    show Bornology.IsBounded (CollaredRegion.padded (NlsGge.SP03.HC37.singleRegion c))
    unfold CollaredRegion.padded
    exact (Bornology.isBounded_biUnion_finset _).2 fun d _ => Metric.isBounded_Ioo _ _
  set T := canonicalPatchPeriod (NlsGge.SP03.HC37.singleRegion c).paddedPatch with hTdef
  have hcellT := patchInCell_canonicalPatchPeriod _ hpadb
  refine ⟨max 1 T, fun L hL hTL => ?_⟩
  have h1L : (1 : ℝ) ≤ L := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hTL)
  have hTL' : T ≤ L := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hTL)
  have hcell : PatchInCell (NlsGge.SP03.HC37.singleRegion c).paddedPatch L :=
    hcellT.trans (Set.Ioo_subset_Ioo (by linarith) (by linarith))
  have hIb : Bornology.IsBounded (I : Set ℝ) := by
    refine Bornology.IsBounded.subset ?_ (subset_closure.trans hIA)
    unfold CollaredRegion.interior
    exact (Bornology.isBounded_biUnion_finset _).2 fun d _ => Metric.isBounded_Ioo _ _
  intro F
  haveI : IsProbabilityMeasure F := by
    show IsProbabilityMeasure (Measure.map _ _); infer_instance
  by_cases hne : (I : Set ℝ).Nonempty
  · have hcl : closure (I : Set ℝ) ⊆ c.interior := fun x hx => by
      have := hIA hx
      simpa [CollaredRegion.interior, NlsGge.SP03.HC37.singleRegion] using this
    have h := NlsGge.SP03.K4Positive.localRef_equiv_resField_eps hp hb hsc 1 one_pos I hIb hne c hcl
      L hL h1L hcell
    have hM : Measurable (NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
        (NlsGge.SP03.HC37.singleRegion c).collarPatch) :=
      NlsGge.SP03.T14.measurable_condMeanM p b hp hb _ hsc L hL _
    have hres := NlsGge.SP03.K3Inputs.T30.measurable_resField (NlsGge.SP03.HC37.singleRegion c) L _ hM
    have hr' : Measurable (SmoothField.restrict hI) := (SmoothField.continuous_restrict hI).measurable
    have hF : F = (physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
        (NlsGge.SP03.T24C.resField I (NlsGge.SP03.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
          (NlsGge.SP03.HC37.singleRegion c).collarPatch)) := by
      show ((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map _).map _ = _
      rw [Measure.map_map hr' hres]
      congr 1
      funext u
      exact NlsGge.SP03.T27.restrict_restrict _ hI _
    rw [hF]
    exact ⟨h.2, h.1⟩
  · exact ⟨ac_of_window_empty I hne _ _, ac_of_window_empty I hne _ _⟩

end NlsGge.Spatial.MX03Support.C3
end

set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03Support.C3
open MeasureTheory ProbabilityTheory
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3

/-- S6 (v3): the C3 v3 conclusion from S5 only (S3 is proved: `s3_single`). -/
theorem collar_gaussian_window_equiv_v3_of (h5 : S5Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (r : CollaredRegion) (c : RationalCollaredInterval) (hr : r.components = {c}) (I : TopologicalSpace.Opens ℝ)
    (hIA : closure (I : Set ℝ) ⊆ r.interior) :
    let hI : I ≤ r.interiorPatch := fun x hx => hIA (subset_closure hx)
    let γ := physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc
      (canonicalPatchPeriod r.paddedPatch) (canonicalPatchPeriod_pos r.paddedPatch)
    let rC : SmoothPeriodic (canonicalPatchPeriod r.paddedPatch) → SmoothField r.collarPatch :=
      fun u => SmoothField.restrict (le_top : r.collarPatch ≤ ⊤) u.1
    let ref := LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
      (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I)
    ∀ᵐ c ∂(γ.map rC),
      ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) ≪ ref ∧
      ref ≪ ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) := by
  intro hI γ rC ref
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  have hIb : Bornology.IsBounded (I : Set ℝ) := by
    refine Bornology.IsBounded.subset ?_ (subset_closure.trans hIA)
    unfold CollaredRegion.interior
    exact (Bornology.isBounded_biUnion_finset _).2 fun c _ => Metric.isBounded_Ioo _ _
  obtain ⟨T₀, hT₀, hk⟩ := kernel_rect_large p b hp hb β a₀ a₂ hsc r
  obtain ⟨T₁, h3L⟩ := s3_single p b hp hb β a₀ a₂ hsc r c hr I hIA
  set L : ℝ := max T₀ T₁ + 1 with hLdef
  have hTL : T₀ < L := by have := le_max_left T₀ T₁; linarith
  have hT1L : T₁ < L := by have := le_max_right T₀ T₁; linarith
  have hL : 0 < L := lt_trans hT₀ hTL
  obtain ⟨hcell, hrect⟩ := hk L hL hTL
  obtain ⟨g, hg, hgM, hae1⟩ := kernel_window_shift p b hp hb β a₀ a₂ hsc r I hIA L hL hrect
  have h3' := h3L L hL hT1L
  have h5' := h5 p b hp hb β a₀ a₂ hsc r I hIA L hL hcell g hg hgM
  -- window circle change
  have hIpad : (I : Set ℝ) ⊆ (r.paddedPatch : Set ℝ) := fun x hx => r.interior_subset_padded (hI hx)
  have hcI : PatchInCell I L := (closure_mono hIpad).trans hcell
  have hW := window_circle p b hp hb _ hsc I hIb L (canonicalPatchPeriod I) hL (canonicalPatchPeriod_pos I) hcI
    (patchInCell_canonicalPatchPeriod I hIb)
  -- collar circle change
  have hpadb : Bornology.IsBounded (r.paddedPatch : Set ℝ) :=
    (Metric.isBounded_Ioo (-(L / 2)) (L / 2)).subset (subset_closure.trans hcell)
  have hcolsub : (r.collarPatch : Set ℝ) ⊆ (r.paddedPatch : Set ℝ) := fun x hx => r.collars_subset_padded hx
  have hcolT : PatchInCell r.collarPatch (canonicalPatchPeriod r.paddedPatch) :=
    (closure_mono hcolsub).trans (patchInCell_canonicalPatchPeriod r.paddedPatch hpadb)
  have hcolL : PatchInCell r.collarPatch L := (closure_mono hcolsub).trans hcell
  have hcolb : Bornology.IsBounded (r.collarPatch : Set ℝ) := hpadb.subset hcolsub
  have hC := window_circle p b hp hb _ hsc r.collarPatch hcolb (canonicalPatchPeriod r.paddedPatch) L
    (canonicalPatchPeriod_pos r.paddedPatch) hL hcolT hcolL
  have hall : ∀ᵐ c ∂((physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL).map
      (NlsGge.SP03.K3Inputs.T31B.collarObs r L)),
      ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) ≪ ref ∧
      ref ≪ ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) := by
    filter_upwards [hae1, h5'] with c h1 h5c
    rw [h1]
    have hadd : Measurable (fun v : SmoothField I => NlsGge.SP03.K3Inputs.T31B.addSmoothField v
        (SmoothField.restrict (le_top : I ≤ ⊤) (g c))) := (continuous_addSmoothField_right _).measurable
    exact ⟨((h3'.1.map hadd).trans h5c.1).trans hW.1, (hW.2.trans h5c.2).trans (h3'.2.map hadd)⟩
  exact hC.1.ae_le hall

end NlsGge.Spatial.MX03Support.C3
end

/-!
restriction of a finite-Cameron–Martin-energy field preserves it up to equivalence.  Zero sorry.
Ingredients (frozen T): `gaussian_support` (Γ with γ_L.map K = Γ, coefficient identity), uniqueness
`physicalFourierGaussian_existsUnique_lift`, CM range characterization `physicalFourierGaussian_existsUnique_cameronMartin`,
`hilbertSmooth` (+ `_eq_of_fourier`, `measurable_hilbertSmooth`, SP03Assembly `hilbertSmooth_add_apply`), PB-18 pushed
forward `SP03.HC36.map_translate_equivalent`. ===== -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03Support.C3
open MeasureTheory ProbabilityTheory
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification

/-- **S5-e.** -/
theorem cm_window_translate (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (I : TopologicalSpace.Opens ℝ) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
    ∀ x₀ : GaussianHilbert (evenSeries sc) L 1,
      NlsGge.Probability.cmPhysicalEnergy (evenSeries sc) L
          (NlsGge.Probability.cmPhysicalCoefficients (evenSeries sc) L 1 x₀) < ⊤ →
      (LocalGaussianReference p b hp hb sc hsc I L hL).map
          (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (SmoothField.restrict (le_top : I ≤ ⊤)
            (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth (lt_trans (by norm_num) hp) hb hsc 1 hL x₀).val)) ≪
        LocalGaussianReference p b hp hb sc hsc I L hL ∧
      LocalGaussianReference p b hp hb sc hsc I L hL ≪
        (LocalGaussianReference p b hp hb sc hsc I L hL).map
          (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (SmoothField.restrict (le_top : I ≤ ⊤)
            (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth (lt_trans (by norm_num) hp) hb hsc 1 hL x₀).val)) := by
  intro x₀ hE
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := ⟨hsc.evenSeries_pos hp₀⟩
  set hS := NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL with hSdef
  set γ := physicalGaussianLaw p b hp hb sc hsc L hL with hγdef
  -- the period-L Gaussian Hilbert law and its sample map
  obtain ⟨_, _, _, _, _, _, Γ, hΓ, _⟩ := gaussian_support p b hp hb sc hsc L hL 1 (by norm_num)
  rcases hΓ with ⟨hprob, hcoord, hrep, _⟩
  obtain ⟨_, _, K, _, _, hK, _, _, hmap, hsample, _⟩ := hrep
  -- the canonical CM data, and identification with Γ by uniqueness of the lift
  obtain ⟨Γc, ⟨hcp, hcmap, hG, hcenter, _, _, hrange⟩, _⟩ :=
    NlsGge.Probability.physicalFourierGaussian_existsUnique_cameronMartin (evenSeries sc) L hL 1 (by norm_num)
  obtain ⟨Γ0, _, hu0⟩ :=
    NlsGge.Probability.physicalFourierGaussian_existsUnique_lift (evenSeries sc) L hL 1 (by norm_num)
  have hΓΓc : Γ = Γc := (hu0 Γ ⟨hprob, hcoord⟩).trans (hu0 Γc ⟨hcp, hcmap⟩).symm
  subst hΓΓc
  haveI hGi : @IsGaussian (GaussianHilbert (evenSeries sc) L 1) _ _
      (inferInstance : NormedSpace ℝ (GaussianHilbert (evenSeries sc) L 1)).toModule _ Γ := hG
  haveI : IsProbabilityMeasure Γ := hprob
  -- x₀ is a CM vector
  obtain ⟨v, hv⟩ := (hrange x₀).2 hE
  -- γ = Γ.map hS
  have hSm : Measurable hS := NlsGge.Thermodynamic.GaussianLocalization.measurable_hilbertSmooth hp₀ hb hsc 1 hL
  have hγΓ : γ = Γ.map hS := by
    rw [← hmap, Measure.map_map hSm hK]
    conv_lhs => rw [← Measure.map_id (μ := γ)]
    refine Measure.map_congr ?_
    filter_upwards [hsample] with u hu
    exact (NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth_eq_of_fourier hp₀ hb hsc 1 hL (K u) u hu).symm
  -- the window observable
  set R : SmoothPeriodic L → SmoothField I := fun u => SmoothField.restrict (le_top : I ≤ ⊤) u.val with hRdef
  have hRm : Measurable R := (measurable_periodicPatchRestriction I L)
  have hLGR : LocalGaussianReference p b hp hb sc hsc I L hL = Γ.map (R ∘ hS) := by
    show γ.map R = _
    rw [hγΓ, Measure.map_map hRm hSm]
  set w : SmoothField I := SmoothField.restrict (le_top : I ≤ ⊤) (hS x₀).val with hwdef
  have hadd : Measurable (fun z : SmoothField I => NlsGge.SP03.K3Inputs.T31B.addSmoothField z w) :=
    (continuous_addSmoothField_right w).measurable
  have hshift : (Γ.map (R ∘ hS)).map (fun z => NlsGge.SP03.K3Inputs.T31B.addSmoothField z w) =
      (Γ.map (fun x => x + x₀)).map (R ∘ hS) := by
    rw [Measure.map_map hadd (hRm.comp hSm), Measure.map_map (hRm.comp hSm) (measurable_add_const _)]
    congr 1
    funext x
    apply SmoothField.ext
    funext z
    simp only [Function.comp, hRdef, hwdef]
    by_cases hz : z ∈ (I : Set ℝ)
    · simp only [SmoothField.restrict, NlsGge.SP03.K3Inputs.T31B.addSmoothField, Set.indicator_of_mem hz]
      exact (NlsGge.Specification.SP03Assembly.hilbertSmooth_add_apply hp₀ hb hsc hL x x₀ z).symm
    · simp [SmoothField.restrict, NlsGge.SP03.K3Inputs.T31B.addSmoothField, Set.indicator_of_notMem hz]
  have hT := NlsGge.SP03.HC36.map_translate_equivalent Γ hcenter v (R ∘ hS) (hRm.comp hSm)
  have hx : (fun x => x + NlsGge.Probability.cameronMartinInclusion Γ v) = (fun x => x + x₀) := by
    funext x; exact congrArg (x + ·) hv
  rw [hx] at hT
  rw [hLGR, hshift]
  exact hT

end NlsGge.Spatial.MX03Support.C3
end

/-!
S5 in u-form.  No placeholder proofs. ===== -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03Support.C3
open MeasureTheory ProbabilityTheory Filter Topology
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3
open scoped ContDiff

/-- **S5-d′.** For a smooth field `m` and a smooth cutoff `χ` supported in the cell `(-L/2, L/2)` and equal to `1` on
the window, finite intrinsic energy of `χ·m` on the circle `L` makes the translate of the window reference by the window
restriction of `m` mutually absolutely continuous with it. -/
theorem cm_window_translate_local (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (L : ℝ) (hL : 0 < L) (I : TopologicalSpace.Opens ℝ) (hIc : (I : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (L / 2))
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Set.Ioo (-(L / 2)) (L / 2))
    (hχI : ∀ x ∈ (I : Set ℝ), χ x = 1) (m : SmoothLocal)
    (hE : NlsGge.Thermodynamic.GaussianLocalization.intrinsicEnergy (evenSeries sc)
      (hsc.evenSeries_pos (lt_trans (by norm_num) hp)) L
      (NlsGge.Thermodynamic.GaussianLocalization.localizedField χ 0 m.toFun) < ⊤) :
    (LocalGaussianReference p b hp hb sc hsc I L hL).map
        (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (SmoothField.restrict (le_top : I ≤ ⊤) m)) ≪
      LocalGaussianReference p b hp hb sc hsc I L hL ∧
    LocalGaussianReference p b hp hb sc hsc I L hL ≪
      (LocalGaussianReference p b hp hb sc hsc I L hL).map
        (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (SmoothField.restrict (le_top : I ≤ ⊤) m)) := by
  have hp₀ : 0 < p := lt_trans (by norm_num) hp
  have hS' : ∀ r, 0 < evenSeries sc r := hsc.evenSeries_pos hp₀
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries sc ξ) := ⟨hS'⟩
  set f : ℝ → ℂ := NlsGge.Thermodynamic.GaussianLocalization.localizedField χ 0 m.toFun with hfdef
  have hfc : ContDiff ℝ ∞ f :=
    (Complex.ofRealCLM.contDiff.comp hχ).mul
      ((SmoothField.contDiff_toFun m).comp (contDiff_id.add contDiff_const))
  have hfsupp : tsupport f ⊆ tsupport χ := closure_mono fun x hx h0 => hx (by
    simp only [hfdef, NlsGge.Thermodynamic.GaussianLocalization.localizedField, h0, Complex.ofReal_zero,
      zero_mul])
  have hfs : tsupport f ⊆ Set.Ioo (-(L / 2)) (L / 2) := hfsupp.trans hχs
  have hfs' : tsupport f ⊆ Set.Ioo (-(L / 2)) (-(L / 2) + L) := by
    rw [show -(L / 2) + L = L / 2 by ring]; exact hfs
  have hz : ∀ y, y ∉ Set.Ioo (-(L / 2)) (L / 2) → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hfs h))
  -- the periodic lift of `f`
  let F : SmoothPeriodic L :=
    ⟨SmoothField.ofContDiff (cellPeriodicLift L (-(L / 2)) hL f)
      (NlsGge.Specification.SP04O3E.contDiff_cellPeriodicLift L (-(L / 2)) hL f hfc hfs'),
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
    NlsGge.SP03.T4.smoothFourierCoefficients_eq_cellFourierCoeff L hL F f hfs hag
  -- a CM-energy-finite Hilbert vector with the same coefficients
  obtain ⟨Γ, -, -, hG, v, hv, -⟩ :=
    NlsGge.Thermodynamic.GaussianLocalization.exists_supported_cameronMartin (evenSeries sc) hS' hL f hE
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : GaussianHilbert (evenSeries sc) L 1,
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries sc) L 1 x₀ = cellFourierCoeff L f := ⟨_, hv⟩
  have hEx : NlsGge.Probability.cmPhysicalEnergy (evenSeries sc) L
      (NlsGge.Probability.cmPhysicalCoefficients (evenSeries sc) L 1 x₀) < ⊤ := by
    rw [hx₀]
    exact lt_of_eq_of_lt
      (NlsGge.Thermodynamic.GaussianLocalization.physicalCMEnergy_cell_eq (evenSeries sc) hS' L f) hE
  have hFx : NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth hp₀ hb hsc 1 hL x₀ = F :=
    NlsGge.Thermodynamic.GaussianLocalization.hilbertSmooth_eq_of_fourier hp₀ hb hsc 1 hL x₀ F
      (hx₀.trans hcoef.symm)
  have hrestr : SmoothField.restrict (le_top : I ≤ ⊤) F.val = SmoothField.restrict (le_top : I ≤ ⊤) m := by
    apply SmoothField.ext
    funext z
    by_cases hzI : z ∈ (I : Set ℝ)
    · have hzo : z ∈ Set.Ioo (-(L / 2)) (-(L / 2) + L) := by
        have := hIc hzI; exact ⟨this.1, by linarith [this.2]⟩
      simp only [SmoothField.restrict, Set.indicator_of_mem hzI]
      show cellPeriodicLift L (-(L / 2)) hL f z = m.toFun z
      rw [cellPeriodicLift_eq_of_mem_Ioo L (-(L / 2)) hL f hzo]
      simp [hfdef, NlsGge.Thermodynamic.GaussianLocalization.localizedField, hχI z hzI]
    · simp [SmoothField.restrict, Set.indicator_of_notMem hzI]
  have h := cm_window_translate p b hp hb sc hsc L hL I x₀ hEx
  rw [hFx, hrestr] at h
  exact h

/-- **S5 (u-form, single component).** On a period cell containing the padded region (`1 ≤ L`), for a.e. sample the
translate of the window reference by the window restriction of the collar-conditional mean is mutually absolutely
continuous with it. -/
theorem s5u (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (r : CollaredRegion)
    (c : RationalCollaredInterval) (hr : r.components = {c})
    (I : TopologicalSpace.Opens ℝ) (hIA : closure (I : Set ℝ) ⊆ r.interior) (L : ℝ) (hL : 0 < L)
    (hcell : PatchInCell r.paddedPatch L) (hL1 : 1 ≤ L) :
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
      ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
    ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      (LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL).map
          (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (SmoothField.restrict (le_top : I ≤ ⊤)
            (NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
              r.collarPatch u).val)) ≪
        LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL ∧
      LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL ≪
        (LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I L hL).map
          (fun v => NlsGge.SP03.K3Inputs.T31B.addSmoothField v (SmoothField.restrict (le_top : I ≤ ⊤)
            (NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
              r.collarPatch u).val)) := by
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  obtain rfl := eq_singleRegion r c hr
  -- geometry: A = c.interior = Ioo l r', inside the cell
  have hAeq : (NlsGge.SP03.HC37.singleRegion c).interior = Set.Ioo (c.left : ℝ) c.right := by
    simp [CollaredRegion.interior, NlsGge.SP03.HC37.singleRegion, RationalCollaredInterval.interior]
  have hlr : (c.left : ℝ) < c.right := by exact_mod_cast c.left_lt_right
  have hAcell : Set.Icc (c.left : ℝ) c.right ⊆ Set.Ioo (-(L / 2)) (L / 2) := by
    intro x hx
    apply hcell
    apply subset_closure
    show x ∈ ⋃ d ∈ (NlsGge.SP03.HC37.singleRegion c).components, d.padded
    refine Set.mem_iUnion₂.mpr ⟨c, Finset.mem_singleton_self c, ?_⟩
    simp only [RationalCollaredInterval.padded, Set.mem_Ioo, Rat.cast_sub, Rat.cast_add]
    have hl : (0 : ℝ) < (c.leftWidth : ℝ) := by exact_mod_cast c.leftWidth_pos
    have hw : (0 : ℝ) < (c.rightWidth : ℝ) := by exact_mod_cast c.rightWidth_pos
    constructor <;> linarith [hx.1, hx.2]
  have hIA' : closure (I : Set ℝ) ⊆ Set.Ioo (c.left : ℝ) c.right := hAeq ▸ hIA
  have hIb : Bornology.IsBounded (I : Set ℝ) :=
    (Metric.isBounded_Ioo _ _).subset (subset_closure.trans hIA')
  obtain ⟨δ, hδ, hth⟩ := hIb.isCompact_closure.exists_thickening_subset_open isOpen_Ioo hIA'
  set K := closure (I : Set ℝ) with hKdef
  -- Gevrey cutoffs
  set σ : ℝ := (1 + p / 2) / 2 with hσdef
  have hσ1 : 1 < σ := by rw [hσdef]; linarith
  have hσp : σ < p / 2 := by rw [hσdef]; linarith
  have hcut := ((NlsGge.InfiniteVolume.Analysis.compact_gevrey_cutoffs).2 σ hσ1).1
  have hth3 : Metric.thickening (δ / 3) K ⊆ Metric.thickening δ K := Metric.thickening_mono (by linarith) K
  have hth23 : Metric.thickening (2 * δ / 3) K ⊆ Metric.thickening δ K := Metric.thickening_mono (by linarith) K
  obtain ⟨χ, hχd, hχcs, hχts, -, hχ1, Cχ, hCχ1, hCχ⟩ := hcut (I : Set ℝ) (Metric.thickening (δ / 3) K) hIb
    (by rw [Metric.isOpen_thickening.interior_eq]; exact Metric.self_subset_thickening (by positivity) K)
  rw [Metric.isOpen_thickening.interior_eq] at hχts
  obtain ⟨ζ, hζd, hζcs, hζts, -, hζ1, Cζ, hCζ1, hCζ⟩ := hcut (Metric.thickening (δ / 3) K)
    (Metric.thickening (2 * δ / 3) K) hIb.isCompact_closure.isBounded.thickening
    (by
      rw [Metric.isOpen_thickening.interior_eq]
      exact (Metric.closure_thickening_subset_cthickening _ _).trans
        (Metric.cthickening_subset_thickening' (by positivity) (by linarith) K))
  rw [Metric.isOpen_thickening.interior_eq] at hζts
  have hχA : tsupport χ ⊆ Set.Ioo (c.left : ℝ) c.right := hχts.trans (hth3.trans hth)
  have hζA : tsupport ζ ⊆ Set.Ioo (c.left : ℝ) c.right := hζts.trans (hth23.trans hth)
  have hpad : ∃ V ∈ 𝓝ˢ (tsupport χ), ∀ x ∈ V, ζ x = 1 :=
    ⟨Metric.thickening (δ / 3) K, Metric.isOpen_thickening.mem_nhdsSet.2 hχts, hζ1⟩
  obtain ⟨sys⟩ := NlsGge.SP03.T15.exists_gevreyCutoffSystem σ hσ1
  -- disjointness from the periodized collars
  have hdisj : Disjoint (Set.Ioo ((c.left : ℝ) + 0) ((c.right : ℝ) + 0))
      (NlsGge.SP03.T11R.periodizeOpen L (NlsGge.SP03.HC37.singleRegion c).collarPatch : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hx hxO
    obtain ⟨k, hk⟩ := hxO
    simp only [add_zero] at hx
    have hxcell : x ∈ Set.Ioo (-(L / 2)) (L / 2) := hAcell ⟨hx.1.le, hx.2.le⟩
    have hkcol : x + k * L ∈ (NlsGge.SP03.HC37.singleRegion c).collars := hk
    have hkpad : x + k * L ∈ Set.Ioo (-(L / 2)) (L / 2) :=
      hcell (subset_closure ((NlsGge.SP03.HC37.singleRegion c).collars_subset_padded hkcol))
    have hk0 : k = 0 := by
      by_contra hk0
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have := Int.one_le_abs hk0; exact_mod_cast this
      have h2 : |(k : ℝ) * L| < L := by
        rw [abs_lt]; constructor <;> linarith [hxcell.1, hxcell.2, hkpad.1, hkpad.2]
      rw [abs_mul, abs_of_pos hL] at h2
      nlinarith
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at hkcol
    have hxint : x ∈ (NlsGge.SP03.HC37.singleRegion c).interior := hAeq ▸ hx
    exact Set.disjoint_left.mp (NlsGge.SP03.T14.interior_disjoint_collars _) hxint hkcol
  obtain ⟨C, -, hg2⟩ := NlsGge.SP03.T11R.g2_shift_energy_uniform p b hp hb (physicalCorrection β a₀ a₂) hsc
    σ hσ1 hσp sys 1 (by norm_num) c.left c.right hlr χ ζ ⟨⟨hχd, Cχ, hCχ1, hCχ⟩, hχcs⟩
    ⟨⟨hζd, Cζ, hCζ1, hCζ⟩, hζcs⟩ hχA hζA hpad L hL
    ⟨-(L / 2), fun x hx => by have := hAcell hx; exact ⟨this.1, by linarith [this.2]⟩⟩
  have hE := (hg2 L hL hL1 0 (NlsGge.SP03.HC37.singleRegion c).collarPatch hdisj).1
  have hIc : (I : Set ℝ) ⊆ Set.Ioo (-(L / 2)) (L / 2) := fun x hx =>
    hAcell ⟨(hIA' (subset_closure hx)).1.le, (hIA' (subset_closure hx)).2.le⟩
  filter_upwards [hE] with u hu
  exact cm_window_translate_local p b hp hb _ hsc L hL I hIc χ hχd (hχA.trans fun x hx =>
    hAcell ⟨hx.1.le, hx.2.le⟩) (fun x hx => hχ1 x hx)
    (NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb (physicalCorrection β a₀ a₂) hsc L hL
      (NlsGge.SP03.HC37.singleRegion c).collarPatch u).val hu

end NlsGge.Spatial.MX03Support.C3
end

/-!


interior law restricted to a smaller target is a Cameron-Martin translation of the intrinsic centered fluctuation,
which lies in the same local Gaussian equivalence class as the unconditioned target law.  Objects: DEF-LOCAL-KERNEL r3
`gaussianCollarKernel` (q_A; frozen SP01FullAssembly block = DEF-SPEC-CLASS r3 3bd4ea2b, APPROVED_WITH_RULING, NOT
admitted), DEF-GAUSSIAN-CLASS `LocalGaussianReference`/`canonicalPatchPeriod` (ADMITTED), FP Gaussian
`physicalGaussianLaw`. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03Support
open MeasureTheory ProbabilityTheory
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3

/-- C3: for every collared region `r` and every bounded open window `I` with `closure I ⊆ A = r.interior`, for
almost every collar datum `c` under the collar marginal of the S-Gaussian on the kernel's own circle, the window
restriction of the Gaussian collar kernel `q_A(c, ·)` and the unconditioned local Gaussian reference on `I` are
mutually absolutely continuous. -/
theorem collar_gaussian_window_equiv
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (a₀ a₂ : ℝ)
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (r : CollaredRegion) (c : RationalCollaredInterval) (hr : r.components = {c}) (I : TopologicalSpace.Opens ℝ)
    (hIA : closure (I : Set ℝ) ⊆ r.interior) :
    let hI : I ≤ r.interiorPatch := fun x hx => hIA (subset_closure hx)
    let γ := physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc
      (canonicalPatchPeriod r.paddedPatch) (canonicalPatchPeriod_pos r.paddedPatch)
    let rC : SmoothPeriodic (canonicalPatchPeriod r.paddedPatch) → SmoothField r.collarPatch :=
      fun u => SmoothField.restrict (le_top : r.collarPatch ≤ ⊤) u.1
    let ref := LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc I
      (canonicalPatchPeriod I) (canonicalPatchPeriod_pos I)
    ∀ᵐ c ∂(γ.map rC),
      ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) ≪ ref ∧
      ref ≪ ((gaussianCollarKernel hp hb hsc r c).map (SmoothField.restrict hI)) := by
  intro hI γ rC ref
  letI : Fact (∀ ξ : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) ξ) :=
    ⟨hsc.evenSeries_pos (lt_trans (by norm_num) hp)⟩
  have hIb : Bornology.IsBounded (I : Set ℝ) := by
    refine Bornology.IsBounded.subset ?_ (subset_closure.trans hIA)
    unfold CollaredRegion.interior
    exact (Bornology.isBounded_biUnion_finset _).2 fun d _ => Metric.isBounded_Ioo _ _
  obtain ⟨T₀, hT₀, hk⟩ := C3.kernel_rect_large p b hp hb β a₀ a₂ hsc r
  obtain ⟨T₁, h3L⟩ := C3.s3_single p b hp hb β a₀ a₂ hsc r c hr I hIA
  set L : ℝ := max (max T₀ T₁) 1 + 1 with hLdef
  have hTL : T₀ < L := by
    have := le_max_left T₀ T₁; have := le_max_left (max T₀ T₁) 1; linarith
  have hT1L : T₁ < L := by
    have := le_max_right T₀ T₁; have := le_max_left (max T₀ T₁) 1; linarith
  have hL1 : 1 ≤ L := by have := le_max_right (max T₀ T₁) 1; linarith
  have hL : 0 < L := by linarith
  obtain ⟨hcell, hrect⟩ := hk L hL hTL
  obtain ⟨g, hg, hgM, hae1⟩ := C3.kernel_window_shift p b hp hb β a₀ a₂ hsc r I hIA L hL hrect
  have h3' := h3L L hL hT1L
  have h5u := C3.s5u p b hp hb β a₀ a₂ hsc r c hr I hIA L hL hcell hL1
  -- window circle change
  have hIpad : (I : Set ℝ) ⊆ (r.paddedPatch : Set ℝ) := fun x hx => r.interior_subset_padded (hI hx)
  have hcI : PatchInCell I L := (closure_mono hIpad).trans hcell
  have hW := C3.window_circle p b hp hb _ hsc I hIb L (canonicalPatchPeriod I) hL (canonicalPatchPeriod_pos I) hcI
    (patchInCell_canonicalPatchPeriod I hIb)
  -- collar circle change
  have hpadb : Bornology.IsBounded (r.paddedPatch : Set ℝ) :=
    (Metric.isBounded_Ioo (-(L / 2)) (L / 2)).subset (subset_closure.trans hcell)
  have hcolsub : (r.collarPatch : Set ℝ) ⊆ (r.paddedPatch : Set ℝ) := fun x hx => r.collars_subset_padded hx
  have hcolT : PatchInCell r.collarPatch (canonicalPatchPeriod r.paddedPatch) :=
    (closure_mono hcolsub).trans (patchInCell_canonicalPatchPeriod r.paddedPatch hpadb)
  have hcolL : PatchInCell r.collarPatch L := (closure_mono hcolsub).trans hcell
  have hcolb : Bornology.IsBounded (r.collarPatch : Set ℝ) := hpadb.subset hcolsub
  have hC := C3.window_circle p b hp hb _ hsc r.collarPatch hcolb (canonicalPatchPeriod r.paddedPatch) L
    (canonicalPatchPeriod_pos r.paddedPatch) hL hcolT hcolL
  -- the property, in u-form on circle L
  have hr' : Measurable (SmoothField.restrict hI) := (SmoothField.continuous_restrict hI).measurable
  have hXm := NlsGge.SP03.K3Inputs.T31B.measurable_collarObs r L
  have hall_u : ∀ᵐ u ∂(physicalGaussianLaw p b hp hb (physicalCorrection β a₀ a₂) hsc L hL),
      ((gaussianCollarKernel hp hb hsc r (NlsGge.SP03.K3Inputs.T31B.collarObs r L u)).map
          (SmoothField.restrict hI)) ≪ ref ∧
      ref ≪ ((gaussianCollarKernel hp hb hsc r (NlsGge.SP03.K3Inputs.T31B.collarObs r L u)).map
          (SmoothField.restrict hI)) := by
    have hae1u := ae_of_ae_map hXm.aemeasurable hae1
    filter_upwards [hae1u, h5u] with u h1 h5
    rw [h1, ← hgM u]
    have hadd : Measurable (fun v : SmoothField I => NlsGge.SP03.K3Inputs.T31B.addSmoothField v
        (SmoothField.restrict (le_top : I ≤ ⊤) (NlsGge.SP03.K3Inputs.T11R.condMeanM p b hp hb
          (physicalCorrection β a₀ a₂) hsc L hL r.collarPatch u).val)) :=
      (C3.continuous_addSmoothField_right _).measurable
    exact ⟨((h3'.1.map hadd).trans h5.1).trans hW.1, (hW.2.trans h5.2).trans (h3'.2.map hadd)⟩
  -- measurability of the property in the collar variable (kernel absolute-continuity sets)
  haveI : PolishSpace (SmoothField I) := SmoothField.polishSpace_smoothField I
  haveI : PolishSpace (SmoothField r.collarPatch) := SmoothField.polishSpace_smoothField r.collarPatch
  let κ := ProbabilityTheory.Kernel.map (gaussianCollarKernel hp hb hsc r) (SmoothField.restrict hI)
  haveI : ProbabilityTheory.IsMarkovKernel κ := ProbabilityTheory.Kernel.IsMarkovKernel.map _ hr'
  let η := ProbabilityTheory.Kernel.const (SmoothField r.collarPatch) ref
  have hset : {c' : SmoothField r.collarPatch |
      ((gaussianCollarKernel hp hb hsc r c').map (SmoothField.restrict hI)) ≪ ref ∧
      ref ≪ ((gaussianCollarKernel hp hb hsc r c').map (SmoothField.restrict hI))} =
      {c' | κ c' ≪ η c'} ∩ {c' | η c' ≪ κ c'} := by
    ext c'
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, κ, η, ProbabilityTheory.Kernel.map_apply _ hr',
      ProbabilityTheory.Kernel.const_apply]
  have hPm : MeasurableSet {c' : SmoothField r.collarPatch |
      ((gaussianCollarKernel hp hb hsc r c').map (SmoothField.restrict hI)) ≪ ref ∧
      ref ≪ ((gaussianCollarKernel hp hb hsc r c').map (SmoothField.restrict hI))} := by
    rw [hset]
    exact (ProbabilityTheory.Kernel.measurableSet_absolutelyContinuous κ η).inter
      (ProbabilityTheory.Kernel.measurableSet_absolutelyContinuous η κ)
  have hall_c := (ae_map_iff hXm.aemeasurable hPm).2 hall_u
  exact hC.1.ae_le hall_c

/-! ### Totalization checks (proved, not assumed): every map pushed forward above is Borel. -/
example (L : ℝ) (r : CollaredRegion) :
    Measurable (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : r.collarPatch ≤ ⊤) u.1) :=
  measurable_periodicPatchRestriction r.collarPatch L

example (r : CollaredRegion) (I : TopologicalSpace.Opens ℝ) (hI : I ≤ r.interiorPatch) :
    Measurable (SmoothField.restrict hI : SmoothField r.interiorPatch → SmoothField I) :=
  (SmoothField.continuous_restrict hI).measurable

end NlsGge.Spatial.MX03Support
end

/-! N1 check: boundedness of `I` is derivable from `hIA` (r.interior is a finite union of bounded intervals). -/
example (r : NlsGge.Specification.CollaredRegion) (I : TopologicalSpace.Opens ℝ) (hIA : closure (I : Set ℝ) ⊆ r.interior) :
    Bornology.IsBounded (I : Set ℝ) := by
  refine Bornology.IsBounded.subset ?_ (subset_closure.trans hIA)
  unfold NlsGge.Specification.CollaredRegion.interior
  exact (Bornology.isBounded_biUnion_finset _).2 fun c _ => Metric.isBounded_Ioo _ _


end

-- ===== p8-mx03 INLINE p1-c3p/stage3/OneComponent.lean =====
section

/-!
open interval has exactly one component (components have pairwise disjoint padded neighbourhoods, and an interval is
preconnected).  Used to apply C3 v3 (single-component) to the exhaustion entries of MX-03. Zero sorry. ===== -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Spatial.MX03Support
open NlsGge.Specification

theorem RationalCollaredInterval_interior_subset_padded (c : RationalCollaredInterval) :
    c.interior ⊆ c.padded := by
  intro x hx
  simp only [RationalCollaredInterval.interior, RationalCollaredInterval.padded, Set.mem_Ioo,
    Rat.cast_sub, Rat.cast_add] at hx ⊢
  have hl : (0 : ℝ) < (c.leftWidth : ℝ) := by exact_mod_cast c.leftWidth_pos
  have hr : (0 : ℝ) < (c.rightWidth : ℝ) := by exact_mod_cast c.rightWidth_pos
  constructor <;> linarith [hx.1, hx.2]

theorem components_eq_singleton_of_interior_Ioo (r : CollaredRegion) (a b : ℝ) (hab : a < b)
    (h : r.interior = Set.Ioo a b) : ∃ c, r.components = {c} := by
  classical
  have hne : r.components.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : r.interior = ∅ := by simp [CollaredRegion.interior, hemp]
    rw [this] at h
    have hm : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    rw [← h] at hm
    exact hm
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, ?_⟩
  ext d
  simp only [Finset.mem_singleton]
  refine ⟨fun hd => ?_, fun hd => hd ▸ hc⟩
  by_contra hdc
  let U : Set ℝ := c.interior
  let V : Set ℝ := ⋃ e ∈ r.components.erase c, e.interior
  have hUo : IsOpen U := isOpen_Ioo
  have hVo : IsOpen V := isOpen_biUnion fun e _ => isOpen_Ioo
  have hsub : Set.Ioo a b ⊆ U ∪ V := by
    rw [← h]
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    by_cases hec : e = c
    · subst hec; exact Or.inl hxe
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_erase.mpr ⟨hec, he⟩, hxe⟩)
  have hcI : c.interior ⊆ Set.Ioo a b := by
    rw [← h]; intro x hx; exact Set.mem_iUnion₂.mpr ⟨c, hc, hx⟩
  have hdI : d.interior ⊆ Set.Ioo a b := by
    rw [← h]; intro x hx; exact Set.mem_iUnion₂.mpr ⟨d, hd, hx⟩
  have hcne : (c.interior).Nonempty := by
    have := c.left_lt_right
    refine ⟨((c.left : ℝ) + c.right) / 2, ?_, ?_⟩ <;>
      · have h' : (c.left : ℝ) < c.right := by exact_mod_cast this
        linarith
  have hdne : (d.interior).Nonempty := by
    have := d.left_lt_right
    refine ⟨((d.left : ℝ) + d.right) / 2, ?_, ?_⟩ <;>
      · have h' : (d.left : ℝ) < d.right := by exact_mod_cast this
        linarith
  obtain ⟨x, hxc⟩ := hcne
  obtain ⟨y, hyd⟩ := hdne
  have hdV : y ∈ V := Set.mem_iUnion₂.mpr ⟨d, Finset.mem_erase.mpr ⟨hdc, hd⟩, hyd⟩
  obtain ⟨z, -, hzU, hzV⟩ := isPreconnected_Ioo U V hUo hVo hsub ⟨x, hcI hxc, hxc⟩ ⟨y, hdI hyd, hdV⟩
  obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hzV
  have hec : e ≠ c := (Finset.mem_erase.mp he).1
  have hdisj := r.disjoint_padded c hc e (Finset.mem_erase.mp he).2 (Ne.symm hec)
  exact Set.disjoint_left.mp hdisj (RationalCollaredInterval_interior_subset_padded c hzU)
    (RationalCollaredInterval_interior_subset_padded e hze)

end NlsGge.Spatial.MX03Support
end

end
