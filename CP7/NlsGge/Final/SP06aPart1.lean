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

/-! S6-b proof file (p1-sp06b). Part 1: verbatim copy of p1-sp06a/BridgeProof.lean (466d2726) body (B1/B2/B3). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace NlsGge.Specification.P1SP06a
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Specification NlsGge.Specification.SP05R1

/-- the cell condition is monotone in the period -/
theorem patchInCell_mono {V : TopologicalSpace.Opens ℝ} {T T' : ℝ} (h : PatchInCell V T) (hTT : T ≤ T') :
    PatchInCell V T' := by
  intro y hy
  obtain ⟨h1, h2⟩ := h hy
  exact ⟨by linarith, by linarith⟩

theorem mem_of_shifted {U : TopologicalSpace.Opens ℝ} {x ℓ : ℝ} (hsub : shiftedOpen U (-x) ≤ fixedPatch ℓ)
    {y : ℝ} (hy : y ∈ (U : Set ℝ)) : y + -x ∈ ((fixedPatch ℓ : TopologicalSpace.Opens ℝ) : Set ℝ) := by
  have hmem : y + -x ∈ shiftedOpen U (-x) := by
    show (y + -x) - (-x) ∈ (U : Set ℝ)
    simpa using hy
  exact hsub hmem

theorem isBounded_of_shifted {U : TopologicalSpace.Opens ℝ} {x ℓ : ℝ} (hsub : shiftedOpen U (-x) ≤ fixedPatch ℓ) :
    Bornology.IsBounded (U : Set ℝ) := by
  refine (Metric.isBounded_Ioo x (x + ℓ)).subset fun y hy => ?_
  have h := mem_of_shifted hsub hy
  change y + -x ∈ Set.Ioo (0 : ℝ) ℓ at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- pointwise: transporting the window restriction back to `U` is restricting the translated periodic field. -/
theorem transport_restrict {U : TopologicalSpace.Opens ℝ} {x ℓ : ℝ} (hsub : shiftedOpen U (-x) ≤ fixedPatch ℓ)
    (T : ℝ) (u : SmoothPeriodic T) :
    translateSmoothField (-x) hsub (SmoothField.restrict (le_top : fixedPatch ℓ ≤ ⊤) u.1) =
      SmoothField.restrict (le_top : U ≤ ⊤) (SP05M3C.shiftP T (-x) u).1 := by
  ext y
  show (U : Set ℝ).indicator (fun y => (SmoothField.restrict (le_top : fixedPatch ℓ ≤ ⊤) u.1).toFun (y + -x)) y =
    (U : Set ℝ).indicator (fun y => u.1.toFun (y + -x)) y
  by_cases hy : y ∈ (U : Set ℝ)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    show ((fixedPatch ℓ : TopologicalSpace.Opens ℝ) : Set ℝ).indicator u.1.toFun (y + -x) = u.1.toFun (y + -x)
    rw [Set.indicator_of_mem (mem_of_shifted hsub hy)]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

/-- the same, on the line: transporting the target marginal back to `U` is restricting to `U`. -/
theorem transport_target {U : TopologicalSpace.Opens ℝ} {x ℓ : ℝ} (hsub : shiftedOpen U (-x) ≤ fixedPatch ℓ)
    (u : SmoothLocal) :
    translateSmoothField (-x) hsub
        (SmoothField.restrict (le_top : fixedPatch ℓ ≤ ⊤) (SmoothField.translate x u)) =
      SmoothField.restrict (le_top : U ≤ ⊤) u := by
  ext y
  show (U : Set ℝ).indicator
      (fun y => (SmoothField.restrict (le_top : fixedPatch ℓ ≤ ⊤) (SmoothField.translate x u)).toFun (y + -x)) y =
    (U : Set ℝ).indicator u.toFun y
  by_cases hy : y ∈ (U : Set ℝ)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    show ((fixedPatch ℓ : TopologicalSpace.Opens ℝ) : Set ℝ).indicator (fun z => u.toFun (z + x)) (y + -x) = u.toFun y
    rw [Set.indicator_of_mem (mem_of_shifted hsub hy)]
    congr 1
    ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

/-- translation invariance: the transported window reference on a circle equals the patch reference on it. -/
theorem transport_reference {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    {U : TopologicalSpace.Opens ℝ} {x ℓ : ℝ} (hsub : shiftedOpen U (-x) ≤ fixedPatch ℓ) (T : ℝ) (hT : 0 < T) :
    (LocalGaussianReference p b hp hb sc hsc (fixedPatch ℓ) T hT).map (translateSmoothField (-x) hsub) =
      LocalGaussianReference p b hp hb sc hsc U T hT := by
  unfold LocalGaussianReference
  rw [Measure.map_map (SP05CanonP4b.measurable_translateSmoothField (-x) hsub)
    (measurable_periodicPatchRestriction (fixedPatch ℓ) T)]
  have key : (translateSmoothField (-x) hsub ∘
      fun u : SmoothPeriodic T => SmoothField.restrict (le_top : fixedPatch ℓ ≤ ⊤) u.1) =
      (fun u : SmoothPeriodic T => SmoothField.restrict (le_top : U ≤ ⊤) u.1) ∘ SP05M3C.shiftP T (-x) :=
    funext fun u => transport_restrict hsub T u
  rw [key, ← Measure.map_map (measurable_periodicPatchRestriction U T) (SP05M3C.measurable_shiftP T (-x)),
    SP05M3C.physicalGaussianLaw_translate_invariant hp hb hsc T hT (-x)]

/-- (B1) SP-03 bridge. -/
theorem sp06a_reference_bridge {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (U : TopologicalSpace.Opens ℝ) (x ℓ : ℝ) (hℓ : 0 < ℓ) (hsub : shiftedOpen U (-x) ≤ fixedPatch ℓ) :
    (LocalGaussianReference p b hp hb sc hsc (fixedPatch ℓ) (canonicalPatchPeriod (fixedPatch ℓ))
        (canonicalPatchPeriod_pos (fixedPatch ℓ))).map (translateSmoothField (-x) hsub) ≪
      LocalGaussianReference p b hp hb sc hsc U (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ∧
    LocalGaussianReference p b hp hb sc hsc U (canonicalPatchPeriod U) (canonicalPatchPeriod_pos U) ≪
      (LocalGaussianReference p b hp hb sc hsc (fixedPatch ℓ) (canonicalPatchPeriod (fixedPatch ℓ))
        (canonicalPatchPeriod_pos (fixedPatch ℓ))).map (translateSmoothField (-x) hsub) := by
  have h₁ := canonicalPatchPeriod_pos (fixedPatch ℓ)
  have h₂ := canonicalPatchPeriod_pos U
  set T₁ := canonicalPatchPeriod (fixedPatch ℓ) with hT₁
  set T₂ := canonicalPatchPeriod U with hT₂
  have hs : 0 < T₁ + T₂ := add_pos h₁ h₂
  have hbU : Bornology.IsBounded (U : Set ℝ) := isBounded_of_shifted hsub
  have hbF : Bornology.IsBounded ((fixedPatch ℓ : TopologicalSpace.Opens ℝ) : Set ℝ) :=
    Metric.isBounded_Ioo 0 ℓ
  have cF1 : PatchInCell (fixedPatch ℓ) T₁ := patchInCell_canonicalPatchPeriod (fixedPatch ℓ) hbF
  have cFs : PatchInCell (fixedPatch ℓ) (T₁ + T₂) := patchInCell_mono cF1 (by linarith)
  have cU2 : PatchInCell U T₂ := patchInCell_canonicalPatchPeriod U hbU
  have cUs : PatchInCell U (T₁ + T₂) := patchInCell_mono cU2 (by linarith)
  have AC1 := NlsGge.SP03.K4Positive.localAC_all_V p b hp hb sc hsc (fixedPatch ℓ) hbF T₁ (T₁ + T₂) h₁ hs cF1 cFs
  have AC2 := NlsGge.SP03.K4Positive.localAC_all_V p b hp hb sc hsc U hbU (T₁ + T₂) T₂ hs h₂ cUs cU2
  have hR := SP05CanonP4b.measurable_translateSmoothField (-x) hsub
  have hid := transport_reference hp hb sc hsc hsub (T₁ + T₂) hs
  refine ⟨?_, ?_⟩
  · have h1 := AC1.1.map hR
    rw [hid] at h1
    exact h1.trans AC2.1
  · have h2 := AC1.2.map hR
    rw [hid] at h2
    exact AC2.2.trans h2

/-- (B2) `P|U` factors through the SP-05 target marginal. -/
theorem sp06a_patch_factor (U : TopologicalSpace.Opens ℝ) (x ℓ : ℝ) (hsub : shiftedOpen U (-x) ≤ fixedPatch ℓ)
    (P : Measure SmoothLocal) :
    patchRestriction P U =
      (P.map (fun u : SmoothLocal =>
        SmoothField.restrict (le_top : fixedPatch ℓ ≤ ⊤) (SmoothField.translate x u))).map
        (translateSmoothField (-x) hsub) := by
  unfold patchRestriction
  have hg : Measurable (fun u : SmoothLocal =>
      SmoothField.restrict (le_top : fixedPatch ℓ ≤ ⊤) (SmoothField.translate x u)) :=
    (smooth_structure_maps_measurable.1 (le_top : fixedPatch ℓ ≤ ⊤)).comp
      (smooth_structure_maps_measurable.2.2.1 x)
  rw [Measure.map_map (SP05CanonP4b.measurable_translateSmoothField (-x) hsub) hg]
  congr 1
  funext u
  exact (transport_target hsub u).symm

/-- (B3) the one-target SP-05 reference is its single factor. -/
theorem sp06a_target_one {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} {a₀ a₂ : ℝ}
    (hsc : IsConvexReference p b (physicalCorrection β a₀ a₂)) (ℓ : ℝ) :
    (targetReference hp hb hsc (fun _ : Fin 1 => ℓ)).map (fun f => f 0) =
      LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc (fixedPatch ℓ)
        (canonicalPatchPeriod (fixedPatch ℓ)) (canonicalPatchPeriod_pos (fixedPatch ℓ)) := by
  unfold targetReference
  exact (measurePreserving_eval (fun j : Fin 1 => LocalGaussianReference p b hp hb (physicalCorrection β a₀ a₂) hsc
    (fixedPatch ((fun _ : Fin 1 => ℓ) j)) (canonicalPatchPeriod (fixedPatch ((fun _ : Fin 1 => ℓ) j)))
    (canonicalPatchPeriod_pos (fixedPatch ((fun _ : Fin 1 => ℓ) j)))) 0).map_eq

end NlsGge.Specification.P1SP06a
