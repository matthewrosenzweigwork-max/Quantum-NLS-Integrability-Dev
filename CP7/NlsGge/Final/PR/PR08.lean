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
import NlsGge.Probability.ConditionalExpectation
import NlsGge.Probability.ForwardMartingale
import NlsGge.Probability.LocalPositiveMeasures
import NlsGge.Probability.MeasureConvergence
import NlsGge.Probability.MeasureUniqueness
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.UniqueWeakLimit
import NlsGge.Signed.PeriodicInvarianceFiniteGap
import NlsGge.Signed.Retained.PeriodicNlsFlowUniqueness
import NlsGge.Final.PR.PR07

-- ===== P9: PR-08 delta (P2PR08Assembly 542fc602 from its M2 marker; EDITS E1) =====
section P9WrapPR08
set_option autoImplicit false
-- ===== PR08Support M2 cbcd402b lines 3-end (wrapped) =====
section PR08SupportWrap
-- [P9 DEDUPE E1: M2 body (cbcd402b lines 3-end) and its 3 closing `end`s removed; identical (up to its #print lines) to the copy inside the P12 D-29 chain; M2's top-level commands follow]
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ContDiff ENNReal
-- ===== PR08Support M3 part ab2b50e9 (wrapped) =====

/-!
review required.  Built by `tools/build_m3.py`: byte-identical body of p1-sp06c/Clause3Proof.lean (sha 8f51a9e2…, lines 2-end; its
import hoisted; placed first, closed by one inserted `end`) + byte-identical stage-M2 body (sha cbcd402b…) + this part.
"SP-06 with finite correction" (source 06:199-203; SP-06 proof 04:982-1012).

**ROUTE NOTE (provisional, coordinator 2026-11-24; the independent M3 reviewer confirms or reclassifies).**  The setwise
patch convergence of the periodic laws to the line law (`patch_setwise_of_admissible`) is obtained from the PROVED
`P1SP06c.sp06_patch_setwise` instantiated at the symbol itself (for PR-08: `W_θ`) with an AUXILIARY convex reference
`S'_θ = W_θ + a₀' + a₂' r²` from the proved `NlsGge.Signed.exists_convex_reference` (Convexification.lean:661).  `S'_θ`
enters ONLY this reference-free qualitative fact; the kernel in the line identity stays the S-relative tilted kernel
(no change-of-reference kernel theorem is used or needed).
* `exteriorIdentity_of_circle_limit`: `P1SP06c.sp06_clause3` (Clause3Proof.lean:388-656) with the kernel ABSTRACTED to
  any Markov `K` on an arbitrary exterior choice `c`.  Generated mechanically from the source lines 399-656 by
  `build_m3.py` (each textual replacement count asserted; diff in diffs/sp06_clause3.diff).  Its two inputs, which were
  derived inside sp06_clause3 from SP-06's hypothesis and SP-01, are explicit hypotheses: `hset` (setwise patch
  convergence, exactly the conclusion form of `sp06_patch_setwise`) and `hcirc` (finite-circle identity of `K` for the
  periodic laws `μ k`, `ν k = (μ k).map val`, for large `L k`, the form proved by M2's `tilted_circle_identity`). ===== -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section

namespace NlsGge.Specification.PR08Support

section M3
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP05R1

/-- Line exterior identity from the finite-circle identities by the setwise local limit passage of SP-06. -/
theorem exteriorIdentity_of_circle_limit (c : ExteriorChoice)
    (K : Kernel (SmoothField c.region.collarPatch) (SmoothField c.region.interiorPatch)) [IsMarkovKernel K]
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (hLtop : Tendsto L atTop atTop)
    (ν : ℕ → ProbabilityMeasure SmoothLocal) (P : ProbabilityMeasure SmoothLocal)
    (μ : ∀ k, Measure (SmoothPeriodic (L k)))
    (hνμ : ∀ k, (ν k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val))
    (hset : ∀ U : TopologicalSpace.Opens ℝ, Bornology.IsBounded (U : Set ℝ) →
      ∀ ψ : SmoothField U → ℝ, Measurable ψ → (∃ C : ℝ, ∀ v, |ψ v| ≤ C) →
        Tendsto (fun k => ∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(ν k : Measure SmoothLocal))
          atTop (nhds (∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(P : Measure SmoothLocal))))
    (hcirc : ∃ L₀ : ℝ, ∀ k, L₀ ≤ L k → ∀ o : ℝ, (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L k) →
      ∀ f : SmoothField c.region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothPeriodic (L k) → ℝ, Measurable[SP01R4.circleExteriorSigma c (L k) o] g →
        (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (restrictInterior c u.val) ∂(μ k) =
          ∫ u, g u * (∫ v, f v ∂(K (restrictCollar c u.val))) ∂(μ k)) :
    ExteriorIdentity (P : Measure SmoothLocal) c K := by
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
  have hKf : Measurable (fun w => ∫ v, f v ∂(K w)) :=
    (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hKb : ∀ w, |∫ v, f v ∂(K w)| ≤ Cf := fun w => by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := K w)
      (Eventually.of_forall fun v => hCf v)
  set F1 : SmoothLocal → ℝ := fun u => f (restrictInterior c u) with hF1
  set F2 : SmoothLocal → ℝ := fun u => ∫ v, f v ∂(K (restrictCollar c u)) with hF2
  have hF1m : Measurable F1 := hf.comp hrI
  have hF2m : Measurable F2 := hKf.comp hrC
  have hF1b : ∀ u, |F1 u| ≤ Cf := fun u => by simpa [Real.norm_eq_abs] using hCf _
  have hF2b : ∀ u, |F2 u| ≤ Cf := fun u => hKb _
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
  have hF1i : Integrable F1 (P : Measure SmoothLocal) := (integrable_const Cf).mono' hF1m.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hF1b u)
  have hF2i : Integrable F2 (P : Measure SmoothLocal) := (integrable_const Cf).mono' hF2m.aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hF2b u)
  -- step 1: the identity on exterior cylinder events
  have hstep1 : ∀ E ∈ piiUnionInter (fun x : {x : ℝ // x ∉ c.region.interior} => {s : Set SmoothLocal | MeasurableSet[MeasurableSpace.comap (fun u : SmoothLocal => u.toFun x.1) (borel ℂ)] s}) Set.univ,
      ∫ u in E, F1 u ∂(P : Measure SmoothLocal) = ∫ u in E, F2 u ∂(P : Measure SmoothLocal) := by
    rintro E ⟨S, -, t, ht, rfl⟩
    have ht' : ∀ x ∈ S, ∃ B : Set ℂ, MeasurableSet B ∧ (fun u : SmoothLocal => u.toFun x.1) ⁻¹' B = t x :=
      fun x hx => ht x hx
    choose! B hB hBt using ht'
    have hEB : ∀ u : SmoothLocal, u ∈ (⋂ x ∈ S, t x) ↔ ∀ x ∈ S, u.toFun x.1 ∈ B x := fun u => by
      simp only [Set.mem_iInter]
      constructor
      · intro h x hx
        have h1 := h x hx
        rw [← hBt x hx] at h1
        exact h1
      · intro h x hx
        rw [← hBt x hx]
        exact h x hx
    have hEm : MeasurableSet (⋂ x ∈ S, t x) := Finset.measurableSet_biInter S fun x hx => by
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
    have hEtE : ∀ u : SmoothLocal, SmoothField.restrict (le_top : U ≤ ⊤) u ∈ Et ↔ u ∈ (⋂ x ∈ S, t x) := fun u => by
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
    set ψ2 : SmoothField U → ℝ := Et.indicator (fun v => ∫ w, f w ∂(K (SmoothField.restrict hCU v))) with hψ2
    have hψ1m : Measurable ψ1 := (hf.comp (smooth_structure_maps_measurable.1 hIU)).indicator hEtm
    have hψ2m : Measurable ψ2 := (hKf.comp (smooth_structure_maps_measurable.1 hCU)).indicator hEtm
    have hψ1b : ∃ C : ℝ, ∀ v, |ψ1 v| ≤ C := ⟨Cf, fun v => by
      by_cases hv : v ∈ Et
      · rw [hψ1, Set.indicator_of_mem hv]
        simpa [Real.norm_eq_abs] using hCf _
      · rw [hψ1, Set.indicator_of_notMem hv, abs_zero]
        exact hC0⟩
    have hψ2b : ∃ C : ℝ, ∀ v, |ψ2 v| ≤ C := ⟨Cf, fun v => by
      by_cases hv : v ∈ Et
      · rw [hψ2, Set.indicator_of_mem hv]
        exact hKb _
      · rw [hψ2, Set.indicator_of_notMem hv, abs_zero]
        exact hC0⟩
    have hp1 : ∀ u, ψ1 (SmoothField.restrict (le_top : U ≤ ⊤) u) = (⋂ x ∈ S, t x).indicator F1 u := fun u => by
      by_cases hu : u ∈ (⋂ x ∈ S, t x)
      · rw [Set.indicator_of_mem hu, hψ1, Set.indicator_of_mem ((hEtE u).2 hu)]
        exact congrArg f (hrr hIU u)
      · rw [Set.indicator_of_notMem hu, hψ1, Set.indicator_of_notMem (fun h => hu ((hEtE u).1 h))]
    have hp2 : ∀ u, ψ2 (SmoothField.restrict (le_top : U ≤ ⊤) u) = (⋂ x ∈ S, t x).indicator F2 u := fun u => by
      by_cases hu : u ∈ (⋂ x ∈ S, t x)
      · rw [Set.indicator_of_mem hu, hψ2, Set.indicator_of_mem ((hEtE u).2 hu)]
        exact congrArg (fun w => ∫ v, f v ∂(K w)) (hrr hCU u)
      · rw [Set.indicator_of_notMem hu, hψ2, Set.indicator_of_notMem (fun h => hu ((hEtE u).1 h))]
    have hl1 := hset U hUb ψ1 hψ1m hψ1b
    have hl2 := hset U hUb ψ2 hψ2m hψ2b
    simp only [hp1, hp2] at hl1 hl2
    obtain ⟨L₀, hL₀⟩ := hcirc
    have heq : ∀ᶠ k in atTop, ∫ u, (⋂ x ∈ S, t x).indicator F1 u ∂(ν k : Measure SmoothLocal) =
        ∫ u, (⋂ x ∈ S, t x).indicator F2 u ∂(ν k : Measure SmoothLocal) := by
      filter_upwards [hLtop.eventually_ge_atTop (max L₀ (2 * R))] with k hk
      have hk0 : L₀ ≤ L k := le_trans (le_max_left _ _) hk
      have hk1 : 2 * R ≤ L k := le_trans (le_max_right _ _) hk
      have hνeq := hνμ k
      have hpad : (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo (-R) (-R + L k) := fun y hy => by
        have h1 := abs_lt.1 (hpR y hy)
        constructor <;> linarith [h1.1, h1.2]
      have hcm : ∀ x ∈ S, MeasurableSet[SP01R4.circleExteriorSigma c (L k) (-R)]
          {u : SmoothPeriodic (L k) | u.val.toFun x.1 ∈ B x} := by
        intro x hx
        have hxI : x.1 ∈ Set.Ico (-R) (-R + L k) ∧ x.1 ∉ c.region.interior := by
          have h1 := abs_lt.1 (hxR x hx)
          exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, x.2⟩
        unfold SP01R4.circleExteriorSigma
        exact (le_iSup (fun y : {y : ℝ // y ∈ Set.Ico (-R) (-R + L k) ∧ y ∉ c.region.interior} =>
          MeasurableSpace.comap (fun u : SmoothPeriodic (L k) => u.val.toFun y.1) (borel ℂ)) ⟨x.1, hxI⟩) _
          ⟨B x, hB x hx, rfl⟩
      have hEc : MeasurableSet[SP01R4.circleExteriorSigma c (L k) (-R)]
          {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} := by
        have hset : {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} =
            ⋂ x ∈ S, {u : SmoothPeriodic (L k) | u.val.toFun x.1 ∈ B x} := by
          ext u
          simp only [Set.mem_setOf_eq, Set.mem_iInter]
          rw [← Set.mem_iInter₂ (s := fun x (_ : x ∈ S) => t x)]
          exact hEB u.val
        rw [hset]
        exact Finset.measurableSet_biInter S hcm
      have hgcm : Measurable[SP01R4.circleExteriorSigma c (L k) (-R)]
          (fun u : SmoothPeriodic (L k) =>
            ({u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)}).indicator (fun _ => (1 : ℝ)) u) :=
        measurable_const.indicator hEc
      have hid := hL₀ k hk0 (-R) hpad f hf ⟨Cf, hCf⟩ _ hgcm ⟨1, fun u => by
        by_cases h : u ∈ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)}
        · rw [Set.indicator_of_mem h]; simp
        · rw [Set.indicator_of_notMem h]; simp⟩
      have hval : Measurable (fun u : SmoothPeriodic (L k) => u.val) := measurable_subtype_coe
      have hc1 : ∀ u : SmoothPeriodic (L k), (⋂ x ∈ S, t x).indicator F1 u.val =
          ({u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)}).indicator (fun _ => (1 : ℝ)) u *
            f (restrictInterior c u.val) := fun u => by
        by_cases hu : u.val ∈ (⋂ x ∈ S, t x)
        · rw [Set.indicator_of_mem hu,
            Set.indicator_of_mem (show u ∈ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} from hu), one_mul]
        · rw [Set.indicator_of_notMem hu,
            Set.indicator_of_notMem (show u ∉ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} from hu), zero_mul]
      have hc2 : ∀ u : SmoothPeriodic (L k), (⋂ x ∈ S, t x).indicator F2 u.val =
          ({u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)}).indicator (fun _ => (1 : ℝ)) u *
            (∫ v, f v ∂(K (restrictCollar c u.val))) := fun u => by
        by_cases hu : u.val ∈ (⋂ x ∈ S, t x)
        · rw [Set.indicator_of_mem hu,
            Set.indicator_of_mem (show u ∈ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} from hu), one_mul]
        · rw [Set.indicator_of_notMem hu,
            Set.indicator_of_notMem (show u ∉ {u : SmoothPeriodic (L k) | u.val ∈ (⋂ x ∈ S, t x)} from hu), zero_mul]
      rw [hνeq, integral_map hval.aemeasurable (hF1m.indicator hEm).aestronglyMeasurable,
        integral_map hval.aemeasurable (hF2m.indicator hEm).aestronglyMeasurable]
      exact (integral_congr_ae (Eventually.of_forall hc1)).trans
        (hid.trans (integral_congr_ae (Eventually.of_forall hc2)).symm)
    have hlimeq := tendsto_nhds_unique (hl1.congr' heq) hl2
    rw [← integral_indicator hEm, ← integral_indicator hEm]
    exact hlimeq
  -- step 2: π-λ extension to every bounded exterior-measurable `g`
  have hG1 : ∀ u, 0 ≤ F1 u + Cf := fun u => by linarith [(abs_le.1 (hF1b u)).1]
  have hG2 : ∀ u, 0 ≤ F2 u + Cf := fun u => by linarith [(abs_le.1 (hF2b u)).1]
  have hint1 : Integrable (fun u => F1 u + Cf) (P : Measure SmoothLocal) := hF1i.add (integrable_const Cf)
  have hint2 : Integrable (fun u => F2 u + Cf) (P : Measure SmoothLocal) := hF2i.add (integrable_const Cf)
  set μ1 := (P : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (F1 u + Cf)) with hμ1
  set μ2 := (P : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (F2 u + Cf)) with hμ2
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
  have hgI : Integrable g (P : Measure SmoothLocal) :=
    (integrable_const Cg).mono' hgB.aestronglyMeasurable (Eventually.of_forall fun u => hCg u)
  have hwd : ∀ (G : SmoothLocal → ℝ), Measurable G → (∀ u, 0 ≤ G u) →
      ∫ u, g u * G u ∂(P : Measure SmoothLocal) =
        ∫ u, g u ∂((P : Measure SmoothLocal).withDensity (fun u => ENNReal.ofReal (G u))) := by
    intro G hGm hG0
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun u => ENNReal.ofReal (G u))
      (ENNReal.measurable_ofReal.comp hGm) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hG0 u)]
    ring
  have hmain : ∫ u, g u * (F1 u + Cf) ∂(P : Measure SmoothLocal) =
      ∫ u, g u * (F2 u + Cf) ∂(P : Measure SmoothLocal) := by
    rw [hwd _ (hF1m.add_const Cf) hG1, hwd _ (hF2m.add_const Cf) hG2, ← hμ1, ← hμ2,
      integral_trim hm hg.stronglyMeasurable, integral_trim hm hg.stronglyMeasurable, htrim]
  have hb1 : Integrable (fun u => g u * F1 u) (P : Measure SmoothLocal) :=
    (integrable_const (Cg * Cf)).mono' (hgB.mul hF1m).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCg u) (hF1b u) (abs_nonneg _) hCg0)
  have hb2 : Integrable (fun u => g u * F2 u) (P : Measure SmoothLocal) :=
    (integrable_const (Cg * Cf)).mono' (hgB.mul hF2m).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hCg u) (hF2b u) (abs_nonneg _) hCg0)
  have hsplit : ∀ G : SmoothLocal → ℝ, Integrable (fun u => g u * G u) (P : Measure SmoothLocal) →
      ∫ u, g u * (G u + Cf) ∂(P : Measure SmoothLocal) =
        ∫ u, g u * G u ∂(P : Measure SmoothLocal) + ∫ u, g u * Cf ∂(P : Measure SmoothLocal) := by
    intro G hG
    rw [← integral_add hG (hgI.mul_const Cf)]
    exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [hsplit F1 hb1, hsplit F2 hb2] at hmain
  linarith

/-- Setwise patch convergence for ANY admissible symbol (no reference hypothesis): `sp06_patch_setwise` at an auxiliary
convex reference from `exists_convex_reference` (ROUTE NOTE above). -/
theorem patch_setwise_of_admissible {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar p) F)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (ν : ℕ → ProbabilityMeasure SmoothLocal)
    (P : ProbabilityMeasure SmoothLocal)
    (hconv : PeriodicExtensionsConverge β L hL ν P)
    (U : TopologicalSpace.Opens ℝ) (hU : Bornology.IsBounded (U : Set ℝ))
    (ψ : SmoothField U → ℝ) (hψ : Measurable ψ) (hψb : ∃ C : ℝ, ∀ v, |ψ v| ≤ C) :
    Tendsto (fun k => ∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(ν k : Measure SmoothLocal))
      atTop (nhds (∫ u, ψ (SmoothField.restrict (le_top : U ≤ ⊤) u) ∂(P : Measure SmoothLocal))) := by
  obtain ⟨B, κ, R', hadm⟩ := hβ
  obtain ⟨a₀', a₂', η, ha₀', ha₂', -, hscW, -⟩ := NlsGge.Signed.exists_convex_reference hp hb hadm
  exact NlsGge.Specification.P1SP06c.sp06_patch_setwise hp hb β ⟨B, κ, R', hadm⟩ ha₀' ha₂' ⟨_, _, hscW⟩ F A L hL ν P
    hconv U hU ψ hψ hψb

end M3

end NlsGge.Specification.PR08Support


end
end PR08SupportWrap
-- ===== GENERATED line chain =====

/-! ===== GENERATED whole-line copies of SP01C3 kernel_ind_meas / rect_prod / rect_identity /
-/
namespace NlsGge.Specification.PR08Support
section LineChain
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Specification NlsGge.Specification.SonnetBR3 NlsGge.Specification.SP01R4 NlsGge.Specification.SP01C3

theorem kernel_ind_meas_line (R : CollaredRegion)
    (Kc : ∀ i : {c // c ∈ R.components},
      Kernel (SmoothField (componentRegion i.1).collarPatch) (SmoothField (componentRegion i.1).interiorPatch))
    [∀ i, IsMarkovKernel (Kc i)]
    (hcol : Measurable[(exteriorSigma R.interior)] (fun u : SmoothLocal => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u))
    (B : ∀ i : {c // c ∈ R.components}, Set (SmoothField (componentRegion i.1).interiorPatch))
    (hB : ∀ i, MeasurableSet (B i)) (i : {c // c ∈ R.components}) :
    Measurable[(exteriorSigma R.interior)] (fun u : SmoothLocal =>
      ∫ v, (B i).indicator (fun _ => (1 : ℝ)) v
        ∂(Kc i (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))) := by
  have heq : (fun u : SmoothLocal =>
      ∫ v, (B i).indicator (fun _ => (1 : ℝ)) v
        ∂(Kc i (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))) =
      fun u : SmoothLocal => (Kc i (SmoothField.restrict (componentRegion_collar_le R i.2)
        (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)) (B i)).toReal := by
    funext u
    rw [integral_ind_one _ (hB i), NlsGge.Specification.SP05Cond.restrict_restrict']
  rw [heq]
  exact ((Kernel.measurable_coe (Kc i) (hB i)).ennreal_toReal).comp
    ((SmoothField.continuous_restrict (componentRegion_collar_le R i.2)).measurable.comp hcol)

theorem rect_prod_line (μ : Measure SmoothLocal) [IsProbabilityMeasure μ]
    (R : CollaredRegion)
    (hm : ∀ i : {c // c ∈ R.components}, (exteriorSigma R.interior) ≤ (exteriorSigma (componentRegion i.1).interior))
    (Kc : ∀ i : {c // c ∈ R.components},
      Kernel (SmoothField (componentRegion i.1).collarPatch) (SmoothField (componentRegion i.1).interiorPatch))
    [∀ i, IsMarkovKernel (Kc i)]
    (hcol : Measurable[(exteriorSigma R.interior)] (fun u : SmoothLocal => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u))
    (hXm : ∀ i j : {c // c ∈ R.components}, j ≠ i → Measurable[(exteriorSigma (componentRegion i.1).interior)]
      (fun u : SmoothLocal => SmoothField.restrict (le_top : (componentRegion j.1).interiorPatch ≤ ⊤) u))
    (Hi : ∀ i : {c // c ∈ R.components},
      ∀ f : SmoothField (componentRegion i.1).interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothLocal → ℝ, Measurable[(exteriorSigma (componentRegion i.1).interior)] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(Kc i
            (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))) ∂μ)
    (B : ∀ i : {c // c ∈ R.components}, Set (SmoothField (componentRegion i.1).interiorPatch))
    (hB : ∀ i, MeasurableSet (B i)) (D : Set (SmoothField R.collarPatch)) (hD : MeasurableSet D) :
    ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
          ∏ i ∈ Finset.univ, (B i).indicator (fun _ => (1 : ℝ))
            (SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u) ∂μ =
      ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
          ∏ i ∈ Finset.univ, (∫ v, (B i).indicator (fun _ => (1 : ℝ)) v ∂(Kc i
            (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))) ∂μ := by
  have hf : ∀ i, Measurable ((B i).indicator (fun _ => (1 : ℝ))) := fun i => measurable_const.indicator (hB i)
  have hfb : ∀ i v, ‖(B i).indicator (fun _ => (1 : ℝ)) v‖ ≤ 1 := fun i v => by
    by_cases hv : v ∈ B i <;> simp [hv]
  have hg : Measurable[(exteriorSigma R.interior)] (fun u : SmoothLocal =>
      D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)) :=
    (measurable_const.indicator hD).comp hcol
  have hgb : ∃ C : ℝ, ∀ u : SmoothLocal,
      ‖D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)‖ ≤ C :=
    ⟨1, fun u => by
      by_cases hu : SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u ∈ D <;> simp [hu]⟩
  have hP := prod_cond (Ω := SmoothLocal) (ι := {c // c ∈ R.components})
    (V := fun i => SmoothField (componentRegion i.1).interiorPatch) μ (exteriorSigma R.interior)
    (fun i => (exteriorSigma (componentRegion i.1).interior)) hm
    (fun i (u : SmoothLocal) =>
      SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u)
    hXm
    (fun i u => Kc i (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))
    (fun i u => (inferInstance : IsProbabilityMeasure
      (Kc i (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))))
    (fun i => (B i).indicator (fun _ => (1 : ℝ))) hf hfb
    (kernel_ind_meas_line R Kc hcol B hB)
    (fun i g hg hgb => Hi i ((B i).indicator (fun _ => (1 : ℝ))) (hf i) ⟨1, hfb i⟩ g hg hgb)
    (Finset.univ : Finset {c // c ∈ R.components})
    (fun u : SmoothLocal =>
      D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)) hg hgb
  exact hP

/-- The integrated rectangle identity at the fixed circle, from the union and component conditional-law identities. -/
theorem rect_identity_line (μ : Measure SmoothLocal) [IsProbabilityMeasure μ]
    (R : CollaredRegion)
    (hm : ∀ i : {c // c ∈ R.components}, (exteriorSigma R.interior) ≤ (exteriorSigma (componentRegion i.1).interior))
    (K : Kernel (SmoothField R.collarPatch) (SmoothField R.interiorPatch)) [IsMarkovKernel K]
    (HR : ∀ f : SmoothField R.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothLocal → ℝ, Measurable[(exteriorSigma R.interior)] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(K (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u))) ∂μ)
    (Kc : ∀ i : {c // c ∈ R.components},
      Kernel (SmoothField (componentRegion i.1).collarPatch) (SmoothField (componentRegion i.1).interiorPatch))
    [∀ i, IsMarkovKernel (Kc i)]
    (hcol : Measurable[(exteriorSigma R.interior)] (fun u : SmoothLocal => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u))
    (hXm : ∀ i j : {c // c ∈ R.components}, j ≠ i → Measurable[(exteriorSigma (componentRegion i.1).interior)]
      (fun u : SmoothLocal => SmoothField.restrict (le_top : (componentRegion j.1).interiorPatch ≤ ⊤) u))
    (Hi : ∀ i : {c // c ∈ R.components},
      ∀ f : SmoothField (componentRegion i.1).interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothLocal → ℝ, Measurable[(exteriorSigma (componentRegion i.1).interior)] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(Kc i
            (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))) ∂μ)
    (B : ∀ i : {c // c ∈ R.components}, Set (SmoothField (componentRegion i.1).interiorPatch))
    (hB : ∀ i, MeasurableSet (B i)) (D : Set (SmoothField R.collarPatch)) (hD : MeasurableSet D) :
    ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
        (K (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)
          (componentInteriorTuple R ⁻¹' Set.pi Set.univ B)).toReal ∂μ =
      ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
        ∏ i, (Kc i (SmoothField.restrict (componentRegion_collar_le R i.2)
          (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)) (B i)).toReal ∂μ := by
  have hpiB : MeasurableSet (componentInteriorTuple R ⁻¹' Set.pi Set.univ B) :=
    measurable_componentInteriorTuple R (MeasurableSet.univ_pi hB)
  have hg : Measurable[(exteriorSigma R.interior)] (fun u : SmoothLocal =>
      D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)) :=
    (measurable_const.indicator hD).comp hcol
  have hgb : ∃ C : ℝ, ∀ u : SmoothLocal,
      ‖D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)‖ ≤ C :=
    ⟨1, fun u => by
      by_cases hu : SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u ∈ D <;> simp [hu]⟩
  have hFm : Measurable ((componentInteriorTuple R ⁻¹' Set.pi Set.univ B).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hpiB
  have hFb : ∃ C : ℝ, ∀ v, ‖(componentInteriorTuple R ⁻¹' Set.pi Set.univ B).indicator
      (fun _ => (1 : ℝ)) v‖ ≤ C := ⟨1, fun v => by
    by_cases hv : v ∈ componentInteriorTuple R ⁻¹' Set.pi Set.univ B <;> simp [hv]⟩
  have hU := HR _ hFm hFb _ hg hgb
  have hP := rect_prod_line μ R hm Kc hcol hXm Hi B hB D hD
  calc ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
        (K (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)
          (componentInteriorTuple R ⁻¹' Set.pi Set.univ B)).toReal ∂μ
      = ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
          (∫ v, (componentInteriorTuple R ⁻¹' Set.pi Set.univ B).indicator (fun _ => (1 : ℝ)) v
            ∂(K (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u))) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [integral_ind_one _ hpiB]
    _ = ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
          (componentInteriorTuple R ⁻¹' Set.pi Set.univ B).indicator (fun _ => (1 : ℝ))
            (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u) ∂μ := hU.symm
    _ = ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
          ∏ i ∈ Finset.univ, (B i).indicator (fun _ => (1 : ℝ))
            (SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          rw [ind_pi_eq_prod]
          congr 1
          exact Finset.prod_congr rfl fun i _ =>
            congrArg _ (NlsGge.Specification.SP05Cond.restrict_restrict' _ _ _)
    _ = ∫ u, D.indicator (fun _ => (1 : ℝ)) (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) *
          ∏ i ∈ Finset.univ, (∫ v, (B i).indicator (fun _ => (1 : ℝ)) v ∂(Kc i
            (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))) ∂μ := hP
    _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          dsimp only
          congr 1
          exact Finset.prod_congr rfl fun i _ => by
            rw [integral_ind_one _ (hB i), NlsGge.Specification.SP05Cond.restrict_restrict']


theorem kernel_product_of_cond_line (μ : Measure SmoothLocal) [IsProbabilityMeasure μ]
    (R : CollaredRegion)
    (hm : ∀ i : {c // c ∈ R.components}, (exteriorSigma R.interior) ≤ (exteriorSigma (componentRegion i.1).interior))
    (hmle : (exteriorSigma R.interior) ≤ (inferInstance : MeasurableSpace (SmoothLocal)))
    (K : Kernel (SmoothField R.collarPatch) (SmoothField R.interiorPatch)) [IsMarkovKernel K]
    (Kc : ∀ i : {c // c ∈ R.components},
      Kernel (SmoothField (componentRegion i.1).collarPatch) (SmoothField (componentRegion i.1).interiorPatch))
    [∀ i, IsMarkovKernel (Kc i)]
    (hcol : Measurable[(exteriorSigma R.interior)] (fun u : SmoothLocal => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u))
    (hXm : ∀ i j : {c // c ∈ R.components}, j ≠ i → Measurable[(exteriorSigma (componentRegion i.1).interior)]
      (fun u : SmoothLocal => SmoothField.restrict (le_top : (componentRegion j.1).interiorPatch ≤ ⊤) u))
    (HR : ∀ f : SmoothField R.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothLocal → ℝ, Measurable[(exteriorSigma R.interior)] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : R.interiorPatch ≤ ⊤) u) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(K (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u))) ∂μ)
    (Hi : ∀ i : {c // c ∈ R.components},
      ∀ f : SmoothField (componentRegion i.1).interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothLocal → ℝ, Measurable[(exteriorSigma (componentRegion i.1).interior)] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (SmoothField.restrict (le_top : (componentRegion i.1).interiorPatch ≤ ⊤) u) ∂μ =
          ∫ u, g u * (∫ v, f v ∂(Kc i
            (SmoothField.restrict (le_top : (componentRegion i.1).collarPatch ≤ ⊤) u))) ∂μ) :
    ∀ᵐ c ∂(μ.map (fun u : SmoothLocal => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)),
      Measure.map (componentInteriorTuple R) (K c) =
        Measure.pi (fun i : {c // c ∈ R.components} =>
          Kc i (SmoothField.restrict (componentRegion_collar_le R i.2) c)) := by
  have hcolM : Measurable (fun u : SmoothLocal => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u) :=
    hcol.mono hmle le_rfl
  have hτ := measurable_componentInteriorTuple R
  have hrc : ∀ i : {c // c ∈ R.components},
      Measurable (SmoothField.restrict (componentRegion_collar_le R i.2)) :=
    fun i => (SmoothField.continuous_restrict _).measurable
  have key : ∀ B : (∀ i : {c // c ∈ R.components}, Set (SmoothField (componentRegion i.1).interiorPatch)),
      (∀ i, MeasurableSet (B i)) →
      ∀ᵐ c ∂(μ.map (fun u : SmoothLocal => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)),
        K c (componentInteriorTuple R ⁻¹' Set.pi Set.univ B) =
          ∏ i, Kc i (SmoothField.restrict (componentRegion_collar_le R i.2) c) (B i) := by
    intro B hB
    have hpiB : MeasurableSet (componentInteriorTuple R ⁻¹' Set.pi Set.univ B) := hτ (MeasurableSet.univ_pi hB)
    have hh1 : Measurable (fun c : SmoothField R.collarPatch =>
        (K c (componentInteriorTuple R ⁻¹' Set.pi Set.univ B)).toReal) :=
      (Kernel.measurable_coe K hpiB).ennreal_toReal
    have hh2 : Measurable (fun c : SmoothField R.collarPatch =>
        ∏ i, (Kc i (SmoothField.restrict (componentRegion_collar_le R i.2) c) (B i)).toReal) :=
      Finset.measurable_prod
        (f := fun i c => (Kc i (SmoothField.restrict (componentRegion_collar_le R i.2) c) (B i)).toReal) _
        (fun i _ => ((Kernel.measurable_coe (Kc i) (hB i)).ennreal_toReal).comp (hrc i))
    have hb1 : ∀ c : SmoothField R.collarPatch,
        ‖(K c (componentInteriorTuple R ⁻¹' Set.pi Set.univ B)).toReal‖ ≤ 1 := fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hb2 : ∀ c : SmoothField R.collarPatch,
        ‖∏ i, (Kc i (SmoothField.restrict (componentRegion_collar_le R i.2) c) (B i)).toReal‖ ≤ 1 :=
      fun c => norm_prod_le_one _ _ fun i => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have hae := ae_eq_of_indicator_integrals μ _ hcolM _ _ hh1 hh2 hb1 hb2
      (fun D hD => rect_identity_line μ R hm K HR Kc hcol hXm Hi B hB D hD)
    filter_upwards [hae] with c hc
    have hne1 : K c (componentInteriorTuple R ⁻¹' Set.pi Set.univ B) ≠ ⊤ := measure_ne_top _ _
    have hne2 : ∏ i, Kc i (SmoothField.restrict (componentRegion_collar_le R i.2) c) (B i) ≠ ⊤ :=
      ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, ENNReal.toReal_prod]
    exact hc
  choose Cs hCs using fun i : {c // c ∈ R.components} =>
    exists_countable_piSystem (SmoothField (componentRegion i.1).interiorPatch)
  haveI : ∀ i, Countable (Cs i) := fun i => (hCs i).1.to_subtype
  have hCm : ∀ i (s : Set (SmoothField (componentRegion i.1).interiorPatch)), s ∈ Cs i → MeasurableSet s := by
    intro i s hs
    have h := MeasurableSpace.measurableSet_generateFrom hs
    rwa [(hCs i).2.2.1] at h
  have hall : ∀ᵐ c ∂(μ.map (fun u : SmoothLocal => SmoothField.restrict (le_top : R.collarPatch ≤ ⊤) u)),
      ∀ B : (∀ i, Cs i),
      K c (componentInteriorTuple R ⁻¹' Set.pi Set.univ (fun i => (B i : Set _))) =
        ∏ i, Kc i (SmoothField.restrict (componentRegion_collar_le R i.2) c) (B i) :=
    ae_all_iff.2 fun B => key (fun i => (B i : Set _)) fun i => hCm i _ (B i).2
  filter_upwards [hall] with c hc
  symm
  refine Measure.pi_eq_generateFrom (C := fun i => Cs i) (fun i => (hCs i).2.2.1) (fun i => (hCs i).2.1)
    (fun i => ⟨fun _ => Set.univ, fun _ => (hCs i).2.2.2, fun _ => measure_lt_top _ _, Set.iUnion_const _⟩) ?_
  intro s hs
  rw [Measure.map_apply hτ (MeasurableSet.univ_pi fun i => hCm i _ (hs i))]
  exact hc fun i => ⟨s i, hs i⟩


end LineChain
end NlsGge.Specification.PR08Support

-- ===== PR08Statement_v2 31aa5d1c helpers (before theorem) =====

/-!

`NlsGge.Pressure.parameter_continuous_specification` (NlsGge/InfiniteVolume/Pressure/ParameterKernels.lean).
Drafted in P4's PR environment (p4-pr/P4PRProbe.lean dd80023a) against the approved DEF-LOCAL-KERNEL r3 objects
(`gaussianCollarKernel` = q_A, `restrictCollar/Interior`, `ExteriorIdentity`), the approved signed SP-01 objects
(`CommonLocalGaussianClass`, `circleExteriorSigma`, `componentRegion`, `componentInteriorTuple`) and DEF-TV
(`probabilityTV`).  S is the ONE fixed reference of DEF-FINITE-TILT (`t.reference_convex`); every θ ∈ ℝ^d is allowed.
The kernels are EXISTENTIAL (source: "the kernels K_{W_θ,A} can be chosen"); they are pinned by being, at every fixed θ,
versions of the physical conditionals of μ_{θ,L} (finite circle) and μ^∞_{W_θ} (line). -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory ProbabilityTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Specification
open scoped ENNReal
open NlsGge.Pressure.Internal

/-- The family entry `c` with its region replaced by the `i`-th component (only `region` is read by
`ExteriorIdentity`/`circleExteriorSigma`/`restrictCollar`/`restrictInterior`; the other fields are carried unchanged). -/
abbrev componentChoice (c : ExteriorChoice) (i : {x // x ∈ c.region.components}) : ExteriorChoice :=
  ⟨SP01R4.componentRegion i.1, c.cutoff, c.auxiliaryPeriod, c.auxiliaryOrigin⟩

/-- `r_{A_i}`: restriction of a whole-line field to the interior of the `i`-th component. -/
def componentInterior (c : ExteriorChoice) (i : {x // x ∈ c.region.components}) (u : SmoothLocal) :
    SmoothField (SP01R4.componentRegion i.1).interiorPatch :=
  SonnetBR3.restrictInterior (componentChoice c i) u

/-- `r_{C_{A_i}}`: restriction of a whole-line field to the collars of the `i`-th component. -/
def componentCollar (c : ExteriorChoice) (i : {x // x ∈ c.region.components}) (u : SmoothLocal) :
    SmoothField (SP01R4.componentRegion i.1).collarPatch :=
  SonnetBR3.restrictCollar (componentChoice c i) u

-- ===== asm tails A, C, D =====


/-!
Step 0: bridge/defeq checks (B1-B5 by `rfl`/term; B6 a proof).  Step 1: the joint kernels, the θ-independent good set
(rational-vertex domination, source 06:156-172), equivalence and TV continuity (06:173-184), circle/line identities
(M2/M3) and factorizations (06:205-212). ===== -/
open MeasureTheory ProbabilityTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Specification
open scoped ENNReal

-- (B1) the M2 density is the literal density of DEF-FINITE-TILT
example (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) :
    (fun u => ENNReal.ofReal (Real.exp (-finiteTiltPotential t θ L u))) =
      PR08Support.tiltedDensity t.physicalCoefficients t.a₀ t.a₂ t.indices θ L := rfl
-- (B2) finiteTiltLaw' is `c • γ_S.withDensity F_θ` at the fixed reference `t.reference_convex`
example (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    finiteTiltLaw' t θ L hL = (fixedReferencePartition t θ L hL)⁻¹ •
      (physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.physicalCoefficients t.a₀ t.a₂)
        t.reference_convex L hL).withDensity
        (PR08Support.tiltedDensity t.physicalCoefficients t.a₀ t.a₂ t.indices θ L) := rfl
-- (B2') ∫ F_θ dγ_S = Z
example (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (L : ℝ) (hL : 0 < L) :
    ∫⁻ u, PR08Support.tiltedDensity t.physicalCoefficients t.a₀ t.a₂ t.indices θ L u
      ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.physicalCoefficients t.a₀ t.a₂)
        t.reference_convex L hL) = fixedReferencePartition t θ L hL := rfl
-- (B3) circle exterior σ-algebras
example (c : ExteriorChoice) (L o : ℝ) :
    SP01R4.circleExteriorSigma c L o = SP05C2CircCopy.circSig c.region L o := rfl
-- (B4) restrictions
example (c : ExteriorChoice) (u : SmoothLocal) :
    SonnetBR3.restrictInterior c u = SmoothField.restrict (le_top : c.region.interiorPatch ≤ ⊤) u := rfl
example (c : ExteriorChoice) (u : SmoothLocal) :
    SonnetBR3.restrictCollar c u = SmoothField.restrict (le_top : c.region.collarPatch ≤ ⊤) u := rfl
example (c : ExteriorChoice) (i : {x // x ∈ c.region.components}) (u : SmoothLocal) :
    componentInterior c i u = SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).interiorPatch ≤ ⊤) u := rfl
example (c : ExteriorChoice) (i : {x // x ∈ c.region.components}) (u : SmoothLocal) :
    componentCollar c i u = SmoothField.restrict (le_top : (SP01R4.componentRegion i.1).collarPatch ≤ ⊤) u := rfl
example (c : ExteriorChoice) (i : {x // x ∈ c.region.components}) (L o : ℝ) :
    SP01R4.circleExteriorSigma (componentChoice c i) L o =
      SP05C2CircCopy.circSig (SP01R4.componentRegion i.1) L o := rfl
-- (B5) item 5: cutoff and auxiliary-cell data exist for every region (component regions included)
example (t : FiniteTiltParameters) (r : CollaredRegion) : Nonempty (r.CutoffData (SonnetBR3.sigmaStar t.p)) :=
  r.nonempty_cutoffData (SonnetBR3.sigmaStar_bounds t.p_gt_two).1
example (t : FiniteTiltParameters) (r : CollaredRegion) (χ : r.CutoffData (SonnetBR3.sigmaStar t.p)) :
    Nonempty (r.AuxiliaryCellData χ) := r.nonempty_auxiliaryCellData χ

/-- The periodic extension of `μ_{θ,L}` at `L = k + 1`. -/
def tiltExtLaw (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (k : ℕ) : ProbabilityMeasure SmoothLocal :=
  ⟨(finiteTiltLaw' t θ ((k : ℝ) + 1) (by positivity)).map (fun u : SmoothPeriodic ((k : ℝ) + 1) => u.val), by
    haveI := finiteTiltLaw'_isProbability t θ ((k : ℝ) + 1) (by positivity)
    exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance⟩

-- (B6) SP-06's hypothesis for the symbol `W_θ` along `L_k = k + 1`
theorem finiteTilt_periodicExtensionsConverge (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) :
    SonnetBR3.PeriodicExtensionsConverge (finiteTiltCoefficients t θ) (fun k : ℕ => (k : ℝ) + 1)
      (fun k => by positivity) (tiltExtLaw t θ) (finiteTiltLineLaw t θ) := by
  refine ⟨tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop, fun k => ?_, ?_⟩
  · exact ⟨finiteTiltLaw' t θ ((k : ℝ) + 1) (by positivity), finiteTiltLaw'_isProbability t θ _ _,
      finiteTiltLaw'_isFourierCanonicalLimit t θ _ _, rfl⟩
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
    have hg : Tendsto (fun k : ℕ => (⟨(k : ℝ) + 1, by positivity⟩ : {L : ℝ // 0 < L})) atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b => ⟨⌈b.val⌉₊, fun k hk => ?_⟩
      show b.val ≤ (k : ℝ) + 1
      have h1 : b.val ≤ (⌈b.val⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈b.val⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h := (finiteTiltLaw'_tendsto_lineLaw t θ f).comp hg
    refine h.congr fun k => ?_
    show ∫ u, f u.val ∂(finiteTiltLaw' t θ ((k : ℝ) + 1) _) =
      ∫ ω, f ω ∂((finiteTiltLaw' t θ ((k : ℝ) + 1) _).map (fun u : SmoothPeriodic ((k : ℝ) + 1) => u.val))
    rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]



open MeasureTheory ProbabilityTheory Filter Topology NlsGge.Signed NlsGge.InfiniteVolume NlsGge.Signed.Periodic
open NlsGge.Specification
open scoped ENNReal

section PR08Assembly
open NlsGge.Specification.SonnetBR3

local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

/-! ### Rational-vertex domination (source 06:156-172) -/

theorem exp_vertex_bound {d : ℕ} (Φ : ℝ) (H a b θ : Fin d → ℝ) (ha : ∀ ℓ, a ℓ ≤ θ ℓ) (hb : ∀ ℓ, θ ℓ ≤ b ℓ) :
    Real.exp (-(Φ + ∑ ℓ, θ ℓ * H ℓ)) ≤
      ∑ ε : Fin d → Bool, Real.exp (-(Φ + ∑ ℓ, (if ε ℓ then a ℓ else b ℓ) * H ℓ)) := by
  classical
  have hsplit : ∀ x : Fin d → ℝ, Real.exp (-(Φ + ∑ ℓ, x ℓ * H ℓ)) =
      Real.exp (-Φ) * ∏ ℓ, Real.exp (-(x ℓ * H ℓ)) := by
    intro x
    rw [← Real.exp_sum, ← Real.exp_add, neg_add, Finset.sum_neg_distrib]
  have h1 : ∀ ℓ, Real.exp (-(θ ℓ * H ℓ)) ≤ ∑ e : Bool, Real.exp (-((if e then a ℓ else b ℓ) * H ℓ)) := by
    intro ℓ
    rw [Fintype.sum_bool]
    show Real.exp (-(θ ℓ * H ℓ)) ≤ Real.exp (-(a ℓ * H ℓ)) + Real.exp (-(b ℓ * H ℓ))
    rcases le_total 0 (H ℓ) with h | h
    · have : -(θ ℓ * H ℓ) ≤ -(a ℓ * H ℓ) := by nlinarith [ha ℓ]
      linarith [Real.exp_le_exp.2 this, Real.exp_pos (-(b ℓ * H ℓ))]
    · have : -(θ ℓ * H ℓ) ≤ -(b ℓ * H ℓ) := by nlinarith [hb ℓ]
      linarith [Real.exp_le_exp.2 this, Real.exp_pos (-(a ℓ * H ℓ))]
  calc Real.exp (-(Φ + ∑ ℓ, θ ℓ * H ℓ)) = Real.exp (-Φ) * ∏ ℓ, Real.exp (-(θ ℓ * H ℓ)) := hsplit θ
    _ ≤ Real.exp (-Φ) * ∏ ℓ, ∑ e : Bool, Real.exp (-((if e then a ℓ else b ℓ) * H ℓ)) := by
        gcongr with ℓ
        exact h1 ℓ
    _ = ∑ ε : Fin d → Bool, Real.exp (-Φ) * ∏ ℓ, Real.exp (-((if ε ℓ then a ℓ else b ℓ) * H ℓ)) := by
        rw [Fintype.prod_sum, Finset.mul_sum]
    _ = _ := Finset.sum_congr rfl fun ε _ => (hsplit (fun ℓ => if ε ℓ then a ℓ else b ℓ)).symm

variable (t : FiniteTiltParameters)

/-- `Φ_θ(c, v)` as a function of the pair `((θ, c), v)`. -/
def pr08JointPotential (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ) :
    ((Fin t.d → ℝ) × SmoothField R.collarPatch) → SmoothField R.interiorPatch → ℝ :=
  fun x v => PR08Support.tiltedLocalPotential R χ cell (physicalWeight t.p_gt_two t.reference_convex)
    t.physicalCoefficients t.a₀ t.a₂ t.indices x.1 (x.2, v)

theorem measurable_pr08JointPotential (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p))
    (cell : R.AuxiliaryCellData χ) : Measurable (Function.uncurry (pr08JointPotential t R χ cell)) := by
  have hpair : Measurable (fun x : ((Fin t.d → ℝ) × SmoothField R.collarPatch) × SmoothField R.interiorPatch =>
      (x.1.2, x.2)) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h1 := (measurable_actualPotential R χ cell (physicalWeight t.p_gt_two t.reference_convex)
    t.physicalCoefficients t.a₀ t.a₂).comp hpair
  have h2 : Measurable (fun x : ((Fin t.d → ℝ) × SmoothField R.collarPatch) × SmoothField R.interiorPatch =>
      ∑ ℓ : Fin t.d, x.1.1 ℓ * PR08Support.localChargeIncrement R χ cell
        (physicalWeight t.p_gt_two t.reference_convex) (t.indices ℓ) (x.1.2, x.2)) :=
    Finset.measurable_sum _ fun ℓ _ => ((measurable_pi_apply ℓ).comp (measurable_fst.comp measurable_fst)).mul
      ((PR08Support.measurable_localChargeIncrement R χ cell _ (t.indices ℓ)).comp hpair)
  exact h1.add h2

/-- The admissible set, lifted to `((θ, c), v)`. -/
def pr08JointAdm (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ) :
    Set (((Fin t.d → ℝ) × SmoothField R.collarPatch) × SmoothField R.interiorPatch) :=
  {x | (x.1.2, x.2) ∈ R.admissibleCollarPairs χ cell (physicalWeight t.p_gt_two t.reference_convex)}

theorem measurableSet_pr08JointAdm (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p))
    (cell : R.AuxiliaryCellData χ) : MeasurableSet (pr08JointAdm t R χ cell) :=
  ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    (R.measurableSet_admissibleCollarPairs χ cell (physicalWeight t.p_gt_two t.reference_convex))

/-- The joint S-relative tilted kernel `(θ, c) ↦ K_θ(c, ·)` (generic `normalizedCollarKernel` on `ℝ^d × Ω_C`). -/
def pr08Kernel (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ) :
    Kernel ((Fin t.d → ℝ) × SmoothField R.collarPatch) (SmoothField R.interiorPatch) :=
  normalizedCollarKernel ((gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R).comap Prod.snd measurable_snd)
    (pr08JointPotential t R χ cell) (measurable_pr08JointPotential t R χ cell) (pr08JointAdm t R χ cell)
    (measurableSet_pr08JointAdm t R χ cell) (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (zeroSmoothField R.interiorPatch)

instance pr08Kernel_isMarkov (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p))
    (cell : R.AuxiliaryCellData χ) : IsMarkovKernel (pr08Kernel t R χ cell) :=
  normalizedCollarKernel_isMarkov _ _ _ _ _ _ _ _

theorem pr08Kernel_apply (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (θ : Fin t.d → ℝ) (c : SmoothField R.collarPatch) :
    pr08Kernel t R χ cell (θ, c) =
      PR08Support.tiltedCollarKernel t.p_gt_two t.b_pos t.reference_convex R χ cell t.indices θ c := rfl

/-- The θ-independent good collar set: good for every rational vertex. -/
def pr08Good (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ) :
    Set (SmoothField R.collarPatch) :=
  ⋂ r : Fin t.d → ℚ, PR08Support.tiltedGoodCollarSet t.p_gt_two t.b_pos t.reference_convex R χ cell t.indices
    (fun ℓ => (r ℓ : ℝ))

theorem measurableSet_pr08Good (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p))
    (cell : R.AuxiliaryCellData χ) : MeasurableSet (pr08Good t R χ cell) :=
  MeasurableSet.iInter fun r => PR08Support.measurableSet_tiltedGood _ _ _ _ _ _ _ _

theorem pr08Good_full (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (Q : Measure SmoothLocal) (hQ : SP01R4.CommonLocalGaussianClass t.p_gt_two t.b_pos t.reference_convex Q) :
    Q ((SmoothField.restrict (le_top : R.collarPatch ≤ ⊤)) ⁻¹' (pr08Good t R χ cell)ᶜ) = 0 := by
  have h : (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤)) ⁻¹' (pr08Good t R χ cell)ᶜ =
      ⋃ r : Fin t.d → ℚ, (SmoothField.restrict (le_top : R.collarPatch ≤ ⊤)) ⁻¹'
        (PR08Support.tiltedGoodCollarSet t.p_gt_two t.b_pos t.reference_convex R χ cell t.indices
          (fun ℓ => (r ℓ : ℝ)))ᶜ := by
    simp only [pr08Good, Set.compl_iInter, Set.preimage_iUnion]
  rw [h]
  exact measure_iUnion_null fun r => PR08Support.tilted_good_full t.p_gt_two t.b_pos t.physicalCoefficients t.a₀ t.a₂
    t.reference_convex R χ cell t.indices _ (fun L hL => fixedReferencePartition_lt_top t _ L hL) Q hQ

/-- The weight `v ↦ e^{-Φ_θ(c,v)}` (real). -/
def pr08W (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (c : SmoothField R.collarPatch) (θ : Fin t.d → ℝ) (v : SmoothField R.interiorPatch) : ℝ :=
  Real.exp (-PR08Support.tiltedLocalPotential R χ cell (physicalWeight t.p_gt_two t.reference_convex)
    t.physicalCoefficients t.a₀ t.a₂ t.indices θ (c, v))

theorem measurable_pr08W (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (c : SmoothField R.collarPatch) (θ : Fin t.d → ℝ) : Measurable (pr08W t R χ cell c θ) :=
  Real.measurable_exp.comp ((PR08Support.measurable_tiltedLocalPotential R χ cell _ _ _ _ _ θ).comp
    (measurable_const.prodMk measurable_id)).neg

theorem continuous_pr08W (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) :
    Continuous (fun θ => pr08W t R χ cell c θ v) := by
  unfold pr08W PR08Support.tiltedLocalPotential
  exact Real.continuous_exp.comp (continuous_const.add (continuous_finset_sum _ fun ℓ _ =>
    (continuous_apply ℓ).mul continuous_const)).neg

theorem pr08W_vertex_le (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (c : SmoothField R.collarPatch) (a b θ : Fin t.d → ℝ) (ha : ∀ ℓ, a ℓ ≤ θ ℓ) (hb : ∀ ℓ, θ ℓ ≤ b ℓ)
    (v : SmoothField R.interiorPatch) :
    pr08W t R χ cell c θ v ≤ ∑ ε : Fin t.d → Bool, pr08W t R χ cell c (fun ℓ => if ε ℓ then a ℓ else b ℓ) v := by
  unfold pr08W PR08Support.tiltedLocalPotential
  exact exp_vertex_bound _ _ a b θ ha hb

theorem collarNormalizer_eq_pr08W (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p))
    (cell : R.AuxiliaryCellData χ) (c : SmoothField R.collarPatch) (θ : Fin t.d → ℝ) :
    collarNormalizer (gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R)
      (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
        PR08Support.tiltedLocalPotential R χ cell (physicalWeight t.p_gt_two t.reference_convex)
          t.physicalCoefficients t.a₀ t.a₂ t.indices θ (c, v)) c =
      ∫⁻ v, ENNReal.ofReal (pr08W t R χ cell c θ v) ∂(gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c) :=
  rfl

/-- On `pr08Good`, every integer vertex has a finite normalizer. -/
theorem pr08Good_vertex_lt_top (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (c : SmoothField R.collarPatch) (hc : c ∈ pr08Good t R χ cell) (a b : Fin t.d → ℤ) (ε : Fin t.d → Bool) :
    ∫⁻ v, ENNReal.ofReal (pr08W t R χ cell c (fun ℓ => if ε ℓ then (a ℓ : ℝ) else (b ℓ : ℝ)) v)
      ∂(gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c) < ⊤ := by
  have h := (Set.mem_iInter.1 hc (fun ℓ => if ε ℓ then (a ℓ : ℚ) else (b ℓ : ℚ))).2.2.1
  have e : (fun ℓ => (((if ε ℓ then (a ℓ : ℚ) else (b ℓ : ℚ)) : ℚ) : ℝ)) =
      fun ℓ => if ε ℓ then (a ℓ : ℝ) else (b ℓ : ℝ) := by
    funext ℓ; split_ifs <;> simp
  rw [← collarNormalizer_eq_pr08W, ← e]
  exact h

theorem pr08Good_box_lt_top (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (c : SmoothField R.collarPatch) (hc : c ∈ pr08Good t R χ cell) (a b : Fin t.d → ℤ)
    (θ : Fin t.d → ℝ) (ha : ∀ ℓ, (a ℓ : ℝ) ≤ θ ℓ) (hb : ∀ ℓ, θ ℓ ≤ (b ℓ : ℝ)) :
    ∫⁻ v, ENNReal.ofReal (pr08W t R χ cell c θ v)
      ∂(gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c) < ⊤ := by
  calc ∫⁻ v, ENNReal.ofReal (pr08W t R χ cell c θ v) ∂(gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c)
      ≤ ∫⁻ v, ∑ ε : Fin t.d → Bool, ENNReal.ofReal
          (pr08W t R χ cell c (fun ℓ => if ε ℓ then (a ℓ : ℝ) else (b ℓ : ℝ)) v)
          ∂(gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c) := by
        refine lintegral_mono fun v => ?_
        refine le_trans (ENNReal.ofReal_le_ofReal (pr08W_vertex_le t R χ cell c _ _ θ ha hb v)) ?_
        exact (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
          (f := fun ε : Fin t.d → Bool => pr08W t R χ cell c (fun ℓ => if ε ℓ then (a ℓ : ℝ) else (b ℓ : ℝ)) v)
          (fun ε _ => (Real.exp_pos _).le)).le
    _ = ∑ ε : Fin t.d → Bool, ∫⁻ v, ENNReal.ofReal
          (pr08W t R χ cell c (fun ℓ => if ε ℓ then (a ℓ : ℝ) else (b ℓ : ℝ)) v)
          ∂(gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c) :=
        lintegral_finset_sum _ fun ε _ => (measurable_pr08W t R χ cell c _).ennreal_ofReal
    _ < ⊤ := ENNReal.sum_lt_top.2 fun ε _ => pr08Good_vertex_lt_top t R χ cell c hc a b ε

theorem collarNormalizer_pos_of_markov {C V : Type*} [MeasurableSpace C] [MeasurableSpace V]
    (q : Kernel C V) [IsMarkovKernel q] (Φ : C → V → ℝ) (c0 : C) (hΦ : Measurable (Φ c0)) :
    0 < collarNormalizer q Φ c0 := by
  have hm : Measurable (fun v => collarWeight Φ c0 v) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg)
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h := (lintegral_eq_zero_iff hm).1 h0
  have hall : ∀ v, collarWeight Φ c0 v ≠ 0 := fun v => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have : (q c0) Set.univ = 0 := by
    have h2 := ae_iff.1 h
    simpa [hall] using h2
  simp at this

/-- On `pr08Good` every real `θ` is good. -/
theorem pr08Good_mem (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (c : SmoothField R.collarPatch) (hc : c ∈ pr08Good t R χ cell) (θ : Fin t.d → ℝ) :
    c ∈ PR08Support.tiltedGoodCollarSet t.p_gt_two t.b_pos t.reference_convex R χ cell t.indices θ := by
  have h0 := Set.mem_iInter.1 hc (fun _ => 0)
  simp only [PR08Support.tiltedGoodCollarSet, goodCollarSet, Set.mem_setOf_eq, Set.mem_univ, implies_true, and_true]
  refine ⟨h0.1, ?_, ?_⟩
  · exact collarNormalizer_pos_of_markov _ _ c
      ((PR08Support.measurable_tiltedLocalPotential R χ cell _ _ _ _ _ θ).comp
        (measurable_const.prodMk measurable_id))
  · rw [collarNormalizer_eq_pr08W]
    exact pr08Good_box_lt_top t R χ cell c hc (fun ℓ => ⌊θ ℓ⌋) (fun ℓ => ⌈θ ℓ⌉) θ
      (fun ℓ => Int.floor_le _) (fun ℓ => Int.le_ceil _)

/-- (2) on `pr08Good` the kernel is strictly equivalent to `q_A(c,·)`. -/
theorem pr08Kernel_equiv (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p)) (cell : R.AuxiliaryCellData χ)
    (θ : Fin t.d → ℝ) (c : SmoothField R.collarPatch) (hc : c ∈ pr08Good t R χ cell) :
    pr08Kernel t R χ cell (θ, c) ≪ gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c ∧
      gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c ≪ pr08Kernel t R χ cell (θ, c) := by
  obtain ⟨hpos, hfin, heq⟩ := PR08Support.tiltedGood_normalizer t.p_gt_two t.b_pos t.reference_convex R χ cell
    t.indices θ c (pr08Good_mem t R χ cell c hc θ)
  rw [pr08Kernel_apply, heq]
  constructor
  · intro s hs
    rw [Measure.smul_apply, withDensity_absolutelyContinuous _ _ hs, smul_zero]
  · have hac := withDensity_absolutelyContinuous'
      (μ := gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c)
      (f := collarWeight (fun (c : SmoothField R.collarPatch) (v : SmoothField R.interiorPatch) =>
        PR08Support.tiltedLocalPotential R χ cell (physicalWeight t.p_gt_two t.reference_convex)
          t.physicalCoefficients t.a₀ t.a₂ t.indices θ (c, v)) c)
      (measurable_pr08W t R χ cell c θ).ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun v => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hs
    rcases hs with h | h
    · exact absurd h (ENNReal.inv_ne_zero.2 hfin.ne)
    · exact hac h

/-- Total variation of two `μ`-densities is bounded by the `L¹` distance of the densities. -/
theorem probabilityTV_le_integral_abs {V : Type*} [MeasurableSpace V] (μ : Measure V) (f g : V → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v)
    (P Q : Measure V) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P = μ.withDensity (fun v => ENNReal.ofReal (f v)))
    (hQ : Q = μ.withDensity (fun v => ENNReal.ofReal (g v))) :
    NlsGge.Probability.probabilityTV P Q ≤ ∫ v, |f v - g v| ∂μ := by
  haveI : Nonempty {D : Set V // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  have hreal : ∀ (h : V → ℝ), Integrable h μ → (∀ v, 0 ≤ h v) → ∀ D : Set V, MeasurableSet D →
      (μ.withDensity (fun v => ENNReal.ofReal (h v))).real D = ∫ v in D, h v ∂μ := by
    intro h hi h0 D hD
    rw [measureReal_def, withDensity_apply _ hD,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Filter.Eventually.of_forall fun v => h0 v),
      ENNReal.toReal_ofReal (setIntegral_nonneg hD fun v _ => h0 v)]
  unfold NlsGge.Probability.probabilityTV
  refine ciSup_le fun D => ?_
  rw [hP, hQ, hreal f hf hf0 D.1 D.2, hreal g hg hg0 D.1 D.2,
    ← integral_sub hf.integrableOn hg.integrableOn]
  calc |∫ v in D.1, (f v - g v) ∂μ| ≤ ∫ v in D.1, |f v - g v| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ v, |f v - g v| ∂μ :=
        setIntegral_le_integral (hf.sub hg).abs (Filter.Eventually.of_forall fun v => abs_nonneg _)

/-- (3) on `pr08Good` the kernel is continuous in `θ` for total variation (dominated convergence on a rational box). -/
theorem pr08Kernel_tv_continuous (R : CollaredRegion) (χ : R.CutoffData (sigmaStar t.p))
    (cell : R.AuxiliaryCellData χ) (c : SmoothField R.collarPatch) (hc : c ∈ pr08Good t R χ cell)
    (θ : Fin t.d → ℝ) :
    Tendsto (fun θ' => NlsGge.Probability.probabilityTV (pr08Kernel t R χ cell (θ', c)) (pr08Kernel t R χ cell (θ, c)))
      (𝓝 θ) (𝓝 0) := by
  set q := gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex R c with hq
  set w := pr08W t R χ cell c with hw
  have hw0 : ∀ θ' v, 0 ≤ w θ' v := fun _ _ => (Real.exp_pos _).le
  have hwm : ∀ θ', Measurable (w θ') := fun θ' => measurable_pr08W t R χ cell c θ'
  have hfin : ∀ θ', ∫⁻ v, ENNReal.ofReal (w θ' v) ∂q < ⊤ := fun θ' => by
    have h := (pr08Good_mem t R χ cell c hc θ').2.2.1
    rw [collarNormalizer_eq_pr08W] at h
    exact h
  have hint : ∀ θ', Integrable (w θ') q := fun θ' =>
    (lintegral_ofReal_ne_top_iff_integrable (hwm θ').aestronglyMeasurable
      (Filter.Eventually.of_forall (hw0 θ'))).1 (hfin θ').ne
  set Z : (Fin t.d → ℝ) → ℝ := fun θ' => ∫ v, w θ' v ∂q with hZ
  have hZeq : ∀ θ', ∫⁻ v, ENNReal.ofReal (w θ' v) ∂q = ENNReal.ofReal (Z θ') := fun θ' =>
    (ofReal_integral_eq_lintegral_ofReal (hint θ') (Filter.Eventually.of_forall (hw0 θ'))).symm
  have hZpos : ∀ θ', 0 < Z θ' := fun θ' => by
    have h := (pr08Good_mem t R χ cell c hc θ').2.1
    rw [collarNormalizer_eq_pr08W, hZeq] at h
    exact ENNReal.ofReal_pos.1 h
  -- the kernel as a density measure
  have hK : ∀ θ', pr08Kernel t R χ cell (θ', c) = q.withDensity (fun v => ENNReal.ofReal (w θ' v / Z θ')) := by
    intro θ'
    obtain ⟨-, -, heq⟩ := PR08Support.tiltedGood_normalizer t.p_gt_two t.b_pos t.reference_convex R χ cell
      t.indices θ' c (pr08Good_mem t R χ cell c hc θ')
    rw [pr08Kernel_apply, heq, collarNormalizer_eq_pr08W, hZeq,
      ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (hZpos θ')).ne')]
    congr 1
    funext v
    show (ENNReal.ofReal (Z θ'))⁻¹ * ENNReal.ofReal (w θ' v) = ENNReal.ofReal (w θ' v / Z θ')
    rw [ENNReal.ofReal_div_of_pos (hZpos θ'), ENNReal.div_eq_inv_mul]
  -- the dominating vertex sum on the box `[⌊θ⌋-1, ⌈θ⌉+1]`
  set a : Fin t.d → ℤ := fun ℓ => ⌊θ ℓ⌋ - 1 with ha
  set b : Fin t.d → ℤ := fun ℓ => ⌈θ ℓ⌉ + 1 with hb
  set D : SmoothField R.interiorPatch → ℝ := fun v =>
    ∑ ε : Fin t.d → Bool, w (fun ℓ => if ε ℓ then (a ℓ : ℝ) else (b ℓ : ℝ)) v with hD
  have hDint : Integrable D q := integrable_finset_sum _ fun ε _ => hint _
  have hbox : ∀ᶠ θ' in 𝓝 θ, (∀ ℓ, (a ℓ : ℝ) ≤ θ' ℓ) ∧ (∀ ℓ, θ' ℓ ≤ (b ℓ : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds θ one_pos] with θ' h'
    have hl : ∀ ℓ, |θ' ℓ - θ ℓ| < 1 := fun ℓ => by
      have := (dist_le_pi_dist θ' θ ℓ).trans_lt h'
      rwa [Real.dist_eq] at this
    refine ⟨fun ℓ => ?_, fun ℓ => ?_⟩
    · have h1 := Int.floor_le (θ ℓ)
      have h2 := (abs_lt.1 (hl ℓ)).1
      simp only [ha]; push_cast; linarith
    · have h1 := Int.le_ceil (θ ℓ)
      have h2 := (abs_lt.1 (hl ℓ)).2
      simp only [hb]; push_cast; linarith
  have hdom : ∀ᶠ θ' in 𝓝 θ, ∀ v, w θ' v ≤ D v := by
    filter_upwards [hbox] with θ' h' v
    exact pr08W_vertex_le t R χ cell c _ _ θ' h'.1 h'.2 v
  -- continuity of the normalizer
  have hZc : Tendsto Z (𝓝 θ) (𝓝 (Z θ)) := by
    refine tendsto_integral_filter_of_dominated_convergence D
      (Filter.Eventually.of_forall fun θ' => (hwm θ').aestronglyMeasurable) ?_ hDint
      (Filter.Eventually.of_forall fun v => (continuous_pr08W t R χ cell c v).tendsto θ)
    filter_upwards [hdom] with θ' h'
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw0 θ' v)]; exact h' v
  have hZhalf : ∀ᶠ θ' in 𝓝 θ, Z θ / 2 < Z θ' :=
    hZc.eventually (lt_mem_nhds (half_lt_self (hZpos θ)))
  -- L¹ convergence of the normalized densities
  set g : (Fin t.d → ℝ) → SmoothField R.interiorPatch → ℝ := fun θ' v => w θ' v / Z θ' with hg
  have hgint : ∀ θ', Integrable (g θ') q := fun θ' => (hint θ').div_const _
  have hg0 : ∀ θ' v, 0 ≤ g θ' v := fun θ' v => div_nonneg (hw0 θ' v) (hZpos θ').le
  have hL1 : Tendsto (fun θ' => ∫ v, |g θ' v - g θ v| ∂q) (𝓝 θ) (𝓝 0) := by
    have hbd : ∀ᶠ θ' in 𝓝 θ, ∀ᵐ v ∂q, ‖|g θ' v - g θ v|‖ ≤ D v / (Z θ / 2) + g θ v := by
      filter_upwards [hdom, hZhalf] with θ' h1 h2
      refine Filter.Eventually.of_forall fun v => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have hZh : 0 < Z θ / 2 := half_pos (hZpos θ)
      have e1 : g θ' v ≤ D v / (Z θ / 2) := by
        show w θ' v / Z θ' ≤ D v / (Z θ / 2)
        calc w θ' v / Z θ' ≤ w θ' v / (Z θ / 2) := div_le_div_of_nonneg_left (hw0 θ' v) hZh h2.le
          _ ≤ D v / (Z θ / 2) := div_le_div_of_nonneg_right (h1 v) hZh.le
      calc |g θ' v - g θ v| ≤ |g θ' v| + |g θ v| := abs_sub _ _
        _ = g θ' v + g θ v := by rw [abs_of_nonneg (hg0 θ' v), abs_of_nonneg (hg0 θ v)]
        _ ≤ D v / (Z θ / 2) + g θ v := by linarith
    have hlim : ∀ᵐ v ∂q, Tendsto (fun θ' => |g θ' v - g θ v|) (𝓝 θ) (𝓝 0) := by
      refine Filter.Eventually.of_forall fun v => ?_
      have h1 : Tendsto (fun θ' => g θ' v) (𝓝 θ) (𝓝 (g θ v)) :=
        ((continuous_pr08W t R χ cell c v).tendsto θ).div hZc (hZpos θ).ne'
      have h2 := (h1.sub_const (g θ v)).abs
      have h3 : |g θ v - g θ v| = 0 := by simp
      rw [h3] at h2
      exact h2
    have hT := tendsto_integral_filter_of_dominated_convergence (μ := q)
      (F := fun θ' v => |g θ' v - g θ v|) (f := fun _ => (0 : ℝ))
      (fun v => D v / (Z θ / 2) + g θ v)
      (Filter.Eventually.of_forall fun θ' => ((hgint θ').sub (hgint θ)).abs.aestronglyMeasurable) hbd
      ((hDint.div_const _).add (hgint θ)) hlim
    rw [integral_zero] at hT
    exact hT
  -- squeeze
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
    (fun θ' => NlsGge.Probability.probabilityTV_nonneg _ _) (fun θ' => ?_)
  exact probabilityTV_le_integral_abs q (g θ') (g θ) (hgint θ') (hgint θ) (hg0 θ') (hg0 θ) _ _ (hK θ') (hK θ)

end PR08Assembly


section PR08Entries
open NlsGge.Specification.SonnetBR3

local notation "CS[" R "," L "," o "]" => NlsGge.Specification.SP05C2CircCopy.circSig R L o

variable (t : FiniteTiltParameters)

/-- (5a/5b) finite-circle identity of one entry (M2 at the fixed reference, `finiteTiltLaw'`). -/
theorem pr08_circle_entry (c : ExteriorChoice) (χ : c.region.CutoffData (sigmaStar t.p))
    (cell : c.region.AuxiliaryCellData χ) :
    ∃ L₀ : ℝ, ∀ θ : Fin t.d → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      ∀ f : SmoothField c.region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
      ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma c L o] g → (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
        ∫ u, g u * f (restrictInterior c u.val) ∂(finiteTiltLaw' t θ L hL) =
          ∫ u, g u * (∫ v, f v ∂(pr08Kernel t c.region χ cell (θ, restrictCollar c u.val)))
            ∂(finiteTiltLaw' t θ L hL) := by
  obtain ⟨L₀, h⟩ := PR08Support.tilted_circle_identity t.p_gt_two t.b_pos t.physicalCoefficients t.a₀ t.a₂
    t.reference_convex c.region χ cell t.indices
  refine ⟨L₀, fun θ L hL hL₀ o hpad f hf hfb g hg hgb => ?_⟩
  haveI := finiteTiltLaw'_isProbability t θ L hL
  exact h θ L hL hL₀ o hpad (fixedReferencePartition_lt_top t θ L hL) (finiteTiltLaw' t θ L hL)
    (fixedReferencePartition t θ L hL)⁻¹ rfl f hf hfb g hg hgb

/-- (4a/4b) whole-line identity of one entry (M3: SP-06 setwise local limit passage). -/
theorem pr08_line_entry {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar t.p) F) (c : ExteriorChoice)
    (χ : c.region.CutoffData (sigmaStar t.p)) (cell : c.region.AuxiliaryCellData χ) (θ : Fin t.d → ℝ) :
    ExteriorIdentity (finiteTiltLineLaw t θ : Measure SmoothLocal) c
      ((pr08Kernel t c.region χ cell).comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id)) := by
  obtain ⟨L₀, h⟩ := pr08_circle_entry t c χ cell
  exact PR08Support.exteriorIdentity_of_circle_limit c _ (fun k : ℕ => (k : ℝ) + 1) (fun k => by positivity)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) (tiltExtLaw t θ) (finiteTiltLineLaw t θ)
    (fun k => finiteTiltLaw' t θ ((k : ℝ) + 1) (by positivity)) (fun k => rfl)
    (fun U hU ψ hψ hψb => PR08Support.patch_setwise_of_admissible t.p_gt_two t.b_pos (finiteTiltCoefficients t θ)
      (finiteTiltCoefficients_admissible t θ) F A _ _ _ _ (finiteTilt_periodicExtensionsConverge t θ) U hU ψ hψ hψb)
    ⟨L₀, fun k hk o hpad f hf hfb g hg hgb => h θ _ _ hk o hpad f hf hfb g hg hgb⟩

/-- (4c) whole-line finite-union factorization. -/
theorem pr08_line_factor {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : AdmissibleExteriorFamily (sigmaStar t.p) F) (c : ExteriorChoice)
    (χ : c.region.CutoffData (sigmaStar t.p)) (cell : c.region.AuxiliaryCellData χ)
    (χc : ∀ i : {x // x ∈ c.region.components}, (SP01R4.componentRegion i.1).CutoffData (sigmaStar t.p))
    (cellc : ∀ i : {x // x ∈ c.region.components}, (SP01R4.componentRegion i.1).AuxiliaryCellData (χc i))
    (θ : Fin t.d → ℝ) :
    ∀ᵐ u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal),
      Measure.map (SP01R4.componentInteriorTuple c.region) (pr08Kernel t c.region χ cell (θ, restrictCollar c u)) =
        Measure.pi (fun i => pr08Kernel t (SP01R4.componentRegion i.1) (χc i) (cellc i)
          (θ, SmoothField.restrict (SP01R4.componentRegion_collar_le c.region i.2) (restrictCollar c u))) := by
  have HR := pr08_line_entry t F A c χ cell θ
  have Hi := fun i => pr08_line_entry t F A (componentChoice c i) (χc i) (cellc i) θ
  have hm : ∀ i : {x // x ∈ c.region.components},
      exteriorSigma c.region.interior ≤ exteriorSigma (SP01R4.componentRegion i.1).interior := by
    intro i
    unfold exteriorSigma
    exact iSup_le fun x => le_iSup_of_le (⟨x.1, fun h => x.2 (SP01R4.componentRegion_interior_le c.region i.2 h)⟩ :
      {x : ℝ // x ∉ (SP01R4.componentRegion i.1).interior}) le_rfl
  have hmle : exteriorSigma c.region.interior ≤ (inferInstance : MeasurableSpace SmoothLocal) :=
    exteriorSigma_le_borel _
  have hcol : Measurable[exteriorSigma c.region.interior]
      (fun u : SmoothLocal => SmoothField.restrict (le_top : c.region.collarPatch ≤ ⊤) u) :=
    SP05G4.measurable_restrict_exteriorSigma' c.region.collarPatch (Set.disjoint_left.2 fun x hx hi =>
      (SP05G4.collarPatch_le_exteriorPatch c.region hx) (subset_closure hi))
  have hXm : ∀ i j : {x // x ∈ c.region.components}, j ≠ i →
      Measurable[exteriorSigma (SP01R4.componentRegion i.1).interior]
        (fun u : SmoothLocal => SmoothField.restrict (le_top : (SP01R4.componentRegion j.1).interiorPatch ≤ ⊤) u) := by
    intro i j hij
    refine SP05G4.measurable_restrict_exteriorSigma' _ (Set.disjoint_left.2 fun x hx hx' => ?_)
    have hxj : x ∈ j.1.interior := by
      have h : x ∈ (SP01R4.componentRegion j.1).interior := hx
      rwa [SP01C3.componentRegion_interior_eq] at h
    have hxi : x ∈ i.1.interior := by
      have h : x ∈ (SP01R4.componentRegion i.1).interior := hx'
      rwa [SP01C3.componentRegion_interior_eq] at h
    exact SP01C3.component_interiors_disjoint c.region i j hij hxj hxi
  have hae := PR08Support.kernel_product_of_cond_line (finiteTiltLineLaw t θ : Measure SmoothLocal) c.region hm hmle
    ((pr08Kernel t c.region χ cell).comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id))
    (fun i => (pr08Kernel t (SP01R4.componentRegion i.1) (χc i) (cellc i)).comap (fun x => (θ, x))
      (measurable_const.prodMk measurable_id))
    hcol hXm (fun f hf hfb g hg hgb => HR f hf hfb g hg hgb) (fun i f hf hfb g hg hgb => Hi i f hf hfb g hg hgb)
  exact ae_of_ae_map (SmoothField.continuous_restrict _).measurable.aemeasurable hae

/-- (5) one threshold, the circle identities of the entry and its components, and the circle factorization. -/
theorem pr08_circle_all (c : ExteriorChoice)
    (χ : c.region.CutoffData (sigmaStar t.p)) (cell : c.region.AuxiliaryCellData χ)
    (χc : ∀ i : {x // x ∈ c.region.components}, (SP01R4.componentRegion i.1).CutoffData (sigmaStar t.p))
    (cellc : ∀ i : {x // x ∈ c.region.components}, (SP01R4.componentRegion i.1).AuxiliaryCellData (χc i)) :
    ∃ L₀ : ℝ, ∀ θ : Fin t.d → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
      (c.region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
      (∀ f : SmoothField c.region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
        ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma c L o] g →
          (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
          ∫ u, g u * f (restrictInterior c u.val) ∂(finiteTiltLaw' t θ L hL) =
            ∫ u, g u * (∫ v, f v ∂(pr08Kernel t c.region χ cell (θ, restrictCollar c u.val)))
              ∂(finiteTiltLaw' t θ L hL)) ∧
      (∀ i : {x // x ∈ c.region.components},
        ∀ f : SmoothField (SP01R4.componentRegion i.1).interiorPatch → ℝ, Measurable f →
        (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
        ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma (componentChoice c i) L o] g →
          (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
          ∫ u, g u * f (componentInterior c i u.val) ∂(finiteTiltLaw' t θ L hL) =
            ∫ u, g u * (∫ v, f v ∂(pr08Kernel t (SP01R4.componentRegion i.1) (χc i) (cellc i)
              (θ, componentCollar c i u.val))) ∂(finiteTiltLaw' t θ L hL)) ∧
      ∀ᵐ u ∂(finiteTiltLaw' t θ L hL),
        Measure.map (SP01R4.componentInteriorTuple c.region)
            (pr08Kernel t c.region χ cell (θ, restrictCollar c u.val)) =
          Measure.pi (fun i => pr08Kernel t (SP01R4.componentRegion i.1) (χc i) (cellc i)
            (θ, SmoothField.restrict (SP01R4.componentRegion_collar_le c.region i.2) (restrictCollar c u.val))) := by
  obtain ⟨L₀R, hR⟩ := pr08_circle_entry t c χ cell
  choose L₀c hc using fun i : {x // x ∈ c.region.components} =>
    pr08_circle_entry t (componentChoice c i) (χc i) (cellc i)
  refine ⟨|L₀R| + ∑ i, |L₀c i|, fun θ L hL hLL o hpad => ?_⟩
  have hsum : 0 ≤ ∑ i, |L₀c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hLR : L₀R ≤ L := by linarith [le_abs_self L₀R]
  have hLc : ∀ i, L₀c i ≤ L := fun i => by
    have := Finset.single_le_sum (f := fun j => |L₀c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (L₀c i), abs_nonneg L₀R]
  have hpadi : ∀ i : {x // x ∈ c.region.components},
      ((SP01R4.componentRegion i.1).paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) :=
    fun i x hx => hpad (SP01C3.componentRegion_padded_le c.region i.2 hx)
  have HR := hR θ L hL hLR o hpad
  have Hi := fun i => hc i θ L hL (hLc i) o (hpadi i)
  refine ⟨HR, fun i => Hi i, ?_⟩
  haveI := finiteTiltLaw'_isProbability t θ L hL
  have hm : ∀ i : {x // x ∈ c.region.components}, CS[c.region, L, o] ≤ CS[SP01R4.componentRegion i.1, L, o] :=
    fun i => SP05C2CircCopy.circSig_mono (fun x hx => SP01R4.componentRegion_interior_le c.region i.2 hx) L o
  have hmle : CS[c.region, L, o] ≤ (inferInstance : MeasurableSpace (SmoothPeriodic L)) :=
    iSup_le fun x => ((measurable_patch_eval (⊤ : TopologicalSpace.Opens ℝ) x.1).comp
      measurable_subtype_coe).comap_le
  have hcol := SP05C2CircCopy.measurable_restrict_circSig c.region L o c.region.collarPatch fun x hx =>
      ⟨Set.Ioo_subset_Ico_self (hpad (SetLike.coe_subset_coe.mpr c.region.collars_subset_padded hx)),
        fun hi => (SP05G4.collarPatch_le_exteriorPatch c.region hx) (subset_closure hi)⟩
  have hXm : ∀ i j : {x // x ∈ c.region.components}, j ≠ i → Measurable[CS[SP01R4.componentRegion i.1, L, o]]
      (fun u : SmoothPeriodic L => SmoothField.restrict (le_top : (SP01R4.componentRegion j.1).interiorPatch ≤ ⊤) u.1) := by
    intro i j hij
    refine SP05C2CircCopy.measurable_restrict_circSig (SP01R4.componentRegion i.1) L o _ fun x hx => ?_
    have hxj : x ∈ j.1.interior := by
      have h : x ∈ (SP01R4.componentRegion j.1).interior := hx
      rwa [SP01C3.componentRegion_interior_eq] at h
    refine ⟨Set.Ioo_subset_Ico_self (hpadi j ((SP01R4.componentRegion j.1).interior_subset_padded hx)), ?_⟩
    rw [SP01C3.componentRegion_interior_eq]
    exact SP01C3.component_interiors_disjoint c.region i j hij hxj
  have hae := SP01C3.kernel_product_of_cond (finiteTiltLaw' t θ L hL) c.region o hm hmle
    ((pr08Kernel t c.region χ cell).comap (fun x => (θ, x)) (measurable_const.prodMk measurable_id))
    (fun i => (pr08Kernel t (SP01R4.componentRegion i.1) (χc i) (cellc i)).comap (fun x => (θ, x))
      (measurable_const.prodMk measurable_id))
    hcol hXm (fun f hf hfb g hg hgb => HR f hf hfb g hg hgb) (fun i f hf hfb g hg hgb => Hi i f hf hfb g hg hgb)
  exact ae_of_ae_map ((SmoothField.continuous_restrict _).measurable.comp measurable_subtype_coe).aemeasurable hae

end PR08Entries


-- ===== PR08Statement_v2 31aa5d1c from the theorem to the end, `sorry` replaced by the proof =====
theorem parameter_continuous_specification (t : FiniteTiltParameters)
    {additional : ℕ → ExteriorChoice} (F : ExteriorFamily additional)
    (A : SonnetBR3.AdmissibleExteriorFamily (SonnetBR3.sigmaStar t.p) F) :
    ∃ (G : ∀ k : ℕ, Set (SmoothField (F.choice k).region.collarPatch))
      (K : ∀ k : ℕ, Kernel ((Fin t.d → ℝ) × SmoothField (F.choice k).region.collarPatch)
        (SmoothField (F.choice k).region.interiorPatch))
      (hK : ∀ k, IsMarkovKernel (K k))
      (Kc : ∀ (k : ℕ) (i : {x // x ∈ (F.choice k).region.components}),
        Kernel ((Fin t.d → ℝ) × SmoothField (SP01R4.componentRegion i.1).collarPatch)
          (SmoothField (SP01R4.componentRegion i.1).interiorPatch))
      (hKc : ∀ k i, IsMarkovKernel (Kc k i)),
    ∀ k : ℕ,
      -- (1) one Borel collar set, full for the common local S-Gaussian class, independent of θ
      MeasurableSet (G k) ∧
      (∀ Q : Measure SmoothLocal, SP01R4.CommonLocalGaussianClass t.p_gt_two t.b_pos t.reference_convex Q →
        Q (SonnetBR3.restrictCollar (F.choice k) ⁻¹' (G k)ᶜ) = 0) ∧
      -- (2) on it, for every θ, strictly equivalent to q_A(c,·)
      (∀ θ : Fin t.d → ℝ, ∀ c ∈ G k,
        K k (θ, c) ≪ SonnetBR3.gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex (F.choice k).region c ∧
        SonnetBR3.gaussianCollarKernel t.p_gt_two t.b_pos t.reference_convex (F.choice k).region c ≪ K k (θ, c)) ∧
      -- (3) on it, continuous in θ for total variation
      (∀ c ∈ G k, ∀ θ : Fin t.d → ℝ,
        Tendsto (fun θ' => NlsGge.Probability.probabilityTV (K k (θ', c)) (K k (θ, c))) (𝓝 θ) (𝓝 0)) ∧
      -- (4) at every fixed θ: a version of the line conditional of μ^∞_{W_θ}, for the region and for each component,
      --     and the finite-union factorization a.s. under μ^∞_{W_θ}
      (∀ θ : Fin t.d → ℝ,
        @SonnetBR3.ExteriorIdentity (finiteTiltLineLaw t θ : Measure SmoothLocal) (F.choice k)
          ((K k).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id))
          (by haveI := hK k; infer_instance) ∧
        (∀ i : {x // x ∈ (F.choice k).region.components}, @SonnetBR3.ExteriorIdentity (finiteTiltLineLaw t θ : Measure SmoothLocal) (componentChoice (F.choice k) i)
          ((Kc k i).comap (fun c => (θ, c)) (measurable_const.prodMk measurable_id))
          (by haveI := hKc k i; infer_instance)) ∧
        ∀ᵐ u ∂(finiteTiltLineLaw t θ : Measure SmoothLocal),
          Measure.map (SP01R4.componentInteriorTuple (F.choice k).region)
              (K k (θ, SonnetBR3.restrictCollar (F.choice k) u)) =
            Measure.pi (fun i => Kc k i (θ, SmoothField.restrict
              (SP01R4.componentRegion_collar_le (F.choice k).region i.2) (SonnetBR3.restrictCollar (F.choice k) u)))) ∧
      -- (5) at every fixed θ: versions of the actual-circle-exterior conditionals of μ_{θ,L} (every sufficiently large
      --     period, every period cell containing the padded region), for the region and each component, and the
      --     factorization a.s. under μ_{θ,L}
      (∃ L₀ : ℝ, ∀ θ : Fin t.d → ℝ, ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L → ∀ o : ℝ,
        ((F.choice k).region.paddedPatch : Set ℝ) ⊆ Set.Ioo o (o + L) →
        (∀ f : SmoothField (F.choice k).region.interiorPatch → ℝ, Measurable f → (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
          ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma (F.choice k) L o] g →
            (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
            ∫ u, g u * f (SonnetBR3.restrictInterior (F.choice k) u.val) ∂(finiteTiltLaw' t θ L hL) =
              ∫ u, g u * (∫ v, f v ∂(K k (θ, SonnetBR3.restrictCollar (F.choice k) u.val)))
                ∂(finiteTiltLaw' t θ L hL)) ∧
        (∀ i : {x // x ∈ (F.choice k).region.components},
          ∀ f : SmoothField (SP01R4.componentRegion i.1).interiorPatch → ℝ, Measurable f →
          (∃ C : ℝ, ∀ v, ‖f v‖ ≤ C) →
          ∀ g : SmoothPeriodic L → ℝ, Measurable[SP01R4.circleExteriorSigma (componentChoice (F.choice k) i) L o] g →
            (∃ C : ℝ, ∀ u, ‖g u‖ ≤ C) →
            ∫ u, g u * f (componentInterior (F.choice k) i u.val) ∂(finiteTiltLaw' t θ L hL) =
              ∫ u, g u * (∫ v, f v ∂(Kc k i (θ, componentCollar (F.choice k) i u.val)))
                ∂(finiteTiltLaw' t θ L hL)) ∧
        ∀ᵐ u ∂(finiteTiltLaw' t θ L hL),
          Measure.map (SP01R4.componentInteriorTuple (F.choice k).region)
              (K k (θ, SonnetBR3.restrictCollar (F.choice k) u.val)) =
            Measure.pi (fun i => Kc k i (θ, SmoothField.restrict
              (SP01R4.componentRegion_collar_le (F.choice k).region i.2)
                (SonnetBR3.restrictCollar (F.choice k) u.val)))) := by
  classical
  let χc : ∀ (k : ℕ) (i : {x // x ∈ (F.choice k).region.components}),
      (SP01R4.componentRegion i.1).CutoffData (SonnetBR3.sigmaStar t.p) := fun k i =>
    Classical.choice ((SP01R4.componentRegion i.1).nonempty_cutoffData (SonnetBR3.sigmaStar_bounds t.p_gt_two).1)
  let cellc : ∀ (k : ℕ) (i : {x // x ∈ (F.choice k).region.components}),
      (SP01R4.componentRegion i.1).AuxiliaryCellData (χc k i) := fun k i =>
    Classical.choice ((SP01R4.componentRegion i.1).nonempty_auxiliaryCellData (χc k i))
  refine ⟨fun k => pr08Good t (F.choice k).region (A.cutoff k) (A.cell k),
    fun k => pr08Kernel t (F.choice k).region (A.cutoff k) (A.cell k), fun k => inferInstance,
    fun k i => pr08Kernel t (SP01R4.componentRegion i.1) (χc k i) (cellc k i), fun k i => inferInstance,
    fun k => ⟨measurableSet_pr08Good t _ _ _, fun Q hQ => pr08Good_full t _ _ _ Q hQ,
      fun θ c hc => pr08Kernel_equiv t _ _ _ θ c hc, fun c hc θ => pr08Kernel_tv_continuous t _ _ _ c hc θ,
      fun θ => ⟨pr08_line_entry t F A (F.choice k) (A.cutoff k) (A.cell k) θ,
        fun i => pr08_line_entry t F A (componentChoice (F.choice k) i) (χc k i) (cellc k i) θ,
        pr08_line_factor t F A (F.choice k) (A.cutoff k) (A.cell k) (χc k) (cellc k) θ⟩,
      pr08_circle_all t (F.choice k) (A.cutoff k) (A.cell k) (χc k) (cellc k)⟩⟩

end NlsGge.Pressure


end
end P9WrapPR08
