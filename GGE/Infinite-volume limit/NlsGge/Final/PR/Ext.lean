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
import NlsGge.Measure.ActualCountableGaussianFiniteRestriction
import NlsGge.Signed.ScalarRemainderTails
import NlsGge.Signed.ScalarLikelihoodFP09Limits
import NlsGge.Signed.IdentificationNormalizers
import NlsGge.Signed.IdentificationFP05Clauses
import NlsGge.Signed.FourierPartitionBoundPlane
import NlsGge.Signed.FourierPartitionBoundSchurFinal
import NlsGge.Final.PR.Chain

open scoped ContDiff
open NlsGge.InfiniteVolume
noncomputable section

--
/-! PR-04(b)-EXT supporting lemmas.  Route = source 06_pressure_finite_anchor.tex:100-110: for `−η/2 < δ < 0` the
reference `S+δ` is a convex reference (IN-FINITE-PERTURBATION, decrement of coefficient 0 by `−δ ≤ η/2`), the Gaussian
precision change (inlined F07 `countableGaussian_tilt38`, now with `q = S`, `q' = S+δ`) gives the partition-ratio
identity on the negative side, so the literal extended pressure equals `𝔭^S_L(θ_δ) + L⁻¹ Σ_n log(1+δ/S_n)` on
`(−η/2, ∞)`; both summands have ordinary derivatives at 0 (P10 s4-d2 lemmas). Normalizer positivity/finiteness are
from the DEF-MASS-ANCHOR characterization at the reference `S+δ` (FP-13 via `fourier_partition_upper_bound`). -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal

theorem P11_physicalGaussianLaw_congr {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ₁ σ₂ : ℕ → ℝ} (h : σ₁ = σ₂)
    (h₁ : IsConvexReference p b σ₁) (h₂ : IsConvexReference p b σ₂) (L : ℝ) (hL : 0 < L) :
    physicalGaussianLaw p b hp hb σ₁ h₁ L hL = physicalGaussianLaw p b hp hb σ₂ h₂ L hL := by
  subst h
  rfl

/-- `S ≥ η` for the convexity constant `η` of the reference. -/
theorem P11_ref_lowerWith (t : FiniteTiltParameters) {B η : ℝ}
    (hW : IsConvexReferenceWith t.p t.b t.referenceCoefficients B η) (x : ℝ) :
    η ≤ evenSeries t.referenceCoefficients x := by
  have hp0 : 0 < t.p := by linarith [t.p_gt_two]
  have h1 := NlsGge.Signed.factorialSymbol_one_le (b := t.b) hp0 x
  have h2 := hW.le_evenSeries hp0 x
  have hη := hW.2.1
  nlinarith [mul_le_mul_of_nonneg_left h1 hη.le]

/-- negative shift `−η/2 < δ < 0`: IN-FINITE-PERTURBATION (decrement of the order-0 coefficient by `−δ`). -/
theorem P11_admissible_neg (t : FiniteTiltParameters) {B η : ℝ}
    (hW : IsConvexReferenceWith t.p t.b t.referenceCoefficients B η) (δ : ℝ) (hδ : -(η / 2) < δ) (hδ0 : δ < 0) :
    IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients δ 0) := by
  have h := ((admissible_finite_perturbation t.p_gt_two t.b_pos).2 _ B η hW 0 (-δ) (by linarith)
    (by linarith)).1
  refine ⟨B + -δ, η - -δ, ?_⟩
  convert h using 1
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [physicalCorrection, factorialWeight_zero]
    all_goals ring
  · simp [physicalCorrection, hj]

/-- `S+δ` is a convex reference for every `δ > −η/2`. -/
theorem P11_admissible (t : FiniteTiltParameters) {B η : ℝ}
    (hW : IsConvexReferenceWith t.p t.b t.referenceCoefficients B η) (δ : ℝ) (hδ : -(η / 2) < δ) :
    IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients δ 0) := by
  rcases le_or_gt 0 δ with h0 | h0
  · exact mass_shift_convex (lt_trans two_pos t.p_gt_two) t.b_pos _ t.reference_convex δ h0
  · exact P11_admissible_neg t hW δ hδ h0

/-- the potential of the reference `S+δ` is `𝒱_{S|S,L}` (`R_{0,L} = 0`). -/
theorem P11_shift_potential (t : FiniteTiltParameters) (δ L : ℝ) (u : SmoothPeriodic L) :
    (∑' j, physicalCorrection t.referenceCoefficients δ 0 j *
        NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder j L u.val.toFun) =
      NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun := by
  rw [P10_relativeScalarTotal_ref_eq]
  refine tsum_congr fun j => ?_
  rcases j with _ | _ | j
  · have h0 : NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder 0 L u.val.toFun = 0 := by
      unfold NlsGge.Signed.Periodic.CP7FP09Probe.scalarRemainder
      exact P10_scalarRemainder_zero L _
    rw [h0]
    simp
  · simp [physicalCorrection]
  · simp [physicalCorrection]

/-- E1/E2 at a single admissible reference `S+δ`. -/
theorem P11_shift_normalizer (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) (δ : ℝ)
    (hτ : IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients δ 0)) :
    0 < (∫⁻ u, ENNReal.ofReal (Real.exp
        (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
        ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ L hL)) ∧
    (∫⁻ u, ENNReal.ofReal (Real.exp
        (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
        ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ L hL))
      < ⊤ ∧
    L⁻¹ * Real.log (∫⁻ u, ENNReal.ofReal (Real.exp
        (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
        ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ L hL)).toReal
      = massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ
          L hL 0 le_rfl := by
  have H := massShiftGaussianPressure_characterization fourier_partition_upper_bound t.p t.b t.p_gt_two t.b_pos
    (physicalCorrection t.referenceCoefficients δ 0) hτ L hL 0 le_rfl
  dsimp only at H
  obtain ⟨-, -, hpos, -, hreal, hpress⟩ := H
  have hγ : physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos
      (physicalCorrection (physicalCorrection t.referenceCoefficients δ 0) 0 0)
      (mass_shift_convex (lt_trans two_pos t.p_gt_two) t.b_pos _ hτ 0 le_rfl) L hL =
      physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ L hL :=
    P11_physicalGaussianLaw_congr t.p_gt_two t.b_pos (P10_physicalCorrection_zero_zero _) _ _ L hL
  rw [hγ] at hpos hreal hpress
  simp only [P11_shift_potential] at hpos hreal hpress
  rw [hreal]
  refine ⟨ENNReal.ofReal_pos.2 hpos, ENNReal.ofReal_lt_top, ?_⟩
  rw [hpress, ENNReal.toReal_ofReal hpos.le]

/-- Gaussian precision DEcrease `S → S+δ`, `−η/2 < δ ≤ 0`: `γ_{S+δ} = d e^{−δ Q₀} γ_S`, `log d = Σ_n log(1+δ/S_n)`. -/
theorem P11_gaussian_tilt_neg (t : FiniteTiltParameters) {B η : ℝ}
    (hW : IsConvexReferenceWith t.p t.b t.referenceCoefficients B η) (L : ℝ) (hL : 0 < L) (δ : ℝ)
    (hδ : -(η / 2) < δ) (hδ0 : δ ≤ 0)
    (hτ : IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients δ 0)) :
    ∃ d : ℝ, 0 < d ∧
      Real.log d = ∑' n : ℤ, Real.log (1 + δ / evenSeries t.referenceCoefficients (physicalFrequency L n)) ∧
      physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ L hL =
        (massShiftGaussian t L hL 0 le_rfl).withDensity (fun u => ENNReal.ofReal d *
          ENNReal.ofReal (Real.exp (-δ * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) := by
  have hS := P11_ref_lowerWith t hW
  have hη := hW.2.1
  have hSn : ∀ n : ℤ, 0 < evenSeries t.referenceCoefficients (physicalFrequency L n) :=
    fun n => hη.trans_le (hS _)
  set q : ℤ → ℝ := fun n => evenSeries t.referenceCoefficients (physicalFrequency L n) + 0 with hqdef
  set q' : ℤ → ℝ := fun n => evenSeries t.referenceCoefficients (physicalFrequency L n) + δ with hq'def
  have hq' : ∀ n, 0 < q' n := fun n => by simp only [hq'def]; linarith [hS (physicalFrequency L n)]
  have hle : ∀ n, q' n ≤ q n := fun n => by simp only [hqdef, hq'def]; linarith
  have hsum : Summable (fun n : ℤ => (q n - q' n) / q n) := by
    have hs := (summable_gaussianMassDensityFinite t L hL 0 le_rfl).mul_left (-δ)
    refine hs.congr fun n => ?_
    simp only [hqdef, hq'def, physicalFrequency]
    rw [div_eq_mul_inv]
    ring
  have hmar : ∀ n, (1 / 2 : ℝ) * q n ≤ q' n := fun n => by
    simp only [hqdef, hq'def]; linarith [hS (physicalFrequency L n)]
  obtain ⟨d, hd0, hd⟩ := NlsGge.Birkhoff.hasProd_ratio38 q q' hq' hle (1 / 2) (by norm_num) hmar hsum
  have hcoord := NlsGge.Birkhoff.countableGaussian_tilt38 q q' hq' hle hsum d hd0 hd
  refine ⟨d, hd0, ?_, ?_⟩
  · -- `log d` through the logarithmic series (summable: `|log(1+x)| ≤ −2x` for `−1/2 < x ≤ 0`)
    have hb : ∀ n : ℤ, 0 ≤ -Real.log (1 + δ / evenSeries t.referenceCoefficients (physicalFrequency L n)) ∧
        -Real.log (1 + δ / evenSeries t.referenceCoefficients (physicalFrequency L n)) ≤
          -2 * δ * (evenSeries t.referenceCoefficients (2 * Real.pi * n / L) + 0)⁻¹ := by
      intro n
      have hS' := hS (physicalFrequency L n)
      have h1 : -(1 / 2) < δ / evenSeries t.referenceCoefficients (physicalFrequency L n) := by
        rw [lt_div_iff₀ (hSn n)]
        linarith
      have h2 : δ / evenSeries t.referenceCoefficients (physicalFrequency L n) ≤ 0 := by
        rw [div_le_iff₀ (hSn n)]
        linarith
      have hx2 : -2 * δ * (evenSeries t.referenceCoefficients (2 * Real.pi * n / L) + 0)⁻¹ =
          -2 * (δ / evenSeries t.referenceCoefficients (physicalFrequency L n)) := by
        simp only [physicalFrequency, add_zero]
        rw [div_eq_mul_inv]
        ring
      rw [hx2]
      set x := δ / evenSeries t.referenceCoefficients (physicalFrequency L n) with hxdef
      have hpos1 : 0 < 1 + x := by linarith
      have hup : Real.log (1 + x) ≤ x := by
        have := Real.log_le_sub_one_of_pos hpos1
        linarith
      have h3 : 1 / (1 + x) ≤ 1 - 2 * x := by
        rw [div_le_iff₀ hpos1]
        nlinarith
      have hlo : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hpos1
      rw [← one_div] at hlo
      constructor <;> linarith
    have hneg : Summable (fun n : ℤ =>
        -Real.log (1 + δ / evenSeries t.referenceCoefficients (physicalFrequency L n))) :=
      Summable.of_nonneg_of_le (fun n => (hb n).1) (fun n => (hb n).2)
        ((summable_gaussianMassDensityFinite t L hL 0 le_rfl).mul_left (-2 * δ))
    have hsl : Summable (fun n : ℤ =>
        Real.log (1 + δ / evenSeries t.referenceCoefficients (physicalFrequency L n))) := by
      simpa only [neg_neg] using hneg.neg
    have hpos : ∀ n : ℤ, 0 < q' n / q n := fun n => div_pos (hq' n) (lt_of_lt_of_le (hq' n) (hle n))
    have hlog : HasSum (fun n : ℤ => Real.log (q' n / q n))
        (∑' n : ℤ, Real.log (1 + δ / evenSeries t.referenceCoefficients (physicalFrequency L n))) := by
      refine hsl.hasSum.congr_fun fun n => ?_
      congr 1
      simp only [hqdef, hq'def, add_zero]
      rw [add_div, div_self (hSn n).ne']
    have hprod := Real.hasProd_of_hasSum_log hpos hlog
    rw [hd.unique hprod, Real.log_exp]
  · have hG : Measurable (NlsGge.Birkhoff.gaussTiltDensity38 (fun n => q n - q' n) d) :=
      NlsGge.Birkhoff.measurable_gaussTiltDensity38 _ d
    have hFG : (fun u : SmoothPeriodic L => ENNReal.ofReal d *
        ENNReal.ofReal (Real.exp (-δ * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) =
        (NlsGge.Birkhoff.gaussTiltDensity38 (fun n => q n - q' n) d) ∘ smoothFourierCoefficients L := by
      funext u
      have hc : ∀ n, 0 ≤ q n - q' n := fun n => sub_nonneg.2 (hle n)
      have hP := (P10_hasSum_coeff_sq L hL u).mul_left (-δ)
      have hsu : Summable (fun n : ℤ => (q n - q' n) * ‖smoothFourierCoefficients L u n‖ ^ 2) :=
        hP.summable.congr fun n => by simp only [hqdef, hq'def]; ring
      simp only [Function.comp_apply]
      rw [NlsGge.Birkhoff.gaussTiltDensity_eq38 _ hc d _ hsu]
      congr 3
      rw [← hP.tsum_eq]
      exact tsum_congr fun n => by simp only [hqdef, hq'def]; ring
    set ν := (massShiftGaussian t L hL 0 le_rfl).withDensity (fun u => ENNReal.ofReal d *
        ENNReal.ofReal (Real.exp (-δ * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) with hν
    have hmap : ν.map (smoothFourierCoefficients L) =
        fourierCoordinateLaw (evenSeries (physicalCorrection t.referenceCoefficients δ 0)) L := by
      rw [hν, P10_map_withDensity_ae (measurable_smoothFourierCoefficients L) hG
        (Filter.Eventually.of_forall fun u => congrFun hFG u), P10_massShiftGaussian_map t L hL 0 le_rfl,
        ← hcoord]
      unfold fourierCoordinateLaw
      congr 1
      funext n
      exact (P10_massShift_rate t δ L n).symm
    exact (physicalGaussianLaw_unique t.p t.b t.p_gt_two t.b_pos _ hτ L hL ν hmap).symm

/-- partition ratio on the negative side: `Z^{S+δ}_{S+δ,L} = d · Z^S_{θ_δ,L}`. -/
theorem P11_partition_neg (t : FiniteTiltParameters) {B η : ℝ}
    (hW : IsConvexReferenceWith t.p t.b t.referenceCoefficients B η) (L : ℝ) (hL : 0 < L) (δ : ℝ)
    (hδ : -(η / 2) < δ) (hδ0 : δ ≤ 0)
    (hτ : IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients δ 0)) :
    ∃ d : ℝ, 0 < d ∧
      Real.log d = ∑' n : ℤ, Real.log (1 + δ / evenSeries t.referenceCoefficients (physicalFrequency L n)) ∧
      (∫⁻ u, ENNReal.ofReal (Real.exp
        (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
        ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ L hL)) =
        ENNReal.ofReal d * fixedReferencePartition (massRayParams t) (fun _ => δ) L hL := by
  obtain ⟨d, hd0, hlog, hγ⟩ := P11_gaussian_tilt_neg t hW L hL δ hδ hδ0 hτ
  refine ⟨d, hd0, hlog, ?_⟩
  have hm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal d *
      ENNReal.ofReal (Real.exp (-δ * NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun))) :=
    measurable_const.mul ((Real.measurable_exp.comp ((P10_measurable_Q0 L).const_mul (-δ))).ennreal_ofReal)
  have hg : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (Real.exp
      (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))) :=
    (Real.measurable_exp.comp (P10_measurable_V t L).neg).ennreal_ofReal
  rw [hγ, lintegral_withDensity_eq_lintegral_mul _ hm hg]
  unfold fixedReferencePartition
  rw [P10_massRay_referenceGaussian, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  simp only [Pi.mul_apply]
  rw [P10_massRay_potential, mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

/-- the literal extended pressure equals `𝔭^S_L(θ_δ) + L⁻¹ Σ_n log(1+δ/S_n)` on `(−η/2, ∞)`. -/
theorem P11_ext_eq (t : FiniteTiltParameters) {B η : ℝ}
    (hW : IsConvexReferenceWith t.p t.b t.referenceCoefficients B η) (L : ℝ) (hL : 0 < L) (δ : ℝ)
    (hδ : -(η / 2) < δ) (hτ : IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients δ 0)) :
    L⁻¹ * Real.log (∫⁻ u, ENNReal.ofReal (Real.exp
        (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
        ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ L hL)).toReal
      = finitePeriodPressure' (massRayParams t) (fun _ => δ) L hL +
        L⁻¹ * ∑' n : ℤ, Real.log (1 + δ / evenSeries t.referenceCoefficients (physicalFrequency L n)) := by
  rcases le_or_gt 0 δ with h0 | h0
  · have hZ : (∫⁻ u, ENNReal.ofReal (Real.exp
        (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
        ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0) hτ L hL)) =
        massShiftPartition t L hL δ h0 := rfl
    rw [hZ, ← massShiftGaussianPressure_eq_log_partition]
    exact P10_massRay_pressure t L hL δ h0
  · obtain ⟨d, hd0, hlog, hZ⟩ := P11_partition_neg t hW L hL δ hδ h0.le hτ
    have hF0 := fixedReferencePartition_pos (massRayParams t) (fun _ => δ) L hL
    have hFt := fixedReferencePartition_lt_top (massRayParams t) (fun _ => δ) L hL
    have hpos : 0 < (fixedReferencePartition (massRayParams t) (fun _ => δ) L hL).toReal :=
      ENNReal.toReal_pos hF0.ne' hFt.ne
    rw [hZ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hd0.le, Real.log_mul hd0.ne' hpos.ne', hlog]
    unfold finitePeriodPressure' finitePeriodPressure
    ring

end NlsGge.Pressure
end
--
/-!

"At t=0 a small negative δ is also permitted: S+δ remains positive and convex with a smaller positive margin.
Consequently the asserted derivative at zero agrees with an ordinary derivative of a local extension."
No new definition: the extension is described by the literal normalized partition `Z^{S+δ}_{S+δ,L}` of
06_pressure.tex:57-59 at the shifted reference `S+δ` (unchanged potential `𝒱_{S|S,L}`), inlined via `let`. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Pressure
open MeasureTheory NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.Pressure.MassAnchorConditional
open scoped ENNReal

/-- Formal statement. -/
theorem mass_ray_pressure_local_extension (t : FiniteTiltParameters) (L : ℝ) (hL : 0 < L) :
    ∃ η' : ℝ, ∃ hη' : 0 < η',
    ∃ hadm : ∀ δ : ℝ, -η' < δ →
        IsConvexReference t.p t.b (physicalCorrection t.referenceCoefficients δ 0),
      let Z : (δ : ℝ) → -η' < δ → ℝ≥0∞ := fun δ hδ =>
        ∫⁻ u, ENNReal.ofReal (Real.exp
          (-NlsGge.Specification.SonnetBR3.relativeScalarTotal t.referenceCoefficients 0 0 L u.val.toFun))
          ∂(physicalGaussianLaw t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0)
              (hadm δ hδ) L hL)
      -- (E1) the extended normalizer is positive and finite (before any real logarithm)
      (∀ (δ : ℝ) (hδ : -η' < δ), 0 < Z δ hδ ∧ Z δ hδ < ⊤) ∧
      -- (E2) it is the DEF-MASS-ANCHOR pressure of the admissible reference `S+δ` at zero mass shift
      (∀ (δ : ℝ) (hδ : -η' < δ), L⁻¹ * Real.log (Z δ hδ).toReal =
        massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos (physicalCorrection t.referenceCoefficients δ 0)
          (hadm δ hδ) L hL 0 le_rfl) ∧
      -- (E3) on the ray `δ ≥ 0` it is the ray partition function `Z^{S+δ}_{S+δ,L}` itself
      (∀ (δ : ℝ) (hδ : 0 ≤ δ), Z δ (lt_of_lt_of_le (neg_neg_of_pos hη') hδ) = massShiftPartition t L hL δ hδ) ∧
      -- (E4) `Q_{0,L}` is integrable under `μ_{S,L}`
      Integrable (fun u : SmoothPeriodic L => NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun)
        (massShiftFiniteLaw t L hL 0 le_rfl) ∧
      -- (E5) a local extension exists (non-vacuity of E6)
      (∃ F : ℝ → ℝ, ∀ (δ : ℝ) (hδ : -η' < δ), F δ = L⁻¹ * Real.log (Z δ hδ).toReal) ∧
      -- (E6) EVERY local extension agrees with `𝔞_L` on `[0,∞)` and has the ordinary derivative at `0`
      ∀ F : ℝ → ℝ, (∀ (δ : ℝ) (hδ : -η' < δ), F δ = L⁻¹ * Real.log (Z δ hδ).toReal) →
        (∀ (δ : ℝ) (hδ : 0 ≤ δ), F δ = massShiftGaussianPressure t.p t.b t.p_gt_two t.b_pos
          t.referenceCoefficients t.reference_convex L hL δ hδ) ∧
        HasDerivAt F (gaussianMassDensityFinite t L 0 -
          L⁻¹ * ∫ u, NlsGge.Hierarchy.Positive.periodCharge 0 L u.val.toFun
            ∂(massShiftFiniteLaw t L hL 0 le_rfl)) 0 := by
  obtain ⟨B, η, hW⟩ := t.reference_convex
  change IsConvexReferenceWith t.p t.b t.referenceCoefficients B η at hW
  have hη := hW.2.1
  refine ⟨η / 2, by linarith, fun δ hδ => P11_admissible t hW δ hδ, ?_⟩
  intro Z
  refine ⟨fun δ hδ => ⟨(P11_shift_normalizer t L hL δ (P11_admissible t hW δ hδ)).1,
      (P11_shift_normalizer t L hL δ (P11_admissible t hW δ hδ)).2.1⟩,
    fun δ hδ => (P11_shift_normalizer t L hL δ (P11_admissible t hW δ hδ)).2.2,
    fun δ hδ => rfl,
    (mass_ray_pressure_derivative t L hL 0 le_rfl).1,
    ⟨fun δ => if h : -(η / 2) < δ then L⁻¹ * Real.log (Z δ h).toReal else 0, fun δ hδ => dif_pos hδ⟩, ?_⟩
  intro F hF
  refine ⟨fun δ hδ => ?_, ?_⟩
  · rw [hF δ (by linarith), massShiftGaussianPressure_eq_log_partition]
    rfl
  · have hd := (P10_hasDerivAt_massRayPressure t L hL 0).add
      ((P10_hasDerivAt_logMass t L hL 0 le_rfl).const_mul L⁻¹)
    have hev : F =ᶠ[nhds 0] fun r : ℝ => finitePeriodPressure' (massRayParams t) (fun _ => r) L hL +
        L⁻¹ * ∑' n : ℤ, Real.log (1 + r / evenSeries t.referenceCoefficients (physicalFrequency L n)) := by
      filter_upwards [Ioi_mem_nhds (show -(η / 2) < (0 : ℝ) by linarith)] with δ hδ
      rw [hF δ hδ]
      exact P11_ext_eq t hW L hL δ hδ (P11_admissible t hW δ hδ)
    have key := hd.congr_of_eventuallyEq hev
    convert key using 1
    rw [P10_massRay_law t L hL 0 le_rfl]
    unfold gaussianMassDensityFinite physicalFrequency
    ring

end NlsGge.Pressure
end
