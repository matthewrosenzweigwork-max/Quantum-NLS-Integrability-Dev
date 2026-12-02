import NlsGge.Measure.ComplexGaussian
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic

/-! Scalar action law for the exact source complex Gaussian. The rate-one
polar-integral proof and rate scaling are reused verbatim up to namespace and
names from NlsGge/Birkhoff/S05FreeEnergy38b.lean; no new source hypothesis. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Function NlsGge.Measure
open scoped ENNReal
namespace LiebLiniger.FixedPeriod.GaussianPolar

/-- Scaling of the proper complex Gaussian: `complexGaussian a` is the image of `complexGaussian 1`
under multiplication by `a^{-1/2}`. -/
lemma complexGaussian_eq_map_smul (a : ℝ) (ha : 0 < a) :
    complexGaussian a = (complexGaussian 1).map (fun z : ℂ => (Real.sqrt a)⁻¹ • z) := by
  set c : ℝ := (Real.sqrt a)⁻¹ with hc
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hvar : (NNReal.mk (c ^ 2) (sq_nonneg _)) * componentVariance 1 = componentVariance a := by
    apply NNReal.eq
    rw [NNReal.coe_mul, componentVariance_coe 1 one_pos, componentVariance_coe a ha]
    show c ^ 2 * (1 / (2 * 1)) = 1 / (2 * a)
    rw [hc, inv_pow, Real.sq_sqrt ha.le]
    field_simp
  have hp : ((gaussianReal 0 (componentVariance 1)).prod (gaussianReal 0 (componentVariance 1))).map
      (Prod.map (fun x : ℝ => c * x) (fun y : ℝ => c * y)) =
      (gaussianReal 0 (componentVariance a)).prod (gaussianReal 0 (componentVariance a)) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    simp only [gaussianReal_map_const_mul, mul_zero, hvar]
  have hf : (fun z : ℂ => c • z) ∘ Complex.measurableEquivRealProd.symm =
      Complex.measurableEquivRealProd.symm ∘ (Prod.map (fun x : ℝ => c * x) (fun y : ℝ => c * y)) := by
    funext p
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  have hm : Measurable (fun z : ℂ => c • z) := by fun_prop
  unfold complexGaussian
  rw [Measure.map_map hm complexGaussian_measurable_transport, hf,
    ← Measure.map_map complexGaussian_measurable_transport (by fun_prop), hp]

/-- The action `a ‖z‖²` of the rate-`a` Gaussian has the same law as `‖w‖²` for the rate-one
Gaussian: the law does not depend on the rate. -/
lemma map_rateSqNorm_complexGaussian (a : ℝ) (ha : 0 < a) :
    (complexGaussian a).map (fun z : ℂ => a * ‖z‖ ^ 2) =
      (complexGaussian 1).map (fun w : ℂ => ‖w‖ ^ 2) := by
  have hsq : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hm : Measurable (fun z : ℂ => (Real.sqrt a)⁻¹ • z) := by fun_prop
  rw [complexGaussian_eq_map_smul a ha,
    Measure.map_map (by fun_prop) hm]
  congr 1
  funext w
  simp only [Function.comp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsq]
  rw [mul_pow, inv_pow, Real.sq_sqrt ha.le]
  field_simp


/-- Radial integral: `∫_0^{√t} r (1/π) e^{-r²} dr = (1 - e^{-t})/(2π)`. -/
lemma radial_integral (t : ℝ) (ht : 0 ≤ t) :
    ∫ r in (0 : ℝ)..Real.sqrt t, r * ((1 / Real.pi) * Real.exp (-r ^ 2)) =
      (1 - Real.exp (-t)) / (2 * Real.pi) := by
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) (Real.sqrt t),
      HasDerivAt (fun r : ℝ => -(1 / (2 * Real.pi)) * Real.exp (-r ^ 2))
        (r * ((1 / Real.pi) * Real.exp (-r ^ 2))) r := by
    intro r _
    have h0 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have h1 := h0.neg
    have h2 := (h1.exp).const_mul (-(1 / (2 * Real.pi)))
    convert h2 using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    exact (by fun_prop : Continuous fun r : ℝ => r * ((1 / Real.pi) * Real.exp (-r ^ 2))).intervalIntegrable _ _)]
  simp only [Real.sq_sqrt ht, neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_one]
  field_simp
  ring

/-- `P(|g|² ≤ t) = 1 - e^{-t}` for the rate-one proper complex Gaussian (polar coordinates). -/
lemma complexGaussian_sqNorm_le (t : ℝ) (ht : 0 ≤ t) :
    complexGaussian 1 {z : ℂ | ‖z‖ ^ 2 ≤ t} = ENNReal.ofReal (1 - Real.exp (-t)) := by
  have hs : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ t} := measurableSet_le (by fun_prop) measurable_const
  rw [complexGaussian_density 1 one_pos, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have hpt : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ({z : ℂ | ‖z‖ ^ 2 ≤ t}.indicator
          (fun z : ℂ => ENNReal.ofReal ((1 / Real.pi) * Real.exp (-1 * ‖z‖ ^ 2)))
          (Complex.polarCoord.symm p)) =
        (Set.Ioc (0 : ℝ) (Real.sqrt t)).indicator
          (fun r : ℝ => ENNReal.ofReal (r * ((1 / Real.pi) * Real.exp (-r ^ 2)))) p.1 * 1 := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    simp only [Set.indicator, Set.mem_ofPred_eq, hn, Set.mem_Ioc, smul_eq_mul, mul_one]
    by_cases hle : p.1 ^ 2 ≤ t
    · have : p.1 ≤ Real.sqrt t := Real.le_sqrt_of_sq_le hle
      simp only [hle, this, and_self, hp1, ite_true]
      rw [← ENNReal.ofReal_mul hp1.le]
      congr 1
      ring_nf
    · have : ¬ p.1 ≤ Real.sqrt t := fun h => hle (by
        have := pow_le_pow_left₀ hp1.le h 2
        rwa [Real.sq_sqrt ht] at this)
      simp [hle, this]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt]
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) =
      (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hF : Measurable (fun r : ℝ => ENNReal.ofReal (r * ((1 / Real.pi) * Real.exp (-r ^ 2)))) := by
    fun_prop
  rw [hprod, lintegral_prod_mul (hF.indicator measurableSet_Ioc).aemeasurable aemeasurable_const,
    lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]
  have hcont : Continuous (fun r : ℝ => r * ((1 / Real.pi) * Real.exp (-r ^ 2))) := by fun_prop
  have hI : ∫⁻ r in Set.Ioc (0 : ℝ) (Real.sqrt t),
      ENNReal.ofReal (r * ((1 / Real.pi) * Real.exp (-r ^ 2))) =
      ENNReal.ofReal ((1 - Real.exp (-t)) / (2 * Real.pi)) := by
    have hint : IntegrableOn (fun r : ℝ => r * ((1 / Real.pi) * Real.exp (-r ^ 2)))
        (Set.Ioc (0 : ℝ) (Real.sqrt t)) :=
      (hcont.continuousOn.integrableOn_Icc (a := 0) (b := Real.sqrt t)).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun r hr => mul_nonneg hr.1.le (by positivity))), ← intervalIntegral.integral_of_le (Real.sqrt_nonneg t),
      radial_integral t ht]
  rw [hI, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo, one_mul, ← ENNReal.ofReal_mul (div_nonneg (by
      have := Real.exp_le_one_iff.2 (show -t ≤ 0 by linarith)
      linarith) (by positivity))]
  congr 1
  field_simp
  ring_nf

/-- **The squared modulus of the rate-one proper complex Gaussian is an exponential random variable
of rate (and mean) one.** -/
theorem map_sqNorm_complexGaussian_eq_expMeasure :
    (complexGaussian 1).map (fun w : ℂ => ‖w‖ ^ 2) = expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  have hE : expMeasure 1 (Set.Iic t) = ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-(1 * t)) else 0) := by
    rw [← cdf_expMeasure_eq one_pos t, cdf_eq_real, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hE, Measure.map_apply (by fun_prop) measurableSet_Iic]
  by_cases ht : 0 ≤ t
  · simp only [ht, ite_true]
    have := complexGaussian_sqNorm_le t ht
    rw [one_mul]
    exact this
  · have : (fun w : ℂ => ‖w‖ ^ 2) ⁻¹' Set.Iic t = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.1 ht) (by positivity)
    simp [this, ht]

/-- For every rate `a > 0`, `a ‖z‖²` under `complexGaussian a` is exponential of mean one. -/
theorem map_rateSqNorm_complexGaussian_eq_expMeasure (a : ℝ) (ha : 0 < a) :
    (complexGaussian a).map (fun z : ℂ => a * ‖z‖ ^ 2) = expMeasure 1 := by
  rw [map_rateSqNorm_complexGaussian a ha, map_sqNorm_complexGaussian_eq_expMeasure]


/-- The actual exponential distribution evaluated on a lower half-line. -/
theorem expMeasure_Iic (a : ℝ) (ha : 0 < a) (t : ℝ) :
    expMeasure a (Set.Iic t) =
      ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-(a * t)) else 0) := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  rw [← cdf_expMeasure_eq ha t, cdf_eq_real, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The unscaled physical action has exponential rate exactly a. -/
theorem map_sqNorm_complexGaussian (a : ℝ) (ha : 0 < a) :
    (complexGaussian a).map (fun z : ℂ => ‖z‖ ^ 2) = expMeasure a := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  have hscaled := congrArg (fun ν : Measure ℝ => ν (Set.Iic (a * t)))
    (map_rateSqNorm_complexGaussian_eq_expMeasure a ha)
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic] at hscaled ⊢
  have hsets : {z : ℂ | a * ‖z‖ ^ 2 ≤ a * t} = {z : ℂ | ‖z‖ ^ 2 ≤ t} := by
    ext z
    exact mul_le_mul_iff_right₀ ha
  change complexGaussian a {z : ℂ | a * ‖z‖ ^ 2 ≤ a * t} = _ at hscaled
  rw [hsets, expMeasure_Iic 1 one_pos (a * t)] at hscaled
  rw [expMeasure_Iic a ha t]
  have hn : 0 ≤ a * t ↔ 0 ≤ t := by
    constructor <;> intro h <;> nlinarith
  change complexGaussian a {z : ℂ | ‖z‖ ^ 2 ≤ t} = _
  simpa only [hn, one_mul] using hscaled

/-- The phase convention at zero affects no positive-rate Gaussian law. -/
theorem complexGaussian_zero_mass (a : ℝ) (ha : 0 < a) :
    complexGaussian a {0} = 0 := by
  rw [complexGaussian_density a ha, withDensity_apply _ (measurableSet_singleton (0 : ℂ))]
  simp

end LiebLiniger.FixedPeriod.GaussianPolar
end
