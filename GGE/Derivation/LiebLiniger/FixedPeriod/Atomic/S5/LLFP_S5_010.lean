import LiebLiniger.FixedPeriod.Atomic.S5.S5TvWeighted

/-! LLFP-S5-010, support-only. Weak convergence against every bounded continuous
real test on the genuine weighted ℓ¹ topology, represented isometrically by
x_m=(1+ξ_m²)^s E_m. The proof follows the manuscript's density-replacement
and fixed-density split. No total-variation claim is made for scaled occupations. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators BoundedContinuousFunction
namespace LiebLiniger.FixedPeriod.S5Tv
open Spectral S5Density
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Scaled quantum occupations as probability laws in weighted action coordinates. -/
def weightedQuantumLaw (s ε : ℝ) : Measure ActionL1 :=
  (quantumActionLaw L hc ε).map (scaledAction L hc s ε)

/-- The classical action law in the same weighted action coordinates. -/
def weightedClassicalLaw (s : ℝ) : Measure ActionL1 :=
  (classicalActionLaw L hc).map (actionRealization L hc s)

theorem weightedQuantumLaw_probability (s ε : ℝ) (hε : 0 < ε) :
    IsProbabilityMeasure (weightedQuantumLaw L hc s ε) := by
  let := quantumActionLaw_probability L hc ε hε
  exact (Measure.isProbabilityMeasure_map_iff (scaledAction_measurable L hc s ε).aemeasurable).2
    inferInstance

theorem weightedClassicalLaw_probability (s : ℝ) :
    IsProbabilityMeasure (weightedClassicalLaw L hc s) := by
  let := classicalActionLaw_probability L hc
  exact (Measure.isProbabilityMeasure_map_iff
    (actionRealization_stronglyMeasurable L hc s).measurable.aemeasurable).2 inferInstance

attribute [local instance] S5005.cfgMeasurableSpace S5005.cfgDiscreteMeasurableSpace

/-- Identification with the existing exact quantum occupation law of S5-005. -/
theorem weightedQuantumLaw_eq_map (s ε : ℝ) (hε : 0 < ε) :
    weightedQuantumLaw L hc s ε =
      (S5005.quantumOccupationLaw L ε hε c).map (scaledConfiguration L s ε) := by
  have heq : quantumActionLaw L hc ε =
      (fullWeightActionLaw hc L).withDensity (S5005.tiltedDensity L ε hε hc) := by
    apply congrArg ((fullWeightActionLaw hc L).withDensity)
    funext E
    exact congrArg ENNReal.ofReal (quantumDensity_eq_labelDensity L hc ε hε E)
  rw [weightedQuantumLaw, heq, ← S5005.map_tilted_eq_quantumOccupationLaw L ε hε hc,
    Measure.map_map (measurable_of_countable (scaledConfiguration L s ε))
      (admissibleOccupationConfiguration_measurable hc L Fact.out ε)]
  rfl

/-- Real-density integration, with finiteness of ENNReal.ofReal explicit. -/
theorem integral_withDensity_real {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (d f : α → ℝ) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) :
    (∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (d x))) = ∫ x, d x * f x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (d x)).toReal * f x = d x * f x
    rw [ENNReal.toReal_ofReal (hd0 x)]

/-- The first term in the source split is uniformly controlled by the L1 density error. -/
theorem density_replacement_bound (s ε : ℝ) (F : ActionL1 →ᵇ ℝ) :
    |∫ E, (quantumDensity L hc ε E - classicalDensity L (c := c) E) *
      F (scaledAction L hc s ε E) ∂fullWeightActionLaw hc L| ≤
      ‖F‖ * ∫ E, |quantumDensity L hc ε E - classicalDensity L (c := c) E|
        ∂fullWeightActionLaw hc L := by
  have hi := (memLp_one_iff_integrable.mp (quantumDensity_memLp L hc ε 1)).sub
    (memLp_one_iff_integrable.mp (classicalDensity_memLp L hc 1))
  have h := norm_integral_le_of_norm_le
    (f := fun E => (quantumDensity L hc ε E - classicalDensity L (c := c) E) *
      F (scaledAction L hc s ε E)) (hi.abs.const_mul ‖F‖)
    (Eventually.of_forall fun E => by
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (abs_nonneg _)).trans_eq
        (mul_comm _ _))
  simpa only [Real.norm_eq_abs, integral_const_mul, Pi.sub_apply] using h

/-- Fixed-density bounded convergence, using the full-measure admissible set. -/
theorem fixed_density_test_tendsto (s : ℝ) (hs : 0 ≤ s) (F : ActionL1 →ᵇ ℝ) :
    Tendsto (fun ε : ℝ => ∫ E, classicalDensity L (c := c) E *
      F (scaledAction L hc s ε E) ∂fullWeightActionLaw hc L) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ E, classicalDensity L (c := c) E * F (actionRealization L hc s E)
        ∂fullWeightActionLaw hc L)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun E => classicalDensity L (c := c) E * ‖F‖)
  · exact Eventually.of_forall fun ε =>
      ((classicalDensity_measurable L hc).mul
        (F.continuous.measurable.comp (scaledAction_measurable L hc s ε))).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun E => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (classicalDensity_bounds L hc E).1]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm _) (classicalDensity_bounds L hc E).1
  · exact (memLp_one_iff_integrable.mp (classicalDensity_memLp L hc 1)).mul_const ‖F‖
  · filter_upwards [admissibleActionSet_ae hc L] with E hE
    exact tendsto_const_nhds.mul
      ((F.continuous.tendsto _).comp (scaledAction_tendsto L hc s hs E hE))

/-- The two integrable terms are the source density-replacement identity. -/
theorem test_integral_split (s ε : ℝ) (F : ActionL1 →ᵇ ℝ) :
    (∫ E, quantumDensity L hc ε E * F (scaledAction L hc s ε E) ∂fullWeightActionLaw hc L) =
      (∫ E, (quantumDensity L hc ε E - classicalDensity L (c := c) E) *
        F (scaledAction L hc s ε E) ∂fullWeightActionLaw hc L) +
      (∫ E, classicalDensity L (c := c) E * F (scaledAction L hc s ε E)
        ∂fullWeightActionLaw hc L) := by
  have hq := memLp_one_iff_integrable.mp (quantumDensity_memLp L hc ε 1)
  have hd := memLp_one_iff_integrable.mp (classicalDensity_memLp L hc 1)
  have hm : AEStronglyMeasurable (fun E => F (scaledAction L hc s ε E))
      (fullWeightActionLaw hc L) :=
    (F.continuous.measurable.comp (scaledAction_measurable L hc s ε)).aestronglyMeasurable
  have hb : ∀ᵐ E ∂fullWeightActionLaw hc L, ‖F (scaledAction L hc s ε E)‖ ≤ ‖F‖ :=
    Eventually.of_forall (fun E => F.norm_coe_le_norm (scaledAction L hc s ε E))
  have hdiff : Integrable
      (fun E => quantumDensity L hc ε E - classicalDensity L (c := c) E)
      (fullWeightActionLaw hc L) := hq.sub hd
  rw [← integral_add (hdiff.mul_bdd hm hb) (hd.mul_bdd hm hb)]
  apply integral_congr_ae
  exact Eventually.of_forall fun E => by ring

/-- S5-010: weak convergence of probability laws for every source exponent s≥0,
against every bounded continuous test in the weighted ℓ¹ norm topology. -/
theorem llfp_s5_010 (s : ℝ) (hs : 0 ≤ s) (F : ActionL1 →ᵇ ℝ) :
    Tendsto (fun ε : ℝ => ∫ x, F x ∂weightedQuantumLaw L hc s ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, F x ∂weightedClassicalLaw L hc s)) := by
  have herr : Tendsto (fun ε : ℝ => ∫ E,
      (quantumDensity L hc ε E - classicalDensity L (c := c) E) *
        F (scaledAction L hc s ε E) ∂fullWeightActionLaw hc L)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := (density_l1_tendsto L hc).const_mul ‖F‖
    rw [mul_zero] at hb
    apply squeeze_zero (fun _ => norm_nonneg _) _ hb
    intro ε
    exact density_replacement_bound L hc s ε F
  have ht := herr.add (fixed_density_test_tendsto L hc s hs F)
  rw [zero_add] at ht
  have hcl : (∫ x, F x ∂weightedClassicalLaw L hc s) =
      ∫ E, classicalDensity L (c := c) E * F (actionRealization L hc s E)
        ∂fullWeightActionLaw hc L := by
    rw [weightedClassicalLaw, integral_map_of_stronglyMeasurable
      (actionRealization_stronglyMeasurable L hc s).measurable F.continuous.measurable.stronglyMeasurable,
      classicalActionLaw, integral_withDensity_real _ _ _ (classicalDensity_measurable L hc)
        (fun E => (classicalDensity_bounds L hc E).1)]
  rw [hcl]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← test_integral_split L hc s ε F, weightedQuantumLaw,
    integral_map_of_stronglyMeasurable (scaledAction_measurable L hc s ε)
      F.continuous.measurable.stronglyMeasurable,
    quantumActionLaw, integral_withDensity_real _ _ _ (quantumDensity_measurable L hc ε)
      (quantumDensity_nonneg L hc ε hε)]

end LiebLiniger.FixedPeriod.S5Tv
