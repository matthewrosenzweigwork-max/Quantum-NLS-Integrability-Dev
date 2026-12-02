import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_009

/-! Support-only weighted action realization for S5-010. We use ordinary ℓ¹
coordinates x_m = (1 + ξ_m²)^s E_m. Decoding divides by this strictly positive
weight. Thus the ordinary ℓ¹ norm is exactly the source weighted action norm.
The realization is zero only off the existing measurable admissible action set. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace LiebLiniger.FixedPeriod.S5Tv
open Spectral S5Density

abbrev ActionL1 := lp (fun _ : ℤ => ℝ) 1

instance actionL1MeasurableSpace : MeasurableSpace ActionL1 := borel ActionL1
instance actionL1BorelSpace : BorelSpace ActionL1 := ⟨rfl⟩

/-- Coordinate measurability implies strong measurability in the ℓ¹ norm topology,
by convergence of the canonical finite sums in that topology. -/
theorem stronglyMeasurable_actionL1 {α : Type*} [MeasurableSpace α]
    (f : α → ActionL1) (hf : ∀ m : ℤ, Measurable (fun a => f a m)) :
    StronglyMeasurable f := by
  apply stronglyMeasurable_of_tendsto (atTop : Filter (Finset ℤ))
    (f := fun t a => ∑ m ∈ t, lp.single 1 m (f a m))
  · intro t
    have ht := t.stronglyMeasurable_sum (fun m _ =>
      (lp.isometry_single (p := (1 : ℝ≥0∞)) m).continuous.comp_stronglyMeasurable
        (hf m).stronglyMeasurable)
    convert ht using 1
    ext a
    simp only [Finset.sum_apply]
  · rw [tendsto_pi_nhds]
    intro a
    exact lp.hasSum_single ENNReal.one_ne_top (f a)

/-- The exact source weight, for all real exponents. -/
def actionWeight (L s : ℝ) (m : ℤ) : ℝ :=
  (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s

theorem actionWeight_pos (L s : ℝ) (m : ℤ) : 0 < actionWeight L s m := by
  exact Real.rpow_pos_of_pos (by positivity) s

/-- Decoding the weighted coordinates into the original actions. -/
def actionDecode (L s : ℝ) (x : ActionL1) (m : ℤ) : ℝ := x m / actionWeight L s m

/-- Literal norm correspondence, including signs and every mode. -/
theorem actionL1_norm (L s : ℝ) (x : ActionL1) :
    ‖x‖ = ∑' m : ℤ, actionWeight L s m * |actionDecode L s x m| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
  apply tsum_congr
  intro m
  rw [actionDecode, abs_div, abs_of_pos (actionWeight_pos L s m), Real.norm_eq_abs]
  field_simp [(actionWeight_pos L s m).ne']

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

include hc in
/-- Admissibility proves membership before constructing any ℓ¹ element. -/
theorem action_memℓp (s : ℝ) (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    Memℓp (fun m => actionWeight L s m * E m) 1 := by
  apply memℓp_gen
  apply (admissible_polynomial_moments hc L Fact.out E hE.1
    ((fullWeightActionSum_ne_top_iff hc L E hE.1).mp hE.2.ne) s).congr
  intro m
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  exact (abs_of_nonneg (mul_nonneg (actionWeight_pos L s m).le (hE.1 m))).symm

/-- Common-space action realization in the source weighted norm. -/
def actionRealization (s : ℝ) (E : ℤ → ℝ) : ActionL1 := by
  classical
  exact if hE : E ∈ admissibleActionSet c L then
    ⟨fun m => actionWeight L s m * E m, action_memℓp L hc s E hE⟩ else 0

theorem actionRealization_apply (s : ℝ) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) (m : ℤ) :
    actionRealization L hc s E m = actionWeight L s m * E m := by
  simp only [actionRealization, dite_eq_left hE]

theorem actionRealization_stronglyMeasurable (s : ℝ) :
    StronglyMeasurable (actionRealization L hc s) := by
  classical
  apply stronglyMeasurable_actionL1
  intro m
  have hm : Measurable (fun E : ℤ → ℝ =>
      if E ∈ admissibleActionSet c L then actionWeight L s m * E m else 0) :=
    Measurable.ite (admissibleActionSet_measurable c L)
      ((measurable_pi_apply m).const_mul _) measurable_const
  convert hm using 1
  ext E
  by_cases hE : E ∈ admissibleActionSet c L
  · simp only [actionRealization, dite_eq_left hE, ite_eq_left hE]
  · simp only [actionRealization, dite_eq_right hE, ite_eq_right hE, lp.coeFn_zero, Pi.zero_apply]

/-- The existing occupation configuration, multiplied by ε and encoded in ℓ¹. -/
def scaledConfiguration (s ε : ℝ) (n : ℤ →₀ ℕ) : ActionL1 :=
  ∑ m ∈ n.support, lp.single 1 m (actionWeight L s m * (ε * (n m : ℝ)))

omit [Fact (0 < L)] in
theorem scaledConfiguration_apply (s ε : ℝ) (n : ℤ →₀ ℕ) (m : ℤ) :
    scaledConfiguration L s ε n m = actionWeight L s m * (ε * (n m : ℝ)) := by
  classical
  simp only [scaledConfiguration, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single,
    Finset.sum_pi_single]
  by_cases hm : m ∈ n.support
  · exact ite_eq_left hm
  · rw [ite_eq_right hm, Finsupp.notMem_support_iff.mp hm, Nat.cast_zero, mul_zero, mul_zero]

/-- Exact measurable floor-coupling map of S5-005, in source weighted coordinates. -/
def scaledAction (s ε : ℝ) (E : ℤ → ℝ) : ActionL1 :=
  scaledConfiguration L s ε (S5005.occupationConfig L ε hc E)

attribute [local instance] S5005.cfgMeasurableSpace S5005.cfgDiscreteMeasurableSpace

theorem scaledAction_measurable (s ε : ℝ) : Measurable (scaledAction L hc s ε) :=
  (measurable_of_countable (scaledConfiguration L s ε)).comp
    (admissibleOccupationConfiguration_measurable hc L Fact.out ε)

/-- The norm distance is the literal full weighted floor error on admissible actions. -/
theorem scaledAction_dist (s ε : ℝ) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) :
    dist (scaledAction L hc s ε E) (actionRealization L hc s E) =
      ∑' m : ℤ, actionWeight L s m * |ε * (occupation ε E m : ℝ) - E m| := by
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
  apply tsum_congr
  intro m
  rw [lp.coeFn_sub, Pi.sub_apply, scaledAction, scaledConfiguration_apply,
    actionRealization_apply L hc s E hE m,
    Spectral.admissibleOccupationConfiguration_apply hc L Fact.out ε E hE m,
    ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (actionWeight_pos L s m)]

/-- Pointwise convergence on the full-measure admissible set in the precise weighted norm. -/
theorem scaledAction_tendsto (s : ℝ) (hs : 0 ≤ s) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) :
    Tendsto (fun ε => scaledAction L hc s ε E) (𝓝[>] (0 : ℝ))
      (𝓝 (actionRealization L hc s E)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [scaledAction_dist L hc s _ E hE]
  exact admissible_weighted_floor_tendsto hc L Fact.out E hE.1
    ((fullWeightActionSum_ne_top_iff hc L E hE.1).mp hE.2.ne) s hs

end LiebLiniger.FixedPeriod.S5Tv
