import LiebLiniger.FixedPeriod.Atomic.S5.S5ChargeClassical
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Support-only S5-014: bounded continuous tests on the common action space.
This intermediate integral theorem does not by itself identify the classical
physical Gibbs law or the exact-state joint spectral calculus.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction Topology ENNReal
namespace LiebLiniger.FixedPeriod.S5Charge
open Spectral Conditional.Nls004 S5Density

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- The source dominated-convergence step for every finite charge family
and every bounded continuous real test. No moment or domination premise is added. -/
theorem weighted_charge_test_tendsto (F : Finset ℕ) (f : (F → ℝ) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ => ∫ E, quantumDensity L hc ε E *
        f (labelChargeVector L hc F ε E) ∂fullWeightActionLaw hc L)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ E, classicalDensity L (c := c) E * f (actionChargeVector L F E)
        ∂fullWeightActionLaw hc L)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => (2 / g30TargetNormalizer L c) * ‖f‖)
  · exact Filter.Eventually.of_forall fun ε =>
      ((quantumDensity_measurable L hc ε).mul
        (f.continuous.measurable.comp (labelChargeVector_measurable L hc F ε))).aestronglyMeasurable
  · filter_upwards [quantumNormalizer_eventually_lower L hc] with ε hε
    exact Filter.Eventually.of_forall fun E => by
      have hb := quantumDensity_bound_of_lower L hc ε hε E
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact mul_le_mul hb.2 (f.norm_coe_le_norm _) (norm_nonneg _)
        (div_nonneg (by norm_num) (classicalNormalizer_pos L hc).le)
  · exact integrable_const _
  · filter_upwards [(llfp_s5_008 L hc).2.1, charge_vector_limit_ae L hc F] with E hD hQ
    exact hD.mul ((f.continuous.tendsto _).comp (hQ (fun _ => 1)))

/-- Bounded-continuous convergence of the exact occupation-induced charge law
against the normalized classical action density. Physical-law identification
remains a separate bridge, not an additional hypothesis. -/
theorem quantumChargeLaw_test_tendsto (F : Finset ℕ) (f : (F → ℝ) →ᵇ ℝ) :
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
        ∫ x, f x ∂quantumChargeLaw L ε hε c F else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ E, classicalDensity L (c := c) E * f (actionChargeVector L F E)
        ∂fullWeightActionLaw hc L)) := by
  apply (weighted_charge_test_tendsto L hc F f).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  rw [dite_eq_left hε, integral_quantumChargeLaw L hc ε hε F f]

end LiebLiniger.FixedPeriod.S5Charge
