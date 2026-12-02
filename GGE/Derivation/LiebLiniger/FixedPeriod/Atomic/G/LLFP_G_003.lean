import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic

/-!
# LLFP-G-003: generic bounded-observable integration

Provisional concrete support for the frozen packet and consolidated source line 1224.
The explicit binders unpack the proposed `BoundedDensityConvergenceData`; no provider
or physical-model assumption is used. This module does not close the G-003 source node.
All parameter-dependent hypotheses concern positive epsilon only. L1 convergence is
expressed by the extended L1 norm, together with actual integrability of the densities.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace LiebLiniger.FixedPeriod.G003

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable complex observable bounded by one belongs to every finite Lp. -/
theorem bounded_observable_memLp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℂ) (hF : Measurable F) (hbound : ∀ x, ‖F x‖ ≤ 1)
    (p : ℝ≥0∞) : MemLp F p μ := by
  exact (memLp_const (1 : ℝ)).mono' hF.aestronglyMeasurable
    (Eventually.of_forall hbound)

/-- Bounded convergence for complex observables, in every finite positive Lp.
The conclusion uses the genuine extended Lp norm, without a totalized real norm. -/
theorem bounded_observable_tendsto_eLpNorm (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ℂ) (Fε : ℝ → Ω → ℂ)
    (hF : Measurable F) (hFε : ∀ ε, 0 < ε → Measurable (Fε ε))
    (hbound : ∀ x, ‖F x‖ ≤ 1)
    (hboundε : ∀ ε, 0 < ε → ∀ x, ‖Fε ε x‖ ≤ 1)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun ε => Fε ε x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (F x)))
    (p : ℝ≥0∞) (hp0 : 0 < p) (hptop : p < ∞) :
    Tendsto (fun ε => eLpNorm (fun x => Fε ε x - F x) p μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop.ne
  have hdiff : ∀ ε, 0 < ε → ∀ x, ‖Fε ε x - F x‖ ≤ 2 := by
    intro ε hε x
    calc
      ‖Fε ε x - F x‖ ≤ ‖Fε ε x‖ + ‖F x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hboundε ε hε x) (hbound x)
      _ = 2 := by norm_num
  have hint : Tendsto (fun ε => ∫ x, ‖Fε ε x - F x‖ ^ p.toReal ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := nhdsWithin 0 (Set.Ioi 0))
      (F := fun ε x => ‖Fε ε x - F x‖ ^ p.toReal) (f := fun _ => (0 : ℝ))
      (fun _ => (2 : ℝ) ^ p.toReal)
    simp only [integral_zero] at ht
    apply ht
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (((hFε ε hε).sub hF).norm.pow_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hdiff ε hε x) hp.le
    · exact integrable_const _
    · filter_upwards [hconv] with x hx
      have hz : Tendsto (fun ε => ‖Fε ε x - F x‖)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        simpa only [sub_self, norm_zero] using (hx.sub (tendsto_const_nhds (x := F x))).norm
      exact hz.rpow_const_nhds_zero hp
  have hroot := ENNReal.continuous_ofReal.tendsto 0 |>.comp
    (hint.rpow_const_nhds_zero (inv_pos.mpr hp))
  simp only [ENNReal.ofReal_zero] at hroot
  apply hroot.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (MemLp.eLpNorm_eq_integral_rpow_norm hp0.ne' hptop.ne
    ((bounded_observable_memLp μ (Fε ε) (hFε ε hε) (hboundε ε hε) p).sub
      (bounded_observable_memLp μ F hF hbound p))).symm

/-- Integrate varying bounded complex tests against genuinely L1-convergent real
 densities. The normalization premise records exactly that the limit is a probability
 density; the analytic estimate itself only needs its nonnegativity and integrability. -/
theorem bounded_test_density_tendsto (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → ℝ) (Dε : ℝ → Ω → ℝ) (F : Ω → ℂ) (Fε : ℝ → Ω → ℂ)
    (hD : Integrable D μ) (hDnonneg : ∀ᵐ x ∂μ, 0 ≤ D x)
    (_hDmass : ∫ x, D x ∂μ = 1)
    (hDε : ∀ ε, 0 < ε → Integrable (Dε ε) μ)
    (hL1 : Tendsto (fun ε => eLpNorm (fun x => Dε ε x - D x) 1 μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))
    (hF : Measurable F) (hFε : ∀ ε, 0 < ε → Measurable (Fε ε))
    (hbound : ∀ x, ‖F x‖ ≤ 1)
    (hboundε : ∀ ε, 0 < ε → ∀ x, ‖Fε ε x‖ ≤ 1)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun ε => Fε ε x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (F x))) :
    Tendsto (fun ε => ∫ x, Dε ε x • Fε ε x ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ x, D x • F x ∂μ)) := by
  have hdiff : ∀ ε, 0 < ε → ∀ x, ‖Fε ε x - F x‖ ≤ 2 := by
    intro ε hε x
    calc
      ‖Fε ε x - F x‖ ≤ ‖Fε ε x‖ + ‖F x‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hboundε ε hε x) (hbound x)
      _ = 2 := by norm_num
  have hL1real : Tendsto (fun ε => ∫ x, ‖Dε ε x - D x‖ ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
    simp only [ENNReal.toReal_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change (eLpNorm (Dε ε - D) 1 μ).toReal = _
    rw [MemLp.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr ((hDε ε hε).sub hD))]
    simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
    exact ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)
  have hfirst : Tendsto (fun ε => ∫ x, (Dε ε x - D x) • Fε ε x ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 : ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hL1real
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply norm_integral_le_of_norm_le ((hDε ε hε).sub hD).norm
    exact Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hboundε ε hε x)
  have hsecond : Tendsto (fun ε => ∫ x, D x • (Fε ε x - F x) ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 : ℂ)) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := nhdsWithin 0 (Set.Ioi 0))
      (F := fun ε x => D x • (Fε ε x - F x)) (f := fun _ => (0 : ℂ))
      (fun x => 2 * D x)
    simp only [integral_zero] at ht
    apply ht
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hD.aestronglyMeasurable.smul ((hFε ε hε).sub hF).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [hDnonneg] with x hx
      rw [norm_smul, Real.norm_of_nonneg hx, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hdiff ε hε x) hx
    · exact hD.const_mul 2
    · filter_upwards [hconv] with x hx
      simpa only [sub_self, smul_zero] using
        (tendsto_const_nhds (x := D x)).smul
          (hx.sub (tendsto_const_nhds (x := F x)))
  have htotal := hfirst.add hsecond
  simp only [add_zero] at htotal
  apply tendsto_sub_nhds_zero_iff.mp
  apply htotal.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hiε := (hDε ε hε).smul_bdd 1 (hFε ε hε).aestronglyMeasurable
    (Eventually.of_forall (hboundε ε hε))
  have hi := hD.smul_bdd 1 hF.aestronglyMeasurable (Eventually.of_forall hbound)
  have hi₁ := ((hDε ε hε).sub hD).smul_bdd 1 (hFε ε hε).aestronglyMeasurable
    (Eventually.of_forall (hboundε ε hε))
  have hi₂ := hD.smul_bdd 2 ((hFε ε hε).sub hF).aestronglyMeasurable
    (Eventually.of_forall (hdiff ε hε))
  change Integrable (fun x => Dε ε x • Fε ε x) μ at hiε
  change Integrable (fun x => D x • F x) μ at hi
  change Integrable (fun x => (Dε ε x - D x) • Fε ε x) μ at hi₁
  change Integrable (fun x => D x • (Fε ε x - F x)) μ at hi₂
  rw [← integral_add hi₁ hi₂, ← integral_sub hiε hi]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [sub_smul, smul_sub]
    abel

end LiebLiniger.FixedPeriod.G003
