import LiebLiniger.FixedPeriod.Atomic.S5.S5DensityRepresentatives

/-! Provisional concrete S5-007 support: frozen LLFP TeX 744-755.
Only the source coefficient bounds and fixed positive period are inputs.
Ledger-conditional S4-023/S5-006 are consumed through their concrete realizations;
this file does not change their qualification or claim whole-node acceptance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.S5Density
open Spectral Conditional Conditional.Nls004

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Almost-sure convergence to the exponential of the same physical remainder
that defines the retained Gibbs normalizer. -/
theorem quantumWeight_tendsto_ae :
    ∀ᵐ E ∂fullWeightActionLaw hc L,
      Tendsto (fun ε : ℝ => quantumWeight L hc ε E) (𝓝[>] (0 : ℝ))
        (𝓝 (classicalWeight L (c := c) E)) := by
  filter_upwards [(Discharged.LLFPS4023_discharged hc L Fact.out (fun _ => 0)).2.2.1]
    with E hE
  have h := Real.continuous_exp.continuousAt.tendsto.comp hE.2.neg
  simpa only [Function.comp_def, quantumWeight, classicalWeight, classical_remainder_eq L hc E] using h

/-- Genuine convergence in every finite Lp, using the existing S4023 core. -/
theorem quantumWeight_tendsto_eLpNorm (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun ε : ℝ => eLpNorm
      (fun E => quantumWeight L hc ε E - classicalWeight L (c := c) E)
      (ENNReal.ofReal p) (fullWeightActionLaw hc L)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply (S4023Core.tendsto_eLpNorm_zero_of_dominated hp
    (memLp_const (2 : ℝ)) ?_ ?_ ?_).1
  · exact Eventually.of_forall fun ε =>
      (quantumWeight_measurable L hc ε).sub (classicalWeight_measurable L hc)
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun E => by
      have hq := quantumWeight_bounds L hc ε E
      have hd := classicalWeight_bounds L hc E
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact abs_le.mpr ⟨by linarith only [hq.1, hd.2], by linarith only [hq.2, hd.1]⟩
  · filter_upwards [quantumWeight_tendsto_ae L hc] with E hE
    have h : Tendsto (fun ε : ℝ => quantumWeight L hc ε E - classicalWeight L (c := c) E)
        (𝓝[>] (0 : ℝ)) (𝓝 (classicalWeight L (c := c) E - classicalWeight L (c := c) E)) :=
      hE.sub tendsto_const_nhds
    simpa only [sub_self] using h

/-- The expectation family tends to the already constructed positive classical
normalizer; the equality to Zq/Z0 is `quantumNormalizer_eq`. -/
theorem relative_partition_tendsto :
    Tendsto (quantumNormalizer L hc) (𝓝[>] (0 : ℝ)) (𝓝 (g30TargetNormalizer L c)) := by
  rw [classicalNormalizer_eq L hc]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun ε => (quantumWeight_measurable L hc ε).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun E => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (quantumWeight_bounds L hc ε E).1]
        using (quantumWeight_bounds L hc ε E).2
  · exact integrable_const 1
  · exact quantumWeight_tendsto_ae L hc

/-- S5-007: exact positive-epsilon partition binding, positive limit,
almost-sure exponential convergence, and membership/convergence for every
finite Lp. No physical-model provider is an input. -/
theorem llfp_s5_007 :
    (∀ (ε : ℝ) (hε : 0 < ε),
      quantumNormalizer L hc ε = S5005.relativePartition L ε hε c) ∧
    0 < g30TargetNormalizer L c ∧
    Tendsto (quantumNormalizer L hc) (𝓝[>] (0 : ℝ)) (𝓝 (g30TargetNormalizer L c)) ∧
    (∀ᵐ E ∂fullWeightActionLaw hc L,
      Tendsto (fun ε : ℝ => quantumWeight L hc ε E) (𝓝[>] (0 : ℝ))
        (𝓝 (classicalWeight L (c := c) E))) ∧
    (∀ p : ℝ, 1 ≤ p →
      (∀ ε : ℝ, MemLp (quantumWeight L hc ε) (ENNReal.ofReal p) (fullWeightActionLaw hc L)) ∧
      MemLp (classicalWeight L (c := c)) (ENNReal.ofReal p) (fullWeightActionLaw hc L) ∧
      Tendsto (fun ε : ℝ => eLpNorm
        (fun E => quantumWeight L hc ε E - classicalWeight L (c := c) E)
        (ENNReal.ofReal p) (fullWeightActionLaw hc L)) (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  exact ⟨quantumNormalizer_eq L hc, classicalNormalizer_pos L hc,
    relative_partition_tendsto L hc, quantumWeight_tendsto_ae L hc,
    fun p hp => ⟨fun ε => quantumWeight_memLp L hc ε _, classicalWeight_memLp L hc _,
      quantumWeight_tendsto_eLpNorm L hc p hp⟩⟩

end LiebLiniger.FixedPeriod.S5Density
