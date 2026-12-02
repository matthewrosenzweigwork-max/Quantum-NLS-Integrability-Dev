import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_007
import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_001

/-! Provisional concrete S5-008 support, frozen LLFP TeX 744-755.
The positive-epsilon density is identified with the existing G001.labelDensity;
the limiting density uses the retained Gibbs remainder and normalizer.
Independent source review and node qualification remain separate gates. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.S5Density
open Spectral Conditional Conditional.Nls004

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Normalization of the existing quantum exponential and its expectation. -/
def quantumDensity (ε : ℝ) (E : ℤ → ℝ) : ℝ :=
  quantumWeight L hc ε E / quantumNormalizer L hc ε

/-- The density of the retained classical Gibbs action mixture. -/
def classicalDensity (E : ℤ → ℝ) : ℝ :=
  classicalWeight L (c := c) E / g30TargetNormalizer L c

/-- Exact identification with the already used real quantum label density. -/
theorem quantumDensity_eq_labelDensity (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ) :
    quantumDensity L hc ε E = G001.labelDensity L ε hε hc E := by
  rw [quantumDensity, quantumWeight_eq L hc ε hε, quantumNormalizer_eq L hc ε hε]
  rfl

/-- Exact identification with the classical density in gibbs_node_statement. -/
theorem classicalDensity_eq (E : ℤ → ℝ) :
    classicalDensity L (c := c) E = Real.exp (-g30Remainder L c E) / g30TargetNormalizer L c := rfl

theorem quantumDensity_measurable (ε : ℝ) : Measurable (quantumDensity L hc ε) :=
  (quantumWeight_measurable L hc ε).div_const _

include hc in
theorem classicalDensity_measurable : Measurable (classicalDensity L (c := c)) :=
  (classicalWeight_measurable L hc).div_const _

theorem quantumDensity_memLp (ε : ℝ) (p : ℝ≥0∞) :
    MemLp (quantumDensity L hc ε) p (fullWeightActionLaw hc L) := by
  change MemLp (fun E => quantumWeight L hc ε E / quantumNormalizer L hc ε)
    p (fullWeightActionLaw hc L)
  simpa only [div_eq_mul_inv] using
    (quantumWeight_memLp L hc ε p).mul_const (quantumNormalizer L hc ε)⁻¹

theorem classicalDensity_memLp (p : ℝ≥0∞) :
    MemLp (classicalDensity L (c := c)) p (fullWeightActionLaw hc L) := by
  change MemLp (fun E => classicalWeight L (c := c) E / g30TargetNormalizer L c)
    p (fullWeightActionLaw hc L)
  simpa only [div_eq_mul_inv] using
    (classicalWeight_memLp L hc p).mul_const (g30TargetNormalizer L c)⁻¹

/-- Reciprocal continuity is used only after positivity of the limiting
normalizer has been proved for the same retained classical law. -/
theorem reciprocal_normalizer_tendsto :
    Tendsto (fun ε : ℝ => (quantumNormalizer L hc ε)⁻¹) (𝓝[>] (0 : ℝ))
      (𝓝 (g30TargetNormalizer L c)⁻¹) :=
  (relative_partition_tendsto L hc).inv₀ (classicalNormalizer_pos L hc).ne'

/-- The source's two-term normalization identity, on the original representatives. -/
theorem density_difference_eq (ε : ℝ) (E : ℤ → ℝ) :
    quantumDensity L hc ε E - classicalDensity L (c := c) E =
      (quantumWeight L hc ε E - classicalWeight L (c := c) E) /
          quantumNormalizer L hc ε +
        classicalWeight L (c := c) E *
          ((quantumNormalizer L hc ε)⁻¹ - (g30TargetNormalizer L c)⁻¹) := by
  unfold quantumDensity classicalDensity
  ring

/-- A common eventual positive denominator bound, chosen before the action. -/
theorem quantumNormalizer_eventually_lower :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), g30TargetNormalizer L c / 2 ≤ quantumNormalizer L hc ε := by
  have h := (tendsto_order.mp (relative_partition_tendsto L hc)).1
    (g30TargetNormalizer L c / 2) (half_lt_self (classicalNormalizer_pos L hc))
  exact h.mono fun _ hε => hε.le

include hc in
theorem classicalDensity_bounds (E : ℤ → ℝ) :
    0 ≤ classicalDensity L (c := c) E ∧
      classicalDensity L (c := c) E ≤ 1 / g30TargetNormalizer L c := by
  have hZ := classicalNormalizer_pos L hc
  exact ⟨div_nonneg (classicalWeight_bounds L hc E).1 hZ.le,
    div_le_div_of_nonneg_right (classicalWeight_bounds L hc E).2 hZ.le⟩

/-- Uniform bound on all ambient actions, hence also on the source a.e. carrier. -/
theorem quantumDensity_bound_of_lower (ε : ℝ)
    (hε : g30TargetNormalizer L c / 2 ≤ quantumNormalizer L hc ε) (E : ℤ → ℝ) :
    0 ≤ quantumDensity L hc ε E ∧
      quantumDensity L hc ε E ≤ 2 / g30TargetNormalizer L c := by
  have hZ := classicalNormalizer_pos L hc
  have hC : 0 < quantumNormalizer L hc ε := (half_pos hZ).trans_le hε
  refine ⟨div_nonneg (quantumWeight_bounds L hc ε E).1 hC.le, ?_⟩
  calc
    quantumDensity L hc ε E ≤ 1 / quantumNormalizer L hc ε :=
      div_le_div_of_nonneg_right (quantumWeight_bounds L hc ε E).2 hC.le
    _ ≤ 1 / (g30TargetNormalizer L c / 2) :=
      one_div_le_one_div_of_le (half_pos hZ) hε
    _ = 2 / g30TargetNormalizer L c := by field_simp

/-- The explicit source radius includes its upper endpoint and is independent
of E and p. The stronger pointwise bound includes all zero modes. -/
theorem quantumDensity_eventual_bound :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ E : ℤ → ℝ,
      0 ≤ quantumDensity L hc ε E ∧
        quantumDensity L hc ε E ≤ 2 / g30TargetNormalizer L c := by
  obtain ⟨ε₀, hε₀, hbound⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (quantumNormalizer_eventually_lower L hc)
  exact ⟨ε₀, hε₀, fun ε hε E => quantumDensity_bound_of_lower L hc ε (hbound hε) E⟩

theorem quantumDensity_tendsto_ae :
    ∀ᵐ E ∂fullWeightActionLaw hc L,
      Tendsto (fun ε : ℝ => quantumDensity L hc ε E) (𝓝[>] (0 : ℝ))
        (𝓝 (classicalDensity L (c := c) E)) := by
  filter_upwards [quantumWeight_tendsto_ae L hc] with E hE
  simpa only [quantumDensity, classicalDensity, div_eq_mul_inv] using
    hE.mul (reciprocal_normalizer_tendsto L hc)

/-- The source normalization identity gives pointwise convergence of the
error. Its uniform bound 3/Z gives the same dominated-convergence argument
as for the unnormalized exponentials, in every finite Lp. -/
theorem quantumDensity_tendsto_eLpNorm (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun ε : ℝ => eLpNorm
      (fun E => quantumDensity L hc ε E - classicalDensity L (c := c) E)
      (ENNReal.ofReal p) (fullWeightActionLaw hc L)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply (S4023Core.tendsto_eLpNorm_zero_of_dominated hp
    (memLp_const (3 / g30TargetNormalizer L c)) ?_ ?_ ?_).1
  · exact Eventually.of_forall fun ε =>
      (quantumDensity_measurable L hc ε).sub (classicalDensity_measurable L hc)
  · filter_upwards [quantumNormalizer_eventually_lower L hc] with ε hε
    exact Eventually.of_forall fun E => by
      have hq := quantumDensity_bound_of_lower L hc ε hε E
      have hd := classicalDensity_bounds L hc E
      have hZ := classicalNormalizer_pos L hc
      calc
        ‖quantumDensity L hc ε E - classicalDensity L (c := c) E‖ ≤
            ‖quantumDensity L hc ε E‖ + ‖classicalDensity L (c := c) E‖ := norm_sub_le _ _
        _ ≤ 2 / g30TargetNormalizer L c + 1 / g30TargetNormalizer L c := by
          rw [Real.norm_eq_abs, abs_of_nonneg hq.1, Real.norm_eq_abs, abs_of_nonneg hd.1]
          exact add_le_add hq.2 hd.2
        _ = ‖3 / g30TargetNormalizer L c‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
            (0 : ℝ) ≤ 3 / g30TargetNormalizer L c)]
          ring
  · filter_upwards [quantumWeight_tendsto_ae L hc] with E hE
    have hfirst : Tendsto (fun ε : ℝ =>
        (quantumWeight L hc ε E - classicalWeight L (c := c) E) *
          (quantumNormalizer L hc ε)⁻¹) (𝓝[>] (0 : ℝ))
        (𝓝 ((classicalWeight L (c := c) E - classicalWeight L (c := c) E) *
          (g30TargetNormalizer L c)⁻¹)) :=
      (hE.sub tendsto_const_nhds).mul (reciprocal_normalizer_tendsto L hc)
    have hsecond : Tendsto (fun ε : ℝ => classicalWeight L (c := c) E *
        ((quantumNormalizer L hc ε)⁻¹ - (g30TargetNormalizer L c)⁻¹))
        (𝓝[>] (0 : ℝ)) (𝓝 (classicalWeight L (c := c) E *
          ((g30TargetNormalizer L c)⁻¹ - (g30TargetNormalizer L c)⁻¹))) :=
      tendsto_const_nhds.mul ((reciprocal_normalizer_tendsto L hc).sub tendsto_const_nhds)
    have hsum := hfirst.add hsecond
    simpa only [density_difference_eq L hc, div_eq_mul_inv, sub_self, zero_mul,
      mul_zero, add_zero] using hsum

/-- S5-008: exact existing quantum/classical densities, almost-sure and every
finite-Lp convergence, and the source's uniform eventual bounds. -/
theorem llfp_s5_008 :
    (∀ (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ),
      quantumDensity L hc ε E = G001.labelDensity L ε hε hc E) ∧
    (∀ᵐ E ∂fullWeightActionLaw hc L,
      Tendsto (fun ε : ℝ => quantumDensity L hc ε E) (𝓝[>] (0 : ℝ))
        (𝓝 (classicalDensity L (c := c) E))) ∧
    (∀ p : ℝ, 1 ≤ p →
      (∀ ε : ℝ, MemLp (quantumDensity L hc ε) (ENNReal.ofReal p) (fullWeightActionLaw hc L)) ∧
      MemLp (classicalDensity L (c := c)) (ENNReal.ofReal p) (fullWeightActionLaw hc L) ∧
      Tendsto (fun ε : ℝ => eLpNorm
        (fun E => quantumDensity L hc ε E - classicalDensity L (c := c) E)
        (ENNReal.ofReal p) (fullWeightActionLaw hc L)) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ E : ℤ → ℝ,
      0 ≤ quantumDensity L hc ε E ∧
        quantumDensity L hc ε E ≤ 2 / g30TargetNormalizer L c) ∧
    (∀ E : ℤ → ℝ, 0 ≤ classicalDensity L (c := c) E ∧
      classicalDensity L (c := c) E ≤ 1 / g30TargetNormalizer L c) := by
  exact ⟨quantumDensity_eq_labelDensity L hc, quantumDensity_tendsto_ae L hc,
    fun p hp => ⟨fun ε => quantumDensity_memLp L hc ε _, classicalDensity_memLp L hc _,
      quantumDensity_tendsto_eLpNorm L hc p hp⟩,
    quantumDensity_eventual_bound L hc, classicalDensity_bounds L hc⟩

end LiebLiniger.FixedPeriod.S5Density
