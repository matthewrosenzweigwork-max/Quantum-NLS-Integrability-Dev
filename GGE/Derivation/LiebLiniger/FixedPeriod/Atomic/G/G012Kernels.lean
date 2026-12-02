import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_010
import LiebLiniger.FixedPeriod.Discharged.Q6015Discharged

/-! Support-only G-012 bridges. Q6-015 is conditional-closed; S5-008 is
support. No node qualification is asserted. Frozen LLFP source: 1232-1245. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open LiebLiniger.FixedPeriod.Conditional LiebLiniger.FixedPeriod.Spectral
open LiebLiniger.FixedPeriod.S5Density LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.PhysicalQuantiles LiebLiniger.FixedPeriod.G010
namespace LiebLiniger.FixedPeriod.G012

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- Reuse the Q6-015 specialization on the full-measure admissible carrier. -/
theorem rdm_tendsto (k : ℕ) (hk : 1 ≤ k) (E : ℤ → ℝ)
    (hE : E ∈ admissibleActionSet c L) :
    Tendsto (fun ε : ℝ => LLFPQ6_scaledRDM hc L k ε E) (𝓝[>] 0)
      (𝓝 (classicalRDM L hc k E)) := by
  let D : Actions :=
    { L := L, period_pos := Fact.out, c := c, bounds := hc, E := E,
      nonnegative := hE.1,
      admissible := (fullWeightActionSum_ne_top_iff hc L E hE.1).1 hE.2.ne }
  rw [classicalRDM_eq_integral L hc k E hE]
  exact (Discharged.LLFPQ6015_discharged D).2.1 k hk

/-- The Q6-015 trace-norm envelope retains the literal mass and normalization. -/
theorem rdm_error_le (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (E : ℤ → ℝ) (hE : E ∈ admissibleActionSet c L) :
    ‖LLFPQ6_scaledRDM hc L k ε E - classicalRDM L hc k E‖ ≤
      2 * (∑' m, E m) ^ k := by
  let D : Actions :=
    { L := L, period_pos := Fact.out, c := c, bounds := hc, E := E,
      nonnegative := hE.1,
      admissible := (fullWeightActionSum_ne_top_iff hc L E hE.1).1 hE.2.ne }
  rw [classicalRDM_eq_integral L hc k E hE]
  exact (Discharged.LLFPQ6015_discharged D).2.2 ε k hε hk

/-- First literal scalar integrand in the source dominated-convergence step. -/
def kernelError (k : ℕ) (ε : ℝ) (E : ℤ → ℝ) : ℝ :=
  quantumDensity L hc ε E * ‖LLFPQ6_scaledRDM hc L k ε E - classicalRDM L hc k E‖

/-- Second literal scalar integrand, using the already integrable mass power. -/
def densityError (k : ℕ) (ε : ℝ) (E : ℤ → ℝ) : ℝ :=
  |quantumDensity L hc ε E - classicalDensity L (c := c) E| * (∑' m, E m) ^ k

/-- Both error integrands have the required a.e. strong measurability. -/
theorem errors_aestronglyMeasurable (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    AEStronglyMeasurable (kernelError L hc k ε) (fullWeightActionLaw hc L) ∧
    AEStronglyMeasurable (densityError L hc k ε) (fullWeightActionLaw hc L) := by
  exact ⟨((quantumDensity_measurable L hc ε).stronglyMeasurable.mul
    ((quantumRDM_stronglyMeasurable L hc k ε hε).sub
      (classicalRDM_stronglyMeasurable L hc k)).norm).aestronglyMeasurable,
    (((quantumDensity_measurable L hc ε).sub
      (classicalDensity_measurable L hc)).abs.aestronglyMeasurable).mul
        (mass_pow_integrable L hc k).aestronglyMeasurable⟩

/-- The source domination constants are independent of the action E. -/
theorem errors_bound (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (hq : ∀ E : ℤ → ℝ, 0 ≤ quantumDensity L hc ε E ∧
      quantumDensity L hc ε E ≤ 2 / Nls004.g30TargetNormalizer L c) :
    ∀ᵐ E ∂fullWeightActionLaw hc L,
      ‖kernelError L hc k ε E‖ ≤ (4 / Nls004.g30TargetNormalizer L c) * (∑' m, E m) ^ k ∧
      ‖densityError L hc k ε E‖ ≤ (3 / Nls004.g30TargetNormalizer L c) * (∑' m, E m) ^ k := by
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  have hM : 0 ≤ (∑' m, E m) ^ k := pow_nonneg (tsum_nonneg hE.1) k
  have hd := classicalDensity_bounds L hc E
  have hZ := classicalNormalizer_pos L hc
  constructor
  · change ‖quantumDensity L hc ε E * _‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hq E).1, norm_norm]
    calc
      _ ≤ (2 / Nls004.g30TargetNormalizer L c) * (2 * (∑' m, E m) ^ k) :=
        mul_le_mul (hq E).2 (rdm_error_le L hc k hk ε hε E hE)
          (norm_nonneg _) (div_nonneg (by norm_num) hZ.le)
      _ = _ := by ring
  · have habs : |quantumDensity L hc ε E - classicalDensity L (c := c) E| ≤
        3 / Nls004.g30TargetNormalizer L c := by
      calc
        _ ≤ |quantumDensity L hc ε E| + |classicalDensity L (c := c) E| := abs_sub _ _
        _ ≤ 2 / Nls004.g30TargetNormalizer L c + 1 / Nls004.g30TargetNormalizer L c := by
          rw [abs_of_nonneg (hq E).1, abs_of_nonneg hd.1]
          exact add_le_add (hq E).2 hd.2
        _ = _ := by ring
    change ‖|quantumDensity L hc ε E - classicalDensity L (c := c) E| * _‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right habs hM

/-- Both scalar integrands tend to zero almost surely, along the full filter. -/
theorem errors_tendsto_ae (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ E ∂fullWeightActionLaw hc L,
      Tendsto (fun ε : ℝ => kernelError L hc k ε E) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => densityError L hc k ε E) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [admissibleActionSet_ae hc L, quantumDensity_tendsto_ae L hc] with E hE hd
  have ht := ((rdm_tendsto L hc k hk E hE).sub (tendsto_const_nhds (x := classicalRDM L hc k E))).norm
  have he := (hd.sub (tendsto_const_nhds (x := classicalDensity L (c := c) E))).abs
  constructor
  · simpa only [kernelError, sub_self, norm_zero, mul_zero] using hd.mul ht
  · simpa only [densityError, sub_self, abs_zero, zero_mul] using
      he.mul (tendsto_const_nhds (x := (∑' m, E m) ^ k))

end LiebLiniger.FixedPeriod.G012
