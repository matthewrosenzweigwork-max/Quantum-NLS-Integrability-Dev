import LiebLiniger.FixedPeriod.Atomic.S5.LLFP_S5_008
import LiebLiniger.FixedPeriod.Atomic.S5.S5TvDensity

/-! LLFP-S5-009, support-only: total variation of the lifted action laws.
Frozen source: sp:cor:partition, lines 749–755. The S5-008 support dependency
retains its separate qualification; this file does not upgrade any claim. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.S5Tv
open Spectral S5Density
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- The lifted quantum action law on the original common action space. -/
def quantumActionLaw (ε : ℝ) : Measure (ℤ → ℝ) :=
  (fullWeightActionLaw hc L).withDensity (fun E => ENNReal.ofReal (quantumDensity L hc ε E))

/-- The normalized classical action law on the original common action space. -/
def classicalActionLaw : Measure (ℤ → ℝ) :=
  (fullWeightActionLaw hc L).withDensity (fun E => ENNReal.ofReal (classicalDensity L (c := c) E))

theorem quantumDensity_nonneg (ε : ℝ) (hε : 0 < ε) (E : ℤ → ℝ) :
    0 ≤ quantumDensity L hc ε E :=
  div_nonneg (quantumWeight_bounds L hc ε E).1 (quantumNormalizer_pos L hc ε hε).le

theorem quantumDensity_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ E, quantumDensity L hc ε E ∂fullWeightActionLaw hc L) = 1 := by
  unfold quantumDensity
  rw [integral_div]
  exact div_self (quantumNormalizer_pos L hc ε hε).ne'

theorem classicalDensity_integral :
    (∫ E, classicalDensity L (c := c) E ∂fullWeightActionLaw hc L) = 1 := by
  unfold classicalDensity
  rw [integral_div, ← classicalNormalizer_eq L hc]
  exact div_self (classicalNormalizer_pos L hc).ne'

/-- Normalization is proved, not an extra hypothesis on the quantum law. -/
theorem quantumActionLaw_probability (ε : ℝ) (hε : 0 < ε) :
    IsProbabilityMeasure (quantumActionLaw L hc ε) :=
  isProbabilityMeasure_withDensity
    (memLp_one_iff_integrable.mp (quantumDensity_memLp L hc ε 1))
    (quantumDensity_nonneg L hc ε hε) (quantumDensity_integral L hc ε hε)

/-- Normalization is proved, not an extra hypothesis on the limiting law. -/
theorem classicalActionLaw_probability : IsProbabilityMeasure (classicalActionLaw L hc) :=
  isProbabilityMeasure_withDensity
    (memLp_one_iff_integrable.mp (classicalDensity_memLp L hc 1))
    (fun E => (classicalDensity_bounds L hc E).1) (classicalDensity_integral L hc)

/-- The source's normalization TV = sup_A |μ(A)-ν(A)| is exactly half L1. -/
theorem quantum_classical_tv_eq_half (ε : ℝ) (hε : 0 < ε) :
    totalVariation (quantumActionLaw L hc ε) (classicalActionLaw L hc) =
      (1 / 2 : ℝ) * ∫ E, |quantumDensity L hc ε E - classicalDensity L (c := c) E|
        ∂fullWeightActionLaw hc L :=
  totalVariation_withDensity_eq_half
    (quantumDensity_measurable L hc ε) (classicalDensity_measurable L hc)
    (memLp_one_iff_integrable.mp (quantumDensity_memLp L hc ε 1))
    (memLp_one_iff_integrable.mp (classicalDensity_memLp L hc 1))
    (quantumDensity_nonneg L hc ε hε) (fun E => (classicalDensity_bounds L hc E).1)
    ((quantumDensity_integral L hc ε hε).trans (classicalDensity_integral L hc).symm)

/-- A uniform measurable-set bound for the two probability laws. -/
theorem quantum_classical_set_bound (ε : ℝ) (hε : 0 < ε)
    (A : Set (ℤ → ℝ)) (hA : MeasurableSet A) :
    |(quantumActionLaw L hc ε).real A - (classicalActionLaw L hc).real A| ≤
      ∫ E, |quantumDensity L hc ε E - classicalDensity L (c := c) E|
        ∂fullWeightActionLaw hc L := by
  have hq := memLp_one_iff_integrable.mp (quantumDensity_memLp L hc ε 1)
  have hd := memLp_one_iff_integrable.mp (classicalDensity_memLp L hc 1)
  rw [quantumActionLaw, classicalActionLaw,
    withDensity_real (quantumDensity_measurable L hc ε) (quantumDensity_nonneg L hc ε hε) hA,
    withDensity_real (classicalDensity_measurable L hc) (fun E => (classicalDensity_bounds L hc E).1) hA,
    ← integral_sub hq.integrableOn hd.integrableOn]
  have h := norm_integral_le_integral_norm
    (f := fun E => quantumDensity L hc ε E - classicalDensity L (c := c) E)
    (μ := (fullWeightActionLaw hc L).restrict A)
  simp only [Real.norm_eq_abs] at h
  exact h.trans (setIntegral_le_integral (hq.sub hd).abs
    (Eventually.of_forall fun _ => abs_nonneg _))

/-- The weaker full-L1 upper bound stated in the packet. -/
theorem quantum_classical_tv_le (ε : ℝ) (hε : 0 < ε) :
    totalVariation (quantumActionLaw L hc ε) (classicalActionLaw L hc) ≤
      ∫ E, |quantumDensity L hc ε E - classicalDensity L (c := c) E|
        ∂fullWeightActionLaw hc L := by
  rw [quantum_classical_tv_eq_half L hc ε hε]
  have h : 0 ≤ ∫ E, |quantumDensity L hc ε E - classicalDensity L (c := c) E|
      ∂fullWeightActionLaw hc L := integral_nonneg fun _ => abs_nonneg _
  linarith only [h]

/-- The p=1 component of S5-008, converted from eLpNorm to a real L1 integral. -/
theorem density_l1_tendsto :
    Tendsto (fun ε : ℝ => ∫ E, |quantumDensity L hc ε E - classicalDensity L (c := c) E|
      ∂fullWeightActionLaw hc L) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (llfp_s5_008 L hc).2.2.1 1 le_rfl
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h.2.2
  simp only [ENNReal.ofReal_one, ENNReal.toReal_zero] at ht
  convert ht using 1
  ext ε
  simp only [Function.comp_apply]
  have hm : AEStronglyMeasurable
      (fun E => quantumDensity L hc ε E - classicalDensity L (c := c) E)
      (fullWeightActionLaw hc L) :=
    ((quantumDensity_measurable L hc ε).sub (classicalDensity_measurable L hc)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hm]
  simpa only [Real.norm_eq_abs] using integral_norm_eq_lintegral_enorm hm

/-- Lifted laws converge in source-normalized total variation as ε decreases to zero. -/
theorem llfp_s5_009 :
    Tendsto (fun ε : ℝ => totalVariation (quantumActionLaw L hc ε) (classicalActionLaw L hc))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (density_l1_tendsto L hc).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (quantum_classical_tv_eq_half L hc ε hε).symm

end LiebLiniger.FixedPeriod.S5Tv
