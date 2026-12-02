import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.NormNum

/-!
Bounded-density input for source S2-004, independent of the still-open physical
S2-003 provider. The auxiliary real kernel assigns zero only at the Lebesgue-null
singularity. Extended-log statements must explicitly remove that singleton.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Interval NNReal ENNReal

namespace LiebLiniger.FixedPeriod.NegativeLogDensityCandidate

/-- Real integrable auxiliary kernel, with explicit support |t|<1. -/
def localNegativeLogKernel (t : ℝ) : ℝ :=
  (Ioo (-1 : ℝ) 1).indicator (fun u : ℝ => -Real.log u) t

lemma localNegativeLogKernel_nonneg (t : ℝ) : 0 ≤ localNegativeLogKernel t := by
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · rw [localNegativeLogKernel, indicator_of_mem ht]
    apply neg_nonneg.mpr
    rw [← Real.log_abs]
    exact Real.log_nonpos (abs_nonneg t) (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  · simp only [localNegativeLogKernel, indicator_of_notMem ht, le_refl]

lemma localNegativeLogKernel_integrable : Integrable localNegativeLogKernel := by
  have hi : IntervalIntegrable (fun t : ℝ => -Real.log t) volume (-1) 1 :=
    (intervalIntegral.intervalIntegrable_log' : IntervalIntegrable Real.log volume (-1) 1).neg
  exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hi).integrable_indicator measurableSet_Ioo)

lemma integral_localNegativeLogKernel : (∫ t : ℝ, localNegativeLogKernel t) = 2 := by
  change (∫ t : ℝ, (Ioo (-1 : ℝ) 1).indicator (fun u : ℝ => -Real.log u) t) = 2
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), intervalIntegral.integral_neg,
    integral_log]
  norm_num [Real.log_neg_eq_log]

lemma localNegativeLogKernel_sub_integrable (x : ℝ) :
    Integrable (fun y : ℝ => localNegativeLogKernel (x - y)) :=
  localNegativeLogKernel_integrable.comp_sub_left x

lemma integral_localNegativeLogKernel_sub (x : ℝ) :
    (∫ y : ℝ, localNegativeLogKernel (x - y)) = 2 := by
  rw [integral_sub_left_eq_self localNegativeLogKernel volume x, integral_localNegativeLogKernel]

lemma localNegativeLogKernel_eq (t : ℝ) :
    localNegativeLogKernel t = if |t| < 1 then -Real.log |t| else 0 := by
  by_cases ht : |t| < 1
  · have ht' : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ht
    rw [localNegativeLogKernel, Set.indicator_of_mem ht', if_pos ht, Real.log_abs]
  · have ht' : t ∉ Ioo (-1 : ℝ) 1 := fun h => ht (abs_lt.mpr h)
    rw [localNegativeLogKernel, Set.indicator_of_notMem ht', if_neg ht]

lemma density_local_kernel_integrable {ρ : ℝ → ℝ} (hρ : Integrable ρ) (B : ℝ≥0)
    (hρpos : ∀ᵐ y : ℝ, 0 ≤ ρ y) (hρbound : ∀ᵐ y : ℝ, ρ y ≤ B) (x : ℝ) :
    Integrable (fun y : ℝ => localNegativeLogKernel (x - y) * ρ y) := by
  have hk := localNegativeLogKernel_sub_integrable x
  refine (hk.const_mul (B : ℝ)).mono' (hk.aestronglyMeasurable.mul hρ.aestronglyMeasurable) ?_
  filter_upwards [hρpos, hρbound] with y hypos hybound
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (localNegativeLogKernel_nonneg _), abs_of_nonneg hypos]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hybound (localNegativeLogKernel_nonneg (x - y))

/-- The actual uniform inner negative-log estimate for every x, with only a
literal nonnegative L∞ density bound as input. -/
theorem density_local_negative_log_bound {ρ : ℝ → ℝ} (hρ : Integrable ρ) (B : ℝ≥0)
    (hρpos : ∀ᵐ y : ℝ, 0 ≤ ρ y) (hρbound : ∀ᵐ y : ℝ, ρ y ≤ B) (x : ℝ) :
    (∫ y : ℝ, localNegativeLogKernel (x - y) * ρ y) ≤ 2 * (B : ℝ) := by
  have hk := localNegativeLogKernel_sub_integrable x
  have hp := density_local_kernel_integrable hρ B hρpos hρbound x
  have hpoint : ∀ᵐ y : ℝ, localNegativeLogKernel (x - y) * ρ y ≤
      (B : ℝ) * localNegativeLogKernel (x - y) := by
    filter_upwards [hρbound] with y hy
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hy (localNegativeLogKernel_nonneg (x - y))
  have hi := integral_mono_ae hp (hk.const_mul (B : ℝ)) hpoint
  rw [integral_const_mul, integral_localNegativeLogKernel_sub] at hi
  simpa only [mul_comm] using hi

lemma ofReal_localNegativeLogKernel (t : ℝ) :
    ENNReal.ofReal (localNegativeLogKernel t) = ENNReal.ofReal (-Real.log |t|) := by
  rw [localNegativeLogKernel_eq]
  split_ifs with ht
  · rfl
  · rw [ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr
      (neg_nonpos.mpr (Real.log_nonneg (le_of_not_gt ht)))]

/-- The full singular kernel agrees with the real integrable auxiliary kernel
only almost everywhere. Its value on the diagonal remains infinity. -/
lemma singular_negative_log_ae (x : ℝ) :
    (fun y : ℝ => if x = y then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log |x-y|))
      =ᵐ[volume] (fun y : ℝ => ENNReal.ofReal (localNegativeLogKernel (x-y))) := by
  filter_upwards [volume.ae_ne x] with y hy
  rw [if_neg (Ne.symm hy), ofReal_localNegativeLogKernel]

/-- Nullity of the diagonal is recorded before replacing the extended singular
kernel by an almost-everywhere equal finite-valued representative. -/
lemma volume_prod_diagonal :
    (volume.prod volume) {z : ℝ × ℝ | z.1 = z.2} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hf (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
    ext y
    simp only [mem_preimage, mem_setOf_eq, mem_singleton_iff]
    exact eq_comm
  simp_rw [hf, measure_singleton]
  exact lintegral_zero

/-- The uniform estimate for the genuine extended negative-log kernel. There is
no finite value assigned to its singularity at y=x. -/
theorem density_singular_negative_log_bound {ρ : ℝ → ℝ} (hρ : Integrable ρ) (B : ℝ≥0)
    (hρpos : ∀ᵐ y : ℝ, 0 ≤ ρ y) (hρbound : ∀ᵐ y : ℝ, ρ y ≤ B) (x : ℝ) :
    (∫⁻ y : ℝ, (if x = y then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log |x-y|)) *
      ENNReal.ofReal (ρ y)) ≤ ENNReal.ofReal (2 * (B : ℝ)) := by
  have hp := density_local_kernel_integrable hρ B hρpos hρbound x
  have hpos : 0 ≤ᵐ[volume] (fun y : ℝ => localNegativeLogKernel (x-y) * ρ y) := by
    filter_upwards [hρpos] with y hy
    exact mul_nonneg (localNegativeLogKernel_nonneg _) hy
  calc
    _ = ∫⁻ y : ℝ, ENNReal.ofReal (localNegativeLogKernel (x-y) * ρ y) := by
      apply lintegral_congr_ae
      filter_upwards [singular_negative_log_ae x] with y hy
      rw [hy, ENNReal.ofReal_mul (localNegativeLogKernel_nonneg _)]
    _ = ENNReal.ofReal (∫ y : ℝ, localNegativeLogKernel (x-y) * ρ y) :=
      (ofReal_integral_eq_lintegral_ofReal hp hpos).symm
    _ ≤ ENNReal.ofReal (2 * (B : ℝ)) :=
      ENNReal.ofReal_le_ofReal (density_local_negative_log_bound hρ B hρpos hρbound x)

/-- Integrating the uniform inner estimate against a probability density gives
finite negative logarithmic energy, with the genuine infinite diagonal kernel. -/
theorem density_negative_log_energy_bound {ρ : ℝ → ℝ} (hρ : Integrable ρ) (B : ℝ≥0)
    (hρpos : ∀ᵐ y : ℝ, 0 ≤ ρ y) (hρbound : ∀ᵐ y : ℝ, ρ y ≤ B)
    (hρmass : (∫ y : ℝ, ρ y) = 1) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ,
      ((if x = y then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log |x-y|)) *
        ENNReal.ofReal (ρ y)) * ENNReal.ofReal (ρ x)) ≤
      ENNReal.ofReal (2 * (B : ℝ)) := by
  have hmass : (∫⁻ x : ℝ, ENNReal.ofReal (ρ x)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ hρpos, hρmass, ENNReal.ofReal_one]
  calc
    _ = ∫⁻ x : ℝ,
        (∫⁻ y : ℝ, (if x = y then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log |x-y|)) *
          ENNReal.ofReal (ρ y)) * ENNReal.ofReal (ρ x) := by
      congr 1
      funext x
      exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (2 * (B : ℝ)) * ENNReal.ofReal (ρ x) := by
      apply lintegral_mono
      intro x
      exact mul_le_mul_left (density_singular_negative_log_bound hρ B hρpos hρbound x) _
    _ = ENNReal.ofReal (2 * (B : ℝ)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]

/-- The same genuine energy on the full product domain. The diagonal has not
been deleted from the statement. -/
theorem density_negative_log_product_bound {ρ : ℝ → ℝ} (hρ : Integrable ρ) (B : ℝ≥0)
    (hρpos : ∀ᵐ y : ℝ, 0 ≤ ρ y) (hρbound : ∀ᵐ y : ℝ, ρ y ≤ B)
    (hρmass : (∫ y : ℝ, ρ y) = 1) :
    (∫⁻ z : ℝ × ℝ,
      ((if z.1 = z.2 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log |z.1-z.2|)) *
        ENNReal.ofReal (ρ z.2)) * ENNReal.ofReal (ρ z.1) ∂volume.prod volume) ≤
      ENNReal.ofReal (2 * (B : ℝ)) := by
  exact (lintegral_prod_le _).trans
    (density_negative_log_energy_bound hρ B hρpos hρbound hρmass)

theorem density_negative_log_product_finite {ρ : ℝ → ℝ} (hρ : Integrable ρ) (B : ℝ≥0)
    (hρpos : ∀ᵐ y : ℝ, 0 ≤ ρ y) (hρbound : ∀ᵐ y : ℝ, ρ y ≤ B)
    (hρmass : (∫ y : ℝ, ρ y) = 1) :
    (∫⁻ z : ℝ × ℝ,
      ((if z.1 = z.2 then (⊤ : ℝ≥0∞) else ENNReal.ofReal (-Real.log |z.1-z.2|)) *
        ENNReal.ofReal (ρ z.2)) * ENNReal.ofReal (ρ z.1) ∂volume.prod volume) < ∞ :=
  lt_of_le_of_lt (density_negative_log_product_bound hρ B hρpos hρbound hρmass)
    ENNReal.ofReal_lt_top

end LiebLiniger.FixedPeriod.NegativeLogDensityCandidate
