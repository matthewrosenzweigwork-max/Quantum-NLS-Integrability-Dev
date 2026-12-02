import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Read-only LLFP S2-014 reconstruction candidate. Not production or accepted evidence.
The improper statement below is a limit of compact interval integrals, never a
Bochner integral of the conditionally integrable sine kernel on a half-line.
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace LLFPVariationCandidate

lemma sine_kernel_ae_sinc :
    (fun t : ℝ => Real.sin t / t) =ᵐ[volume] Real.sinc := by
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with t ht
  exact (Real.sinc_of_ne_zero ht).symm

lemma sine_kernel_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.sin t / t) volume a b := by
  exact (Real.continuous_sinc.intervalIntegrable a b).congr_ae
    (ae_restrict_of_ae sine_kernel_ae_sinc.symm)

lemma abs_sine_kernel_le_one (t : ℝ) : |Real.sin t / t| ≤ 1 := by
  by_cases ht : t = 0
  · simp [ht]
  · simpa only [Real.sinc_of_ne_zero ht] using Real.abs_sinc_le_one t

lemma sine_integral_small_bound {a b : ℝ} (hab : a ≤ b) :
    |∫ t in a..b, Real.sin t / t| ≤ b - a := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := (1 : ℝ))
    (f := fun t : ℝ => Real.sin t / t)
    (fun t _ => by simpa only [Real.norm_eq_abs] using abs_sine_kernel_le_one t)
  simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] using h

lemma inv_sq_continuousOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => 1 / t ^ 2) (uIcc a b) := by
  rw [uIcc_of_le hab]
  exact continuousOn_const.div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha ht.1)))

lemma cos_div_sq_continuousOn {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => Real.cos t / t ^ 2) (uIcc a b) := by
  rw [uIcc_of_le hab]
  exact Real.continuous_cos.continuousOn.div (continuousOn_id.pow 2)
    (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ha ht.1)))

lemma integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / t ^ 2) = 1 / a - 1 / b := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -x⁻¹) (1 / t ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ht.1)
    simpa only [Pi.neg_apply, neg_neg, one_div] using! (hasDerivAt_inv ht0).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (inv_sq_continuousOn ha hab).intervalIntegrable
  simpa only [one_div, neg_sub_neg] using h

lemma sine_integral_by_parts {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, Real.sin t / t) =
      Real.cos a / a - Real.cos b / b -
        ∫ t in a..b, Real.cos t / t ^ 2 := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => -Real.cos x / x)
        (Real.sin t / t + Real.cos t / t ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ht.1)
    convert ((Real.hasDerivAt_cos t).neg.div (hasDerivAt_id t) ht0) using 1
    · ext x
      simp only [Pi.div_apply, Pi.neg_apply, id_eq]
    · simp only [Pi.neg_apply, id_eq, neg_neg, mul_one]
      field_simp [ht0]
      <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((sine_kernel_intervalIntegrable a b).add
      (cos_div_sq_continuousOn ha hab).intervalIntegrable)
  rw [intervalIntegral.integral_add (sine_kernel_intervalIntegrable a b)
    (cos_div_sq_continuousOn ha hab).intervalIntegrable] at h
  simp only [neg_div, sub_neg_eq_add] at h
  linarith only [h]

lemma cos_remainder_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, Real.cos t / t ^ 2| ≤ 1 / a - 1 / b := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    (f := fun t : ℝ => Real.cos t / t ^ 2)
    (g := fun t : ℝ => 1 / t ^ 2)
    (Filter.Eventually.of_forall fun t ht => by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (sq_nonneg t))
    (inv_sq_continuousOn ha hab).intervalIntegrable
  simpa only [Real.norm_eq_abs, integral_inv_sq ha hab] using h

lemma sine_integral_tail_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, Real.sin t / t| ≤ 2 / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hca : |Real.cos a / a| ≤ 1 / a := by
    rw [abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one a) ha.le
  have hcb : |Real.cos b / b| ≤ 1 / b := by
    rw [abs_div, abs_of_pos hb]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one b) hb.le
  rw [sine_integral_by_parts ha hab]
  calc
    |Real.cos a / a - Real.cos b / b - ∫ t in a..b, Real.cos t / t ^ 2|
        ≤ |Real.cos a / a| + |Real.cos b / b| +
            |∫ t in a..b, Real.cos t / t ^ 2| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 1 / a + 1 / b + (1 / a - 1 / b) :=
      add_le_add (add_le_add hca hcb) (cos_remainder_bound ha hab)
    _ = 2 / a := by ring

theorem sine_integral_bound_four (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    |∫ t in a..b, Real.sin t / t| ≤ 4 := by
  by_cases ha1 : 1 ≤ a
  · have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have htail := sine_integral_tail_bound ha0 hab.le
    have htwo : 2 / a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith only [ha1])
    linarith only [htail, htwo]
  · have ha1' : a < 1 := lt_of_not_ge ha1
    by_cases hb1 : b ≤ 1
    · have hsmall := sine_integral_small_bound hab.le
      linarith only [hsmall, ha, hb1]
    · have hb1' : 1 < b := lt_of_not_ge hb1
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (sine_kernel_intervalIntegrable a 1) (sine_kernel_intervalIntegrable 1 b)
      have hsmall := sine_integral_small_bound ha1'.le
      have htail := sine_integral_tail_bound zero_lt_one hb1'.le
      rw [← hsplit]
      have habs := abs_add_le (∫ t in a..1, Real.sin t / t)
        (∫ t in (1 : ℝ)..b, Real.sin t / t)
      norm_num only [div_one] at htail
      linarith only [habs, hsmall, htail, ha]

theorem sine_integral_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a < b →
      |∫ t in a..b, Real.sin t / t| ≤ C :=
  ⟨4, by norm_num, sine_integral_bound_four⟩

lemma cos_remainder_integrable :
    IntegrableOn (fun t : ℝ => Real.cos t / t ^ 2) (Ioi (1 : ℝ)) := by
  have hc : ContinuousOn (fun t : ℝ => Real.cos t / t ^ 2) (Ioi (1 : ℝ)) :=
    Real.continuous_cos.continuousOn.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_trans zero_lt_one ht)))
  refine ((integrable_inv_one_add_sq.const_mul 2).restrict).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 < t := ht
  have htpos : 0 < t := lt_trans zero_lt_one ht
  have htsq : 1 ≤ t ^ 2 := by nlinarith only [ht1]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
  calc
    |Real.cos t| / t ^ 2 ≤ 1 / t ^ 2 :=
      div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (sq_nonneg t)
    _ ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ (sq_pos_of_pos htpos) (by positivity : 0 < 1 + t ^ 2)).mpr
      nlinarith only [htsq]

theorem sine_integral_improper_exists (a : ℝ) :
    ∃ l : ℝ, Tendsto (fun b : ℝ => ∫ t in a..b, Real.sin t / t) atTop (𝓝 l) := by
  have hr := intervalIntegral_tendsto_integral_Ioi (1 : ℝ)
    cos_remainder_integrable tendsto_id
  have hc : Tendsto (fun b : ℝ => Real.cos b / b) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Eventually.of_forall Real.neg_one_le_cos)
      (Eventually.of_forall Real.cos_le_one) tendsto_id
  have htail : Tendsto (fun b : ℝ => ∫ t in (1 : ℝ)..b, Real.sin t / t)
      atTop (𝓝 (Real.cos 1 - ∫ t in Ioi (1 : ℝ), Real.cos t / t ^ 2)) := by
    have hh : Tendsto
        (fun b : ℝ => Real.cos 1 - Real.cos b / b -
          ∫ t in (1 : ℝ)..b, Real.cos t / t ^ 2) atTop
        (𝓝 (Real.cos 1 - 0 - ∫ t in Ioi (1 : ℝ), Real.cos t / t ^ 2)) :=
      (tendsto_const_nhds.sub hc).sub hr
    simp only [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
    simpa only [div_one] using (sine_integral_by_parts zero_lt_one hb).symm
  refine ⟨(∫ t in a..1, Real.sin t / t) +
    (Real.cos 1 - ∫ t in Ioi (1 : ℝ), Real.cos t / t ^ 2), ?_⟩
  apply (tendsto_const_nhds.add htail).congr'
  exact Eventually.of_forall fun b =>
    intervalIntegral.integral_add_adjacent_intervals
      (sine_kernel_intervalIntegrable a 1) (sine_kernel_intervalIntegrable 1 b)

theorem sine_integral_improper_exists_bounded (a : ℝ) (ha : 0 ≤ a) :
    ∃ l : ℝ, Tendsto (fun b : ℝ => ∫ t in a..b, Real.sin t / t) atTop (𝓝 l) ∧
      |l| ≤ 4 := by
  obtain ⟨l, hl⟩ := sine_integral_improper_exists a
  refine ⟨l, hl, le_of_tendsto hl.abs ?_⟩
  filter_upwards [eventually_gt_atTop a] with b hb
  exact sine_integral_bound_four a b ha hb

end LLFPVariationCandidate
