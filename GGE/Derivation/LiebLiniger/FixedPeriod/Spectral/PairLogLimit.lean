import LiebLiniger.FixedPeriod.Spectral.QuadraticLimit
import LiebLiniger.FixedPeriod.Spectral.TruncatedLog
import LiebLiniger.FixedPeriod.Spectral.PairDistanceCore
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! LLFP-S3-014: actual finite truncated pair integrals on the source unit square. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace LiebLiniger.FixedPeriod.VariationalLimitCandidate

open CellAveragingCandidate

/-- Literal source pair integrand, including the vanishing ε shift. -/
def pairLogKernel (f : UnitL2) (ε δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  truncatedLog δ (|f z.1 - f z.2| + ε)

def truncatedPairLog (f : UnitL2) (ε δ : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, pairLogKernel f ε δ z ∂unitMeasure.prod unitMeasure

lemma truncated_log_abs_le {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    |truncatedLog δ r| ≤ (1 / δ) * |r| + |truncatedLog δ 0| := by
  calc
    |truncatedLog δ r| = |(truncatedLog δ r - truncatedLog δ 0) + truncatedLog δ 0| := by
      rw [sub_add_cancel]
    _ ≤ |truncatedLog δ r - truncatedLog δ 0| + |truncatedLog δ 0| := abs_add_le _ _
    _ ≤ (1 / δ) * |r| + |truncatedLog δ 0| := by
      simpa only [sub_zero] using add_le_add (truncated_log_abs_sub_le hδ r 0) (le_refl |truncatedLog δ 0|)

lemma pairLogKernel_integrable (f : UnitL2) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (pairLogKernel f ε δ) (unitMeasure.prod unitMeasure) := by
  have hf : Integrable (f : ℝ → ℝ) unitMeasure := (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable (fun z : ℝ × ℝ => |f z.1 - f z.2| + ε)
      (unitMeasure.prod unitMeasure) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using!
      (((hf.comp_fst unitMeasure).sub (hf.comp_snd unitMeasure)).norm.add (integrable_const ε))
  have ha : AEStronglyMeasurable (pairLogKernel f ε δ) (unitMeasure.prod unitMeasure) := by
    simpa only [Function.comp_def, pairLogKernel] using!
      (truncated_log_lipschitz_global hδ).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable
  refine ((hg.norm.const_mul (1 / δ)).add (integrable_const |truncatedLog δ 0|)).mono' ha ?_
  exact Eventually.of_forall fun z => by
    simpa only [pairLogKernel, Pi.add_apply, Real.norm_eq_abs] using! truncated_log_abs_le hδ (|f z.1 - f z.2| + ε)

lemma truncatedPairLog_eq_doubleIntegral (f : UnitL2) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    truncatedPairLog f ε δ =
      ∫ t : ℝ, ∫ s : ℝ, truncatedLog δ (|f t - f s| + ε) ∂unitMeasure ∂unitMeasure :=
  integral_prod _ (pairLogKernel_integrable f ε hδ)

/-- The source L¹≤L² estimate on the probability unit interval. -/
lemma integral_abs_le_L2norm (f : UnitL2) : (∫ t : ℝ, |f t| ∂unitMeasure) ≤ ‖f‖ := by
  have hm := eLpNorm_le_eLpNorm_of_exponent_le (f := (f : ℝ → ℝ)) (μ := unitMeasure)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have ht := ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top hm
  calc
    (∫ t : ℝ, |f t| ∂unitMeasure) = lpNorm (f : ℝ → ℝ) 1 unitMeasure := by
      simpa only [Real.norm_eq_abs] using
        (lpNorm_one_eq_integral_norm (Lp.memLp f).aestronglyMeasurable).symm
    _ ≤ lpNorm (f : ℝ → ℝ) 2 unitMeasure := ht
    _ = ‖f‖ := (Lp.norm_def f).symm

lemma integral_abs_sub_le_L2norm (q f : UnitL2) :
    (∫ t : ℝ, |q t - f t| ∂unitMeasure) ≤ ‖q - f‖ := by
  calc
    (∫ t : ℝ, |q t - f t| ∂unitMeasure) = ∫ t : ℝ, |(q - f) t| ∂unitMeasure := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub q f] with t ht
      simp only [ht, Pi.sub_apply]
    _ ≤ ‖q - f‖ := integral_abs_le_L2norm (q - f)

lemma pair_distance_shift_sub_le (a b c d ε : ℝ) :
    |(|a - b| + ε) - (|c - d|)| ≤ |a - c| + |b - d| + |ε| :=
  pair_distance_shift_sub_le_core a b c d ε

lemma pair_log_kernel_abs_sub_le {δ : ℝ} (hδ : 0 < δ) (a b c d ε : ℝ) :
    |truncatedLog δ (|a - b| + ε) - truncatedLog δ (|c - d|)| ≤
      (1 / δ) * (|a - c| + |b - d| + |ε|) :=
  (truncated_log_abs_sub_le hδ _ _).trans
    (mul_le_mul_of_nonneg_left (pair_distance_shift_sub_le a b c d ε) (by positivity))

/-- Quantitative source estimate; in particular both pair integrals are finite. -/
theorem truncated_pair_log_difference_le (q f : UnitL2) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |truncatedPairLog q ε δ - truncatedPairLog f 0 δ| ≤ (1 / δ) * (2 * ‖q - f‖ + |ε|) := by
  have hq := pairLogKernel_integrable q ε hδ
  have hf := pairLogKernel_integrable f 0 hδ
  have hd : Integrable (fun t : ℝ => |q t - f t|) unitMeasure := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using!
      (((Lp.memLp q).integrable (by norm_num)).sub
        ((Lp.memLp f).integrable (by norm_num))).norm
  have ha := hd.comp_fst unitMeasure
  have hb := hd.comp_snd unitMeasure
  have hc : Integrable (fun z : ℝ × ℝ => (1 / δ) * (|q z.1 - f z.1| + |q z.2 - f z.2| + |ε|))
      (unitMeasure.prod unitMeasure) := ((ha.add hb).add (integrable_const |ε|)).const_mul (1 / δ)
  have he₁ : (∫ z : ℝ × ℝ, |q z.1 - f z.1| ∂unitMeasure.prod unitMeasure) =
      ∫ t : ℝ, |q t - f t| ∂unitMeasure := by
    rw [integral_prod _ ha]
    simp only [integral_const, probReal_univ, one_smul]
  have he₂ : (∫ z : ℝ × ℝ, |q z.2 - f z.2| ∂unitMeasure.prod unitMeasure) =
      ∫ t : ℝ, |q t - f t| ∂unitMeasure := by
    rw [integral_prod _ hb]
    simp only [integral_const, probReal_univ, one_smul]
  have hbound := norm_integral_le_of_norm_le (f := fun z : ℝ × ℝ =>
    pairLogKernel q ε δ z - pairLogKernel f 0 δ z) hc
    (Eventually.of_forall fun z => by
      simpa only [pairLogKernel, add_zero, Real.norm_eq_abs] using
        pair_log_kernel_abs_sub_le hδ (q z.1) (q z.2) (f z.1) (f z.2) ε)
  rw [integral_sub hq hf] at hbound
  change |truncatedPairLog q ε δ - truncatedPairLog f 0 δ| ≤ _ at hbound
  have hab : Integrable (fun z : ℝ × ℝ => |q z.1 - f z.1| + |q z.2 - f z.2|)
      (unitMeasure.prod unitMeasure) := by
    simpa only [Pi.add_apply] using! ha.add hb
  have hi : (∫ z : ℝ × ℝ, (1 / δ) * (|q z.1 - f z.1| + |q z.2 - f z.2| + |ε|)
      ∂unitMeasure.prod unitMeasure) =
      (1 / δ) * (2 * (∫ t : ℝ, |q t - f t| ∂unitMeasure) + |ε|) := by
    rw [integral_const_mul, integral_add hab (integrable_const |ε|), integral_add ha hb,
      he₁, he₂, integral_const]
    simp only [probReal_univ, one_smul]
    ring
  rw [hi] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (integral_abs_sub_le_L2norm q f) (by norm_num)) (le_refl |ε|))
    (by positivity))

/-- Exact S3-014: no pair-interaction convergence is assumed. -/
theorem truncated_pair_log_tendsto {ι : Type*} {l : Filter ι} {qε : ι → UnitL2} {f : UnitL2}
    {ε : ι → ℝ} (hq : Tendsto qε l (𝓝 f)) (hε : Tendsto ε l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => truncatedPairLog (qε i) (ε i) δ) l (𝓝 (truncatedPairLog f 0 δ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : Tendsto (fun i => (1 / δ) * (2 * ‖qε i - f‖ + |ε i|)) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, abs_zero, add_zero] using
      (((hq.sub_const f).norm.const_mul 2).add hε.abs).const_mul (1 / δ)
  apply squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hb
  simpa only [Real.norm_eq_abs] using truncated_pair_log_difference_le (qε i) f (ε i) hδ

/-- Finite truncation makes the source varying-mass multiplication legitimate. -/
theorem mass_truncated_pair_log_tendsto {ι : Type*} {l : Filter ι} {qε : ι → UnitL2} {f : UnitL2}
    {ε Mε : ι → ℝ} {M : ℝ} (hq : Tendsto qε l (𝓝 f)) (hε : Tendsto ε l (𝓝 0))
    (hM : Tendsto Mε l (𝓝 M)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => Mε i * truncatedPairLog (qε i) (ε i) δ) l
      (𝓝 (M * truncatedPairLog f 0 δ)) := hM.mul (truncated_pair_log_tendsto hq hε hδ)

end LiebLiniger.FixedPeriod.VariationalLimitCandidate
