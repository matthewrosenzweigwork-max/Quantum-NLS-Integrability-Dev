import LiebLiniger.FixedPeriod.Spectral.QuadraticLimit
import LiebLiniger.FixedPeriod.Spectral.TruncatedLog
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Collision-sensitive extended logarithmic energy on the same real L²
unit-interval carrier. The finite terms are proved finite before the possibly
infinite nonnegative singular part is added. No physical q-finiteness is assumed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LiebLiniger.FixedPeriod.VariationalLimitCandidate
open CellAveragingCandidate

lemma positive_log_le_sq {r : ℝ} (hr : 0 ≤ r) : max 0 (Real.log r) ≤ r ^ 2 := by
  apply max_le (sq_nonneg r)
  by_cases h : r ≤ 1
  · exact (Real.log_nonpos hr h).trans (sq_nonneg r)
  · have hr1 : 1 < r := lt_of_not_ge h
    have hl := Real.log_le_sub_one_of_pos (zero_lt_one.trans hr1)
    nlinarith [sq_nonneg r]

lemma positive_log_pair_bound (x y : ℝ) :
    max 0 (Real.log |x - y|) ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  apply (positive_log_le_sq (abs_nonneg (x - y))).trans
  rw [sq_abs]
  nlinarith [sq_nonneg (x + y)]

/-- S2-005's general positive logarithmic tail, independent of the negative
part and of any atomlessness or physical classical-quantile input. -/
theorem positive_log_pair_integrable {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) :
    Integrable (fun z : ℝ × ℝ => max 0 (Real.log |f z.1 - f z.2|))
      (unitMeasure.prod unitMeasure) := by
  have ha : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1) (unitMeasure.prod unitMeasure) :=
    hf.aestronglyMeasurable.comp_fst
  have hb : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.2) (unitMeasure.prod unitMeasure) :=
    hf.aestronglyMeasurable.comp_snd
  have hlog : AEMeasurable (fun z : ℝ × ℝ => Real.log |f z.1 - f z.2|)
      (unitMeasure.prod unitMeasure) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using! (ha.sub hb).norm.aemeasurable.log
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => max 0 (Real.log |f z.1 - f z.2|))
      (unitMeasure.prod unitMeasure) := (aemeasurable_const.max hlog).aestronglyMeasurable
  have hdom : Integrable (fun z : ℝ × ℝ => 2 * (f z.1) ^ 2 + 2 * (f z.2) ^ 2)
      (unitMeasure.prod unitMeasure) :=
    ((hf.integrable_sq.comp_fst unitMeasure).const_mul 2).add
      ((hf.integrable_sq.comp_snd unitMeasure).const_mul 2)
  apply hdom.mono' hm
  exact Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    exact positive_log_pair_bound (f z.1) (f z.2))

def positiveLogIntegral (f : UnitL2) : ℝ :=
  ∫ z : ℝ × ℝ, max 0 (Real.log |f z.1 - f z.2|) ∂unitMeasure.prod unitMeasure

lemma quadratic_integrable (f p : UnitL2) :
    Integrable (fun t : ℝ => (f t - p t) ^ 2) unitMeasure :=
  ((Lp.memLp f).sub (Lp.memLp p)).integrable_sq

/-- The genuine nonnegative negative-log kernel. Collision has value infinity,
not the totalized real value Real.log 0. Only nonnegative separations are used. -/
def negativeLogKernel (r : ℝ) : ℝ≥0∞ :=
  if r = 0 then ⊤ else ENNReal.ofReal (-Real.log r)

@[simp] lemma negativeLogKernel_zero : negativeLogKernel 0 = ⊤ := by
  simp only [negativeLogKernel, ite_true]

lemma negativeLogKernel_of_pos {r : ℝ} (hr : 0 < r) :
    negativeLogKernel r = ENNReal.ofReal (-Real.log r) := by
  rw [negativeLogKernel, if_neg hr.ne']

lemma negativeLogKernel_measurable : Measurable negativeLogKernel := by
  exact measurable_const.ite measurableSet_eq
    Real.measurable_log.neg.ennreal_ofReal

def negativeLogIntegral (f : UnitL2) : ℝ≥0∞ :=
  ∫⁻ z : ℝ × ℝ, negativeLogKernel |f z.1 - f z.2| ∂unitMeasure.prod unitMeasure

/-- Finite real offset plus a nonnegative extended energy. This contains no
subtraction involving either infinity. Source use has M>0. -/
def limitFunctional (L M : ℝ) (f p : UnitL2) : EReal :=
  ((quadraticPart L f p - M * positiveLogIntegral f : ℝ) : EReal) +
    ((ENNReal.ofReal M * negativeLogIntegral f : ℝ≥0∞) : EReal)

lemma limitFunctional_ne_bot (L M : ℝ) (f p : UnitL2) :
    limitFunctional L M f p ≠ ⊥ := by
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ennreal_ne_bot _⟩

lemma negative_log_pair_aemeasurable (f : UnitL2) :
    AEMeasurable (fun z : ℝ × ℝ => negativeLogKernel |f z.1 - f z.2|)
      (unitMeasure.prod unitMeasure) := by
  have ha : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1)
      (unitMeasure.prod unitMeasure) := (Lp.memLp f).aestronglyMeasurable.comp_fst
  have hb : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.2)
      (unitMeasure.prod unitMeasure) := (Lp.memLp f).aestronglyMeasurable.comp_snd
  apply negativeLogKernel_measurable.comp_aemeasurable
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using! (ha.sub hb).norm.aemeasurable

/-- Positive source mass makes infinity equivalent to divergence of the genuine
nonnegative logarithmic energy. Neither finite term is totalized at infinity. -/
theorem limitFunctional_eq_top_iff (L M : ℝ) (f p : UnitL2) (hM : 0 < M) :
    limitFunctional L M f p = ⊤ ↔ negativeLogIntegral f = ⊤ := by
  have hM0 : ENNReal.ofReal M ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hM
  simp only [limitFunctional, EReal.coe_add_eq_top_iff,
    EReal.coe_ennreal_eq_top_iff, ENNReal.mul_eq_top,
    ENNReal.ofReal_ne_top, false_and, or_false]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨hM0, h⟩

/-- A positive-measure flat set creates a positive-measure collision square,
which has infinite negative logarithmic energy. -/
theorem negativeLogIntegral_eq_top_of_flat_set (f : UnitL2) (A : Set ℝ)
    (hA : MeasurableSet A) (hpos : 0 < unitMeasure A) (c : ℝ)
    (hflat : ∀ t ∈ A, f t = c) : negativeLogIntegral f = ⊤ := by
  have hpair : (unitMeasure.prod unitMeasure) (A ×ˢ A) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hpos.ne' hpos.ne'
  have hint : (∫⁻ z : ℝ × ℝ, (A ×ˢ A).indicator (fun _ => (⊤ : ℝ≥0∞)) z
      ∂unitMeasure.prod unitMeasure) = ⊤ := by
    rw [lintegral_indicator_const (hA.prod hA), ENNReal.top_mul hpair]
  apply top_le_iff.mp
  rw [← hint]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ A ×ˢ A
  · rw [Set.indicator_of_mem hz]
    change (⊤ : ℝ≥0∞) ≤ negativeLogKernel |f z.1 - f z.2|
    rw [hflat z.1 hz.1, hflat z.2 hz.2, sub_self, abs_zero, negativeLogKernel_zero]
  · rw [Set.indicator_of_notMem hz]
    exact zero_le

theorem limitFunctional_eq_top_of_flat_set (L M : ℝ) (f p : UnitL2)
    (hM : 0 < M) (A : Set ℝ) (hA : MeasurableSet A)
    (hpos : 0 < unitMeasure A) (c : ℝ) (hflat : ∀ t ∈ A, f t = c) :
    limitFunctional L M f p = ⊤ := by
  rw [limitFunctional_eq_top_iff L M f p hM]
  exact negativeLogIntegral_eq_top_of_flat_set f A hA hpos c hflat

/-- The finite negative part of the source lower-truncated logarithm. -/
def negativeLogCutoff (δ r : ℝ) : ℝ := max 0 (-truncatedLog δ r)

lemma log_max_of_pos {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    Real.log (max r δ) = max (Real.log r) (Real.log δ) := by
  rcases le_total r δ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hr h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hδ h)]

lemma pos_sub_neg (x : ℝ) : max 0 x - max 0 (-x) = x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx, max_eq_left (neg_nonpos.mpr hx), sub_zero]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [max_eq_left hx', max_eq_right (neg_nonneg.mpr hx')]
    ring

lemma positive_log_cutoff {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    max 0 (truncatedLog δ r) = max 0 (Real.log r) := by
  by_cases h : r ≤ δ
  · rw [truncatedLog, max_eq_right h,
      max_eq_left (Real.log_nonpos hδ.le hδ1),
      max_eq_left (Real.log_nonpos hr (h.trans hδ1))]
  · rw [truncatedLog, max_eq_left (le_of_not_ge h)]

lemma truncatedLog_eq_positive_sub_cutoff {r δ : ℝ} (hr : 0 ≤ r)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    truncatedLog δ r = max 0 (Real.log r) - negativeLogCutoff δ r := by
  rw [← positive_log_cutoff hr hδ hδ1, negativeLogCutoff]
  exact (pos_sub_neg _).symm

lemma negativeLogCutoff_bound {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    0 ≤ negativeLogCutoff δ r ∧ negativeLogCutoff δ r ≤ max 0 (-Real.log δ) := by
  constructor
  · exact le_max_left _ _
  · apply max_le_max le_rfl
    exact neg_le_neg (Real.log_le_log hδ (le_max_right r δ))

/-- The exponential cutoffs give literal bounded truncations of the genuine
ENNReal kernel, including the collision branch. -/
lemma negativeLogCutoff_exp_eq_min (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (negativeLogCutoff (Real.exp (-(n : ℝ))) r) =
      min (negativeLogKernel r) (n : ℝ≥0∞) := by
  by_cases hr0 : r = 0
  · subst r
    simp only [negativeLogCutoff, truncatedLog,
      max_eq_right (Real.exp_pos _).le, Real.log_exp, neg_neg,
      negativeLogKernel_zero, min_top_left]
    rw [max_eq_right (Nat.cast_nonneg n)]
    simp only [ENNReal.ofReal_natCast]
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [negativeLogKernel, if_neg hr0, negativeLogCutoff, truncatedLog,
      log_max_of_pos hrp (Real.exp_pos _), Real.log_exp, ← min_neg_neg, neg_neg,
      ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max,
      ENNReal.ofReal_min, ENNReal.ofReal_natCast]

lemma negativeLogKernel_eq_iSup_cutoffs {r : ℝ} (hr : 0 ≤ r) :
    negativeLogKernel r =
      ⨆ n : ℕ, ENNReal.ofReal (negativeLogCutoff (Real.exp (-(n : ℝ))) r) := by
  simp_rw [negativeLogCutoff_exp_eq_min _ hr]
  rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]

lemma negativeLogCutoff_pair_integrable (f : UnitL2) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : ℝ × ℝ => negativeLogCutoff δ |f z.1 - f z.2|)
      (unitMeasure.prod unitMeasure) := by
  have ha : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.1)
      (unitMeasure.prod unitMeasure) := (Lp.memLp f).aestronglyMeasurable.comp_fst
  have hb : AEStronglyMeasurable (fun z : ℝ × ℝ => f z.2)
      (unitMeasure.prod unitMeasure) := (Lp.memLp f).aestronglyMeasurable.comp_snd
  have hsep : AEMeasurable (fun z : ℝ × ℝ => |f z.1 - f z.2|)
      (unitMeasure.prod unitMeasure) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using! (ha.sub hb).norm.aemeasurable
  have ht : AEMeasurable (fun z : ℝ × ℝ => truncatedLog δ |f z.1 - f z.2|)
      (unitMeasure.prod unitMeasure) :=
    (truncated_log_lipschitz_global hδ).continuous.measurable.comp_aemeasurable hsep
  have hn : AEStronglyMeasurable (fun z : ℝ × ℝ => negativeLogCutoff δ |f z.1 - f z.2|)
      (unitMeasure.prod unitMeasure) :=
    (aemeasurable_const.max ht.neg).aestronglyMeasurable
  apply (integrable_const (max 0 (-Real.log δ))).mono' hn
  exact Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (negativeLogCutoff_bound hδ _).1]
    exact (negativeLogCutoff_bound hδ _).2)

lemma negativeLogIntegral_eq_iSup_cutoffs (f : UnitL2) :
    negativeLogIntegral f = ⨆ n : ℕ,
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        (negativeLogCutoff (Real.exp (-(n : ℝ))) |f z.1 - f z.2|)
        ∂unitMeasure.prod unitMeasure := by
  unfold negativeLogIntegral
  simp_rw [negativeLogKernel_eq_iSup_cutoffs (abs_nonneg _)]
  apply lintegral_iSup'
  · intro n
    exact (negativeLogCutoff_pair_integrable f (Real.exp_pos _)).aemeasurable.ennreal_ofReal
  · exact Eventually.of_forall (fun z n m hnm => by
      change ENNReal.ofReal (negativeLogCutoff (Real.exp (-(n : ℝ))) |f z.1 - f z.2|) ≤
        ENNReal.ofReal (negativeLogCutoff (Real.exp (-(m : ℝ))) |f z.1 - f z.2|)
      rw [negativeLogCutoff_exp_eq_min n (abs_nonneg _),
        negativeLogCutoff_exp_eq_min m (abs_nonneg _)]
      exact min_le_min_left _ (by exact_mod_cast hnm))

def negativeLogCutoffIntegral (f : UnitL2) (δ : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, negativeLogCutoff δ |f z.1 - f z.2| ∂unitMeasure.prod unitMeasure

lemma negativeLogCutoffIntegral_nonneg (f : UnitL2) (δ : ℝ) :
    0 ≤ negativeLogCutoffIntegral f δ :=
  integral_nonneg (fun _ => le_max_left _ _)

lemma ofReal_negativeLogCutoffIntegral (f : UnitL2) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (negativeLogCutoffIntegral f δ) =
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (negativeLogCutoff δ |f z.1 - f z.2|)
        ∂unitMeasure.prod unitMeasure := by
  exact ofReal_integral_eq_lintegral_ofReal (negativeLogCutoff_pair_integrable f hδ)
    (Eventually.of_forall (fun _ => le_max_left _ _))

lemma negativeLogCutoff_le_kernel {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    ENNReal.ofReal (negativeLogCutoff δ r) ≤ negativeLogKernel r := by
  by_cases hr0 : r = 0
  · subst r
    rw [negativeLogKernel_zero]
    exact le_top
  · have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    rw [negativeLogKernel, if_neg hr0, negativeLogCutoff,
      ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
    exact ENNReal.ofReal_le_ofReal
      (neg_le_neg (Real.log_le_log hrp (le_max_left r δ)))

lemma negativeLogCutoffIntegral_le (f : UnitL2) {δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (negativeLogCutoffIntegral f δ) ≤ negativeLogIntegral f := by
  rw [ofReal_negativeLogCutoffIntegral f hδ]
  exact lintegral_mono (fun _ => negativeLogCutoff_le_kernel hδ (abs_nonneg _))

lemma negativeLogCutoffIntegral_tendsto (f : UnitL2) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      (negativeLogCutoffIntegral f (Real.exp (-(n : ℝ)))))
      atTop (𝓝 (negativeLogIntegral f)) := by
  have hm : Monotone (fun n : ℕ => ENNReal.ofReal
      (negativeLogCutoffIntegral f (Real.exp (-(n : ℝ))))) := by
    intro n m hnm
    change ENNReal.ofReal (negativeLogCutoffIntegral f (Real.exp (-(n : ℝ)))) ≤
      ENNReal.ofReal (negativeLogCutoffIntegral f (Real.exp (-(m : ℝ))))
    rw [ofReal_negativeLogCutoffIntegral f (Real.exp_pos _),
      ofReal_negativeLogCutoffIntegral f (Real.exp_pos _)]
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (negativeLogCutoff (Real.exp (-(n : ℝ))) |f z.1 - f z.2|) ≤
      ENNReal.ofReal (negativeLogCutoff (Real.exp (-(m : ℝ))) |f z.1 - f z.2|)
    rw [negativeLogCutoff_exp_eq_min n (abs_nonneg _),
      negativeLogCutoff_exp_eq_min m (abs_nonneg _)]
    exact min_le_min_left _ (by exact_mod_cast hnm)
  have hs : negativeLogIntegral f = ⨆ n : ℕ,
      ENNReal.ofReal (negativeLogCutoffIntegral f (Real.exp (-(n : ℝ)))) := by
    simp_rw [ofReal_negativeLogCutoffIntegral f (Real.exp_pos _)]
    exact negativeLogIntegral_eq_iSup_cutoffs f
  rw [hs]
  exact tendsto_atTop_iSup hm

lemma ereal_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (ENNReal.ofReal r : EReal) = (r : EReal) := by
  calc
    (ENNReal.ofReal r : EReal) = ((ENNReal.ofReal r).toReal : EReal) :=
      (EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top).symm
    _ = (r : EReal) := congrArg (fun x : ℝ => (x : EReal)) (ENNReal.toReal_ofReal hr)

lemma cutoff_affine_eq (L M : ℝ) (f p : UnitL2) (hM : 0 ≤ M) (δ : ℝ) :
    ((quadraticPart L f p - M * positiveLogIntegral f : ℝ) : EReal) +
      ((ENNReal.ofReal M * ENNReal.ofReal (negativeLogCutoffIntegral f δ) : ℝ≥0∞) : EReal) =
    ((quadraticPart L f p - M *
      (positiveLogIntegral f - negativeLogCutoffIntegral f δ) : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_mul hM,
    ereal_ofReal_of_nonneg (mul_nonneg hM (negativeLogCutoffIntegral_nonneg f δ)),
    ← EReal.coe_add]
  congr 1
  ring

lemma cutoff_affine_tendsto (L M : ℝ) (f p : UnitL2) (hM : 0 < M) :
    Tendsto (fun n : ℕ =>
      ((quadraticPart L f p - M *
        (positiveLogIntegral f - negativeLogCutoffIntegral f (Real.exp (-(n : ℝ)))) : ℝ) : EReal))
      atTop (𝓝 (limitFunctional L M f p)) := by
  have hM0 : ENNReal.ofReal M ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hM
  have hw : Tendsto (fun n : ℕ => ENNReal.ofReal M * ENNReal.ofReal
      (negativeLogCutoffIntegral f (Real.exp (-(n : ℝ)))))
      atTop (𝓝 (ENNReal.ofReal M * negativeLogIntegral f)) :=
    ENNReal.Tendsto.mul tendsto_const_nhds (Or.inl hM0)
      (negativeLogCutoffIntegral_tendsto f) (Or.inr ENNReal.ofReal_ne_top)
  have hwe := EReal.tendsto_coe_ennreal.mpr hw
  have hadd := (EReal.continuousAt_add
    (p := (((quadraticPart L f p - M * positiveLogIntegral f : ℝ) : EReal),
      ((ENNReal.ofReal M * negativeLogIntegral f : ℝ≥0∞) : EReal)))
    (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds hwe)
  simpa only [limitFunctional, Function.comp_def, cutoff_affine_eq L M f p hM.le] using hadd

/-- Monotone removal of the cutoff for the genuine collision-sensitive energy.
This is stated first with its positive-minus-negative scalar decomposition;
the literal truncated-log integral is identified separately. -/
theorem limitFunctional_eq_iSup_cutoff_parts (L M : ℝ) (f p : UnitL2) (hM : 0 < M) :
    limitFunctional L M f p = ⨆ (δ : ℝ) (_ : 0 < δ ∧ δ ≤ 1),
      ((quadraticPart L f p - M *
        (positiveLogIntegral f - negativeLogCutoffIntegral f δ) : ℝ) : EReal) := by
  apply le_antisymm
  · apply le_of_tendsto' (cutoff_affine_tendsto L M f p hM)
    intro n
    exact le_iSup_of_le (Real.exp (-(n : ℝ)))
      (le_iSup_of_le ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))⟩ le_rfl)
  · apply iSup_le
    intro δ
    apply iSup_le
    intro hδ
    rw [← cutoff_affine_eq L M f p hM.le δ]
    unfold limitFunctional
    exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (mul_le_mul_right (negativeLogCutoffIntegral_le f hδ.1) (ENNReal.ofReal M)))

lemma truncatedLog_pair_integrable (f : UnitL2) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Integrable (fun z : ℝ × ℝ => truncatedLog δ |f z.1 - f z.2|)
      (unitMeasure.prod unitMeasure) := by
  have hi := (positive_log_pair_integrable (Lp.memLp f)).sub
    (negativeLogCutoff_pair_integrable f hδ)
  apply hi.congr
  exact Eventually.of_forall (fun z =>
    (truncatedLog_eq_positive_sub_cutoff (abs_nonneg _) hδ hδ1).symm)

lemma integral_truncatedLog_eq_parts (f : UnitL2) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ z : ℝ × ℝ, truncatedLog δ |f z.1 - f z.2| ∂unitMeasure.prod unitMeasure) =
      positiveLogIntegral f - negativeLogCutoffIntegral f δ := by
  calc
    (∫ z : ℝ × ℝ, truncatedLog δ |f z.1 - f z.2| ∂unitMeasure.prod unitMeasure) =
        ∫ z : ℝ × ℝ, (max 0 (Real.log |f z.1 - f z.2|) -
          negativeLogCutoff δ |f z.1 - f z.2|) ∂unitMeasure.prod unitMeasure := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z =>
        truncatedLog_eq_positive_sub_cutoff (abs_nonneg _) hδ hδ1)
    _ = positiveLogIntegral f - negativeLogCutoffIntegral f δ :=
      integral_sub (positive_log_pair_integrable (Lp.memLp f))
        (negativeLogCutoff_pair_integrable f hδ)

/-- The actual cutoff-removal formula, before folding the already shared
truncatedPairLog abbreviation. All cutoffs in the full source interval occur. -/
theorem limitFunctional_eq_iSup_truncatedIntegral (L M : ℝ) (f p : UnitL2) (hM : 0 < M) :
    limitFunctional L M f p = ⨆ (δ : ℝ) (_ : 0 < δ ∧ δ ≤ 1),
      ((quadraticPart L f p - M *
        (∫ z : ℝ × ℝ, truncatedLog δ |f z.1 - f z.2|
          ∂unitMeasure.prod unitMeasure) : ℝ) : EReal) := by
  rw [limitFunctional_eq_iSup_cutoff_parts L M f p hM]
  apply iSup_congr
  intro δ
  apply iSup_congr
  intro hδ
  rw [integral_truncatedLog_eq_parts f hδ.1 hδ.2]

/-- In particular, a nontrivial flat source interval forces infinite energy. -/
theorem limitFunctional_eq_top_of_flat_interval (L M : ℝ) (f p : UnitL2)
    (hM : 0 < M) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (c : ℝ) (hflat : ∀ t ∈ Ioo a b, f t = c) : limitFunctional L M f p = ⊤ := by
  apply limitFunctional_eq_top_of_flat_set L M f p hM (Ioo a b) measurableSet_Ioo _ c hflat
  have hsub : Ioo a b ⊆ Ioc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ha.trans_lt ht.1, ht.2.le.trans hb⟩
  rw [unitMeasure, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr hsub, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- The flat-set obstruction is unchanged by null-set representatives. -/
theorem negativeLogIntegral_eq_top_of_ae_flat_set (f : UnitL2) (A : Set ℝ)
    (hA : MeasurableSet A) (hpos : 0 < unitMeasure A) (c : ℝ)
    (hflat : (f : ℝ → ℝ) =ᵐ[unitMeasure.restrict A] (fun _ => c)) :
    negativeLogIntegral f = ⊤ := by
  have hflat' : ∀ᵐ t ∂unitMeasure, t ∈ A → f t = c :=
    (ae_restrict_iff' hA).mp hflat
  have hfst : ∀ᵐ z : ℝ × ℝ ∂unitMeasure.prod unitMeasure, z.1 ∈ A → f z.1 = c :=
    Measure.quasiMeasurePreserving_fst.ae hflat'
  have hsnd : ∀ᵐ z : ℝ × ℝ ∂unitMeasure.prod unitMeasure, z.2 ∈ A → f z.2 = c :=
    Measure.quasiMeasurePreserving_snd.ae hflat'
  have hpair : (unitMeasure.prod unitMeasure) (A ×ˢ A) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hpos.ne' hpos.ne'
  have hint : (∫⁻ z : ℝ × ℝ, (A ×ˢ A).indicator (fun _ => (⊤ : ℝ≥0∞)) z
      ∂unitMeasure.prod unitMeasure) = ⊤ := by
    rw [lintegral_indicator_const (hA.prod hA), ENNReal.top_mul hpair]
  apply top_le_iff.mp
  rw [← hint]
  apply lintegral_mono_ae
  filter_upwards [hfst, hsnd] with z hzfst hzsnd
  by_cases hz : z ∈ A ×ˢ A
  · rw [Set.indicator_of_mem hz]
    change (⊤ : ℝ≥0∞) ≤ negativeLogKernel |f z.1 - f z.2|
    rw [hzfst hz.1, hzsnd hz.2, sub_self, abs_zero, negativeLogKernel_zero]
  · rw [Set.indicator_of_notMem hz]
    exact zero_le

theorem limitFunctional_eq_top_of_ae_flat_set (L M : ℝ) (f p : UnitL2)
    (hM : 0 < M) (A : Set ℝ) (hA : MeasurableSet A)
    (hpos : 0 < unitMeasure A) (c : ℝ)
    (hflat : (f : ℝ → ℝ) =ᵐ[unitMeasure.restrict A] (fun _ => c)) :
    limitFunctional L M f p = ⊤ := by
  rw [limitFunctional_eq_top_iff L M f p hM]
  exact negativeLogIntegral_eq_top_of_ae_flat_set f A hA hpos c hflat

end LiebLiniger.FixedPeriod.VariationalLimitCandidate
