import LiebLiniger.FixedPeriod.Spectral.SineIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Concrete S2-015 candidate, not compiled or accepted evidence. -/

open MeasureTheory Set Filter
open scoped Topology Interval

noncomputable section

namespace LLFPVariationCandidate

def dampedSineKernel (a b t : ℝ) : ℝ :=
  Real.exp (-a * t) * (Real.sin (b * t) / t)

def dampedSineIntegral (a b : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), dampedSineKernel a b t

lemma abs_scaled_sine_kernel_le (b : ℝ) {t : ℝ} (ht : 0 < t) :
    |Real.sin (b * t) / t| ≤ |b| := by
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  simpa only [abs_mul, abs_of_pos ht] using
    (Real.abs_sin_le_abs (x := b * t))

lemma dampedSineKernel_integrable {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (dampedSineKernel a b) (Ioi (0 : ℝ)) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hc : ContinuousOn (dampedSineKernel a b) (Ioi (0 : ℝ)) := by
    unfold dampedSineKernel
    exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a * t))).continuousOn.mul
      ((by fun_prop : Continuous (fun t : ℝ => Real.sin (b * t))).continuousOn.div
        continuousOn_id (fun t ht => ne_of_gt ht))
  refine (hi.mul_const |b|).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [dampedSineKernel, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_scaled_sine_kernel_le b ht) (Real.exp_pos _).le

lemma dampedCosine_integral {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * Real.cos (b * t)) =
      a / (a ^ 2 + b ^ 2) := by
  let z : ℂ := -(a : ℂ) + (b : ℂ) * Complex.I
  have hz : z.re < 0 := by
    dsimp [z]
    simpa only [Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero] using neg_neg_of_pos ha
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have he := congrArg Complex.re (integral_exp_mul_complex_Ioi hz 0)
  have hri : (∫ t in Ioi (0 : ℝ), (Complex.exp (z * t)).re) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (z * t)).re := by
    simpa only [RCLike.re_eq_complex_re] using! integral_re hi
  rw [← hri] at he
  have hfun : (fun t : ℝ => (Complex.exp (z * t)).re) =
      (fun t : ℝ => Real.exp (-a * t) * Real.cos (b * t)) := by
    funext t
    simp only [Complex.exp_re, z, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one, neg_zero]
  change (∫ t in Ioi (0 : ℝ), (Complex.exp (z * t)).re) = _ at he
  rw [hfun] at he
  calc
    (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * Real.cos (b * t))
        = (-Complex.exp (z * 0) / z).re := he
    _ = a / (a ^ 2 + b ^ 2) := by
      simp only [mul_zero, Complex.exp_zero, Complex.div_re, Complex.normSq_apply,
        z, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, mul_zero, zero_mul, sub_zero,
        add_zero, zero_add, mul_one, neg_zero, zero_div]
      congr 1 <;> ring

lemma hasDerivAt_dampedSineIntegral {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (dampedSineIntegral a) (a / (a ^ 2 + b ^ 2)) b := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0
  have hd : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ (univ : Set ℝ),
      HasDerivAt (fun b : ℝ => dampedSineKernel a b t)
        (Real.exp (-a * t) * Real.cos (x * t)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro x _
    have ht0 : t ≠ 0 := ne_of_gt ht
    have hs := ((Real.hasDerivAt_sin (x * t)).comp x
      (hasDerivAt_mul_const t)).div_const t
    have hh := hs.const_mul (Real.exp (-a * t))
    simpa only [Function.comp_apply, dampedSineKernel, mul_div_cancel_right₀ _ ht0]
      using hh
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := univ)
    (F := fun b t : ℝ => dampedSineKernel a b t)
    (F' := fun b t : ℝ => Real.exp (-a * t) * Real.cos (b * t))
    (bound := fun t : ℝ => Real.exp (-a * t))
    (x₀ := b) (by simp)
    (Eventually.of_forall fun x => (dampedSineKernel_integrable ha x).aestronglyMeasurable)
    (dampedSineKernel_integrable ha b)
    (by fun_prop)
    (Eventually.of_forall fun t => by
      intro x _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
    hi hd
  simpa only [dampedSineIntegral, dampedCosine_integral ha b] using! h.2

theorem dampedSineIntegral_eq_arctan {a : ℝ} (ha : 0 < a) (b : ℝ) :
    dampedSineIntegral a b = Real.arctan (b / a) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hA : ∀ x : ℝ, HasDerivAt (fun b : ℝ => Real.arctan (b / a))
      (a / (a ^ 2 + x ^ 2)) x := by
    intro x
    have hden : a ^ 2 + x ^ 2 ≠ 0 := ne_of_gt
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha0) (sq_nonneg x))
    have hd := (Real.hasDerivAt_arctan (x / a)).comp x
      ((hasDerivAt_id x).div_const a)
    convert hd using 1
    · funext y
      rfl
    · field_simp [ha0, hden]
  have heq := isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun x _ => (hasDerivAt_dampedSineIntegral ha x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hA x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [(hasDerivAt_dampedSineIntegral ha x).deriv, (hA x).deriv])
    (x := (0 : ℝ)) (by simp)
    (by simp [dampedSineIntegral, dampedSineKernel])
  exact heq (by simp)

lemma weighted_sine_bound {w w' : ℝ → ℝ} {A B : ℝ} (hAB : A ≤ B)
    (hw : ∀ t ∈ uIcc A B, HasDerivAt w (w' t) t)
    (hw'i : IntervalIntegrable w' volume A B)
    (hwA : 0 ≤ w A) (hwB : 0 ≤ w B)
    (hwn : ∀ t ∈ Icc A B, w' t ≤ 0) :
    |∫ t in A..B, w t * Real.sin t| ≤ 2 * w A := by
  have hs : ∀ t ∈ uIcc A B,
      HasDerivAt (fun x : ℝ => -Real.cos x) (Real.sin t) t := by
    intro t _
    simpa only [Pi.neg_apply, neg_neg] using! (Real.hasDerivAt_cos t).neg
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hs hw'i
    (Real.continuous_sin.intervalIntegrable A B)
  have hwneg : IntervalIntegrable (fun t => -w' t) volume A B := by
    simpa only [Pi.neg_apply] using! hw'i.neg
  have hrem : |∫ t in A..B, w' t * (-Real.cos t)| ≤ w A - w B := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hAB
      (f := fun t => w' t * (-Real.cos t)) (g := fun t => -w' t)
      (Eventually.of_forall fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonpos (hwn t ⟨ht.1.le, ht.2⟩)]
        exact mul_le_of_le_one_right (neg_nonneg.mpr (hwn t ⟨ht.1.le, ht.2⟩))
          (Real.abs_cos_le_one t)) hwneg
    rw [intervalIntegral.integral_neg] at hb
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hw hw'i] at hb
    simpa only [Real.norm_eq_abs, neg_sub] using hb
  have hA : |w A * (-Real.cos A)| ≤ w A := by
    rw [abs_mul, abs_of_nonneg hwA, abs_neg]
    exact mul_le_of_le_one_right hwA (Real.abs_cos_le_one A)
  have hB : |w B * (-Real.cos B)| ≤ w B := by
    rw [abs_mul, abs_of_nonneg hwB, abs_neg]
    exact mul_le_of_le_one_right hwB (Real.abs_cos_le_one B)
  rw [hp]
  have hh := (abs_sub (w B * (-Real.cos B) - w A * (-Real.cos A))
    (∫ t in A..B, w' t * (-Real.cos t))).trans
      (add_le_add (abs_sub _ _) le_rfl)
  linarith only [hh, hA, hB, hrem]

lemma damped_sine_finite_tail_bound {s A B : ℝ} (hs : 0 ≤ s)
    (hA : 0 < A) (hAB : A ≤ B) :
    |∫ t in A..B, dampedSineKernel s 1 t| ≤ 2 / A := by
  let w : ℝ → ℝ := fun t => Real.exp (-s * t) / t
  let w' : ℝ → ℝ := fun t => -(Real.exp (-s * t) * (s * t + 1)) / t ^ 2
  have hw : ∀ t ∈ uIcc A B, HasDerivAt w (w' t) t := by
    intro t ht
    rw [uIcc_of_le hAB] at ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hA ht.1)
    have he := (Real.hasDerivAt_exp (-s * t)).comp t (hasDerivAt_const_mul (-s))
    convert he.div (hasDerivAt_id t) ht0 using 1
    · ext x
      simp only [w, Pi.div_apply, Function.comp_apply, id_eq]
    · dsimp [w']
      field_simp [ht0]
      <;> ring
  have hwc : ContinuousOn w' (uIcc A B) := by
    rw [uIcc_of_le hAB]
    exact (by fun_prop : Continuous (fun t : ℝ => -(Real.exp (-s * t) * (s * t + 1)))).continuousOn.div
      (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hA ht.1)))
  have hwp (t : ℝ) (ht : 0 < t) : 0 ≤ w t :=
    div_nonneg (Real.exp_pos _).le ht.le
  have hwn : ∀ t ∈ Icc A B, w' t ≤ 0 := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hA ht.1
    dsimp [w']
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (by positivity))) (sq_nonneg t)
  have hb := weighted_sine_bound hAB hw hwc.intervalIntegrable
    (hwp A hA) (hwp B (lt_of_lt_of_le hA hAB)) hwn
  have hwa : w A ≤ 1 / A := by
    apply div_le_div_of_nonneg_right ?_ hA.le
    apply Real.exp_le_one_iff.mpr
    simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hs hA.le)
  have heq : (fun t => dampedSineKernel s 1 t) = (fun t => w t * Real.sin t) := by
    funext t
    dsimp [dampedSineKernel, w]
    ring
  rw [heq]
  calc
    |∫ t in A..B, w t * Real.sin t| ≤ 2 * w A := hb
    _ ≤ 2 * (1 / A) := mul_le_mul_of_nonneg_left hwa (by norm_num)
    _ = 2 / A := by ring

lemma damped_sine_tail_bound {s A : ℝ} (hs : 0 < s) (hA : 0 < A) :
    |∫ t in Ioi A, dampedSineKernel s 1 t| ≤ 2 / A := by
  have hi : IntegrableOn (dampedSineKernel s 1) (Ioi A) :=
    (dampedSineKernel_integrable hs 1).mono_set (Ioi_subset_Ioi hA.le)
  have hl := (intervalIntegral_tendsto_integral_Ioi A hi tendsto_id).abs
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop A] with B hAB
  exact damped_sine_finite_tail_bound hs.le hA hAB

lemma sine_improper_approximation {l A : ℝ} (hA : 0 < A)
    (hl : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, Real.sin t / t) atTop (𝓝 l)) :
    |l - ∫ t in (0 : ℝ)..A, Real.sin t / t| ≤ 2 / A := by
  apply le_of_tendsto (hl.sub_const (∫ t in (0 : ℝ)..A, Real.sin t / t)).abs
  filter_upwards [eventually_ge_atTop A] with B hAB
  have he := intervalIntegral.integral_add_adjacent_intervals
    (sine_kernel_intervalIntegrable 0 A) (sine_kernel_intervalIntegrable A B)
  have hsub : (∫ t in (0 : ℝ)..B, Real.sin t / t) -
      (∫ t in (0 : ℝ)..A, Real.sin t / t) = ∫ t in A..B, Real.sin t / t := by
    linarith only [he]
  rw [hsub]
  exact sine_integral_tail_bound hA hAB

lemma damped_sine_compact_tendsto {A : ℝ} (hA : 0 < A) :
    Tendsto (fun s : ℝ => ∫ t in (0 : ℝ)..A, dampedSineKernel s 1 t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..A, Real.sin t / t)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun s => by
      have hm : Measurable (dampedSineKernel s 1) := by unfold dampedSineKernel; fun_prop
      exact hm.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Eventually.of_forall fun t ht => by
      rw [uIoc_of_le hA.le] at ht
      have hst : 0 ≤ s * t := mul_nonneg hs.le ht.1.le
      rw [dampedSineKernel, one_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-s * t) * |Real.sin t / t|
            ≤ 1 * 1 := mul_le_mul (Real.exp_le_one_iff.mpr (by linarith only [hst]))
              (abs_sine_kernel_le_one t) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ => by
      have hh : Tendsto (fun s : ℝ => Real.exp (-s * t) * (Real.sin t / t))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-0 * t) * (Real.sin t / t))) :=
        (by fun_prop : Continuous (fun s : ℝ => Real.exp (-s * t) * (Real.sin t / t))).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      simpa only [dampedSineKernel, one_mul, neg_zero, zero_mul, Real.exp_zero, one_mul] using hh

lemma damped_sine_tendsto_half_pi :
    Tendsto (fun s : ℝ => dampedSineIntegral s 1) (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi / 2)) := by
  have hinv : Tendsto (fun s : ℝ => 1 / s) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero :
      Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] (0 : ℝ)) atTop)
  have hh := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hinv
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (dampedSineIntegral_eq_arctan hs 1).symm

theorem sine_integral_half_pi :
    Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, Real.sin t / t) atTop (𝓝 (Real.pi / 2)) := by
  obtain ⟨l, hl⟩ := sine_integral_improper_exists 0
  have hbound : ∀ A : ℝ, 0 < A → |Real.pi / 2 - l| ≤ 4 / A := by
    intro A hA
    have h0 := sine_improper_approximation hA hl
    have hc := damped_sine_compact_tendsto hA
    have hlhs := (damped_sine_tendsto_half_pi.sub_const l).abs
    have hrhs : Tendsto (fun s : ℝ => 4 / A +
        |(∫ t in (0 : ℝ)..A, dampedSineKernel s 1 t) -
          (∫ t in (0 : ℝ)..A, Real.sin t / t)|)
        (𝓝[>] (0 : ℝ)) (𝓝 (4 / A)) := by
      simpa only [sub_self, abs_zero, add_zero] using
        tendsto_const_nhds.add (hc.sub_const (∫ t in (0 : ℝ)..A, Real.sin t / t)).abs
    apply le_of_tendsto_of_tendsto hlhs hrhs
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := damped_sine_tail_bound hs hA
    have he := intervalIntegral.integral_Ioi_sub_Ioi (dampedSineKernel_integrable hs 1) hA.le
    change dampedSineIntegral s 1 - (∫ t in Ioi A, dampedSineKernel s 1 t) =
      (∫ t in (0 : ℝ)..A, dampedSineKernel s 1 t) at he
    have hsum : dampedSineIntegral s 1 - l =
        (∫ t in Ioi A, dampedSineKernel s 1 t) +
        ((∫ t in (0 : ℝ)..A, dampedSineKernel s 1 t) -
          (∫ t in (0 : ℝ)..A, Real.sin t / t)) +
        ((∫ t in (0 : ℝ)..A, Real.sin t / t) - l) := by
      linarith only [he]
    rw [hsum]
    have hh := (abs_add_le
      ((∫ t in Ioi A, dampedSineKernel s 1 t) +
        ((∫ t in (0 : ℝ)..A, dampedSineKernel s 1 t) -
          (∫ t in (0 : ℝ)..A, Real.sin t / t)))
      ((∫ t in (0 : ℝ)..A, Real.sin t / t) - l)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_sub_comm] at h0
    exact hh.trans ((add_le_add (add_le_add h1 le_rfl) h0).trans_eq (by ring))
  have hz : Tendsto (fun A : ℝ => 4 / A) atTop (𝓝 0) := tendsto_id.const_div_atTop 4
  have he : |Real.pi / 2 - l| ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    exact hbound A hA
  have heq : Real.pi / 2 = l := sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm he (abs_nonneg _)))
  rwa [heq]

end LLFPVariationCandidate
