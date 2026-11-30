import NlsGge.Signed.Retained.PeriodicNlsFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Classical uniqueness for the smooth periodic cubic NLS. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace NlsGge.Signed.Periodic.NlsFlow

/-- Differentiation under a compact spatial integral, with a continuous derivative. -/
theorem hasDerivAt_spatial_integral {F D : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t) (a b t : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, F s x) (∫ x in a..b, D t x) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc :
    IsCompact (Set.Icc (t - 1) (t + 1) ×ˢ Set.uIcc a b)).exists_bound_of_continuousOn
      hD.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.Ioo (t - 1) (t + 1)) (bound := fun _ => M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun x hx s hs => hM (s, x) ⟨⟨hs.1.le, hs.2.le⟩,
      Set.uIoc_subset_uIcc hx⟩) intervalIntegrable_const
    (Eventually.of_forall fun x _ s _ => hd s x)).2

/-- The cubic nonlinearity is Lipschitz on each bounded complex disk. -/
theorem cubic_norm_sub_le (a b : ℂ) (M : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖(‖a‖ ^ 2 : ℂ) * a - (‖b‖ ^ 2 : ℂ) * b‖ ≤ 3 * M ^ 2 * ‖a - b‖ := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  have he : (‖a‖ ^ 2 : ℂ) * a - (‖b‖ ^ 2 : ℂ) * b =
      (‖a‖ ^ 2 : ℂ) * (a - b) + ((‖a‖ ^ 2 : ℂ) - (‖b‖ ^ 2 : ℂ)) * b := by ring
  have hn : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (2 * M) * ‖a - b‖ := by
    calc |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
           rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
           ring
         _ ≤ ‖a - b‖ * (2 * M) := mul_le_mul (abs_norm_sub_norm_le a b)
           (by linarith) (by positivity) (norm_nonneg _)
         _ = _ := by ring
  rw [he]
  calc
    _ ≤ ‖(‖a‖ ^ 2 : ℂ) * (a - b)‖ + ‖((‖a‖ ^ 2 : ℂ) - (‖b‖ ^ 2 : ℂ)) * b‖ := norm_add_le _ _
    _ = ‖a‖ ^ 2 * ‖a - b‖ + |‖a‖ ^ 2 - ‖b‖ ^ 2| * ‖b‖ := by
      simp only [norm_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖a‖)]
    _ ≤ M ^ 2 * ‖a - b‖ + ((2 * M) * ‖a - b‖) * M :=
      add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2) (norm_nonneg _))
        (mul_le_mul hn hb (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The Schrödinger term contributes zero to the periodic L² energy derivative. -/
theorem periodic_linear_energy_zero (L : ℝ) {w wx wxx : ℝ → ℂ}
    (hw : Continuous w) (hx : Continuous wx) (hxx : Continuous wxx)
    (hwp : w L = w 0) (hxp : wx L = wx 0)
    (hd : ∀ x, HasDerivAt w (wx x) x) (hdd : ∀ x, HasDerivAt wx (wxx x) x) :
    (∫ x in (0 : ℝ)..L, 2 * (conj (w x) * (Complex.I * wxx x)).re) = 0 := by
  have hi : (∫ x in (0 : ℝ)..L, conj (w x) * wxx x) =
      -(∫ x in (0 : ℝ)..L, conj (wx x) * wx x) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => conj (w x)) (v := wx)
      (u' := fun x => conj (wx x)) (v' := wxx)
      (fun x _ => (hd x).star) (fun x _ => hdd x)
      (hx.star.intervalIntegrable 0 L) (hxx.intervalIntegrable 0 L)]
    rw [hwp, hxp, sub_self, zero_sub]
  have hci : IntervalIntegrable (fun x => conj (w x) * wxx x) volume 0 L :=
    (hw.star.mul hxx).intervalIntegrable 0 L
  have hz : (∫ x in (0 : ℝ)..L, conj (wx x) * wx x).im = 0 := by
    have hix : IntervalIntegrable (fun x => conj (wx x) * wx x) volume 0 L :=
      (hx.star.mul hx).intervalIntegrable 0 L
    have him : (∫ x in (0 : ℝ)..L, (conj (wx x) * wx x).im) =
        (∫ x in (0 : ℝ)..L, conj (wx x) * wx x).im := by
      simpa only [Complex.imCLM_apply] using Complex.imCLM.intervalIntegral_comp_comm hix
    rw [← him]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, neg_mul,
      mul_comm (wx _).im (wx _).re, add_neg_cancel, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_const_mul]
  have he : (fun x => (conj (w x) * (Complex.I * wxx x)).re) =
      fun x => -(conj (w x) * wxx x).im := by
    funext x
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub]
    ring
  rw [he, intervalIntegral.integral_neg]
  have him : (∫ x in (0 : ℝ)..L, (conj (w x) * wxx x).im) =
      (∫ x in (0 : ℝ)..L, conj (w x) * wxx x).im :=
    by simpa only [Complex.imCLM_apply] using Complex.imCLM.intervalIntegral_comp_comm hci
  rw [him, hi, Complex.neg_im, hz]
  ring

/-- Energy identity for the difference of two smooth periodic classical solutions. -/
theorem smooth_difference_energy_deriv (L : ℝ) (A B : ℝ → SmoothPeriodic L)
    (hA : Continuous (fun q : ℝ × ℝ => (A q.1).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => deriv (A q.1).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (A q.1).val.toFun q.2))
    (hB : Continuous (fun q : ℝ × ℝ => (B q.1).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => deriv (B q.1).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (B q.1).val.toFun q.2))
    (htA : ∀ t x, HasDerivAt (fun s => (A s).val.toFun x)
      (-Complex.I * (-iteratedDeriv 2 (A t).val.toFun x +
        2 * ((‖(A t).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (A t).val.toFun x)) t)
    (htB : ∀ t x, HasDerivAt (fun s => (B s).val.toFun x)
      (-Complex.I * (-iteratedDeriv 2 (B t).val.toFun x +
        2 * ((‖(B t).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (B t).val.toFun x)) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, ‖(A s).val.toFun x - (B s).val.toFun x‖ ^ 2)
      (∫ x in (0 : ℝ)..L, 2 * (conj ((A t).val.toFun x - (B t).val.toFun x) *
        (-2 * Complex.I * (((‖(A t).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (A t).val.toFun x -
          ((‖(B t).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (B t).val.toFun x))).re) t := by
  let w : ℝ → ℝ → ℂ := fun s x => (A s).val.toFun x - (B s).val.toFun x
  let wx : ℝ → ℝ → ℂ := fun s x => deriv (A s).val.toFun x - deriv (B s).val.toFun x
  let wxx : ℝ → ℝ → ℂ := fun s x => iteratedDeriv 2 (A s).val.toFun x - iteratedDeriv 2 (B s).val.toFun x
  let R : ℝ → ℝ → ℂ := fun s x => -2 * Complex.I *
    (((‖(A s).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (A s).val.toFun x -
     ((‖(B s).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (B s).val.toFun x)
  have hc : Continuous (Function.uncurry w) := hA.1.sub hB.1
  have hcx : Continuous (Function.uncurry wx) := hA.2.1.sub hB.2.1
  have hcxx : Continuous (Function.uncurry wxx) := hA.2.2.sub hB.2.2
  have hR : Continuous (Function.uncurry R) := by
    unfold R Function.uncurry
    exact continuous_const.mul ((Complex.continuous_ofReal.comp (hA.1.norm.pow 2)).mul hA.1 |>.sub
      ((Complex.continuous_ofReal.comp (hB.1.norm.pow 2)).mul hB.1))
  have hd : ∀ s x, HasDerivAt (fun r => w r x) (Complex.I * wxx s x + R s x) s := by
    intro s x
    convert (htA s x).sub (htB s x) using 1
    dsimp [w, wxx, R]
    ring
  have hnorm : ∀ s x, HasDerivAt (fun r => ‖w r x‖ ^ 2)
      (2 * (conj (w s x) * (Complex.I * wxx s x + R s x)).re) s := by
    intro s x
    simpa only [real_inner_eq_re_inner (𝕜 := ℂ), RCLike.inner_apply', RCLike.re_eq_complex_re]
      using (hd s x).norm_sq
  have hD : Continuous (fun q : ℝ × ℝ =>
      2 * (conj (w q.1 q.2) * (Complex.I * wxx q.1 q.2 + R q.1 q.2)).re) :=
    continuous_const.mul (Complex.continuous_re.comp (hc.star.mul (continuous_const.mul hcxx |>.add hR)))
  have he := hasDerivAt_spatial_integral (F := fun s x => ‖w s x‖ ^ 2)
    (D := fun s x => 2 * (conj (w s x) * (Complex.I * wxx s x + R s x)).re)
    (by
      convert hc.norm.mul hc.norm using 1
      funext q
      exact pow_two _) hD hnorm 0 L t
  have hdx (s x : ℝ) : HasDerivAt (w s) (wx s x) x :=
    ((smoothPeriodic_contDiff L (A s)).differentiable (by simp)).differentiableAt.hasDerivAt.sub
      (((smoothPeriodic_contDiff L (B s)).differentiable (by simp)).differentiableAt.hasDerivAt)
  have hdxx (s x : ℝ) : HasDerivAt (wx s) (wxx s x) x := by
    have h (v : SmoothPeriodic L) : HasDerivAt (deriv v.val.toFun)
        (iteratedDeriv 2 v.val.toFun x) x := by
      rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      have hv : ContDiff ℝ 2 v.val.toFun := (smoothPeriodic_contDiff L v).of_le (by simp)
      exact hv.differentiable_deriv_two.differentiableAt.hasDerivAt
    exact (h (A s)).sub (h (B s))
  have hper (v : SmoothPeriodic L) : deriv v.val.toFun L = deriv v.val.toFun 0 := by
    have hp : (fun x => v.val.toFun (x + L)) = v.val.toFun := funext v.property
    have h := congrArg (fun f : ℝ → ℂ => deriv f 0) hp
    simpa only [deriv_comp_add_const, zero_add] using h
  have hzero := periodic_linear_energy_zero L
    (hc.comp (continuous_const.prodMk continuous_id))
    (hcx.comp (continuous_const.prodMk continuous_id))
    (hcxx.comp (continuous_const.prodMk continuous_id))
    (by dsimp [w]; rw [show (A t).val.toFun L = (A t).val.toFun 0 by simpa using (A t).property 0,
      show (B t).val.toFun L = (B t).val.toFun 0 by simpa using (B t).property 0])
    (by dsimp [wx]; rw [hper, hper]) (hdx t) (hdxx t)
  have hi1 : IntervalIntegrable (fun x => 2 * (conj (w t x) * (Complex.I * wxx t x)).re) volume 0 L := by
    exact (continuous_const.mul (Complex.continuous_re.comp
      ((hc.comp (continuous_const.prodMk continuous_id)).star.mul
        (continuous_const.mul (hcxx.comp (continuous_const.prodMk continuous_id)))))).intervalIntegrable 0 L
  have hi2 : IntervalIntegrable (fun x => 2 * (conj (w t x) * R t x).re) volume 0 L := by
    exact (continuous_const.mul (Complex.continuous_re.comp
      ((hc.comp (continuous_const.prodMk continuous_id)).star.mul
        (hR.comp (continuous_const.prodMk continuous_id))))).intervalIntegrable 0 L
  apply he.congr_deriv
  change (∫ x in (0 : ℝ)..L, 2 * (conj (w t x) * (Complex.I * wxx t x + R t x)).re) =
    ∫ x in (0 : ℝ)..L, 2 * (conj (w t x) * R t x).re
  simp_rw [mul_add, Complex.add_re, mul_add]
  rw [intervalIntegral.integral_add hi1 hi2]
  rw [show (∫ x in (0 : ℝ)..L, 2 * (conj (w t x) * (Complex.I * wxx t x)).re) = 0 from hzero, zero_add]

/-- Pointwise estimate for the nonlinear part of the difference energy. -/
theorem cubic_energy_bound (a b : ℂ) (M : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖2 * (conj (a - b) * (-2 * Complex.I *
      (((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b))).re‖ ≤
      12 * M ^ 2 * ‖a - b‖ ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg a).trans ha
  calc
    _ = 2 * |(conj (a - b) * (-2 * Complex.I *
          (((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b))).re| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * ‖conj (a - b) * (-2 * Complex.I *
          (((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b))‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ = 4 * ‖a - b‖ * ‖((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b‖ := by
      simp only [norm_mul, Complex.norm_conj, norm_neg, Complex.norm_I, mul_one]
      norm_num
      ring
    _ ≤ 4 * ‖a - b‖ * (3 * M ^ 2 * ‖a - b‖) :=
      mul_le_mul_of_nonneg_left (by simpa only [Complex.ofReal_pow] using cubic_norm_sub_le a b M ha hb) (by positivity)
    _ = _ := by ring

/-- Classical uniqueness uses precisely joint continuity through two spatial derivatives
and the pointwise cubic PDE, for arbitrary positive period and both signs of time. -/
theorem smooth_classical_unique (L : ℝ) (hL : 0 < L) (A B : ℝ → SmoothPeriodic L)
    (hA : Continuous (fun q : ℝ × ℝ => (A q.1).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => deriv (A q.1).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (A q.1).val.toFun q.2))
    (hB : Continuous (fun q : ℝ × ℝ => (B q.1).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => deriv (B q.1).val.toFun q.2) ∧
      Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (B q.1).val.toFun q.2))
    (htA : ∀ t x, HasDerivAt (fun s => (A s).val.toFun x)
      (-Complex.I * (-iteratedDeriv 2 (A t).val.toFun x +
        2 * ((‖(A t).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (A t).val.toFun x)) t)
    (htB : ∀ t x, HasDerivAt (fun s => (B s).val.toFun x)
      (-Complex.I * (-iteratedDeriv 2 (B t).val.toFun x +
        2 * ((‖(B t).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (B t).val.toFun x)) t) (h0 : A 0 = B 0) : A = B := by
  let w : ℝ → ℝ → ℂ := fun s x => (A s).val.toFun x - (B s).val.toFun x
  let E : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..L, ‖w s x‖ ^ 2
  let D : ℝ → ℝ := fun s => ∫ x in (0 : ℝ)..L, 2 * (conj (w s x) *
    (-2 * Complex.I * (((‖(A s).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (A s).val.toFun x -
      ((‖(B s).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (B s).val.toFun x))).re
  have hc : Continuous (Function.uncurry w) := hA.1.sub hB.1
  have he (s : ℝ) : HasDerivAt E (D s) s :=
    smooth_difference_energy_deriv L A B hA hB htA htB s
  have hE0 : E 0 = 0 := by
    dsimp [E, w]
    simp only [h0, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), intervalIntegral.integral_zero]
  have hEn (s : ℝ) : 0 ≤ E s :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have hEt (t : ℝ) : E t = 0 := by
    obtain ⟨MA, hMA⟩ := (isCompact_uIcc.prod isCompact_Icc :
      IsCompact (Set.uIcc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) L)).exists_bound_of_continuousOn hA.1.continuousOn
    obtain ⟨MB, hMB⟩ := (isCompact_uIcc.prod isCompact_Icc :
      IsCompact (Set.uIcc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) L)).exists_bound_of_continuousOn hB.1.continuousOn
    let M := max MA MB
    have hbound (r : ℝ) (hr : r ∈ Set.Ico (0 : ℝ) 1) : ‖D (t * r)‖ ≤ 12 * M ^ 2 * E (t * r) := by
      have htr : t * r ∈ Set.uIcc (0 : ℝ) t := by
        rcases le_total 0 t with ht | ht
        · rw [Set.uIcc_of_le ht]
          constructor
          · exact mul_nonneg ht hr.1
          · nlinarith [mul_nonneg ht (sub_nonneg.mpr hr.2.le)]
        · rw [Set.uIcc_of_ge ht]
          constructor
          · nlinarith [mul_nonpos_of_nonpos_of_nonneg ht (sub_nonneg.mpr hr.2.le)]
          · exact mul_nonpos_of_nonpos_of_nonneg ht hr.1
      have hwc : Continuous (w (t * r)) := hc.comp (continuous_const.prodMk continuous_id)
      have hi : IntervalIntegrable (fun x => 12 * M ^ 2 * ‖w (t * r) x‖ ^ 2) volume 0 L := by
        exact (continuous_const.mul (hwc.norm.pow 2)).intervalIntegrable 0 L
      calc
        ‖D (t * r)‖ ≤ ∫ x in (0 : ℝ)..L, 12 * M ^ 2 * ‖w (t * r) x‖ ^ 2 := by
          apply intervalIntegral.norm_integral_le_of_norm_le hL.le _ hi
          exact Eventually.of_forall fun x hx => cubic_energy_bound _ _ M
            ((hMA (t * r, x) ⟨htr, ⟨hx.1.le, hx.2⟩⟩).trans (le_max_left _ _))
            ((hMB (t * r, x) ⟨htr, ⟨hx.1.le, hx.2⟩⟩).trans (le_max_right _ _))
        _ = 12 * M ^ 2 * E (t * r) := intervalIntegral.integral_const_mul _ _
    have hder (r : ℝ) : HasDerivAt (fun r => E (t * r)) (t * D (t * r)) r := by
      simpa only [Function.comp_def, mul_one, mul_comm] using
        (he (t * r)).comp r ((hasDerivAt_id r).const_mul t)
    have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (K := |t| * (12 * M ^ 2)) (a := 0) (b := 1)
      (f := fun r => E (t * r)) (f' := fun r => t * D (t * r))
      ((continuous_iff_continuousAt.mpr fun r => (hder r).continuousAt).continuousOn)
      (fun r _ => (hder r).hasDerivWithinAt)
      (by simpa only [mul_zero] using hE0)
      (fun r hr => by
        rw [norm_mul, Real.norm_eq_abs t, Real.norm_of_nonneg (hEn (t * r))]
        calc |t| * ‖D (t * r)‖ ≤ |t| * (12 * M ^ 2 * E (t * r)) :=
               mul_le_mul_of_nonneg_left (hbound r hr) (abs_nonneg _)
             _ = _ := by ring)
    simpa only [mul_one] using hz 1 ⟨zero_le_one, le_rfl⟩
  funext t
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  let y := toIcoMod hL 0 x
  have hy : y ∈ Set.Icc (0 : ℝ) L := ⟨(toIcoMod_mem_Ico' hL x).1, (toIcoMod_mem_Ico' hL x).2.le⟩
  have hzero : w t y = 0 := by
    by_contra hn
    have hpos : 0 < ‖w t y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
    have hw2 : Continuous (fun z => ‖w t z‖ ^ 2) := by
      convert (hc.comp (continuous_const.prodMk continuous_id)).norm.mul
        (hc.comp (continuous_const.prodMk continuous_id)).norm using 1
      funext z
      exact pow_two _
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
      continuous_const.continuousOn hw2.continuousOn
      (fun z _ => sq_nonneg (‖w t z‖)) ⟨y, hy, hpos⟩
    have : 0 < E t := by simpa only [intervalIntegral.integral_zero] using hlt
    rw [hEt] at this
    exact lt_irrefl _ this
  have hpA : (A t).val.toFun y = (A t).val.toFun x := by
    exact ((A t).property : Function.Periodic (A t).val.toFun L).sub_zsmul_eq (toIcoDiv hL 0 x)
  have hpB : (B t).val.toFun y = (B t).val.toFun x := by
    exact ((B t).property : Function.Periodic (B t).val.toFun L).sub_zsmul_eq (toIcoDiv hL 0 x)
  exact hpA.symm.trans ((sub_eq_zero.mp hzero).trans hpB)

/-- The classical characterization in the approved FP-08 statement identifies
its arbitrary solution map with the constructed physical-period flow. -/
theorem classical_flow_eq_physicalFlow (L : ℝ) (hL : 0 < L) :
    ∀ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) →
      (∀ u : SmoothPeriodic L,
        Continuous (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => deriv (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (S q.1 u).val.toFun q.2)) →
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) →
      S = physicalFlow L hL := by
  intro S hS0 hSreg hSpde
  funext t u
  have heq := smooth_classical_unique L hL (fun s => S s u)
    (fun s => physicalFlow L hL s u) (hSreg u)
    ⟨(physicalFlow_classical L hL u).1.1,
      (physicalFlow_classical L hL u).1.2.1,
      (physicalFlow_classical L hL u).1.2.2.1⟩
    (hSpde u) (physicalFlow_classical L hL u).2
    ((hS0 u).trans (physicalFlow_zero L hL u).symm)
  exact congrFun heq t

end NlsGge.Signed.Periodic.NlsFlow
