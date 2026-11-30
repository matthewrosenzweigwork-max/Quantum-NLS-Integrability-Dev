import NlsGge.InfiniteVolume.Nls.Difference.FixedTime

set_option autoImplicit false

/-!
# NS-19, part D(i)–(iii): integral bounds for the three flux terms

Source: `proof:NS-19`, display `(D01-flux)` and the following paragraph.  Generic forms of:
(i) the `a'`-flux is at most `(2/R)‖f‖₂‖f_x‖₂` (Cauchy–Schwarz, `|a'/a| ≤ (2R)⁻¹`);
(ii) the `χ'`-flux is controlled pointwise by `|u|²+|v|²+|u_x|²+|v_x|²` on the support of `χ_R'`;
(iii) the retained conjugate cubic term is at most `4 Λ y` where `|u||v| ≤ Λ` on the window.
-/

namespace NlsGge.InfiniteVolume.Nls.Difference

open MeasureTheory Set NlsGge.InfiniteVolume.Nls
open scoped ContDiff

theorem term_one_bound {F : ℝ → ℂ} {a : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hlog : ∀ x, |deriv a x / a x| ≤ (2 * R)⁻¹) (hF : MemLp F 2 volume)
    (hF' : MemLp (deriv F) 2 volume) (hint : Integrable (fun x => ‖F x‖ * ‖deriv F x‖)) :
    ∫ x, 4 * |deriv a x / a x| * ‖F x‖ * ‖deriv F x‖ ≤
      2 / R * (lpNorm F 2 volume * lpNorm (deriv F) 2 volume) := by
  calc ∫ x, 4 * |deriv a x / a x| * ‖F x‖ * ‖deriv F x‖
      ≤ ∫ x, 4 * (2 * R)⁻¹ * (‖F x‖ * ‖deriv F x‖) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          (hint.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
        have h0 : 0 ≤ ‖F x‖ * ‖deriv F x‖ := by positivity
        calc 4 * |deriv a x / a x| * ‖F x‖ * ‖deriv F x‖
            = 4 * |deriv a x / a x| * (‖F x‖ * ‖deriv F x‖) := by ring
          _ ≤ 4 * (2 * R)⁻¹ * (‖F x‖ * ‖deriv F x‖) := by gcongr; exact hlog x
    _ = 4 * (2 * R)⁻¹ * ∫ x, ‖F x‖ * ‖deriv F x‖ := integral_const_mul _ _
    _ ≤ 4 * (2 * R)⁻¹ * (lpNorm F 2 volume * lpNorm (deriv F) 2 volume) := by
        gcongr; exact integral_norm_mul_le_lpNorm_two _ _ hF hF'
    _ = 2 / R * (lpNorm F 2 volume * lpNorm (deriv F) 2 volume) := by
        field_simp; ring

theorem norm_mul_norm_le_four (U V U' V' : ℂ) :
    ‖U - V‖ * ‖U' - V'‖ ≤ ‖U‖ ^ 2 + ‖V‖ ^ 2 + ‖U'‖ ^ 2 + ‖V'‖ ^ 2 := by
  have h1 := norm_sub_le U V
  have h2 := norm_sub_le U' V'
  have h3 : 0 ≤ ‖U - V‖ := norm_nonneg _
  have h4 : 0 ≤ ‖U' - V'‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖U - V‖ - ‖U' - V'‖), sq_nonneg (‖U‖ - ‖V‖), sq_nonneg (‖U'‖ - ‖V'‖),
    norm_nonneg U, norm_nonneg V, norm_nonneg U', norm_nonneg V']

theorem term_two_bound {U V : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) {a χ : ℝ → ℝ}
    {κ K : ℝ} (hκ : 0 ≤ κ) (hχK : ∀ x, x ∉ Icc (-K) K → deriv χ x = 0)
    (hpt : ∀ x, deriv χ x ≠ 0 → 4 * a x ^ 2 * |deriv χ x| ≤ κ) :
    ∫ x, 4 * a x ^ 2 * |deriv χ x| * ‖U x - V x‖ * ‖deriv U x - deriv V x‖ ≤
      κ * ∫ x in Icc (-K) K, (‖U x‖ ^ 2 + ‖V x‖ ^ 2 + ‖deriv U x‖ ^ 2 + ‖deriv V x‖ ^ 2) := by
  have hc : Continuous (fun x => ‖U x‖ ^ 2 + ‖V x‖ ^ 2 + ‖deriv U x‖ ^ 2 + ‖deriv V x‖ ^ 2) := by
    have hdU : Continuous (deriv U) := (hU.deriv' : ContDiff ℝ ∞ (deriv U)).continuous
    have hdV : Continuous (deriv V) := (hV.deriv' : ContDiff ℝ ∞ (deriv V)).continuous
    fun_prop
  have hint : Integrable (fun x => κ * (Icc (-K) K).indicator
      (fun x => ‖U x‖ ^ 2 + ‖V x‖ ^ 2 + ‖deriv U x‖ ^ 2 + ‖deriv V x‖ ^ 2) x) :=
    ((hc.integrableOn_Icc).integrable_indicator measurableSet_Icc).const_mul κ
  calc ∫ x, 4 * a x ^ 2 * |deriv χ x| * ‖U x - V x‖ * ‖deriv U x - deriv V x‖
      ≤ ∫ x, κ * (Icc (-K) K).indicator
          (fun x => ‖U x‖ ^ 2 + ‖V x‖ ^ 2 + ‖deriv U x‖ ^ 2 + ‖deriv V x‖ ^ 2) x := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          hint (Filter.Eventually.of_forall fun x => ?_)
        beta_reduce
        by_cases h0 : deriv χ x = 0
        · simp only [h0, abs_zero, mul_zero, zero_mul]
          exact mul_nonneg hκ (indicator_nonneg (fun y _ => by positivity) x)
        · have hx : x ∈ Icc (-K) K := by
            by_contra hn; exact h0 (hχK x hn)
          rw [indicator_of_mem hx]
          have hq := norm_mul_norm_le_four (U x) (V x) (deriv U x) (deriv V x)
          calc 4 * a x ^ 2 * |deriv χ x| * ‖U x - V x‖ * ‖deriv U x - deriv V x‖
              = (4 * a x ^ 2 * |deriv χ x|) * (‖U x - V x‖ * ‖deriv U x - deriv V x‖) := by ring
            _ ≤ κ * (‖U x‖ ^ 2 + ‖V x‖ ^ 2 + ‖deriv U x‖ ^ 2 + ‖deriv V x‖ ^ 2) :=
                mul_le_mul (hpt x h0) hq (by positivity) hκ
    _ = κ * ∫ x in Icc (-K) K, (‖U x‖ ^ 2 + ‖V x‖ ^ 2 + ‖deriv U x‖ ^ 2 + ‖deriv V x‖ ^ 2) := by
        rw [integral_const_mul, integral_indicator measurableSet_Icc]

theorem term_three_bound {U V : ℝ → ℂ} {η : ℝ → ℝ} {K Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hη : ∀ x, x ∉ Icc (-K) K → η x = 0) (hamp : ∀ x ∈ Icc (-K) K, ‖U x‖ * ‖V x‖ ≤ Λ)
    (hint : Integrable (fun x => ‖((η x : ℝ) : ℂ) * (U x - V x)‖ ^ 2)) :
    ∫ x, 4 * η x ^ 2 * ‖U x‖ * ‖V x‖ * ‖U x - V x‖ ^ 2 ≤
      4 * Λ * ∫ x, ‖((η x : ℝ) : ℂ) * (U x - V x)‖ ^ 2 := by
  have hn : ∀ x, ‖((η x : ℝ) : ℂ) * (U x - V x)‖ ^ 2 = η x ^ 2 * ‖U x - V x‖ ^ 2 := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
    (hint.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [hn x]
  by_cases hx : x ∈ Icc (-K) K
  · have h := hamp x hx
    calc 4 * η x ^ 2 * ‖U x‖ * ‖V x‖ * ‖U x - V x‖ ^ 2
        = (4 * η x ^ 2 * ‖U x - V x‖ ^ 2) * (‖U x‖ * ‖V x‖) := by ring
      _ ≤ (4 * η x ^ 2 * ‖U x - V x‖ ^ 2) * Λ := by gcongr
      _ = 4 * Λ * (η x ^ 2 * ‖U x - V x‖ ^ 2) := by ring
  · rw [hη x hx]; simp

end NlsGge.InfiniteVolume.Nls.Difference
