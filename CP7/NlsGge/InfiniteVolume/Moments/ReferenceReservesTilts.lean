import NlsGge.InfiniteVolume.Moments.ReferenceReservesEntropy

/-!
# Square moments under finite physical tilts

The generic probability step in proof:MO-04, with r₀=2. A single integrable
reference reserve dominates |F|+2A. Jensen controls the actual denominator;
the weighted second moment is then bounded without a separate denominator
hypothesis. The physical reference reserve is a separate open obligation.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- One integrable majorant for |F|+2A yields all guards and the square
moment estimate under the actual probability tilt. R is the actual reference
expectation of exp G, not a postulated tilted normalizer. -/
theorem tilted_square_moment_of_reserve {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F A G : X → ℝ)
    (hF : Measurable F) (hA : Measurable A)
    (hA0 : ∀ x, 0 ≤ A x) (hG : Integrable (fun x => Real.exp (G x)) μ)
    (hdom : ∀ x, |F x| + 2 * A x ≤ G x) :
    let R := ∫ x, Real.exp (G x) ∂μ
    let M := ∫ x, Real.exp (F x) ∂μ
    Integrable F μ ∧ Integrable (fun x => Real.exp (F x)) μ ∧
      0 < R ∧ 0 < M ∧ R⁻¹ ≤ M ∧
      IsProbabilityMeasure (μ.tilted F) ∧
      Integrable (fun x => Real.exp (A x) ^ 2) (μ.tilted F) ∧
      (∫ x, Real.exp (A x) ^ 2 ∂μ.tilted F) ≤ R ^ 2 := by
  intro R M
  have habsdom : ∀ x, |F x| ≤ G x := fun x =>
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hA0 x))).trans (hdom x)
  have habs : Integrable (fun x => Real.exp (|F x|)) μ := by
    refine hG.mono' (Real.measurable_exp.comp hF.abs).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (habsdom x)
  have hFi := integrable_of_exp_abs μ F hF habs
  have he : Integrable (fun x => Real.exp (F x)) μ := by
    refine habs.mono' (Real.measurable_exp.comp hF).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have hR : 0 < R := integral_exp_pos hG
  have hM : 0 < M := integral_exp_pos he
  have habsbound : (∫ x, |F x| ∂μ) ≤ Real.log R := by
    refine (integral_le_log_exp μ _ hFi.abs habs).trans ?_
    exact Real.log_le_log (integral_exp_pos habs)
      (integral_mono habs hG (fun x => Real.exp_le_exp.mpr (habsdom x)))
  have hFbelow : -Real.log R ≤ ∫ x, F x ∂μ := by
    have h := integral_mono hFi.abs.neg hFi (fun x => neg_abs_le (F x))
    change (∫ x, -|F x| ∂μ) ≤ _ at h
    rw [integral_neg] at h
    linarith only [h, habsbound]
  have hden : R⁻¹ ≤ M := by
    have hj := hFbelow.trans (integral_le_log_exp μ F hFi he)
    have hh := Real.exp_le_exp.mpr hj
    rwa [Real.exp_neg, Real.exp_log hR, Real.exp_log hM] at hh
  have hnum : Integrable (fun x => Real.exp (F x + 2 * A x)) μ := by
    refine hG.mono' (Real.measurable_exp.comp (hF.add (hA.const_mul 2))).aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((add_le_add (le_abs_self (F x)) (le_refl (2 * A x))).trans (hdom x))
  have hnumle : (∫ x, Real.exp (F x + 2 * A x) ∂μ) ≤ R :=
    integral_mono hnum hG (fun x => Real.exp_le_exp.mpr
      ((add_le_add (le_abs_self (F x)) (le_refl (2 * A x))).trans (hdom x)))
  have hsq : Integrable (fun x => Real.exp (A x) ^ 2) (μ.tilted F) := by
    apply (integrable_tilted_iff he _).mpr
    convert hnum using 1
    funext x
    rw [smul_eq_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
  refine ⟨hFi, he, hR, hM, hden, isProbabilityMeasure_tilted he, hsq, ?_⟩
  have heq : (∫ x, Real.exp (A x) ^ 2 ∂μ.tilted F) =
      (∫ x, Real.exp (F x + 2 * A x) ∂μ) / M := by
    simp_rw [← Real.exp_nat_mul]
    exact integral_exp_tilted F (fun x => 2 * A x)
  rw [heq]
  calc (∫ x, Real.exp (F x + 2 * A x) ∂μ) / M ≤ R / M :=
      div_le_div_of_nonneg_right hnumle hM.le
    _ ≤ R / R⁻¹ := div_le_div_of_nonneg_left hR.le (inv_pos.mpr hR) hden
    _ = R ^ 2 := by rw [div_inv_eq_mul, pow_two]

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
