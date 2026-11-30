import NlsGge.Signed.SymbolDefinitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-! Numerical damping algebra and Tonelli for the canonical rectangle proof. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal
open MeasureTheory NlsGge.Signed
namespace NlsGge.InfiniteVolume.Nls

/-- The original-radius weight converts the factorial charge estimate into
exactly the summable damping exponent, with the same constant for every grade. -/
theorem weighted_charge_mean_damping_le
    (p a b L CW : ℝ) (j : ℕ) (Q : ℝ)
    (hQ : factorialWeight p b j / L * Q ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) :
    (b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)) * (Q / L) ≤
      CW * ((j : ℝ) + 1) ^ (p / 2 - 1 - a) := by
  have hJ : 0 < (j : ℝ) + 1 := by positivity
  have hJpow : 0 < ((j : ℝ) + 1) ^ a := Real.rpow_pos_of_pos hJ a
  have he : (b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)) * (Q / L) =
      (factorialWeight p b j / L * Q) / ((j : ℝ) + 1) ^ a := by
    unfold factorialWeight
    ring
  rw [he]
  calc
    _ ≤ (CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) / ((j : ℝ) + 1) ^ a :=
      div_le_div_of_nonneg_right hQ hJpow.le
    _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hJ]

/-- Tonelli integrates any jointly measurable uniform nonnegative pointwise
mean over a finite rectangle. Endpoints may coincide or be reversed. -/
theorem expected_nonnegative_rectangle_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (F : Ω → ℝ × ℝ → ℝ≥0∞)
    (hF : Measurable (fun q : Ω × (ℝ × ℝ) => F q.1 q.2))
    (B : ℝ≥0∞) (hB : ∀ t x : ℝ, (∫⁻ u, F u (t, x) ∂P) ≤ B)
    (a b c d : ℝ) :
    (∫⁻ u, (∫⁻ t in Set.Icc a b, ∫⁻ x in Set.Icc c d, F u (t, x)) ∂P) ≤
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) * B := by
  have h₁ : Measurable (fun q : (Ω × ℝ) × ℝ => F q.1.1 (q.1.2, q.2)) :=
    hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h₂ : Measurable (fun q : Ω × ℝ => ∫⁻ x in Set.Icc c d, F q.1 (q.2, x)) := by
    exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Icc c d)) h₁
  calc
    _ = ∫⁻ t in Set.Icc a b, ∫⁻ x in Set.Icc c d, ∫⁻ u, F u (t, x) ∂P := by
      rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Set.Icc a b))
        (f := fun u t => ∫⁻ x in Set.Icc c d, F u (t, x)) h₂.aemeasurable]
      apply lintegral_congr
      intro t
      exact lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Set.Icc c d))
        (hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
    _ ≤ ∫⁻ t in Set.Icc a b, ∫⁻ x in Set.Icc c d, B :=
      lintegral_mono fun t => lintegral_mono fun x => hB t x
    _ = _ := by
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      ring

end NlsGge.InfiniteVolume.Nls
