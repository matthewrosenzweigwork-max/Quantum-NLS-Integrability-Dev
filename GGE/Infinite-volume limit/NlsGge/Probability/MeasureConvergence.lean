import Mathlib

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Topology

namespace NlsGge.Probability

theorem measure_convergence_foundations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    (∀ (u : ℕ → Ω → ℝ≥0∞) (f : Ω → ℝ≥0∞),
      (∀ n, Measurable (u n)) → Monotone u →
      (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) →
      Monotone (fun n => ∫⁻ x, u n x ∂μ) ∧
      Tendsto (fun n => ∫⁻ x, u n x ∂μ) atTop (𝓝 (∫⁻ x, f x ∂μ))) ∧
    (∀ u : ℕ → Ω → ℝ≥0∞, (∀ n, Measurable (u n)) →
      (∫⁻ x, liminf (fun n => u n x) atTop ∂μ) ≤
        liminf (fun n => ∫⁻ x, u n x ∂μ) atTop) ∧
    (∀ (u : ℕ → Ω → ℝ) (f g : Ω → ℝ),
      (∀ n, Measurable (u n)) → Integrable g μ → (∀ᵐ x ∂μ, 0 ≤ g x) →
      (∀ n, ∀ᵐ x ∂μ, |u n x| ≤ g x) →
      (∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) →
      Integrable f μ ∧ (∀ n, Integrable (u n) μ) ∧
      Tendsto (fun n => ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u f humeas humono hlim
    exact ⟨fun i j hij => lintegral_mono (humono hij),
      lintegral_tendsto_of_tendsto_of_monotone (fun n => (humeas n).aemeasurable)
        (ae_of_all μ (fun x i j hij => humono hij x)) (ae_of_all μ hlim)⟩
  · intro u humeas
    exact lintegral_liminf_le humeas
  · intro u f g humeas hg hgpos hubound hlim
    have hum : ∀ n, AEStronglyMeasurable (u n) μ :=
      fun n => (humeas n).aestronglyMeasurable
    have hfm : AEStronglyMeasurable f μ :=
      aestronglyMeasurable_of_tendsto_ae atTop hum hlim
    have hfbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x := by
      filter_upwards [ae_all_iff.2 hubound, hlim] with x hx hxl
      exact le_of_tendsto (hxl.norm) (Eventually.of_forall (fun n => by
        simpa only [Real.norm_eq_abs] using hx n))
    have hfint : Integrable f μ := hg.mono' hfm hfbound
    have huint : ∀ n, Integrable (u n) μ := fun n =>
      hg.mono' (hum n) (by simpa only [Real.norm_eq_abs] using hubound n)
    refine ⟨hfint, huint, ?_, ?_⟩
    · have ht := tendsto_integral_of_dominated_convergence (fun x => 2 * g x)
        (fun n => ((hum n).sub hfm).norm) (hg.const_mul 2) ?_ ?_
        (f := fun _ => (0 : ℝ))
      · simpa only [Pi.sub_apply, Real.norm_eq_abs, integral_zero] using ht
      · intro n
        filter_upwards [hubound n, hfbound] with x hx hfx
        simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs]
        calc |u n x - f x| ≤ |u n x| + |f x| := abs_sub _ _
          _ ≤ g x + g x := add_le_add hx (by simpa only [Real.norm_eq_abs] using hfx)
          _ = 2 * g x := (two_mul (g x)).symm
      · filter_upwards [hlim] with x hx
        have ht : Tendsto (fun n => u n x - f x) atTop (𝓝 (f x - f x)) :=
          hx.sub tendsto_const_nhds
        simpa only [Pi.sub_apply, sub_self, norm_zero] using ht.norm
    · exact tendsto_integral_of_dominated_convergence g hum hg
        (by simpa only [Real.norm_eq_abs] using hubound) hlim

end NlsGge.Probability
