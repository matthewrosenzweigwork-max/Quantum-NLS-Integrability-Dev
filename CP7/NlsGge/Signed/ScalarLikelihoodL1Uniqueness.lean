import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniqueness of real L¹ likelihood limits

Generic support for FP-09's final representative-independence clause.
All real integrals have integrability guards; no physical input is assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology

namespace NlsGge.Signed.Periodic.ScalarLikelihood

/-- An integrable real L¹ limit is also a limit in measure. -/
theorem tendstoInMeasure_of_integral_abs_sub_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ)
    (hL1 : Tendsto (fun n => ∫ x, |F n x - f x| ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ F atTop f := by
  have hn (n : ℕ) : eLpNorm (F n - f) 1 μ =
      ENNReal.ofReal (∫ x, |F n x - f x| ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm ((hF n).sub hf).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hF n).sub hf)]
    rfl
  have hLp : Tendsto (fun n => eLpNorm (F n - f) 1 μ) atTop (𝓝 0) := by
    simp_rw [hn]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hL1
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hLp

/-- Two integrable real L¹ limits of the same sequence agree almost everywhere. -/
theorem ae_eq_of_integral_abs_sub_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : ℕ → Ω → ℝ} {f g : Ω → ℝ}
    (hF : ∀ n, Integrable (F n) μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hLf : Tendsto (fun n => ∫ x, |F n x - f x| ∂μ) atTop (𝓝 0))
    (hLg : Tendsto (fun n => ∫ x, |F n x - g x| ∂μ) atTop (𝓝 0)) :
    f =ᵐ[μ] g := by
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_integral_abs_sub_tendsto hF hf hLf)
    (tendstoInMeasure_of_integral_abs_sub_tendsto hF hg hLg)

end NlsGge.Signed.Periodic.ScalarLikelihood
