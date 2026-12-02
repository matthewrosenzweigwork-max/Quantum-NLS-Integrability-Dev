import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Support-only generic algebra and Bochner estimates used by G-012.
These isolate ordinary normed-space algebra from the trace-class carrier. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.G012

/-- Literal two-term scalar decomposition, valid in every real normed space. -/
theorem smul_sub_decomposition {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (x y : V) :
    a • x - b • y = a • (x - y) + (a - b) • y := by
  rw [smul_sub, sub_smul, sub_add_sub_cancel]

/-- The triangle inequality for the literal scalar decomposition. -/
theorem smul_sub_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (ha : 0 ≤ a) (x y : V) :
    ‖a • x - b • y‖ ≤ a * ‖x - y‖ + |a - b| * ‖y‖ := by
  rw [smul_sub_decomposition]
  calc
    _ ≤ ‖a • (x - y)‖ + ‖(a - b) • y‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, Real.norm_eq_abs]

/-- Integral linearity and the norm inequality, after all integrability checks. -/
theorem integral_sub_norm_le {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure Ω) (f g : Ω → V) (a b : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (h : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ a x + b x) :
    ‖(∫ x, f x ∂μ) - (∫ x, g x ∂μ)‖ ≤ (∫ x, a x ∂μ) + (∫ x, b x ∂μ) := by
  rw [← integral_sub hf hg, ← integral_add ha hb]
  exact norm_integral_le_of_norm_le (ha.add hb) h

end LiebLiniger.FixedPeriod.G012
