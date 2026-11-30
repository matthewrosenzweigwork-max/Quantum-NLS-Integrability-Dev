import Mathlib

/-! Elementary integration over a good parameter set and its complement. -/
open MeasureTheory Set

noncomputable section
namespace NlsGge.Specification

variable {E : Type*} [MeasurableSpace E]

theorem integrable_probability_event_function (π : Measure E) [IsProbabilityMeasure π]
    {f : E → ℝ} (hf : Measurable f) (h0 : ∀ e, 0 ≤ f e) (h1 : ∀ e, f e ≤ 1) :
    Integrable f π := by
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun e => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 e)]
    exact h1 e

/-- Discarding bad parameters costs at most their probability. -/
theorem integral_event_le_bad_mass_add (π : Measure E) [IsProbabilityMeasure π]
    {f : E → ℝ} (hf : Integrable f π) (h1 : ∀ e, f e ≤ 1)
    {s : Set E} (hs : MeasurableSet s) {C : ℝ} (hC : 0 ≤ C)
    (hgood : ∀ e ∈ s, f e ≤ C) :
    (∫ e, f e ∂π) ≤ π.real sᶜ + C := by
  have hg : (∫ e in s, f e ∂π) ≤ π.real s * C := by
    simpa only [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on hf.integrableOn (integrable_const C) hs hgood
  have hb : (∫ e in sᶜ, f e ∂π) ≤ π.real sᶜ := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      setIntegral_mono_on hf.integrableOn (integrable_const (1 : ℝ)) hs.compl
        (fun e _ => h1 e)
  rw [← integral_add_compl hs hf]
  have hm : π.real s ≤ 1 := measureReal_le_one
  nlinarith only [hg, hb, mul_le_mul_of_nonneg_right hm hC]

/-- A square-root comparison on a set of mass at least one half gives the exact
reverse constant used in SP-08. -/
theorem event_le_sqrt_integral_of_half_mass (π : Measure E) [IsProbabilityMeasure π]
    {f : E → ℝ} (hf : Integrable f π) (h0 : ∀ e, 0 ≤ f e)
    {s : Set E} (hs : MeasurableSet s) (hmass : (1 / 2 : ℝ) ≤ π.real s)
    {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hgood : ∀ e ∈ s, q ≤ C * Real.sqrt (f e)) :
    q ≤ Real.sqrt 2 * C * Real.sqrt (∫ e, f e ∂π) := by
  have hsq : ∀ e ∈ s, q ^ 2 ≤ C ^ 2 * f e := by
    intro e he
    have hb := hgood e he
    have hsqrt := Real.sq_sqrt (h0 e)
    have hnonneg := Real.sqrt_nonneg (f e)
    nlinarith only [hb, hsqrt, hnonneg, hq, hC,
      mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (mul_nonneg hC hnonneg) hq)]
  have hint : π.real s * q ^ 2 ≤ C ^ 2 * ∫ e in s, f e ∂π := by
    have := setIntegral_mono_on (integrable_const (q ^ 2))
      (hf.const_mul (C ^ 2)).integrableOn hs hsq
    simpa only [setIntegral_const, smul_eq_mul, integral_const_mul] using this
  have hsub : (∫ e in s, f e ∂π) ≤ ∫ e, f e ∂π :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall h0) hf
  have hI : 0 ≤ ∫ e, f e ∂π := integral_nonneg h0
  have hIroot := Real.sq_sqrt hI
  have htwo : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hright : 0 ≤ Real.sqrt 2 * C * Real.sqrt (∫ e, f e ∂π) := by positivity
  have hsquares : q ^ 2 ≤ (Real.sqrt 2 * C * Real.sqrt (∫ e, f e ∂π)) ^ 2 := by
    calc
      q ^ 2 ≤ 2 * (π.real s * q ^ 2) := by nlinarith [sq_nonneg q]
      _ ≤ 2 * (C ^ 2 * ∫ e in s, f e ∂π) := by linarith only [hint]
      _ ≤ 2 * (C ^ 2 * ∫ e, f e ∂π) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, htwo, hIroot]; ring
  nlinarith only [hsquares, hright, hq]

end NlsGge.Specification
