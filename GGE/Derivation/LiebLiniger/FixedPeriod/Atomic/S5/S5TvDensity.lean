import Mathlib

/-! Support-only density lemmas for LLFP-S5-009. Total variation uses the
supremum of absolute differences over measurable sets, without a factor two. -/
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.S5Tv

variable {α : Type*} [MeasurableSpace α]

/-- The source convention: supremum over measurable sets of probability differences. -/
def totalVariation (μ ν : Measure α) : ℝ :=
  sSup {r : ℝ | ∃ A : Set α, MeasurableSet A ∧ r = |μ.real A - ν.real A|}

/-- Nonnegative real densities give the expected real set probabilities. -/
theorem withDensity_real {μ : Measure α} {f : α → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {A : Set α} (hA : MeasurableSet A) :
    (μ.withDensity (fun x => ENNReal.ofReal (f x))).real A = ∫ x in A, f x ∂μ := by
  rw [Measure.real, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hf0) hf.aestronglyMeasurable).symm

/-- Probability normalization is derived from an integrable density of integral one. -/
theorem isProbabilityMeasure_withDensity {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (h1 : ∫ x, f x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (f x))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hf0), h1,
    ENNReal.ofReal_one]

/-- Every set integral of a zero-mean integrable function is bounded by half its L1 norm. -/
theorem abs_setIntegral_le_half {μ : Measure α} {h : α → ℝ}
    (hi : Integrable h μ) (h0 : ∫ x, h x ∂μ = 0)
    {A : Set α} (hA : MeasurableSet A) :
    |∫ x in A, h x ∂μ| ≤ (1 / 2 : ℝ) * ∫ x, |h x| ∂μ := by
  have hsum := integral_add_compl hA hi
  have habs := integral_add_compl hA hi.abs
  have hleft := norm_integral_le_integral_norm (f := h) (μ := μ.restrict A)
  have hright := norm_integral_le_integral_norm (f := h) (μ := μ.restrict Aᶜ)
  simp only [Real.norm_eq_abs] at hleft hright
  rw [h0] at hsum
  have hc : ∫ x in Aᶜ, h x ∂μ = -(∫ x in A, h x ∂μ) := by linarith only [hsum]
  rw [hc, abs_neg] at hright
  linarith only [hleft, hright, habs]

/-- The nonnegative set attains the half-L1 bound. -/
theorem setIntegral_nonneg_eq_half {μ : Measure α} {h : α → ℝ}
    (hm : Measurable h) (hi : Integrable h μ) (h0 : ∫ x, h x ∂μ = 0) :
    (∫ x in {x | 0 ≤ h x}, h x ∂μ) = (1 / 2 : ℝ) * ∫ x, |h x| ∂μ := by
  have hpos : (∫ x in {x | 0 ≤ h x}, h x ∂μ) = ∫ x, (h x)⁺ ∂μ := by
    rw [← integral_indicator (measurableSet_le measurable_const hm)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : 0 ≤ h x
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ite_true, posPart_def, max_eq_left hx]
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hx, ite_false, posPart_def, max_eq_right (le_of_not_ge hx)]
  rw [hpos, integral_abs_eq_two_mul_integral_posPart_sub_integral hi, h0]
  ring

/-- For nonnegative integrable densities of equal mass, source TV is half L1. -/
theorem totalVariation_withDensity_eq_half {μ : Measure α} {f g : α → ℝ}
    (fm : Measurable f) (gm : Measurable g)
    (fi : Integrable f μ) (gi : Integrable g μ)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x)
    (heq : ∫ x, f x ∂μ = ∫ x, g x ∂μ) :
    totalVariation (μ.withDensity (fun x => ENNReal.ofReal (f x)))
      (μ.withDensity (fun x => ENNReal.ofReal (g x))) =
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ := by
  let h : α → ℝ := fun x => f x - g x
  have hi : Integrable h μ := fi.sub gi
  have hm : Measurable h := fm.sub gm
  have h0 : ∫ x, h x ∂μ = 0 := by rw [integral_sub fi gi, heq, sub_self]
  have hset (A : Set α) (hA : MeasurableSet A) :
      |(μ.withDensity (fun x => ENNReal.ofReal (f x))).real A -
        (μ.withDensity (fun x => ENNReal.ofReal (g x))).real A| =
        |∫ x in A, h x ∂μ| := by
    rw [withDensity_real fm f0 hA, withDensity_real gm g0 hA,
      integral_sub fi.integrableOn gi.integrableOn]
  have hbound (A : Set α) (hA : MeasurableSet A) := abs_setIntegral_le_half hi h0 hA
  have hattain : |∫ x in {x | 0 ≤ h x}, h x ∂μ| =
      (1 / 2 : ℝ) * ∫ x, |h x| ∂μ := by
    rw [abs_of_nonneg (setIntegral_nonneg (measurableSet_le measurable_const hm)
      (fun _ hx => hx)), setIntegral_nonneg_eq_half hm hi h0]
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
    · rintro r ⟨A, hA, rfl⟩
      rw [hset A hA]
      exact hbound A hA
  · rw [← hattain, ← hset _ (measurableSet_le measurable_const hm)]
    apply le_csSup
    · refine ⟨(1 / 2 : ℝ) * ∫ x, |h x| ∂μ, ?_⟩
      rintro r ⟨A, hA, rfl⟩
      rw [hset A hA]
      exact hbound A hA
    · exact ⟨_, measurableSet_le measurable_const hm, rfl⟩

end LiebLiniger.FixedPeriod.S5Tv
