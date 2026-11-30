import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Measure domination from bounded continuous tests

This is the generic regularity step used after the local Ramer Fatou estimate.
Finiteness of the initially arbitrary left measure is proved by testing one.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace NlsGge.Probability.RamerJacobiMeasureBound

/-- Bounded continuous nonnegative real tests determine domination by a finite
Borel measure on a second countable metric space. -/
theorem le_of_lintegral_bounded_continuous
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ ν : Measure X) [IsFiniteMeasure μ]
    (h : ∀ F : X → ℝ, Continuous F → (∃ C : ℝ, ∀ x, |F x| ≤ C) →
      (∀ x, 0 ≤ F x) →
      (∫⁻ x, ENNReal.ofReal (F x) ∂ν) ≤ ∫⁻ x, ENNReal.ofReal (F x) ∂μ) :
    ν ≤ μ := by
  have hmass : ν univ ≤ μ univ := by
    simpa only [ENNReal.ofReal_one, lintegral_one] using
      h (fun _ => 1) continuous_const ⟨1, fun _ => by norm_num⟩ (fun _ => zero_le_one)
  let : IsFiniteMeasure ν := ⟨hmass.trans_lt (measure_lt_top μ univ)⟩
  have hclosed : ∀ C : Set X, IsClosed C → ν C ≤ μ C := by
    intro C hC
    apply ge_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hC μ)
    intro n
    apply (HasOuterApproxClosed.measure_le_lintegral hC ν n).trans
    have ht := h (fun x => (hC.apprSeq n x : ℝ))
      (NNReal.continuous_coe.comp (hC.apprSeq n).continuous)
      ⟨1, fun x => by
        rw [abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC n x⟩
      (fun x => NNReal.coe_nonneg _)
    simpa using ht
  apply Measure.le_iff.mpr
  intro A hA
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top ν A)]
  exact iSup_le fun C => iSup_le fun hCA => iSup_le fun hC =>
    (hclosed C hC).trans (measure_mono hCA)

end NlsGge.Probability.RamerJacobiMeasureBound
