import LiebLiniger.FixedPeriod.Conditional.Nls004G30MClause

/-! G30 normalizer clause for the same fixed data and original Fourier target. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Spectral

theorem actualData_exponential_integrable (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    Integrable (fun E => Real.exp (-(actualData L).remainder c E))
      (fullWeightActionLaw hc L) := by
  have h := G24_integrable_actionWeight (1 / L) (one_div_pos.mpr Fact.out)
    (g30Base hc L)
  rw [← g30_actionLaw_scale L hc] at h
  exact h.comp_measurable (by fun_prop)

theorem actualData_normalizer_identification (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    (actualData L).targetNormalizer c =
      ∫ E, Real.exp (-(actualData L).remainder c E) ∂fullWeightActionLaw hc L := by
  change g30TargetNormalizer L c = _
  rw [g30TargetNormalizer_eq L hc,
    G24_normalizer (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L)
      g30Aux g30Aux_gt g30Aux_lt,
    ← g30_actionLaw_scale L hc]
  exact integral_map (by fun_prop : Measurable (fun E : LLFPNls004Actions =>
      fun n => L * E n)).aemeasurable
      ((G23_iii (1 / L) (one_div_pos.mpr Fact.out) (g30Base hc L)).1.neg.exp.aestronglyMeasurable)

/-- All Z fields, preserving the probability-one action set before every phase. -/
theorem actualData_normalizer (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    LLFPNls004NormalizerClause (actualData L) c hc where
  remainder_measurable :=
    g30_remainder_measurable L (actualData L) (actualData_inverseBindings L) hc
  remainder_nonnegative :=
    g30_remainder_nonnegative L (actualData L) (actualData_inverseBindings L) hc
  gap_integrable := g30_gap_integrable L (actualData L) hc
  gap_absolute_sum :=
    g30_gap_absolute_sum L (actualData L) (actualData_inverseBindings L) hc
  remainder_hasSum :=
    g30_remainder_hasSum L (actualData L) (actualData_inverseBindings L) hc
  exponential_integrable := actualData_exponential_integrable L c hc
  identification := actualData_normalizer_identification L c hc
  positive := g30TargetNormalizer_pos L hc

end LiebLiniger.FixedPeriod.Conditional.Nls004
