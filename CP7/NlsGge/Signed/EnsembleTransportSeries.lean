import Mathlib

/-!
# FP-02 generic lemma: integrability of a pointwise-absolutely-summable series of integrable functions
with summable `L¹` norms (used for the spectral identification `∑ β_j Q_{2j} = ∫ W dσ`).
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.EnsembleAux

open MeasureTheory Filter Topology
open scoped ENNReal

theorem integrable_tsum_of_summable_integral_norm {F : ℕ → ℝ → ℝ}
    (hint : ∀ j, Integrable (F j))
    (hsum : Summable fun j => ∫ t, ‖F j t‖)
    (hpt : ∀ t, Summable fun j => ‖F j t‖) :
    Integrable (fun t => ∑' j, F j t) := by
  have hpt' : ∀ t, Summable fun j => F j t := fun t => (hpt t).of_norm
  have hmeas : AEStronglyMeasurable (fun t => ∑' j, F j t) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N t => ∑ j ∈ Finset.range N, F j t) (fun N => ?_) ?_
    · have := Finset.aestronglyMeasurable_sum (Finset.range N) fun j _ => (hint j).1
      convert this using 1
      funext t; simp
    · exact Filter.Eventually.of_forall fun t => (hpt' t).hasSum.tendsto_sum_nat
  refine ⟨hmeas, ?_⟩
  have h1 : ∀ t, ‖∑' j, F j t‖ₑ ≤ ∑' j, ‖F j t‖ₑ := fun t => enorm_tsum_le_tsum_enorm
  have h2 : ∫⁻ t, ∑' j, ‖F j t‖ₑ = ∑' j, ENNReal.ofReal (∫ t, ‖F j t‖) := by
    rw [lintegral_tsum (fun j => (hint j).1.enorm)]
    congr 1; funext j
    rw [ofReal_integral_norm_eq_lintegral_enorm (hint j)]
  have h3 : ∑' j, ENNReal.ofReal (∫ t, ‖F j t‖) = ENNReal.ofReal (∑' j, ∫ t, ‖F j t‖) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun j => integral_nonneg fun t => norm_nonneg _) hsum).symm
  show ∫⁻ t, ‖∑' j, F j t‖ₑ < ⊤
  calc ∫⁻ t, ‖∑' j, F j t‖ₑ ≤ ∫⁻ t, ∑' j, ‖F j t‖ₑ := lintegral_mono h1
    _ = _ := by rw [h2, h3]
    _ < ⊤ := ENNReal.ofReal_lt_top

end NlsGge.Signed.EnsembleAux
