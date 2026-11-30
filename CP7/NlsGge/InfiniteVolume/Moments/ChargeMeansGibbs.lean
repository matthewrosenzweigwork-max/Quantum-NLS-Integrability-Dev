import Mathlib
import NlsGge.InfiniteVolume.Moments.ChargeMeansGeneric

/-!
# MO-01 generic helper (hard-chain, round 62): the Gibbs variational inequality


Jensen under `ν`, applied to `e^G/(dν/dμ)`, gives `E_ν G ≤ Ent(ν|μ) + log E_μ e^G`."

Mathlib search (pinned d13f23b7): no Donsker–Varadhan / Gibbs variational inequality exists (no hit for
`DonskerVaradhan`, `integral_le_klDiv_add_log`, `le_log_integral_exp`).  Available API used:
* `MeasureTheory.llr μ ν = log (dμ/dν).toReal` (`Mathlib/MeasureTheory/Measure/LogLikelihoodRatio.lean`);
* `MeasureTheory.integral_llr_tilted_right` (:238): `∫ llr ν (μ.tilted G) dν = ∫ llr ν μ dν − ∫ G dν + log ∫ e^G dμ`;
* `MeasureTheory.integrable_llr_tilted_right` (:231);
* `InformationTheory.integral_llr_add_sub_measure_univ_nonneg` (`KullbackLeibler/Basic.lean:152`): KL nonnegativity;
* `MeasureTheory.absolutelyContinuous_tilted`, `isProbabilityMeasure_tilted` (`Measure/Tilted.lean:283,126`).
The proof is the standard one through the tilted measure `μ_G = e^G μ / E_μ e^G` and `KL(ν | μ_G) ≥ 0`, which is the
same inequality as the source's Jensen step (recorded for review: equivalent elementary argument).
`Ent(ν|μ) = ∫ llr ν μ dν`, the relative entropy of the strictly positive likelihood with integrable logarithm.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory InformationTheory Real

namespace NlsGge.InfiniteVolume.Moments.ChargeMeansGeneric

theorem gibbs_variational {α : Type*} [MeasurableSpace α] {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (hllr : Integrable (llr ν μ) ν) {G : α → ℝ}
    (hGm : Measurable G) {B : ℝ} (hGb : ∀ x, |G x| ≤ B) :
    ∫ x, G x ∂ν ≤ ∫ x, llr ν μ x ∂ν + Real.log (∫ x, Real.exp (G x) ∂μ) := by
  have hGν : Integrable G ν :=
    Integrable.of_bound hGm.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hGb x)
  have hexp : Integrable (fun x => Real.exp (G x)) μ :=
    Integrable.of_bound (hGm.exp).aestronglyMeasurable (Real.exp B) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hGb x)))
  haveI : IsProbabilityMeasure (μ.tilted G) := isProbabilityMeasure_tilted hexp
  have hac : ν ≪ μ.tilted G := hνμ.trans (absolutelyContinuous_tilted hexp)
  have hint : Integrable (llr ν (μ.tilted G)) ν := integrable_llr_tilted_right hνμ hGν hllr hexp
  have hkl := integral_llr_add_sub_measure_univ_nonneg hac hint
  rw [integral_llr_tilted_right hνμ hGν hexp hllr] at hkl
  simp only [probReal_univ] at hkl
  linarith

/-- proof:MO-01's combination: finite relative entropy `≤ E` and an exponential moment `E_μ e^{d f} ≤ e^M` give
`E_ν f ≤ (E + M)/d` in extended form (finiteness first), via `G = d min(f, R)` and `R ↑ ∞`. -/
theorem lintegral_le_of_entropy_of_exp_moment {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (hllr : Integrable (llr ν μ) ν)
    {f : α → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {d E M : ℝ} (hd : 0 < d)
    (hE : ∫ x, llr ν μ x ∂ν ≤ E)
    (hM : ∫⁻ x, ENNReal.ofReal (Real.exp (d * f x)) ∂μ ≤ ENNReal.ofReal (Real.exp M)) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ENNReal.ofReal ((E + M) / d) := by
  refine lintegral_le_of_truncations_le hfm fun R => ?_
  set g : α → ℝ := fun x => min (f x) R with hg
  have hgm : Measurable g := hfm.min measurable_const
  have hg0 : ∀ x, 0 ≤ g x := fun x => le_min (hf0 x) (Nat.cast_nonneg R)
  have hgR : ∀ x, g x ≤ R := fun x => min_le_right _ _
  have hGb : ∀ x, |d * g x| ≤ d * R := fun x => by
    rw [abs_of_nonneg (mul_nonneg hd.le (hg0 x))]
    exact mul_le_mul_of_nonneg_left (hgR x) hd.le
  have hgib := gibbs_variational hνμ hllr (hgm.const_mul d) hGb
  -- `∫ e^{d g} dμ ≤ e^M`
  have hexp_int : Integrable (fun x => Real.exp (d * g x)) μ :=
    Integrable.of_bound ((hgm.const_mul d).exp).aestronglyMeasurable (Real.exp (d * R))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hgR x) hd.le))
  have hlin : ENNReal.ofReal (∫ x, Real.exp (d * g x) ∂μ) ≤ ENNReal.ofReal (Real.exp M) := by
    rw [ofReal_integral_eq_lintegral_ofReal hexp_int (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) hM
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) hd.le)
  have hle : ∫ x, Real.exp (d * g x) ∂μ ≤ Real.exp M :=
    (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlin
  have hpos : 0 < ∫ x, Real.exp (d * g x) ∂μ := integral_exp_pos hexp_int
  have hlog : Real.log (∫ x, Real.exp (d * g x) ∂μ) ≤ M := by
    have := Real.log_le_log hpos hle
    rwa [Real.log_exp] at this
  have hgν : Integrable g ν :=
    Integrable.of_bound hgm.aestronglyMeasurable R (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgR x)
  have hmean : ∫ x, g x ∂ν ≤ (E + M) / d := by
    rw [le_div_iff₀ hd]
    have : ∫ x, d * g x ∂ν = d * ∫ x, g x ∂ν := integral_const_mul d g
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hgν (Filter.Eventually.of_forall hg0)]
  exact ENNReal.ofReal_le_ofReal hmean

end NlsGge.InfiniteVolume.Moments.ChargeMeansGeneric
