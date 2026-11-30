import NlsGge.InfiniteVolume.Moments.ChargeMeansGibbs

/-! MO-01 r73 (static): the statement-independent combination step of proof:MO-01.  From the entropy bound `Ent(ν|μ₀) ≤ 2DL`
and the reserve `log E_{μ₀} e^{d_j Q} ≤ C L (j+1)^{p/2-1}` (the two MO-13 outputs) to
`ω_j/L · E_ν Q ≤ (4/η)(2D + C (j+1)^{p/2-1})`, with finiteness of `E_ν Q` first.  `d_j = η ω_j/4`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory InformationTheory Real
namespace NlsGge.InfiniteVolume.Moments.ChargeMeansGeneric

theorem charge_mean_of_reserves {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (hllr : Integrable (llr ν μ) ν)
    {Q : α → ℝ} (hQm : Measurable Q) (hQ0 : ∀ x, 0 ≤ Q x)
    {ω η L D C α' : ℝ} (hω : 0 < ω) (hη : 0 < η) (hL : 0 < L) (hD : 0 ≤ D) (hC : 0 ≤ C) {j : ℝ} (hj : 1 ≤ j)
    (hα : 0 ≤ α')
    (hE : ∫ x, llr ν μ x ∂ν ≤ 2 * D * L)
    (hM : ∫⁻ x, ENNReal.ofReal (Real.exp ((η * ω / 4) * Q x)) ∂μ ≤ ENNReal.ofReal (Real.exp (C * L * j ^ α'))) :
    (∫⁻ x, ENNReal.ofReal (Q x) ∂ν) < ⊤ ∧
      ω / L * (∫⁻ x, ENNReal.ofReal (Q x) ∂ν).toReal ≤ (4 / η) * (2 * D + C) * j ^ α' := by
  have hd : 0 < η * ω / 4 := by positivity
  have h1 := lintegral_le_of_entropy_of_exp_moment hνμ hllr hQm hQ0 hd hE hM
  refine ⟨lt_of_le_of_lt h1 ENNReal.ofReal_lt_top, ?_⟩
  have hjα : 1 ≤ j ^ α' := Real.one_le_rpow hj hα
  have h2 : (∫⁻ x, ENNReal.ofReal (Q x) ∂ν).toReal ≤ (2 * D * L + C * L * j ^ α') / (η * ω / 4) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) h1)
  have h3 : ω / L * (∫⁻ x, ENNReal.ofReal (Q x) ∂ν).toReal ≤ ω / L * ((2 * D * L + C * L * j ^ α') / (η * ω / 4)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  refine h3.trans ?_
  have e : ω / L * ((2 * D * L + C * L * j ^ α') / (η * ω / 4)) = (4 / η) * (2 * D + C * j ^ α') := by
    field_simp
  rw [e]
  have : (2 * D + C * j ^ α') ≤ (2 * D + C) * j ^ α' := by nlinarith [mul_nonneg hC (sub_nonneg.mpr hjα), mul_nonneg hD (sub_nonneg.mpr hjα)]
  calc (4 / η) * (2 * D + C * j ^ α') ≤ (4 / η) * ((2 * D + C) * j ^ α') :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end NlsGge.InfiniteVolume.Moments.ChargeMeansGeneric
