import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# FP-16 helper, step (C): integrability of the comparison profile and its derivative

Helper file for `covariance_convolution_bound` (crosswalk `NlsGge/Signed/CovarianceConvolution.lean`).
Generic real analysis only; no DEF-GAUSSIAN objects.

With `ρ = 2/p`, `α = (p-1)/p` (so `0 < ρ < 1`, `0 < α < 1`) and `δ = p(2-2^ρ) > 0`, set
`g_*(t) = (1+t)^α e^{-δ t^ρ}` (`gStar`). The source uses `I = ∫_0^∞ g_*` and `V = ∫_0^∞ |g_*'|`.

* `integrableOn_gStar`: `g_*` is integrable on `(0,∞)`.
* `gStar_hasDerivAt`: `g_*` has the derivative `gStarD` on `(0,∞)`.
* `abs_gStarD_le`: `|gStarD t| ≤ gStarBound t` on `(0,∞)`.
* `integrableOn_gStarBound`: the bound is integrable on `(0,∞)`; hence `|g_*'|` is integrable.
-/

open Set MeasureTheory

noncomputable section

namespace NlsGge.Signed.CovarianceAux

/-- The comparison profile `g_*(t) = (1+t)^α e^{-δ t^ρ}`. -/
def gStar (ρ α δ t : ℝ) : ℝ := (1 + t) ^ α * Real.exp (-(δ * t ^ ρ))

/-- Its derivative on `(0,∞)`. -/
def gStarD (ρ α δ t : ℝ) : ℝ :=
  α * (1 + t) ^ (α - 1) * Real.exp (-(δ * t ^ ρ)) +
    (1 + t) ^ α * (Real.exp (-(δ * t ^ ρ)) * (-(δ * (ρ * t ^ (ρ - 1)))))

/-- Integrable majorant of `|g_*'|` on `(0,∞)`. -/
def gStarBound (ρ α δ t : ℝ) : ℝ :=
  α * Real.exp (-(δ * t ^ ρ)) +
    δ * ρ * (t ^ (ρ - 1) * Real.exp (-(δ * t ^ ρ)) +
      t ^ (ρ - 1 + α) * Real.exp (-(δ * t ^ ρ)))

/-- Integrability of `exp(-δ t^ρ)`, `t^s exp(-δ t^ρ)` on `(0,∞)` for `s > -1`. -/
theorem integrableOn_pow_exp {ρ δ s : ℝ} (hs : -1 < s) (hρ : 0 < ρ) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-(δ * t ^ ρ))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow hs hρ hδ
  simpa [neg_mul] using h

theorem integrableOn_gStar {ρ α δ : ℝ} (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    IntegrableOn (gStar ρ α δ) (Ioi 0) := by
  have h0 : IntegrableOn (fun t : ℝ => t ^ (0 : ℝ) * Real.exp (-(δ * t ^ ρ))) (Ioi 0) :=
    integrableOn_pow_exp (by norm_num) hρ hδ
  have hα : IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-(δ * t ^ ρ))) (Ioi 0) :=
    integrableOn_pow_exp (by linarith) hρ hδ
  have hsum := h0.add hα
  have hmeas : Measurable (gStar ρ α δ) := by
    unfold gStar
    exact ((measurable_const.add measurable_id).pow_const α).mul
      (Real.measurable_exp.comp ((measurable_id.pow_const ρ).const_mul δ).neg)
  refine Integrable.mono' hsum hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 ≤ t := le_of_lt ht
  have hexp : 0 ≤ Real.exp (-(δ * t ^ ρ)) := (Real.exp_pos _).le
  have hsub : (1 + t) ^ α ≤ 1 + t ^ α := by
    have := Real.rpow_add_le_add_rpow (a := 1) (b := t) zero_le_one ht0 hα0 hα1
    simpa [Real.one_rpow] using this
  have hpow0 : t ^ (0 : ℝ) = 1 := Real.rpow_zero t
  have hgnn : 0 ≤ gStar ρ α δ t := mul_nonneg (Real.rpow_nonneg (by linarith) _) hexp
  show ‖gStar ρ α δ t‖ ≤ t ^ (0 : ℝ) * Real.exp (-(δ * t ^ ρ)) + t ^ α * Real.exp (-(δ * t ^ ρ))
  rw [hpow0, Real.norm_of_nonneg hgnn]
  have hmul := mul_le_mul_of_nonneg_right hsub hexp
  unfold gStar
  linarith [hmul, show (1 + t ^ α) * Real.exp (-(δ * t ^ ρ)) =
    Real.exp (-(δ * t ^ ρ)) + t ^ α * Real.exp (-(δ * t ^ ρ)) by ring]

/-- Derivative of `g_*` on `(0,∞)`. -/
theorem gStar_hasDerivAt {ρ α δ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    HasDerivAt (gStar ρ α δ) (gStarD ρ α δ t) t := by
  have hpos : (0 : ℝ) < 1 + t := by linarith
  have hc : HasDerivAt (fun s : ℝ => (1 + s) ^ α) (1 * α * (1 + t) ^ (α - 1)) t := by
    have := ((hasDerivAt_id t).const_add 1).rpow_const (p := α) (Or.inl hpos.ne')
    simpa using this
  have h1 : HasDerivAt (fun s : ℝ => s ^ ρ) (ρ * t ^ (ρ - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have he : HasDerivAt (fun s : ℝ => Real.exp (-(δ * s ^ ρ)))
      (Real.exp (-(δ * t ^ ρ)) * (-(δ * (ρ * t ^ (ρ - 1))))) t :=
    ((h1.const_mul δ).neg).exp
  have hm := hc.mul he
  unfold gStar gStarD
  convert hm using 1
  ring

/-- Pointwise majorant: `|g_*'(t)| ≤ gStarBound(t)` on `(0,∞)`. -/
theorem abs_gStarD_le {ρ α δ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ : 0 < δ) (ht : 0 < t) : |gStarD ρ α δ t| ≤ gStarBound ρ α δ t := by
  set e := Real.exp (-(δ * t ^ ρ)) with he_def
  have he0 : 0 < e := Real.exp_pos _
  have hr : 0 < 1 + t := by linarith
  have hu : (1 + t) ^ (α - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hu0 : 0 ≤ (1 + t) ^ (α - 1) := Real.rpow_nonneg hr.le _
  have hsub : (1 + t) ^ α ≤ 1 + t ^ α := by
    have := Real.rpow_add_le_add_rpow (a := 1) (b := t) zero_le_one ht.le hα0 hα1
    simpa [Real.one_rpow] using this
  have hv0 : 0 ≤ (1 + t) ^ α := Real.rpow_nonneg hr.le _
  have hτ0 : 0 ≤ t ^ (ρ - 1) := Real.rpow_nonneg ht.le _
  have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht.le _
  have hsplit : t ^ (ρ - 1 + α) = t ^ (ρ - 1) * t ^ α := Real.rpow_add ht _ _
  set A := α * (1 + t) ^ (α - 1) * e with hA
  set X := (1 + t) ^ α * e * (δ * (ρ * t ^ (ρ - 1))) with hX
  have hD : gStarD ρ α δ t = A - X := by
    unfold gStarD; rw [hA, hX]; ring
  have hA0 : 0 ≤ A := by rw [hA]; exact mul_nonneg (mul_nonneg hα0 hu0) he0.le
  have hAle : A ≤ α * e := by
    rw [hA]
    have := mul_le_mul_of_nonneg_left hu hα0
    have := mul_le_mul_of_nonneg_right this he0.le
    linarith [this, show α * 1 * e = α * e by ring]
  have hK0 : 0 ≤ e * (δ * (ρ * t ^ (ρ - 1))) :=
    mul_nonneg he0.le (mul_nonneg hδ.le (mul_nonneg hρ0.le hτ0))
  have hXle : X ≤ δ * ρ * (t ^ (ρ - 1) * e + t ^ (ρ - 1 + α) * e) := by
    have c := mul_le_mul_of_nonneg_right hsub hK0
    rw [hsplit]
    calc X = (1 + t) ^ α * (e * (δ * (ρ * t ^ (ρ - 1)))) := by rw [hX]; ring
      _ ≤ (1 + t ^ α) * (e * (δ * (ρ * t ^ (ρ - 1)))) := c
      _ = δ * ρ * (t ^ (ρ - 1) * e + t ^ (ρ - 1) * t ^ α * e) := by ring
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (mul_nonneg hv0 he0.le) (mul_nonneg hδ.le (mul_nonneg hρ0.le hτ0))
  have hY0 : 0 ≤ δ * ρ * (t ^ (ρ - 1) * e + t ^ (ρ - 1 + α) * e) := by
    rw [hsplit]
    exact mul_nonneg (mul_nonneg hδ.le hρ0.le)
      (add_nonneg (mul_nonneg hτ0 he0.le) (mul_nonneg (mul_nonneg hτ0 htα) he0.le))
  rw [hD, gStarBound, abs_le]
  constructor
  · linarith [hXle, hA0, hY0, mul_nonneg hα0 he0.le]
  · linarith [hAle, hY0, hA0]

/-- The majorant is integrable on `(0,∞)`. -/
theorem integrableOn_gStarBound {ρ α δ : ℝ} (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hδ : 0 < δ) :
    IntegrableOn (gStarBound ρ α δ) (Ioi 0) := by
  have h0 : IntegrableOn (fun t : ℝ => Real.exp (-(δ * t ^ ρ))) (Ioi 0) := by
    simpa [Real.rpow_zero] using integrableOn_pow_exp (s := 0) (by norm_num) hρ hδ
  have h1 := integrableOn_pow_exp (s := ρ - 1) (by linarith) hρ hδ
  have h2 := integrableOn_pow_exp (s := ρ - 1 + α) (by linarith) hρ hδ
  exact (h0.const_mul α).add ((h1.add h2).const_mul (δ * ρ))

/-- `|g_*'|` is integrable on `(0,∞)`, i.e. `V = ∫_0^∞ |g_*'|` is finite. -/
theorem integrableOn_abs_gStarD {ρ α δ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => |gStarD ρ α δ t|) (Ioi 0) := by
  have hm : Measurable (gStarD ρ α δ) := by
    unfold gStarD
    fun_prop
  refine Integrable.mono' (integrableOn_gStarBound hρ0 hα0 hδ)
    (continuous_abs.measurable.comp hm).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  simp only [Real.norm_eq_abs, abs_abs]
  exact abs_gStarD_le hρ0 hρ1 hα0 hα1 hδ ht

end NlsGge.Signed.CovarianceAux

end
