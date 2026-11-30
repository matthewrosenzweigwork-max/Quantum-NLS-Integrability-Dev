import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# HI-01 generic helpers (hard-chain, round 48): the regularized Grönwall step of `proof:HI-01`

* `le_mul_exp_integral_of_abs_deriv_le`: a positive `C¹` function with `|z'| ≤ λ z` almost everywhere on
  `J = [a,b]`, `λ` integrable, satisfies `z t ≤ z s · exp ∫_J λ` for all `s, t ∈ J`

  either direction from `t_*` gives ...").
* `mul_log_pow_le`: `y log_+^{2d}(1/y) ≤ K^{2d}(y + e^{-K})` for `y ≥ 0`, `K ≥ 2d`
  (`:430-438`, with `K = κH`).  Proved by `1 + x ≤ eˣ` instead of the source's monotonicity of
  `s log^{2d}(1/s)`; the two are equivalent elementary facts (recorded for review).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

theorem le_mul_exp_integral_of_abs_deriv_le {z z' lam : ℝ → ℝ} {a b : ℝ}
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (z' t) t) (hz' : ContinuousOn z' (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < z t) (hlam : IntegrableOn lam (Icc a b))
    (hle : ∀ᵐ t ∂volume, t ∈ Icc a b → |z' t| ≤ lam t * z t) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, z t ≤ z s * Real.exp (∫ x in Icc a b, lam x) := by
  intro s hs t ht
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hzc : ContinuousOn z (Icc a b) := fun x hx => (hz x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun x => z' x / z x) (uIcc s t) :=
    (hz'.mono hsub).div (hzc.mono hsub) fun x hx => (hpos x (hsub hx)).ne'
  have hlog : ∀ x ∈ uIcc s t, HasDerivAt (fun y => Real.log (z y)) (z' x / z x) x :=
    fun x hx => (hz x (hsub hx)).log (hpos x (hsub hx)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog (hfc.intervalIntegrable)
  have hnn : ∀ᵐ x ∂volume, x ∈ Icc a b → 0 ≤ lam x := by
    filter_upwards [hle] with x hx hxJ
    have h1 := (abs_nonneg _).trans (hx hxJ)
    exact nonneg_of_mul_nonneg_left h1 (hpos x hxJ)
  have hbound : |∫ x in s..t, z' x / z x| ≤ ∫ x in Icc a b, lam x := by
    rw [← Real.norm_eq_abs, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint : IntegrableOn (fun x => ‖z' x / z x‖) (uIoc s t) :=
      ((hfc.norm).integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
    have hJ : uIoc s t ⊆ Icc a b := uIoc_subset_uIcc.trans hsub
    calc ∫ x in uIoc s t, ‖z' x / z x‖ ≤ ∫ x in uIoc s t, lam x := by
          refine setIntegral_mono_on_ae hint (hlam.mono_set hJ) measurableSet_uIoc ?_
          filter_upwards [hle] with x hx hxs
          have hxJ := hJ hxs
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos x hxJ), div_le_iff₀ (hpos x hxJ)]
          exact hx hxJ
      _ ≤ ∫ x in Icc a b, lam x :=
          setIntegral_mono_set hlam (by
            rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
            exact hnn.mono fun x hx hxJ => hx hxJ) (Filter.Eventually.of_forall hJ)
  have hlt : Real.log (z t) ≤ Real.log (z s) + ∫ x in Icc a b, lam x := by
    have := (le_abs_self _).trans hbound
    rw [hftc] at this
    linarith
  have hzt := hpos t ht
  have hzs := hpos s hs
  calc z t = Real.exp (Real.log (z t)) := (Real.exp_log hzt).symm
    _ ≤ Real.exp (Real.log (z s) + ∫ x in Icc a b, lam x) := Real.exp_le_exp.mpr hlt
    _ = z s * Real.exp (∫ x in Icc a b, lam x) := by rw [Real.exp_add, Real.exp_log hzs]

/-- `y log_+^{2d}(1/y) ≤ K^{2d}(y + e^{-K})` for `y ≥ 0` and `K ≥ 2d` (`log_+(1/y) = max 0 (−log y)`). -/
theorem mul_log_pow_le (d : ℕ) {K y : ℝ} (hK : 2 * (d : ℝ) ≤ K) (hy : 0 ≤ y) :
    y * (max 0 (-Real.log y)) ^ (2 * d) ≤ K ^ (2 * d) * (y + Real.exp (-K)) := by
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hE : 0 < Real.exp (-K) := Real.exp_pos _
  rcases le_or_gt (Real.exp (-K)) y with h | h
  · -- `−log y ≤ K`
    have hy0 : 0 < y := hE.trans_le h
    have hl : -Real.log y ≤ K := by
      have := Real.log_le_log hE h
      rw [Real.log_exp] at this; linarith
    have hm : max 0 (-Real.log y) ≤ K := max_le hK0 hl
    calc y * (max 0 (-Real.log y)) ^ (2 * d) ≤ y * K ^ (2 * d) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) hm _) hy
      _ ≤ K ^ (2 * d) * (y + Real.exp (-K)) := by nlinarith [pow_nonneg hK0 (2 * d)]
  · rcases hy.eq_or_lt with h0 | hy0
    · rw [← h0]; simp only [zero_mul]; positivity
    -- `w = −log y > K`
    set w := -Real.log y with hw
    have hyw : y = Real.exp (-w) := by rw [hw, neg_neg, Real.exp_log hy0]
    have hKw : K < w := by
      have := Real.log_lt_log hy0 h
      rw [Real.log_exp] at this; linarith
    have hw0 : 0 ≤ w := hK0.trans hKw.le
    have hm : max 0 w = w := max_eq_right hw0
    rw [hm]
    -- `e^{-w} w^{2d} ≤ e^{-K} K^{2d}`
    have key : Real.exp (-w) * w ^ (2 * d) ≤ Real.exp (-K) * K ^ (2 * d) := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp only [mul_zero, pow_zero, mul_one]
        exact Real.exp_le_exp.mpr (by linarith)
      have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
      -- `(w/K)^{2d} ≤ (exp((w−K)/K))^{2d} = exp(2d(w−K)/K) ≤ exp(w−K)`
      have h1 : w / K ≤ Real.exp ((w - K) / K) := by
        have := Real.add_one_le_exp ((w - K) / K)
        have e : (w - K) / K + 1 = w / K := by field_simp; ring
        linarith
      have h2 : (w / K) ^ (2 * d) ≤ Real.exp ((w - K) / K) ^ (2 * d) :=
        pow_le_pow_left₀ (div_nonneg hw0 hKpos.le) h1 _
      have h3 : Real.exp ((w - K) / K) ^ (2 * d) ≤ Real.exp (w - K) := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hwK : 0 ≤ w - K := by linarith
        rw [mul_div_assoc']
        rw [div_le_iff₀ hKpos]
        push_cast
        nlinarith
      have h4 : w ^ (2 * d) ≤ K ^ (2 * d) * Real.exp (w - K) := by
        have := h2.trans h3
        rw [div_pow, div_le_iff₀ (by positivity)] at this
        linarith
      calc Real.exp (-w) * w ^ (2 * d) ≤ Real.exp (-w) * (K ^ (2 * d) * Real.exp (w - K)) :=
            mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
        _ = Real.exp (-K) * K ^ (2 * d) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
    rw [hyw]
    calc Real.exp (-w) * w ^ (2 * d) ≤ Real.exp (-K) * K ^ (2 * d) := key
      _ ≤ K ^ (2 * d) * (Real.exp (-w) + Real.exp (-K)) := by
          nlinarith [pow_nonneg hK0 (2 * d), Real.exp_pos (-w)]

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
