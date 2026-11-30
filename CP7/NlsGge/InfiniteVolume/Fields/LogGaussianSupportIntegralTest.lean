import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Generic logarithmic integral test

These lemmas do not depend on any unreviewed logarithmic field-space statement.
They isolate the elementary threshold used by the ST-08 support proof.
-/

set_option autoImplicit false
open MeasureTheory Set

namespace NlsGge.Thermodynamic.LogIntegralTest

/-- The logarithmic integral test, by the change of variable `y = log x`.
The integrand is real and nonnegative on the stated interval; integrability,
rather than a totalized integral value, records the exact threshold. -/
theorem integrableOn_inv_mul_log_rpow_iff {a : ℝ} (ha : 1 < a) (q : ℝ) :
    IntegrableOn (fun x : ℝ => x⁻¹ * (Real.log x) ^ (-q)) (Ioi a) ↔ 1 < q := by
  have hlog : 0 < Real.log a := Real.log_pos ha
  have h := (integrableOn_comp_log_Ioi (fun y : ℝ => y ^ (-q))
    (lt_trans zero_lt_one ha)).trans (integrableOn_Ioi_rpow_iff hlog)
  simpa only [smul_eq_mul, neg_lt_neg_iff] using h

/-- At the harmonic logarithmic endpoint the positive integral diverges. -/
theorem not_integrableOn_inv_mul_log_inv {a : ℝ} (ha : 1 < a) :
    ¬ IntegrableOn (fun x : ℝ => x⁻¹ * (Real.log x)⁻¹) (Ioi a) := by
  simpa only [Real.rpow_neg_one] using (not_congr (integrableOn_inv_mul_log_rpow_iff ha 1)).mpr (lt_irrefl 1)

/-- The unweighted harmonic series diverges; the totalized real `tsum` is
intentionally not used as an infinite energy. -/
theorem not_summable_harmonic : ¬ Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
  simpa using Real.not_summable_one_div_natCast

/-- Exact natural-number logarithmic series test. The finitely many totalized
values at `n = 0, 1` do not change summability. -/
theorem summable_inv_mul_log_rpow_iff (q : ℝ) :
    Summable (fun n : ℕ => (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-q)) ↔ 1 < q := by
  by_cases hq : 0 ≤ q
  · let f : ℝ → ℝ := fun x => x⁻¹ * (Real.log x) ^ (-q)
    have hnonneg : ∀ x ∈ Ioi (2 : ℝ), 0 ≤ f x := by
      intro x hx
      change 2 < x at hx
      exact mul_nonneg (inv_nonneg.mpr (by linarith [hx]))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith [hx])) _)
    have hanti : AntitoneOn f (Ici (2 : ℝ)) := by
      intro x hx y hy hxy
      change 2 ≤ x at hx
      change 2 ≤ y at hy
      have hxpos : 0 < x := by linarith [hx]
      have hxlog : 0 < Real.log x := Real.log_pos (by linarith [hx])
      apply mul_le_mul (inv_anti₀ hxpos hxy)
      · exact Real.rpow_le_rpow_of_nonpos hxlog
          (Real.log_le_log hxpos hxy) (neg_nonpos.mpr hq)
      · exact Real.rpow_nonneg (Real.log_nonneg (by linarith : 1 ≤ y)) _
      · exact inv_nonneg.mpr hxpos.le
    have hiff : Summable (fun n : ℕ => f n) ↔ IntegrableOn f (Ioi (2 : ℝ)) := by
      constructor
      · intro hs
        exact hanti.integrableOn_Ioi_of_summable_comp_add
          ((summable_nat_add_iff 2).mpr hs) hnonneg
      · intro hi
        exact hanti.summable_of_integrableOn_Ioi hi hnonneg
    exact hiff.trans (integrableOn_inv_mul_log_rpow_iff (by norm_num) q)
  · have hqneg : q < 0 := lt_of_not_ge hq
    constructor
    · intro hs
      have hlarge : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) :=
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
      have hh : Summable (fun n : ℕ => (n : ℝ)⁻¹) :=
        hs.of_norm_bounded_eventually_nat (by
          filter_upwards [hlarge] with n hn
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
          have hw : 1 ≤ Real.log (n : ℝ) ^ (-q) :=
            Real.one_le_rpow hn (neg_nonneg.mpr hqneg.le)
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (Nat.cast_nonneg n)))
      exact False.elim (not_summable_harmonic hh)
    · intro h
      linarith

/-- Finiteness of the extended nonnegative sum, rather than a totalized real
sum, has exactly the same threshold. -/
theorem tsum_ofReal_inv_mul_log_rpow_lt_top_iff (q : ℝ) :
    (∑' n : ℕ, ENNReal.ofReal ((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-q))) < ⊤ ↔
      1 < q := by
  have hnonneg (n : ℕ) : 0 ≤ (n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-q) := by
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    apply Real.rpow_nonneg
    cases n with
    | zero => simp only [Nat.cast_zero, Real.log_zero, le_refl]
    | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  rw [lt_top_iff_ne_top]
  have hiff := ENNReal.tsum_coe_ne_top_iff_summable_coe
    (f := fun n : ℕ => ((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-q)).toNNReal)
  simp only [Real.coe_toNNReal _ (hnonneg _)] at hiff
  exact hiff.trans (summable_inv_mul_log_rpow_iff q)

/-- Below and at the endpoint the extended nonnegative sum is infinite. -/
theorem tsum_ofReal_inv_mul_log_rpow_eq_top {q : ℝ} (hq : q ≤ 1) :
    (∑' n : ℕ, ENNReal.ofReal ((n : ℝ)⁻¹ * (Real.log (n : ℝ)) ^ (-q))) = ⊤ := by
  apply top_unique
  exact le_of_not_gt (fun h => (not_lt.mpr hq)
    ((tsum_ofReal_inv_mul_log_rpow_lt_top_iff q).mp h))

end NlsGge.Thermodynamic.LogIntegralTest
