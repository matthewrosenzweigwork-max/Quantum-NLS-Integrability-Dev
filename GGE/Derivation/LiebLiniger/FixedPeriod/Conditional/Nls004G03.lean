import LiebLiniger.FixedPeriod.Conditional.Nls004G01
import NlsGge.Measure.CountableSupport

/-! Polynomial growth of the geometric rates and summability of their reciprocals.
The proof uses a single nonnegative term of the complete G01 series. -/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.Weights

private theorem jn_eq_japaneseBracket (n : ℤ) :
    jn n = NlsGge.Pilot.japaneseBracket n := rfl

private theorem geometricTerm_le_rate
    {b lo up : ℝ} (hlo : 0 < lo) (hlu : lo ≤ up) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (n : ℤ) (j : ℕ) :
    alpha b d.val j * (2 * Real.pi * (n : ℝ)) ^ (2 * j) ≤ rate b d.val n := by
  have hs := V_hasSum_geometric lo up b hlo hlu d (2 * Real.pi * (n : ℝ))
  have hnonneg (m : ℕ) : 0 ≤ alpha b d.val m * (2 * Real.pi * (n : ℝ)) ^ (2 * m) := by
    have hcoef : 0 < d.val m := lt_of_lt_of_le hlo (d.property.2.2 m).1
    have hbpow : 0 ≤ b ^ (2 * m) := pow_nonneg hb.le _
    have hden : 0 < (Nat.factorial m : ℝ) ^ 4 := by positivity
    have halpha : 0 ≤ alpha b d.val m := by
      unfold alpha
      exact div_nonneg (mul_nonneg hcoef.le hbpow) hden.le
    have hmon : 0 ≤ (2 * Real.pi * (n : ℝ)) ^ (2 * m) := by
      rw [show 2 * m = m * 2 by omega, pow_mul]
      exact sq_nonneg _
    exact mul_nonneg halpha hmon
  calc
    alpha b d.val j * (2 * Real.pi * (n : ℝ)) ^ (2 * j)
        ≤ ∑' m : ℕ, alpha b d.val m * (2 * Real.pi * (n : ℝ)) ^ (2 * m) :=
          hs.summable.le_tsum j (fun m _ => hnonneg m)
    _ = V b d.val (2 * Real.pi * (n : ℝ)) := hs.tsum_eq
    _ = rate b d.val n := rfl

private theorem alpha_lower
    {b lo up : ℝ} (_hlo : 0 < lo) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (j : ℕ) :
    lo * b ^ (2 * j) / (Nat.factorial j : ℝ) ^ 4 ≤ alpha b d.val j := by
  have hcoef : lo ≤ d.val j := (d.property.2.2 j).1
  have hbpow : 0 ≤ b ^ (2 * j) := by positivity
  have hden : 0 ≤ (Nat.factorial j : ℝ) ^ 4 := by positivity
  unfold alpha
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef hbpow) hden

private theorem rate_lower_single_term
    {b lo up : ℝ} (hlo : 0 < lo) (hlu : lo ≤ up) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (k : ℕ) (n : ℤ) :
    (lo * b ^ (2 * k) * (2 * Real.pi) ^ (2 * k) /
      (Nat.factorial k : ℝ) ^ 4) * |(n : ℝ)| ^ (2 * k) ≤ rate b d.val n := by
  have hα := alpha_lower hlo hb d k
  have hsingle := geometricTerm_le_rate hlo hlu hb d n k
  have hpower : (2 * Real.pi * (n : ℝ)) ^ (2 * k) =
      (2 * Real.pi) ^ (2 * k) * |(n : ℝ)| ^ (2 * k) := by
    rw [mul_pow]
    have heven : (n : ℝ) ^ (2 * k) = |(n : ℝ)| ^ (2 * k) := by
      calc
        (n : ℝ) ^ (2 * k) = |(n : ℝ) ^ (2 * k)| :=
          (abs_of_nonneg (by
            rw [show 2 * k = k * 2 by omega, pow_mul]
            exact sq_nonneg _)).symm
        _ = |(n : ℝ)| ^ (2 * k) := abs_pow _ _
    rw [heven]
  have hscale : 0 ≤ (2 * Real.pi) ^ (2 * k) * |(n : ℝ)| ^ (2 * k) := by positivity
  calc
    (lo * b ^ (2 * k) * (2 * Real.pi) ^ (2 * k) /
        (Nat.factorial k : ℝ) ^ 4) * |(n : ℝ)| ^ (2 * k)
        = (lo * b ^ (2 * k) / (Nat.factorial k : ℝ) ^ 4) *
            ((2 * Real.pi) ^ (2 * k) * |(n : ℝ)| ^ (2 * k)) := by ring
    _ ≤ alpha b d.val k *
          ((2 * Real.pi) ^ (2 * k) * |(n : ℝ)| ^ (2 * k)) :=
        mul_le_mul_of_nonneg_right hα hscale
    _ = alpha b d.val k * (2 * Real.pi * (n : ℝ)) ^ (2 * k) := by rw [← hpower]
    _ ≤ rate b d.val n := hsingle

private theorem rate_scale_pos
    {b lo : ℝ} (hlo : 0 < lo) (hb : 0 < b) (k : ℕ) :
    0 < lo * b ^ (2 * k) * (2 * Real.pi) ^ (2 * k) /
      (Nat.factorial k : ℝ) ^ 4 := by positivity

private theorem rate_lower_at_zero
    {b lo up : ℝ} (hlo : 0 < lo) (hlu : lo ≤ up) (hb : 0 < b)
    (d : BoundedCoefficients lo up) : lo ≤ rate b d.val 0 := by
  have hsingle := geometricTerm_le_rate hlo hlu hb d 0 0
  have hcoef : lo ≤ d.val 0 := (d.property.2.2 0).1
  have hterm : d.val 0 ≤ rate b d.val 0 := by
    simpa [alpha, rate, V] using hsingle
  exact hcoef.trans hterm

/-- Uniform polynomial domination of the geometric rates.  The constant depends
on the fixed scale, the lower coefficient bound, and the requested exponent;
it is selected before the coefficient sequence and frequency. -/
theorem polynomial_rate_dominates
    {b lo up : ℝ} (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (p : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : BoundedCoefficients lo up) (n : ℤ),
      jn n ^ p ≤ C * rate b d.val n := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((p + 2) / 2)
  have hk' : p + 2 < 2 * (k : ℝ) := by linarith
  let K : ℝ := lo * b ^ (2 * k) * (2 * Real.pi) ^ (2 * k) /
    (Nat.factorial k : ℝ) ^ 4
  have hK : 0 < K := rate_scale_pos hlo hb k
  let C : ℝ := max (1 / lo) ((2 : ℝ) ^ k / K)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro d n
  by_cases hn : n = 0
  · subst n
    have hjn : jn 0 = 1 := by simp [jn]
    have hrate := rate_lower_at_zero hlo hlu hb d
    rw [hjn]
    rw [Real.one_rpow]
    have hinv : 0 ≤ 1 / lo := by positivity
    have hprod : (1 / lo) * lo = 1 := by field_simp [ne_of_gt hlo]
    have hmul := mul_le_mul_of_nonneg_left hrate hinv
    have hfirst : 1 ≤ (1 / lo) * rate b d.val 0 := by
      calc
        1 = (1 / lo) * lo := hprod.symm
        _ ≤ (1 / lo) * rate b d.val 0 := hmul
    have hratepos : 0 < rate b d.val 0 := lt_of_lt_of_le hlo hrate
    calc
      1 ≤ (1 / lo) * rate b d.val 0 := hfirst
      _ ≤ C * rate b d.val 0 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hratepos.le
  · have hnabs : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have hjpos : 0 < jn n := by
      rw [jn_eq_japaneseBracket]
      exact japaneseBracket_pos n
    have hjone : 1 ≤ jn n := by
      rw [jn_eq_japaneseBracket]
      exact japaneseBracket_one_le n
    have hjupper : jn n ≤ Real.sqrt 2 * |(n : ℝ)| := by
      have hsqjn : (jn n) ^ 2 = 1 + (n : ℝ) ^ 2 := by
        simp only [jn, Real.sq_sqrt (by positivity : 0 ≤ 1 + (n : ℝ) ^ 2)]
      have hsqright : (Real.sqrt 2 * |(n : ℝ)|) ^ 2 = 2 * (n : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)), sq_abs]
      have hsqineq : 1 + (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by
        nlinarith [hnabs, sq_abs (n : ℝ), sq_nonneg (|(n : ℝ)| - 1)]
      have hright : 0 ≤ Real.sqrt 2 * |(n : ℝ)| := by positivity
      nlinarith [hsqjn, hsqright]
    have hpow : jn n ^ p ≤ jn n ^ (2 * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hjone (by linarith)
    have hcastpow : jn n ^ (2 * (k : ℝ)) = jn n ^ (2 * k) := by
      calc
        jn n ^ (2 * (k : ℝ)) = jn n ^ (((2 * k : ℕ) : ℝ)) := by
          congr 1
          push_cast
          ring
        _ = jn n ^ (2 * k) := Real.rpow_natCast _ _
    have hpow_nat : jn n ^ (2 * k) ≤ (Real.sqrt 2 * |(n : ℝ)|) ^ (2 * k) :=
      pow_le_pow_left₀ (le_of_lt hjpos) hjupper (2 * k)
    have hsqrt : (Real.sqrt 2) ^ (2 * k) = (2 : ℝ) ^ k := by
      calc
        (Real.sqrt 2) ^ (2 * k) = (Real.sqrt 2) ^ (k * 2) := by congr 1 <;> omega
        _ = ((Real.sqrt 2) ^ 2) ^ k := by
          rw [← pow_mul]
          congr 1
          omega
        _ = (2 : ℝ) ^ k := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    have hpowbound : jn n ^ p ≤ (2 : ℝ) ^ k * |(n : ℝ)| ^ (2 * k) := by
      calc
        jn n ^ p ≤ jn n ^ (2 * (k : ℝ)) := hpow
        _ = jn n ^ (2 * k) := hcastpow
        _ ≤ (Real.sqrt 2 * |(n : ℝ)|) ^ (2 * k) := hpow_nat
        _ = (2 : ℝ) ^ k * |(n : ℝ)| ^ (2 * k) := by rw [mul_pow, hsqrt]
    have hrate := rate_lower_single_term hlo hlu hb d k n
    have hmid : (2 : ℝ) ^ k * |(n : ℝ)| ^ (2 * k) ≤ ((2 : ℝ) ^ k / K) * rate b d.val n := by
      have hfac : 0 ≤ (2 : ℝ) ^ k / K := div_nonneg (by positivity) hK.le
      have hmul := mul_le_mul_of_nonneg_left hrate hfac
      have heq : ((2 : ℝ) ^ k / K) * (K * |(n : ℝ)| ^ (2 * k)) =
          (2 : ℝ) ^ k * |(n : ℝ)| ^ (2 * k) := by
        field_simp [ne_of_gt hK]
      rw [← heq]
      exact hmul
    calc
      jn n ^ p ≤ (2 : ℝ) ^ k * |(n : ℝ)| ^ (2 * k) := hpowbound
      _ ≤ ((2 : ℝ) ^ k / K) * rate b d.val n := hmid
      _ ≤ C * rate b d.val n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (V_pos lo up b hlo hlu d (2 * Real.pi * (n : ℝ))))

/-- Every real polynomial power divided by the geometric rate is summable,
including the zero frequency. -/
theorem summable_reciprocal_rate
    {b lo up : ℝ} (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (p : ℝ) (d : BoundedCoefficients lo up) :
    Summable (fun n : ℤ => jn n ^ p / rate b d.val n) := by
  obtain ⟨C, hC, hcmp⟩ := polynomial_rate_dominates hb hlo hlu (p + 2)
  have hbr : Summable (fun n : ℤ => Real.rpow (jn n) (-2)) := by
    refine (NlsGge.Measure.summable_japaneseBracket_rpow_neg 2 (by norm_num)).congr ?_
    intro n
    rw [jn_eq_japaneseBracket]
  have hbase := hbr.mul_left C
  refine Summable.of_nonneg_of_le
    (fun n : ℤ => div_nonneg (Real.rpow_nonneg (le_of_lt (by rw [jn_eq_japaneseBracket]; exact japaneseBracket_pos n)) p)
      (le_of_lt (V_pos lo up b hlo hlu d (2 * Real.pi * (n : ℝ)))))
    (fun n : ℤ => ?_) hbase
  have hrate : 0 < rate b d.val n := V_pos lo up b hlo hlu d (2 * Real.pi * (n : ℝ))
  have hpowpos : 0 < Real.rpow (jn n) (-2) := Real.rpow_pos_of_pos (by rw [jn_eq_japaneseBracket]; exact japaneseBracket_pos n) _
  have hmul := mul_le_mul_of_nonneg_right (hcmp d n) hpowpos.le
  have hpowid : Real.rpow (jn n) (p + 2) * Real.rpow (jn n) (-2) = Real.rpow (jn n) p := by
    calc
      Real.rpow (jn n) (p + 2) * Real.rpow (jn n) (-2) =
          Real.rpow (jn n) ((p + 2) + (-2)) :=
        (Real.rpow_add (by rw [jn_eq_japaneseBracket]; exact japaneseBracket_pos n) (p + 2) (-2)).symm
      _ = Real.rpow (jn n) p := by congr 1 <;> ring
  have hnum : jn n ^ p ≤ rate b d.val n * (C * jn n ^ (-2 : ℝ)) := by
    calc
      jn n ^ p = Real.rpow (jn n) (p + 2) * Real.rpow (jn n) (-2) := hpowid.symm
      _ ≤ C * rate b d.val n * Real.rpow (jn n) (-2) := hmul
      _ = rate b d.val n * (C * Real.rpow (jn n) (-2)) := by ring
  rw [div_le_iff₀ hrate]
  calc
    jn n ^ p ≤ rate b d.val n * (C * Real.rpow (jn n) (-2)) := hnum
    _ = (C * Real.rpow (jn n) (-2)) * rate b d.val n := by ring

end LiebLiniger.FixedPeriod.Conditional.Nls004
