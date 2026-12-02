import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import NlsGge.Schur.ActualSchurBallConstants38V1

/-!
# NLS-004 G08 P5: geometric low-mode product (cut (iv), support only)

Direct port of `NlsGge.Schur.ballLowProduct_le38` to the geometric symbol.
The bounded base sequence `d.val` with values in `[lo, up]` is the only coefficient
input; the symbol at the mode `n` is `rate b d.val n = weight d.val (b * (2π n))`.
The size bound is `weight_upper` applied at the argument `b * (2π n)`, whose
absolute value is at most `2π b M` on the low modes `|n| ≤ M`.

The constant `geomLowConstant b A up` depends on `b`, `A` and `up` only.

This file makes no acceptance claim; it requires an independent review.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot

/-- The explicit low-mode constant `(2A+3)(2+|log up|+4√(2πb(A+1)))`. -/
def geomLowConstant (b A up : ℝ) : ℝ :=
  (2 * A + 3) * (2 + |Real.log up| + 4 * Real.sqrt (2 * Real.pi * b * (A + 1)))

theorem geomLowConstant_nonneg (b A up : ℝ) (hA : 1 ≤ A) :
    0 ≤ geomLowConstant b A up := by
  unfold geomLowConstant
  exact mul_nonneg (by linarith) (by positivity)

theorem geom_ballLowProduct_le {ι : Type*} (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo)
    (hlu : lo ≤ up) (d : BoundedCoefficients lo up) (A R : ℝ) (hA : 1 ≤ A) (hR : 1 ≤ R)
    (M : ℕ) (hM : (M : ℝ) ≤ A * R ^ 6 + 1) (s : Finset ι) (n : ι → ℤ)
    (hn : ∀ i ∈ s, |n i| ≤ (M : ℤ)) (hcard : (s.card : ℝ) ≤ 2 * M + 1) :
    ∏ i ∈ s, (R ^ 2 * rate b d.val (n i)) ≤
      Real.exp (geomLowConstant b A up * (1 + R) ^ 9) := by
  have hcp : 0 < up := lt_of_lt_of_le hlo hlu
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the exponent of the per-mode bound
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = 2 * Real.log R + |Real.log up| + 4 * Real.sqrt (2 * Real.pi * b * M) := ⟨_, rfl⟩
  -- per-factor bound
  have hfac : ∀ i ∈ s, R ^ 2 * rate b d.val (n i) ≤ Real.exp K := by
    intro i hi
    have hw := NlsGge.Weights.weight_upper lo up d.val hlo
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2)
      (b * (2 * Real.pi * (n i : ℝ)))
    have hni : |(n i : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hn i hi
    have h2 : (0 : ℝ) ≤ 2 * Real.pi * b := by positivity
    have habs : |b * (2 * Real.pi * (n i : ℝ))| ≤ 2 * Real.pi * b * M := by
      rw [abs_mul, abs_of_pos hb, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [mul_le_mul_of_nonneg_left hni h2]
    have hsq : Real.sqrt |b * (2 * Real.pi * (n i : ℝ))| ≤ Real.sqrt (2 * Real.pi * b * M) :=
      Real.sqrt_le_sqrt habs
    have hcpl : up ≤ Real.exp |Real.log up| := by
      calc up = Real.exp (Real.log up) := (Real.exp_log hcp).symm
        _ ≤ Real.exp |Real.log up| := Real.exp_le_exp.mpr (le_abs_self _)
    have hR2 : R ^ 2 = Real.exp (2 * Real.log R) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < R ^ 2), Real.log_pow]
      push_cast
      ring_nf
    calc R ^ 2 * rate b d.val (n i)
        = R ^ 2 * NlsGge.Weights.weight d.val (b * (2 * Real.pi * (n i : ℝ))) := rfl
      _ ≤ R ^ 2 * (up * Real.exp (4 * Real.sqrt |b * (2 * Real.pi * (n i : ℝ))|)) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = Real.exp (2 * Real.log R) * (up * Real.exp (4 * Real.sqrt |b * (2 * Real.pi * (n i : ℝ))|)) := by
          rw [hR2]
      _ ≤ Real.exp (2 * Real.log R) *
            (Real.exp |Real.log up| * Real.exp (4 * Real.sqrt (2 * Real.pi * b * M))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact mul_le_mul hcpl (Real.exp_le_exp.mpr (by linarith [hsq])) (Real.exp_pos _).le
            (Real.exp_pos _).le
      _ = Real.exp K := by
          rw [hK, ← Real.exp_add, ← Real.exp_add]
          ring_nf
  have hpos : ∀ i ∈ s, 0 ≤ R ^ 2 * rate b d.val (n i) := by
    intro i _
    have h := NlsGge.Weights.weight_pos lo up d.val hlo
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2)
      (b * (2 * Real.pi * (n i : ℝ)))
    exact mul_nonneg (sq_nonneg R) h.le
  have hprod : ∏ i ∈ s, (R ^ 2 * rate b d.val (n i)) ≤ Real.exp K ^ s.card := by
    calc ∏ i ∈ s, (R ^ 2 * rate b d.val (n i)) ≤ ∏ _i ∈ s, Real.exp K :=
          Finset.prod_le_prod₀ hpos hfac
      _ = Real.exp K ^ s.card := by simp
  rw [← Real.exp_nat_mul] at hprod
  refine le_trans hprod (Real.exp_le_exp.mpr ?_)
  -- arithmetic: card * K ≤ geomLowConstant * (1+R)^9
  have hK0 : 0 ≤ K := by
    have := Real.log_nonneg hR
    have := abs_nonneg (Real.log up)
    have := Real.sqrt_nonneg (2 * Real.pi * b * M)
    rw [hK]
    linarith
  have hlogR : Real.log R ≤ R := by
    have := Real.log_le_sub_one_of_pos hR0
    linarith
  have h3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR
  have h6 : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ hR
  have hR3 : R ≤ R ^ 3 := by
    have h2 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
    nlinarith
  have hM1 : (M : ℝ) ≤ (A + 1) * R ^ 6 := by nlinarith
  have hR6 : Real.sqrt (R ^ 6) = R ^ 3 := by
    rw [show R ^ 6 = (R ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hpb : (0 : ℝ) ≤ 2 * Real.pi * b := by positivity
  have hsqM : Real.sqrt (2 * Real.pi * b * M) ≤
      Real.sqrt (2 * Real.pi * b * (A + 1)) * R ^ 3 := by
    calc Real.sqrt (2 * Real.pi * b * M)
        ≤ Real.sqrt (2 * Real.pi * b * (A + 1) * R ^ 6) := by
          apply Real.sqrt_le_sqrt
          linarith [mul_le_mul_of_nonneg_left hM1 hpb]
      _ = Real.sqrt (2 * Real.pi * b * (A + 1)) * R ^ 3 := by
          rw [Real.sqrt_mul (by positivity), hR6]
  have hcard' : (s.card : ℝ) ≤ (2 * A + 3) * R ^ 6 := by
    nlinarith
  have hKb : K ≤ (2 + |Real.log up| + 4 * Real.sqrt (2 * Real.pi * b * (A + 1))) * R ^ 3 := by
    have e : (2 + |Real.log up| + 4 * Real.sqrt (2 * Real.pi * b * (A + 1))) * R ^ 3 =
        2 * R ^ 3 + |Real.log up| * R ^ 3 + 4 * (Real.sqrt (2 * Real.pi * b * (A + 1)) * R ^ 3) := by
      ring
    have hA1 : |Real.log up| ≤ |Real.log up| * R ^ 3 :=
      le_mul_of_one_le_right (abs_nonneg _) h3
    rw [hK, e]
    linarith [hlogR, hR3, hA1, hsqM]
  have hnn : 0 ≤ (2 * A + 3) * R ^ 6 := mul_nonneg (by linarith) (by positivity)
  have hG0 : 0 ≤ geomLowConstant b A up := geomLowConstant_nonneg b A up hA
  calc (s.card : ℝ) * K
      ≤ ((2 * A + 3) * R ^ 6) *
          ((2 + |Real.log up| + 4 * Real.sqrt (2 * Real.pi * b * (A + 1))) * R ^ 3) :=
        mul_le_mul hcard' hKb hK0 hnn
    _ = geomLowConstant b A up * R ^ 9 := by
        unfold geomLowConstant
        ring
    _ ≤ geomLowConstant b A up * (1 + R) ^ 9 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0.le (by linarith) 9) hG0

end LiebLiniger.FixedPeriod.Conditional.Nls004
