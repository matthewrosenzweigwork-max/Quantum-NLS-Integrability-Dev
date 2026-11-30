import Mathlib

/-!
# Factorial ratios for the energy comparison (MO-09 helper, stage 1 C)


exact factorial ratios `eq:C07-energy-ratios` (lines 150-161 of the same file):
`A_j = w_j / sqrt(w_{j-1} w_{j+1}) = ((j+1)/j)^{p/2} (j(j+2)/(j+1)^2)^{a/2}`,
`A_j <= min{exp(p/(2j)), 2^{p/2}}`, and `R_j = sqrt(w_j / w_{j-1}) = b j^{-p/2} (j/(j+1))^{a/2}`.
Stated with the index shift `j = k + 1` so that no natural-number subtraction occurs.
The weight `energyWeight p a b j = b^(2j) / ((j!)^p (j+1)^a)` uses real powers, as in the MO-09 probe.
-/

open Real

namespace NlsGge.InfiniteVolume.PositiveEnergy.Comparison

/-- The energy weight `w_j = b^(2j) / ((j!)^p (j+1)^a)` (spec `eq:C07-energy-weights`). -/
noncomputable def energyWeight (p a b : ℝ) (j : ℕ) : ℝ :=
  b ^ (2 * j) / (((j.factorial : ℝ)) ^ p * (((j : ℝ) + 1)) ^ a)

lemma energyWeight_pos {p a b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < energyWeight p a b j := by
  unfold energyWeight
  have h1 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  exact div_pos (pow_pos hb _) (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _))

/-- One-step ratio of the weights: `w_{k+1}/w_k = b^2 (k+1)^{-p} ((k+1)/(k+2))^a`. -/
lemma energyWeight_succ_div {p a b : ℝ} (hb : 0 < b) (k : ℕ) :
    energyWeight p a b (k + 1) / energyWeight p a b k =
      b ^ 2 * (((k : ℝ) + 1) ^ (-p) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ a) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  unfold energyWeight
  rw [Nat.factorial_succ]
  push_cast
  have e : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
  rw [e, Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg hk1.le,
    Real.div_rpow hk1.le hk2.le]
  have hp1 : (0 : ℝ) < ((k : ℝ) + 1) ^ p := Real.rpow_pos_of_pos hk1 _
  have hp2 : (0 : ℝ) < ((k : ℝ) + 2) ^ a := Real.rpow_pos_of_pos hk2 _
  have hp3 : (0 : ℝ) < ((k : ℝ) + 1) ^ a := Real.rpow_pos_of_pos hk1 _
  have hp4 : (0 : ℝ) < (k.factorial : ℝ) ^ p := Real.rpow_pos_of_pos hf _
  rw [show (2 * (k + 1) : ℕ) = 2 * k + 2 by ring, pow_add]
  field_simp

/-- Exact square of the factorial ratio `A_{k+1}`, from two one-step ratios. -/
lemma energyWeight_ratio_sq {p a b : ℝ} (hb : 0 < b) (k : ℕ) :
    energyWeight p a b (k + 1) ^ 2 / (energyWeight p a b k * energyWeight p a b (k + 2)) =
      (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ p *
        (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ a := by
  have hw0 := energyWeight_pos (p := p) (a := a) hb k
  have hw1 := energyWeight_pos (p := p) (a := a) hb (k + 1)
  have hw2 := energyWeight_pos (p := p) (a := a) hb (k + 2)
  have h1 := energyWeight_succ_div (p := p) (a := a) hb k
  have h2 := energyWeight_succ_div (p := p) (a := a) hb (k + 1)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h2
  have e2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
  have e3 : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
  rw [e2, e3] at h2
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hdiv : energyWeight p a b (k + 1) ^ 2 / (energyWeight p a b k * energyWeight p a b (k + 2))
      = (energyWeight p a b (k + 1) / energyWeight p a b k) /
        (energyWeight p a b (k + 2) / energyWeight p a b (k + 1)) := by
    field_simp
  rw [hdiv, h1, h2]
  have f1 : ((k : ℝ) + 1) ^ (-p) / ((k : ℝ) + 2) ^ (-p) = (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ p := by
    rw [Real.rpow_neg hk1.le, Real.rpow_neg hk2.le, Real.div_rpow hk2.le hk1.le]
    field_simp
  have f2 : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ a / (((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ a =
      (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ a := by
    rw [← Real.div_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have hb2 : b ^ 2 ≠ 0 := by positivity
  calc b ^ 2 * (((k : ℝ) + 1) ^ (-p) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ a) /
        (b ^ 2 * (((k : ℝ) + 2) ^ (-p) * (((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ a))
      = (((k : ℝ) + 1) ^ (-p) / ((k : ℝ) + 2) ^ (-p)) *
          ((((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ a / (((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ a) := by
        field_simp
    _ = _ := by rw [f1, f2]

/-- The factorial ratio `A_{k+1} = w_{k+1} / sqrt(w_k w_{k+2})`, in closed form (spec
`eq:C07-energy-ratios`, with `j = k + 1`). -/
lemma energyRatio_eq {p a b : ℝ} (hb : 0 < b) (k : ℕ) :
    energyWeight p a b (k + 1) / Real.sqrt (energyWeight p a b k * energyWeight p a b (k + 2)) =
      (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (p / 2) *
        (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ (a / 2) := by
  have hw0 := energyWeight_pos (p := p) (a := a) hb k
  have hw1 := energyWeight_pos (p := p) (a := a) hb (k + 1)
  have hw2 := energyWeight_pos (p := p) (a := a) hb (k + 2)
  have hP : 0 ≤ energyWeight p a b k * energyWeight p a b (k + 2) := by positivity
  have hX : 0 ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ p := by positivity
  have hY : 0 ≤ (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ a := by positivity
  have hsqrt : energyWeight p a b (k + 1) / Real.sqrt (energyWeight p a b k * energyWeight p a b (k + 2))
      = Real.sqrt (energyWeight p a b (k + 1) ^ 2 /
          (energyWeight p a b k * energyWeight p a b (k + 2))) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hw1.le]
  rw [hsqrt, energyWeight_ratio_sq hb k, Real.sqrt_eq_rpow, Real.mul_rpow hX hY,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  rw [show p * (1 / 2) = p / 2 by ring, show a * (1 / 2) = a / 2 by ring]

/-- The factorial ratio `R_{k+1} = sqrt(w_{k+1} / w_k)`, in closed form (spec `eq:C07-energy-ratios`,
with `j = k + 1`): `b j^{-p/2} (j/(j+1))^{a/2}`. -/
lemma energyRatioR_eq {p a b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.sqrt (energyWeight p a b (k + 1) / energyWeight p a b k) =
      b * (((k : ℝ) + 1) ^ (-(p / 2))) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (a / 2) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hX : 0 ≤ ((k : ℝ) + 1) ^ (-p) * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ a := by positivity
  rw [energyWeight_succ_div hb k, Real.sqrt_mul (by positivity), Real.sqrt_sq hb.le,
    Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hk1.le, ← Real.rpow_mul (by positivity)]
  rw [show -p * (1 / 2) = -(p / 2) by ring, show a * (1 / 2) = a / 2 by ring]
  ring

/-- Upper bound `A_{k+1} <= 2^{p/2}` (spec `eq:C07-energy-ratios`). -/
lemma energyRatio_le_two_pow {p a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hp : 0 ≤ p) (k : ℕ) :
    energyWeight p a b (k + 1) / Real.sqrt (energyWeight p a b k * energyWeight p a b (k + 2)) ≤
      (2 : ℝ) ^ (p / 2) := by
  rw [energyRatio_eq hb k]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hX : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ hk1]
    linarith [(show (0 : ℝ) ≤ (k : ℝ) by positivity)]
  have hX0 : 0 ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by positivity
  have hY : (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [(show (0 : ℝ) ≤ (k : ℝ) by positivity)]
  have hY0 : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2 := by positivity
  have h1 : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (p / 2) ≤ (2 : ℝ) ^ (p / 2) :=
    Real.rpow_le_rpow hX0 hX (by positivity)
  have h2 : (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ (a / 2) ≤ 1 := by
    calc (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ (a / 2)
        ≤ (1 : ℝ) ^ (a / 2) := Real.rpow_le_rpow hY0 hY (by positivity)
      _ = 1 := Real.one_rpow _
  have h0 : 0 ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (p / 2) := by positivity
  calc (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (p / 2) *
        (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ (a / 2)
      ≤ (2 : ℝ) ^ (p / 2) * 1 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (p / 2) := mul_one _

/-- Upper bound `A_{k+1} <= exp(p/(2(k+1)))` (spec `eq:C07-energy-ratios`). -/
lemma energyRatio_le_exp {p a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hp : 0 ≤ p) (k : ℕ) :
    energyWeight p a b (k + 1) / Real.sqrt (energyWeight p a b k * energyWeight p a b (k + 2)) ≤
      Real.exp (p / (2 * ((k : ℝ) + 1))) := by
  rw [energyRatio_eq hb k]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hX0 : 0 ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by positivity
  have hY : (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [(show (0 : ℝ) ≤ (k : ℝ) by positivity)]
  have hY0 : 0 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2 := by positivity
  -- (k+2)/(k+1) = 1 + 1/(k+1) <= exp(1/(k+1))
  have hbase : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
    have h := Real.add_one_le_exp (1 / ((k : ℝ) + 1))
    have e : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + 1 / ((k : ℝ) + 1) := by
      field_simp
      ring
    rw [e]
    linarith [h]
  have h1 : (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (p / 2) ≤
      (Real.exp (1 / ((k : ℝ) + 1))) ^ (p / 2) :=
    Real.rpow_le_rpow hX0 hbase (by positivity)
  have hexp : (Real.exp (1 / ((k : ℝ) + 1))) ^ (p / 2) = Real.exp (p / (2 * ((k : ℝ) + 1))) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have h2 : (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ (a / 2) ≤ 1 := by
    calc (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ (a / 2)
        ≤ (1 : ℝ) ^ (a / 2) := Real.rpow_le_rpow hY0 hY (by positivity)
      _ = 1 := Real.one_rpow _
  have h0 : 0 ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (p / 2) := by positivity
  calc (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (p / 2) *
        (((k : ℝ) + 1) * ((k : ℝ) + 3) / ((k : ℝ) + 2) ^ 2) ^ (a / 2)
      ≤ Real.exp (p / (2 * ((k : ℝ) + 1))) * 1 := by
        apply mul_le_mul _ h2 (by positivity) (by positivity)
        rw [← hexp]
        exact h1
    _ = Real.exp (p / (2 * ((k : ℝ) + 1))) := mul_one _

end NlsGge.InfiniteVolume.PositiveEnergy.Comparison
