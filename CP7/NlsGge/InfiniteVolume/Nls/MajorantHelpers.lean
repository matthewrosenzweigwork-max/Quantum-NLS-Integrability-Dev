import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms
import Mathlib.Analysis.Complex.Exponential

/-! # Scalar majorant estimates supporting NS-10 -/

open scoped ENNReal NNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- A scalar exponential-series bound used in NS-10. -/
lemma inverseMajorant_term_le (d t : ℝ) (hd : 0 < d) (ht : 0 ≤ t) (k : ℕ) :
    ((k : ℝ) + 1) * t ^ k / (k.factorial : ℝ) ^ d ≤
      (1 / 2 : ℝ) ^ k * Real.exp (d * (4 * t) ^ (1 / d)) := by
  let s : ℝ := (4 * t) ^ (1 / d)
  have hs : 0 ≤ s := Real.rpow_nonneg (by positivity) _
  have hsd : s ^ d = 4 * t := by
    dsimp only [s]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 4 * t), one_div_mul_cancel hd.ne', Real.rpow_one]
  have hterm := Real.rpow_le_rpow (by positivity : 0 ≤ s ^ k / (k.factorial : ℝ))
    (Real.pow_div_factorial_le_exp s hs k) hd.le
  rw [Real.div_rpow (pow_nonneg hs k) (by positivity),
    ← Real.rpow_natCast_mul hs, mul_comm (k : ℝ) d, Real.rpow_mul_natCast hs,
    hsd, ← Real.exp_mul, mul_comm s d] at hterm
  have hk : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    exact_mod_cast Nat.succ_le_iff.mpr k.lt_two_pow_self
  calc
    _ ≤ (2 : ℝ)^k * t ^ k / (k.factorial : ℝ)^d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (pow_nonneg ht k))
        (Real.rpow_nonneg (by positivity) _)
    _ = (1 / 2 : ℝ)^k * ((4 * t)^k / (k.factorial : ℝ)^d) := by
      have hpow : (2 : ℝ)^k = (1 / 2 : ℝ)^k * (4 : ℝ)^k := by
        rw [← mul_pow]
        norm_num
      rw [hpow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)

lemma inverseMajorant_le_exp (d : ℝ) (hd : 0 < d) (t : ℝ≥0) :
    inverseMajorant d t ≤ ENNReal.ofReal (2 * Real.exp (d * (4 * (t : ℝ)) ^ (1 / d))) := by
  unfold inverseMajorant
  calc
    _ ≤ ∑' k : ℕ, ENNReal.ofReal
        ((1 / 2 : ℝ)^k * Real.exp (d * (4 * (t : ℝ)) ^ (1 / d))) :=
      ENNReal.tsum_le_tsum (fun k => ENNReal.ofReal_le_ofReal
        (inverseMajorant_term_le d t hd t.prop k))
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_right _)]
      rw [tsum_mul_right, tsum_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)]
      norm_num

end NlsGge.InfiniteVolume.PositiveEnergy

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The scalar majorant has the growth required in the NS-10 proof. -/
lemma inverseMajorant_exponential_growth (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0,
      inverseMajorant d t ≤ ENNReal.ofReal (Real.exp (C * (1 + (t : ℝ) ^ (1 / d)))) := by
  let B : ℝ := d * (4 : ℝ) ^ (1 / d)
  have hB : 0 < B := mul_pos hd (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨1 + Real.log 2 + B, by positivity, fun t => ?_⟩
  apply (inverseMajorant_le_exp d hd t).trans
  apply ENNReal.ofReal_le_ofReal
  have hpow : d * (4 * (t : ℝ)) ^ (1 / d) = B * (t : ℝ) ^ (1 / d) := by
    exact (congrArg (fun r : ℝ => d * r)
      (Real.mul_rpow (x := 4) (y := (t : ℝ)) (z := 1 / d) (by norm_num) t.prop)).trans
        (mul_assoc _ _ _).symm
  rw [hpow]
  have heq : 2 * Real.exp (B * (t : ℝ) ^ (1 / d)) =
      Real.exp (Real.log 2 + B * (t : ℝ) ^ (1 / d)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  rw [heq]
  apply Real.exp_le_exp.mpr
  have ht : 0 ≤ (t : ℝ) ^ (1 / d) := Real.rpow_nonneg t.prop _
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith only [ht, hB, hlog]

end NlsGge.InfiniteVolume.PositiveEnergy
