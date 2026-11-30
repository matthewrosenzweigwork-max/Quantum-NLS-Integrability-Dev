import NlsGge.InfiniteVolume.PositiveEnergy.WeightedLimit

/-!
# MO-15 (assembly helper): the slot function `max ‖c_t‖ ‖c_{-t}‖` has weighted norm² ≤ 2‖c‖²
-/

set_option autoImplicit false
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.InfiniteVolume NlsGge.Signed

noncomputable section

variable {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ) {T : ℝ}

theorem weight_freq_neg (t : ℤ) :
    (convexSobolevWeight hp hS s).toFun (freq T (-t)) = (convexSobolevWeight hp hS s).toFun (freq T t) := by
  have : freq T (-t) = -freq T t := by unfold freq; push_cast; ring
  show evenSeries sc (freq T (-t)) * (1 + freq T (-t) ^ 2) ^ (-s) =
    evenSeries sc (freq T t) * (1 + freq T t ^ 2) ^ (-s)
  rw [this, evenSeries_even, neg_sq]

theorem slot_norm_le (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight hp hS s).toFun (freq T t) *
      (max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) ^ 2) ≤ ENNReal.ofReal (2 * ‖c‖ ^ 2) := by
  set W := (convexSobolevWeight hp hS s).toFun with hW
  have hH := NlsGge.Pilot.weightedHilbert_hasSum (fun n : ℤ => W (freq T n)) c
  have hnn : ∀ t : ℤ, 0 ≤ W (freq T t) * ‖(c : ℤ → ℂ) t‖ ^ 2 :=
    fun t => mul_nonneg ((convexSobolevWeight hp hS s).nonneg _) (sq_nonneg _)
  have e1 : ∑' t : ℤ, ENNReal.ofReal (W (freq T t) * ‖(c : ℤ → ℂ) t‖ ^ 2) = ENNReal.ofReal (‖c‖ ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hH.summable, hH.tsum_eq]
  have e2 : ∑' t : ℤ, ENNReal.ofReal (W (freq T t) * ‖(c : ℤ → ℂ) (-t)‖ ^ 2) =
      ENNReal.ofReal (‖c‖ ^ 2) := by
    rw [← e1, ← (Equiv.neg ℤ).tsum_eq (fun t => ENNReal.ofReal (W (freq T t) * ‖(c : ℤ → ℂ) t‖ ^ 2))]
    refine tsum_congr fun t => ?_
    simp only [Equiv.neg_apply]
    rw [hW, weight_freq_neg hp hS s]
  calc ∑' t : ℤ, ENNReal.ofReal (W (freq T t) * (max ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖) ^ 2)
      ≤ ∑' t : ℤ, (ENNReal.ofReal (W (freq T t) * ‖(c : ℤ → ℂ) t‖ ^ 2) +
          ENNReal.ofReal (W (freq T t) * ‖(c : ℤ → ℂ) (-t)‖ ^ 2)) := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        rw [← ENNReal.ofReal_add (hnn t) (mul_nonneg ((convexSobolevWeight hp hS s).nonneg _) (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ ((convexSobolevWeight hp hS s).nonneg _)
        rcases max_choice ‖(c : ℤ → ℂ) t‖ ‖(c : ℤ → ℂ) (-t)‖ with h | h <;> rw [h] <;>
          nlinarith [sq_nonneg ‖(c : ℤ → ℂ) t‖, sq_nonneg ‖(c : ℤ → ℂ) (-t)‖]
    _ = ENNReal.ofReal (2 * ‖c‖ ^ 2) := by
        rw [ENNReal.tsum_add, e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end

end NlsGge.InfiniteVolume.PositiveEnergy
