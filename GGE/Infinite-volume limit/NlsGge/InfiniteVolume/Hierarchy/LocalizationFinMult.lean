import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinId
import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutParts

/-! CP7 HI-14 (static, r71): the multipliers `Θ_c = a_S (1/a_S)^{(c+1)}` have all derivatives of order `≤ j` bounded by `E/S`
(`c + 1 ≤ 2j`), uniformly in `S ≥ 1`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem iwA_smooth_iter (S : ℝ) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n (iwA S)) := iteratedDeriv_smooth_real (iwA_smooth S) n

theorem Thm_bound (j : ℕ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ S : ℝ, 1 ≤ S → ∀ c : ℕ, c + 1 ≤ 2 * j → ∀ i, i ≤ j → ∀ x : ℝ,
    |iteratedDeriv i (Thm S c) x| ≤ E / S := by
  choose Dw hDw0 hDw using weight_iter_bound
  choose Dv hDv0 hDv using invweight_iter_bound
  set D : ℝ := ∑ k ∈ Finset.range (j + 1), Dw k with hD
  set D' : ℝ := ∑ k ∈ Finset.range (3 * j + 1), Dv k with hD'
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ => hDw0 k
  have hD'0 : 0 ≤ D' := Finset.sum_nonneg fun k _ => hDv0 k
  refine ⟨2 ^ j * (D + 1) * D', by positivity, ?_⟩
  intro S hS c hc i hi x
  have hS0 : 0 < S := by linarith
  have ha := weightA_smooth S
  have hm := iteratedDeriv_mul (n := i) (x := x) (f := weightA S) (g := iteratedDeriv (c + 1) (iwA S))
    (ha.contDiffAt.of_le (by exact_mod_cast le_top)) ((iwA_smooth_iter S (c + 1)).contDiffAt.of_le (by exact_mod_cast le_top))
  have hm' : iteratedDeriv i (Thm S c) x = ∑ p ∈ Finset.range (i + 1),
      (i.choose p : ℝ) * iteratedDeriv p (weightA S) x * iteratedDeriv (i - p) (iteratedDeriv (c + 1) (iwA S)) x := by
    have : Thm S c = weightA S * iteratedDeriv (c + 1) (iwA S) := rfl
    rw [this]; exact hm
  rw [hm']
  have hai : weightA S x * iwA S x = 1 := by rw [mul_comm]; exact iwA_mul_weightA S x
  have hapos : 0 < weightA S x := Real.exp_pos _
  have hipos : 0 < iwA S x := Real.exp_pos _
  calc _ ≤ ∑ p ∈ Finset.range (i + 1), |(i.choose p : ℝ) * iteratedDeriv p (weightA S) x *
        iteratedDeriv (i - p) (iteratedDeriv (c + 1) (iwA S)) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.range (i + 1), (i.choose p : ℝ) * ((D + 1) * D' / S) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpi : p ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), iteratedDeriv_iter_add_real]
        have hq : c + 1 + (i - p) ≤ 3 * j := by omega
        have hDq : Dv (c + 1 + (i - p)) ≤ D' := Finset.single_le_sum (f := Dv) (fun k _ => hDv0 k)
          (Finset.mem_range.mpr (by omega))
        have hDp : Dw p ≤ D := Finset.single_le_sum (f := Dw) (fun k _ => hDw0 k) (Finset.mem_range.mpr (by omega))
        have hiw := hDv (c + 1 + (i - p)) S hS x
        have hw := hDw p S hS x
        have hcast : 0 ≤ (i.choose p : ℝ) := Nat.cast_nonneg _
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hcast
        rcases Nat.eq_zero_or_pos p with hp0 | hp0
        · subst hp0
          have h2 := hiw.2 (by omega)
          have h1 : |iteratedDeriv 0 (weightA S) x| ≤ weightA S x := by
            simp only [iteratedDeriv_zero]; rw [abs_of_pos hapos]
          calc _ ≤ weightA S x * (Dv (c + 1 + (i - 0)) * iwA S x / S) :=
                mul_le_mul h1 h2 (abs_nonneg _) hapos.le
            _ = Dv (c + 1 + (i - 0)) / S * (weightA S x * iwA S x) := by ring
            _ = Dv (c + 1 + (i - 0)) / S := by rw [hai, mul_one]
            _ ≤ (D + 1) * D' / S := by
                rw [div_le_div_iff_of_pos_right hS0]
                nlinarith [hDv0 (c + 1 + (i - 0))]
        · have h2 := hw.2 (by omega)
          calc _ ≤ (Dw p * weightA S x / S) * (Dv (c + 1 + (i - p)) * iwA S x) :=
                mul_le_mul h2 hiw.1 (abs_nonneg _) (by have := hDw0 p; positivity)
            _ = Dw p * Dv (c + 1 + (i - p)) / S * (weightA S x * iwA S x) := by ring
            _ = Dw p * Dv (c + 1 + (i - p)) / S := by rw [hai, mul_one]
            _ ≤ (D + 1) * D' / S := by
                rw [div_le_div_iff_of_pos_right hS0]
                nlinarith [hDw0 p, hDv0 (c + 1 + (i - p))]
    _ = 2 ^ i * ((D + 1) * D' / S) := by
        rw [← Finset.sum_mul]
        have : ∑ p ∈ Finset.range (i + 1), (i.choose p : ℝ) = 2 ^ i := by exact_mod_cast Nat.sum_range_choose i
        rw [this]
    _ ≤ 2 ^ j * ((D + 1) * D' / S) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
    _ = _ := by ring

#print axioms Thm_bound

end NlsGge.InfiniteVolume.Hierarchy
end
