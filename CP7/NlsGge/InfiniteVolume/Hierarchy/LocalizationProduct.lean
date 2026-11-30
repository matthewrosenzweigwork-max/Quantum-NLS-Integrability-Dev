import NlsGge.InfiniteVolume.Hierarchy.LocalizationOperator

/-! CP7 HI-14 (static): the `H^j`-norm of a product.  If `‖Θ^{(i)}‖_∞ ≤ S_i` for `i ≤ j`, then
`‖Θ h‖²_{H^j} ≤ (j+1)³ 4^j (∑_i |S_i|)² ‖h‖²_{H^j}` (Leibniz, pointwise Cauchy–Schwarz for the finite sum, integration). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem lineSobolev_mul_le (j : ℕ) (Θ h : ℝ → ℂ) (hΘ : ContDiff ℝ ∞ Θ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (S : ℕ → ℝ) (hS : ∀ i, i ≤ j → ∀ x, ‖iteratedDeriv i Θ x‖ ≤ S i) :
    lineSobolevNormSq j (fun y => Θ y * h y) ≤
      (((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (∑ i ∈ Finset.range (j + 1), |S i|) ^ 2 * lineSobolevNormSq j h := by
  classical
  set T : ℝ := ∑ i ∈ Finset.range (j + 1), |S i| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => abs_nonneg _
  set Nh : ℝ := lineSobolevNormSq j h with hNh
  have hNh0 : 0 ≤ Nh := Finset.sum_nonneg fun m _ => integral_nonneg fun x => by positivity
  have hSi : ∀ i, i ≤ j → |S i| ≤ T := fun i hi =>
    Finset.single_le_sum (f := fun i => |S i|) (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hSnn : ∀ i, i ≤ j → ∀ x, 0 ≤ S i := fun i hi x => (norm_nonneg _).trans (hS i hi x)
  have hk : ∀ k, k ≤ j → ∫ x, ‖iteratedDeriv k (fun y => Θ y * h y) x‖ ^ 2 ≤
      ((j + 1) ^ 2 * 4 ^ j : ℝ) * T ^ 2 * Nh := by
    intro k hkj
    have hpt : ∀ x, ‖iteratedDeriv k (fun y => Θ y * h y) x‖ ^ 2 ≤
        ((k + 1 : ℝ)) * ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * S i) ^ 2 * ‖iteratedDeriv (k - i) h x‖ ^ 2 := by
      intro x
      have hm := iteratedDeriv_mul (n := k) (x := x) (f := Θ) (g := h)
        (hΘ.contDiffAt.of_le (by exact_mod_cast le_top)) (hh.contDiffAt.of_le (by exact_mod_cast le_top))
      have hm' : iteratedDeriv k (fun y => Θ y * h y) x = ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℂ) * iteratedDeriv i Θ x * iteratedDeriv (k - i) h x := hm
      rw [hm']
      have h1 : ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i Θ x * iteratedDeriv (k - i) h x‖ ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * S i * ‖iteratedDeriv (k - i) h x‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul]
        have : ‖(k.choose i : ℂ)‖ = (k.choose i : ℝ) := by simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS i (hik.trans hkj) x) (Nat.cast_nonneg _))
          (norm_nonneg _)
      have h2 : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * S i * ‖iteratedDeriv (k - i) h x‖) ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * S i * ‖iteratedDeriv (k - i) h x‖) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1))
          (f := fun i => (k.choose i : ℝ) * S i * ‖iteratedDeriv (k - i) h x‖)
        simpa using this
      have h3 : 0 ≤ ‖∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) * iteratedDeriv i Θ x * iteratedDeriv (k - i) h x‖ :=
        norm_nonneg _
      calc _ ≤ (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * S i * ‖iteratedDeriv (k - i) h x‖) ^ 2 :=
            pow_le_pow_left₀ h3 h1 2
        _ ≤ _ := by
            refine h2.trans ?_
            push_cast
            refine le_of_eq ?_
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
    have hint : Integrable (fun x => ((k + 1 : ℝ)) * ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * S i) ^ 2 * ‖iteratedDeriv (k - i) h x‖ ^ 2) := by
      refine Integrable.const_mul (integrable_finset_sum _ fun i _ => ?_) _
      exact (integrable_sqnorm_iter hh hc (k - i)).const_mul _
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) hint
      (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul, integral_finset_sum _ fun i _ =>
      (integrable_sqnorm_iter hh hc (k - i)).const_mul (((k.choose i : ℝ) * S i) ^ 2)]
    simp_rw [integral_const_mul]
    have hbd : ∀ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * S i) ^ 2 * ∫ x, ‖iteratedDeriv (k - i) h x‖ ^ 2 ≤
        (4 : ℝ) ^ j * T ^ 2 * Nh := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch : (k.choose i : ℝ) ≤ 2 ^ j := by
        have : k.choose i ≤ 2 ^ k := Nat.choose_le_two_pow k i
        have h2 : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hkj
        exact (by exact_mod_cast this : (k.choose i : ℝ) ≤ 2 ^ k).trans h2
      have hS' : |S i| ≤ T := hSi i (hik.trans hkj)
      have hI : ∫ x, ‖iteratedDeriv (k - i) h x‖ ^ 2 ≤ Nh := sq_le_lineSobolev hh hc j (k - i) (by omega)
      have hSS : S i ^ 2 ≤ T ^ 2 := by
        have : S i ^ 2 = |S i| ^ 2 := (sq_abs _).symm
        rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) hS' 2
      have hI0 : 0 ≤ ∫ x, ‖iteratedDeriv (k - i) h x‖ ^ 2 := integral_nonneg fun x => by positivity
      calc ((k.choose i : ℝ) * S i) ^ 2 * ∫ x, ‖iteratedDeriv (k - i) h x‖ ^ 2
          = (k.choose i : ℝ) ^ 2 * S i ^ 2 * ∫ x, ‖iteratedDeriv (k - i) h x‖ ^ 2 := by ring
        _ ≤ ((2 : ℝ) ^ j) ^ 2 * T ^ 2 * Nh := by
            refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2) hSS (sq_nonneg _)
              (by positivity)) hI hI0 (by positivity)
        _ = (4 : ℝ) ^ j * T ^ 2 * Nh := by
            rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    have hsum := Finset.sum_le_sum hbd
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc (k + 1 : ℝ) * ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) * S i) ^ 2 * ∫ x, ‖iteratedDeriv (k - i) h x‖ ^ 2
        ≤ (k + 1 : ℝ) * (((k + 1 : ℕ) : ℝ) * ((4 : ℝ) ^ j * T ^ 2 * Nh)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ ((j + 1 : ℝ) ^ 2 * 4 ^ j) * T ^ 2 * Nh := by
          have hk1 : (k + 1 : ℝ) ≤ j + 1 := by exact_mod_cast Nat.succ_le_succ hkj
          push_cast
          have hX : 0 ≤ (4 : ℝ) ^ j * T ^ 2 * Nh := by positivity
          have := mul_le_mul hk1 hk1 (by positivity) (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right this hX]
  unfold lineSobolevNormSq
  calc ∑ m ∈ Finset.range (j + 1), ∫ x, ‖iteratedDeriv m (fun y => Θ y * h y) x‖ ^ 2
      ≤ ∑ m ∈ Finset.range (j + 1), ((j + 1) ^ 2 * 4 ^ j : ℝ) * T ^ 2 * Nh :=
        Finset.sum_le_sum fun m hm => hk m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

#print axioms lineSobolev_mul_le

end NlsGge.InfiniteVolume.Hierarchy
