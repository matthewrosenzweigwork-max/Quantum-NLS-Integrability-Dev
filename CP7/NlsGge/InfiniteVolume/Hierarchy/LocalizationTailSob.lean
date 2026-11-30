import NlsGge.InfiniteVolume.Hierarchy.LocalizationTail
import NlsGge.InfiniteVolume.Hierarchy.LocalizationOperator

/-! CP7 HI-14 (static): `H^j`-norm of a function concentrated in `L ≤ |x| ≤ 2L` whose first `j` derivatives are bounded by
`B a_S(x)`: `‖G‖²_{H^j} ≤ (j+1) B² · 2L · e^{-L/S}` (the `F_out` tail estimate). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem lineSobolev_tail_le (j : ℕ) (G : ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (S L B : ℝ) (hS : 0 < S) (hL : 1 ≤ L)
    (hB : 0 ≤ B)
    (hsupp : ∀ k, k ≤ j → ∀ x : ℝ, ¬ (L ≤ |x| ∧ |x| ≤ 2 * L) → iteratedDeriv k G x = 0)
    (hb : ∀ k, k ≤ j → ∀ x : ℝ, ‖iteratedDeriv k G x‖ ≤ B * weightA S x) :
    lineSobolevNormSq j G ≤ ((j + 1 : ℝ)) * (B ^ 2 * (2 * L) * Real.exp (-(L / S))) := by
  classical
  set U : Set ℝ := Icc (-(2 * L)) (-L) ∪ Icc L (2 * L) with hU
  have hUm : MeasurableSet U := measurableSet_Icc.union measurableSet_Icc
  have hUvol : volume U ≤ ENNReal.ofReal (2 * L) := by
    refine (measure_union_le _ _).trans ?_
    simp only [Real.volume_Icc]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  set c : ℝ := B ^ 2 * Real.exp (-(L / S)) with hc
  have hc0 : 0 ≤ c := by positivity
  have hint : Integrable (U.indicator (fun _ => c)) := by
    refine (integrable_indicator_iff hUm).mpr ?_
    refine integrableOn_const ?_
    exact (hUvol.trans_lt ENNReal.ofReal_lt_top).ne
  have hk : ∀ k, k ≤ j → ∫ x, ‖iteratedDeriv k G x‖ ^ 2 ≤ B ^ 2 * (2 * L) * Real.exp (-(L / S)) := by
    intro k hk
    have hpt : ∀ x, ‖iteratedDeriv k G x‖ ^ 2 ≤ U.indicator (fun _ => c) x := by
      intro x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        have hxabs : L ≤ |x| := by
          rcases hx with hx | hx
          · rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]
          · rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1
        have h1 := hb k hk x
        have h2 := weightA_sq_le S L x hS hxabs
        have hw0 : 0 ≤ weightA S x := (Real.exp_pos _).le
        calc ‖iteratedDeriv k G x‖ ^ 2 ≤ (B * weightA S x) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = B ^ 2 * weightA S x ^ 2 := by ring
          _ ≤ B ^ 2 * Real.exp (-(L / S)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      · rw [Set.indicator_of_notMem hx]
        have : ¬ (L ≤ |x| ∧ |x| ≤ 2 * L) := by
          rintro ⟨h1, h2⟩
          apply hx
          rcases le_total 0 x with h | h
          · rw [abs_of_nonneg h] at h1 h2; exact Or.inr ⟨h1, h2⟩
          · rw [abs_of_nonpos h] at h1 h2; exact Or.inl ⟨by linarith, by linarith⟩
        rw [hsupp k hk x this]; simp
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity) hint
      (Filter.Eventually.of_forall hpt)).trans ?_
    rw [integral_indicator hUm, setIntegral_const, smul_eq_mul]
    have hvol : (volume U).toReal ≤ 2 * L := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUvol
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    calc (volume U).toReal * c ≤ (2 * L) * c := mul_le_mul_of_nonneg_right hvol hc0
      _ = B ^ 2 * (2 * L) * Real.exp (-(L / S)) := by rw [hc]; ring
  unfold lineSobolevNormSq
  calc ∑ k ∈ Finset.range (j + 1), ∫ x, ‖iteratedDeriv k G x‖ ^ 2
      ≤ ∑ k ∈ Finset.range (j + 1), B ^ 2 * (2 * L) * Real.exp (-(L / S)) :=
        Finset.sum_le_sum fun k hk' => hk k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

#print axioms lineSobolev_tail_le

end NlsGge.InfiniteVolume.Hierarchy
