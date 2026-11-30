import Mathlib
import NlsGge.Signed.WeightedBirkhoffAux

/-!
# FP-13 generic part: shell summation

* `shell_lintegral_bound`: abstract shell decomposition. With a nonnegative measurable gauge `n` ("`H¹` norm"),
  `q ≥ c n^s` on `{n ≥ 1}`: `∫⁻ w e^{-δ q} ≤ ∫⁻_{n<1} w + ∑_{j≥1} e^{-δ c j^s} ∫⁻_{n<j+1} w`.
* `summable_exp_poly_sub`: `∑_j exp(a (j+2)^d - b j^s) < ∞` for `0 < d < s`, `a, b > 0`, `1 ≤ s`
  (the spec's `∑_j e^{C(j+2)^d - c δ j^{k+1}}` with `k+1 > d`).
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.FourierPartitionShell

open MeasureTheory
open scoped ENNReal

theorem shell_lintegral_bound {X : Type*} [MeasurableSpace X] (ν : Measure X) (w : X → ℝ≥0∞)
    (hw : Measurable w) (n q : X → ℝ) (hn : Measurable n) (hn0 : ∀ x, 0 ≤ n x)
    (δ c s : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hs : 0 ≤ s)
    (hq : ∀ x, 1 ≤ n x → c * n x ^ s ≤ q x) (hq0 : ∀ x, 0 ≤ q x) :
    ∫⁻ x, w x * ENNReal.ofReal (Real.exp (-δ * q x)) ∂ν ≤
      ∫⁻ x in {x | n x < 1}, w x ∂ν +
        ∑' j : ℕ, ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
          ∫⁻ x in {x | n x < (j : ℝ) + 2}, w x ∂ν := by
  set A : Set X := {x | n x < 1} with hA
  set B : ℕ → Set X := fun j => {x | n x < (j : ℝ) + 2} with hB
  have hAm : MeasurableSet A := measurableSet_lt hn measurable_const
  have hBm : ∀ j, MeasurableSet (B j) := fun j => measurableSet_lt hn measurable_const
  set F : ℕ → X → ℝ≥0∞ := fun j x => (B j).indicator (fun x =>
    w x * ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s)))) x with hF
  have hpt : ∀ x, w x * ENNReal.ofReal (Real.exp (-δ * q x)) ≤
      A.indicator w x + ∑' j, F j x := by
    intro x
    by_cases h1 : n x < 1
    · have : w x * ENNReal.ofReal (Real.exp (-δ * q x)) ≤ w x := by
        calc _ ≤ w x * 1 := by
              gcongr
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by nlinarith [hq0 x]))
          _ = w x := mul_one _
      refine this.trans ?_
      rw [Set.indicator_of_mem (show x ∈ A from h1)]
      exact le_self_add
    · replace h1 := not_lt.1 h1
      set j : ℕ := ⌊n x⌋₊ with hj
      have hj1 : 1 ≤ j := by
        rw [hj]; exact (Nat.one_le_floor_iff _).2 h1
      have hjn : (j : ℝ) ≤ n x := Nat.floor_le (hn0 x)
      have hnj : n x < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      -- index j-1
      obtain ⟨i, hi⟩ : ∃ i : ℕ, j = i + 1 := ⟨j - 1, by omega⟩
      have hx : x ∈ B i := by
        show n x < (i : ℝ) + 2
        have : (j : ℝ) = (i : ℝ) + 1 := by rw [hi]; push_cast; ring
        linarith
      have hqx : c * ((i : ℝ) + 1) ^ s ≤ q x := by
        refine le_trans ?_ (hq x h1)
        have : (j : ℝ) = (i : ℝ) + 1 := by rw [hi]; push_cast; ring
        rw [← this]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hjn hs) hc.le
      calc w x * ENNReal.ofReal (Real.exp (-δ * q x))
          ≤ w x * ENNReal.ofReal (Real.exp (-δ * (c * ((i : ℝ) + 1) ^ s))) := by
            exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
              (by nlinarith [mul_le_mul_of_nonneg_left hqx hδ.le])))
        _ = F i x := by simp [hF, Set.indicator_of_mem hx]
        _ ≤ ∑' j, F j x := ENNReal.le_tsum (f := fun j => F j x) i
        _ ≤ _ := le_add_self
  calc ∫⁻ x, w x * ENNReal.ofReal (Real.exp (-δ * q x)) ∂ν
      ≤ ∫⁻ x, (A.indicator w x + ∑' j, F j x) ∂ν := lintegral_mono hpt
    _ = ∫⁻ x, A.indicator w x ∂ν + ∑' j, ∫⁻ x, F j x ∂ν := by
        rw [lintegral_add_left (hw.indicator hAm), lintegral_tsum]
        intro j
        exact ((hw.mul measurable_const).indicator (hBm j)).aemeasurable
    _ = _ := by
        congr 1
        · rw [lintegral_indicator hAm]
        · refine tsum_congr fun j => ?_
          simp only [hF]
          rw [lintegral_indicator (hBm j), lintegral_mul_const _ hw, mul_comm]


theorem summable_exp_poly_sub {a b d s : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hds : d < s)
    (hs : 1 ≤ s) :
    Summable fun j : ℕ => Real.exp (a * ((j : ℝ) + 3) ^ d - b * ((j : ℝ) + 1) ^ s) := by
  have hs0 : 0 < s := by linarith
  have hρ0 : 0 < d / s := by positivity
  have hρ1 : d / s < 1 := by rw [div_lt_one hs0]; exact hds
  obtain ⟨C, hC0, hY⟩ := NlsGge.Signed.WeightedAux.young_rpow_le (A := a * 3 ^ d) (c := b / 2)
    (ρ := d / s) (by positivity) (by positivity) hρ0 hρ1
  have hgeo : Summable fun j : ℕ => Real.exp C * Real.exp (-(b / 2)) *
      (Real.exp (-(b / 2))) ^ j := by
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le ?_).mul_left _
    exact Real.exp_lt_one_iff.2 (by linarith)
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_) hgeo
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h3 : ((j : ℝ) + 3) ^ d ≤ 3 ^ d * ((j : ℝ) + 1) ^ d := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by linarith) hd.le
  have ht : ((j : ℝ) + 1) ^ d = (((j : ℝ) + 1) ^ s) ^ (d / s) := by
    rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hs0.ne']
  have hY' := hY (((j : ℝ) + 1) ^ s) (Real.rpow_nonneg (by linarith) _)
  have hss : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ s := by
    calc (j : ℝ) + 1 = ((j : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hj1 hs
  have hexp : a * ((j : ℝ) + 3) ^ d - b * ((j : ℝ) + 1) ^ s ≤ C - (b / 2) * ((j : ℝ) + 1) := by
    have h4 : a * ((j : ℝ) + 3) ^ d ≤ a * 3 ^ d * (((j : ℝ) + 1) ^ s) ^ (d / s) := by
      rw [← ht, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 ha.le
    nlinarith [mul_le_mul_of_nonneg_left hss hb.le]
  calc Real.exp (a * ((j : ℝ) + 3) ^ d - b * ((j : ℝ) + 1) ^ s)
      ≤ Real.exp (C - (b / 2) * ((j : ℝ) + 1)) := Real.exp_le_exp.2 hexp
    _ = Real.exp C * Real.exp (-(b / 2)) * (Real.exp (-(b / 2))) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring

end NlsGge.Signed.FourierPartitionShell
