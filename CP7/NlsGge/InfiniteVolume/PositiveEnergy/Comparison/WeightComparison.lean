import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.Spatial
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.FiniteDomain
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.IndividualNorms
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.GlobalRecurrence
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison.WindowEndpoint

/-!
# MO-08: comparison with a positive spatial weight (`thm:MO-08`)

Export `NlsGge.InfiniteVolume.PositiveEnergy.positive_spatial_weight_comparison`

parameters and `L₀, C₀` of MO-12 (with `D₀ = 2√2 D`); for `j ≥ N` average the MO-12 endpoint bound over
`S_j^- × S_j^+`; sum over `j ≥ N` with the multiplicity bound `∑_{j: k ∈ S_j^±} j^{-1/2} ≲ 4D + 5`
(nonnegative extended reals, no finiteness assumed); the finitely many indices `j < N` are controlled by
MO-10(3) at a strong index `s ∈ S_N^+ ⊂ (N, N + D√N]` together with MO-10(2).  The constant is a finite
sum over the finite range of such `s`, hence depends only on the window parameters.  No `sorry`.
-/
set_option autoImplicit false

noncomputable section
open scoped ContDiff ENNReal NNReal
open MeasureTheory NlsGge.Hierarchy.Positive

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-! ### Averaging the endpoint bound -/

lemma avg_bound {Qf : ℕ → ℝ} (hQ : ∀ i, 0 ≤ Qf i) {C₀ e : ℝ} (hC : 0 ≤ C₀) {j : ℕ}
    {Sm Sp : Finset ℕ} (he : 0 < e) (hm : e ≤ (Sm.card : ℝ)) (hp : e ≤ (Sp.card : ℝ))
    (hpair : ∀ l ∈ Sm, ∀ r ∈ Sp, Qf j ≤ C₀ * (Qf l + Qf r)) :
    Qf j ≤ (C₀ / e) * (∑ k ∈ Sm, Qf k + ∑ k ∈ Sp, Qf k) := by
  set nm : ℝ := (Sm.card : ℝ) with hnm
  set np : ℝ := (Sp.card : ℝ) with hnp
  have hnm0 : 0 < nm := lt_of_lt_of_le he hm
  have hnp0 : 0 < np := lt_of_lt_of_le he hp
  set A := ∑ k ∈ Sm, Qf k with hA
  set B := ∑ k ∈ Sp, Qf k with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => hQ k
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => hQ k
  have step1 : ∀ r ∈ Sp, nm * Qf j ≤ C₀ * A + nm * C₀ * Qf r := by
    intro r hr
    have h := Finset.sum_le_sum (s := Sm) (f := fun _ => Qf j) (g := fun l => C₀ * (Qf l + Qf r))
      (fun l hl => hpair l hl r hr)
    have e1 : ∑ _l ∈ Sm, Qf j = nm * Qf j := by rw [Finset.sum_const, nsmul_eq_mul]
    have e2 : ∑ l ∈ Sm, C₀ * (Qf l + Qf r) = C₀ * A + nm * C₀ * Qf r := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    rw [e1, e2] at h; exact h
  have step2 : np * (nm * Qf j) ≤ np * (C₀ * A) + nm * C₀ * B := by
    have h := Finset.sum_le_sum (s := Sp) (f := fun _ => nm * Qf j)
      (g := fun r => C₀ * A + nm * C₀ * Qf r) step1
    have e1 : ∑ _r ∈ Sp, nm * Qf j = np * (nm * Qf j) := by rw [Finset.sum_const, nsmul_eq_mul]
    have e2 : ∑ r ∈ Sp, (C₀ * A + nm * C₀ * Qf r) = np * (C₀ * A) + nm * C₀ * B := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [e1, e2] at h; exact h
  have key : Qf j ≤ C₀ * A / nm + C₀ * B / np := by
    rw [div_add_div _ _ hnm0.ne' hnp0.ne', le_div_iff₀ (mul_pos hnm0 hnp0)]
    nlinarith [step2]
  have k1 : C₀ * A / nm ≤ C₀ * A / e :=
    div_le_div_of_nonneg_left (mul_nonneg hC hA0) he hm
  have k2 : C₀ * B / np ≤ C₀ * B / e :=
    div_le_div_of_nonneg_left (mul_nonneg hC hB0) he hp
  calc Qf j ≤ C₀ * A / nm + C₀ * B / np := key
    _ ≤ C₀ * A / e + C₀ * B / e := add_le_add k1 k2
    _ = (C₀ / e) * (A + B) := by ring

lemma half_bound {D : ℝ} (hD : 0 < D) {j : ℕ} (hj : 4 * D ^ 2 ≤ (j : ℝ)) :
    D * Real.sqrt j ≤ (j : ℝ) / 2 := by
  have h1 : 2 * D ≤ Real.sqrt j := by
    rw [show 2 * D = Real.sqrt ((2 * D) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 := Real.mul_self_sqrt (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  nlinarith [Real.sqrt_nonneg (j : ℝ)]

lemma pair_cond {D δ₀ : ℝ} (hD : 0 < D) (hδ₀ : 0 < δ₀) {L₀ j l r : ℕ} (hj : 4 * D ^ 2 ≤ (j : ℝ))
    (hj2 : 2 * L₀ ≤ j) (hj1 : 1 ≤ j)
    (hl1 : (j : ℝ) - D * Real.sqrt j ≤ l) (hl2 : (l : ℝ) ≤ (j : ℝ) - δ₀ * Real.sqrt j)
    (hr1 : (j : ℝ) + δ₀ * Real.sqrt j ≤ r) (hr2 : (r : ℝ) ≤ (j : ℝ) + D * Real.sqrt j) :
    L₀ ≤ l ∧ l < r ∧ (r : ℝ) - l ≤ (2 * Real.sqrt 2 * D) * Real.sqrt l ∧ l ≤ j ∧ j ≤ r := by
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 (by linarith)
  have hhb := half_bound hD hj
  have hlj : (l : ℝ) < j := by nlinarith [mul_pos hδ₀ hsj]
  have hjr : (j : ℝ) < r := by nlinarith [mul_pos hδ₀ hsj]
  have hj2' : (2 * L₀ : ℝ) ≤ j := by exact_mod_cast hj2
  have hl_half : (j : ℝ) / 2 ≤ l := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : (L₀ : ℝ) ≤ l := by linarith
    exact_mod_cast this
  · have : (l : ℝ) < r := by linarith
    exact_mod_cast this
  · have hs : Real.sqrt j ≤ Real.sqrt 2 * Real.sqrt l := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have : (r : ℝ) - l ≤ 2 * (D * Real.sqrt j) := by linarith
    calc (r : ℝ) - l ≤ 2 * (D * Real.sqrt j) := this
      _ ≤ 2 * (D * (Real.sqrt 2 * Real.sqrt l)) := by gcongr
      _ = _ := by ring
  · exact_mod_cast hlj.le
  · exact_mod_cast hjr.le

/-! ### The multiplicity bound -/

lemma mult_sum {D ε C₀ : ℝ} (hD : 0 < D) (hε : 0 < ε) (hC : 0 ≤ C₀) {k : ℕ} (hk : 1 ≤ k)
    (J : Set ℕ)
    (hJ : ∀ j ∈ J, (k : ℝ) ≤ 2 * j ∧ (j : ℝ) ≤ 2 * k ∧ |(j : ℝ) - k| ≤ D * Real.sqrt j) :
    ∑' j : ℕ, J.indicator (fun j : ℕ => ENNReal.ofReal (C₀ / (ε * Real.sqrt j))) j ≤
      ENNReal.ofReal (C₀ * (4 * D + 5) / ε) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℕ := ⌈D * Real.sqrt (2 * k)⌉₊ with ht
  have hsk : 1 ≤ Real.sqrt k := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hk1
  have hskpos : 0 < Real.sqrt k := by linarith
  have hs2 : Real.sqrt (2 * k) = Real.sqrt 2 * Real.sqrt k := Real.sqrt_mul (by norm_num) _
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2le : Real.sqrt 2 ≤ 5 / 3 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have ht1 : (t : ℝ) < D * Real.sqrt (2 * k) + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht2 : D * Real.sqrt (2 * k) ≤ t := Nat.le_ceil _
  -- membership in a finite window
  have hmem : ∀ j ∈ J, j ∈ Finset.Icc (k - t) (k + t) := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hJ j hj
    have hsq : Real.sqrt j ≤ Real.sqrt (2 * k) := Real.sqrt_le_sqrt h2
    have h4 : |(j : ℝ) - k| ≤ t := by
      calc |(j : ℝ) - k| ≤ D * Real.sqrt j := h3
        _ ≤ D * Real.sqrt (2 * k) := mul_le_mul_of_nonneg_left hsq hD.le
        _ ≤ t := ht2
    rw [abs_le] at h4
    have h5 : (k : ℝ) ≤ j + t := by linarith
    have h6 : (j : ℝ) ≤ k + t := by linarith
    have h5' : k ≤ j + t := by exact_mod_cast h5
    have h6' : j ≤ k + t := by exact_mod_cast h6
    rw [Finset.mem_Icc]; omega
  have hsupp : ∀ j ∉ Finset.Icc (k - t) (k + t),
      J.indicator (fun j : ℕ => ENNReal.ofReal (C₀ / (ε * Real.sqrt j))) j = 0 := by
    intro j hj
    apply Set.indicator_of_notMem
    intro hjJ; exact hj (hmem j hjJ)
  rw [tsum_eq_sum hsupp]
  set B : ℝ := C₀ / ε * (Real.sqrt 2 / Real.sqrt k) with hB
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ j ∈ Finset.Icc (k - t) (k + t),
      J.indicator (fun j : ℕ => ENNReal.ofReal (C₀ / (ε * Real.sqrt j))) j ≤ ENNReal.ofReal B := by
    intro j _
    by_cases hj : j ∈ J
    · rw [Set.indicator_of_mem hj]
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨h1, h2, h3⟩ := hJ j hj
      have hj1 : (1 : ℝ) ≤ j := by
        have h0 : (0 : ℝ) < j := by linarith
        have h0' : 0 < j := by exact_mod_cast h0
        exact_mod_cast h0'
      have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 (by linarith)
      have hks : Real.sqrt k ≤ Real.sqrt 2 * Real.sqrt j := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt h1
      have : 1 / Real.sqrt j ≤ Real.sqrt 2 / Real.sqrt k := by
        rw [div_le_div_iff₀ hsj hskpos]; linarith
      calc C₀ / (ε * Real.sqrt j) = C₀ / ε * (1 / Real.sqrt j) := by field_simp
        _ ≤ C₀ / ε * (Real.sqrt 2 / Real.sqrt k) :=
            mul_le_mul_of_nonneg_left this (by positivity)
    · rw [Set.indicator_of_notMem hj]; exact zero_le
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  refine hsum.trans ?_
  rw [nsmul_eq_mul]
  have hcard : (Finset.Icc (k - t) (k + t)).card ≤ 2 * t + 1 := by
    rw [Nat.card_Icc]; omega
  have hcardR : (((Finset.Icc (k - t) (k + t)).card : ℕ) : ℝ) ≤ 2 * (t : ℝ) + 1 := by
    exact_mod_cast hcard
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hmain : (2 * (t : ℝ) + 1) * (Real.sqrt 2 / Real.sqrt k) ≤ 4 * D + 5 := by
    rw [← mul_div_assoc, div_le_iff₀ hskpos]
    have h1 : (t : ℝ) ≤ D * (Real.sqrt 2 * Real.sqrt k) + 1 := by rw [hs2] at ht1; linarith
    have h2 : (2 * (t : ℝ) + 1) * Real.sqrt 2 ≤
        (2 * (D * (Real.sqrt 2 * Real.sqrt k) + 1) + 1) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hs2pos.le
    have h3 : (2 * (D * (Real.sqrt 2 * Real.sqrt k) + 1) + 1) * Real.sqrt 2 =
        4 * D * Real.sqrt k + 3 * Real.sqrt 2 := by
      have : (2 * (D * (Real.sqrt 2 * Real.sqrt k) + 1) + 1) * Real.sqrt 2 =
          2 * D * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt k + 3 * Real.sqrt 2 := by ring
      rw [this, hs2sq]; ring
    nlinarith [mul_pos hD hskpos]
  calc ((Finset.Icc (k - t) (k + t)).card : ℝ) * B ≤ (2 * (t : ℝ) + 1) * B :=
        mul_le_mul_of_nonneg_right hcardR hB0
    _ = C₀ / ε * ((2 * (t : ℝ) + 1) * (Real.sqrt 2 / Real.sqrt k)) := by rw [hB]; ring
    _ ≤ C₀ / ε * (4 * D + 5) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = C₀ * (4 * D + 5) / ε := by ring

/-! ### Summing over the high indices -/

lemma high_sum_bound {D ε C₀ δ : ℝ} (hD : 0 < D) (hε : 0 < ε) (hC : 0 ≤ C₀) (hδ : 0 < δ)
    (N : ℕ) (hN4 : 4 * D ^ 2 ≤ (N : ℝ)) (hN1 : 1 ≤ N)
    (c : ℕ → ℝ≥0) (q : ℕ → ℝ≥0∞) (T : ℕ → Finset ℕ)
    (hT : ∀ j, N ≤ j → ∀ k ∈ T j, δ ≤ (c k : ℝ) ∧ |(j : ℝ) - k| ≤ D * Real.sqrt j)
    (hbd : ∀ j, N ≤ j → q j ≤ ENNReal.ofReal (C₀ / (ε * Real.sqrt j)) * ∑ k ∈ T j, q k) :
    ∑' j : ℕ, (if N ≤ j then q j else 0) ≤
      ENNReal.ofReal (C₀ * (4 * D + 5) / (ε * δ)) * ∑' k : ℕ, (c k : ℝ≥0∞) * q k := by
  set g : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (C₀ / (ε * Real.sqrt j)) with hg
  set F : ℕ → ℕ → ℝ≥0∞ := fun j k => (if N ≤ j ∧ k ∈ T j then g j else 0) * q k with hF
  have step1 : ∀ j, (if N ≤ j then q j else 0) ≤ ∑' k, F j k := by
    intro j
    by_cases hj : N ≤ j
    · rw [if_pos hj]
      refine (hbd j hj).trans ?_
      have : ∑' k, F j k = ∑ k ∈ T j, g j * q k := by
        rw [tsum_eq_sum (s := T j)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp only [hF, if_pos (And.intro hj hk)]
        · intro k hk; simp [hF, hk]
      rw [this, ← Finset.mul_sum]
    · rw [if_neg hj]; exact zero_le
  have step2 : ∑' j, (if N ≤ j then q j else 0) ≤ ∑' k, ∑' j, F j k :=
    calc _ ≤ ∑' j, ∑' k, F j k := ENNReal.tsum_le_tsum step1
      _ = _ := ENNReal.tsum_comm
  have hM0 : 0 ≤ C₀ * (4 * D + 5) / ε := by positivity
  have step3 : ∀ k, ∑' j, F j k ≤
      ENNReal.ofReal (C₀ * (4 * D + 5) / ε) * (if δ ≤ (c k : ℝ) then q k else 0) := by
    intro k
    by_cases hk : δ ≤ (c k : ℝ)
    · rw [if_pos hk]
      set J : Set ℕ := {j | N ≤ j ∧ k ∈ T j} with hJ
      have hFJ : ∀ j, F j k = J.indicator g j * q k := by
        intro j; simp only [hF, Set.indicator, hJ, Set.mem_setOf_eq]
      have hcond : ∀ j ∈ J, (k : ℝ) ≤ 2 * j ∧ (j : ℝ) ≤ 2 * k ∧ |(j : ℝ) - k| ≤ D * Real.sqrt j := by
        intro j hj
        obtain ⟨hNj, hkT⟩ := hj
        obtain ⟨_, hab⟩ := hT j hNj k hkT
        have hjN : (N : ℝ) ≤ j := by exact_mod_cast hNj
        have hhb := half_bound hD (show 4 * D ^ 2 ≤ (j : ℝ) by linarith)
        have h2 := (abs_le.1 (hab.trans hhb))
        refine ⟨?_, ?_, hab⟩
        · have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          linarith [h2.1, h2.2]
        · linarith [h2.1, h2.2]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · have : ∀ j, F j k = 0 := by
          intro j
          rw [hFJ j]
          by_cases hj : j ∈ J
          · exfalso
            have := (hcond j hj).2.1
            have hjN : (N : ℝ) ≤ j := by exact_mod_cast hj.1
            have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
            rw [hk0] at *
            simp at *
            linarith
          · rw [Set.indicator_of_notMem hj, zero_mul]
        rw [ENNReal.tsum_eq_zero.2 this]; exact zero_le
      · have hms := mult_sum hD hε hC (k := k) hk0 J hcond
        calc ∑' j, F j k = ∑' j, J.indicator g j * q k := tsum_congr hFJ
          _ = (∑' j, J.indicator g j) * q k := ENNReal.tsum_mul_right
          _ ≤ ENNReal.ofReal (C₀ * (4 * D + 5) / ε) * q k := mul_le_mul' hms le_rfl
    · rw [if_neg hk, mul_zero]
      refine le_of_eq (ENNReal.tsum_eq_zero.2 fun j => ?_)
      simp only [hF]
      by_cases h : N ≤ j ∧ k ∈ T j
      · exact absurd (hT j h.1 k h.2).1 hk
      · rw [if_neg h, zero_mul]
  have step4 : ∀ k, (if δ ≤ (c k : ℝ) then q k else 0) ≤
      ENNReal.ofReal δ⁻¹ * ((c k : ℝ≥0∞) * q k) := by
    intro k
    by_cases hk : δ ≤ (c k : ℝ)
    · rw [if_pos hk]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal δ⁻¹ * (c k : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le), ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        rw [← div_eq_inv_mul, le_div_iff₀ hδ]; linarith
      calc q k = 1 * q k := (one_mul _).symm
        _ ≤ (ENNReal.ofReal δ⁻¹ * (c k : ℝ≥0∞)) * q k := mul_le_mul' h1 le_rfl
        _ = _ := mul_assoc _ _ _
    · rw [if_neg hk]; exact zero_le
  calc ∑' j, (if N ≤ j then q j else 0) ≤ ∑' k, ∑' j, F j k := step2
    _ ≤ ∑' k, ENNReal.ofReal (C₀ * (4 * D + 5) / ε) *
          (ENNReal.ofReal δ⁻¹ * ((c k : ℝ≥0∞) * q k)) :=
        ENNReal.tsum_le_tsum fun k => (step3 k).trans (mul_le_mul' le_rfl (step4 k))
    _ = ENNReal.ofReal (C₀ * (4 * D + 5) / ε) *
          (ENNReal.ofReal δ⁻¹ * ∑' k, (c k : ℝ≥0∞) * q k) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hM0]
        congr 2
        field_simp

/-! ### The low indices -/

lemma inv_coe_le {δ : ℝ} (hδ : 0 < δ) {c : ℝ≥0} (h : δ ≤ (c : ℝ)) :
    ((c : ℝ≥0∞))⁻¹ ≤ ENNReal.ofReal δ⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos hδ]
  apply ENNReal.inv_le_inv.2
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h

lemma inv_coe_mul_le {δ w : ℝ} (hδ : 0 < δ) (hw : 0 < w) {c : ℝ≥0} (h : δ ≤ (c : ℝ)) :
    ((c : ℝ≥0∞) * ENNReal.ofReal w)⁻¹ ≤ ENNReal.ofReal (δ⁻¹ * w⁻¹) := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := coe_ne_zero_of_delta hδ h
  have hw0 : ENNReal.ofReal w ≠ 0 := (ENNReal.ofReal_pos.2 hw).ne'
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.coe_ne_top),
    ENNReal.ofReal_mul (inv_nonneg.2 hδ.le), ENNReal.ofReal_inv_of_pos hw]
  exact mul_le_mul' (inv_coe_le hδ h |>.trans (by rw [ENNReal.ofReal_inv_of_pos hδ])) le_rfl

lemma low_part {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a) (hlam : 0 < lam)
    {δ : ℝ} (hδ : 0 < δ) (N Smax : ℕ) :
    ∃ K : ℝ, ∀ (c : ℕ → ℝ≥0) (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u → ∀ s : ℕ, N < s → s ≤ Smax →
      δ ≤ (c s : ℝ) →
      ∑ j ∈ Finset.range N, weight p a b j * weightedIntegral lam y u j ≤
        ENNReal.ofReal K * (chiMass lam + sparseEnergy c p a b lam y u) := by
  obtain ⟨_, part2, part3⟩ := individual_weighted_norms hp hb ha hlam δ hδ
  choose Cf hCf using part3
  set Csum : ℝ := ∑ s' ∈ Finset.range (Smax + 1), ∑ j ∈ Finset.range N,
    (if h : j < s' then |Cf j s' h| else 0) with hCsum
  set Wsum : ℝ := ∑ s' ∈ Finset.range (Smax + 1), (Comparison.energyWeight p a b s')⁻¹ with hWsum
  have hW0 : 0 ≤ Wsum := Finset.sum_nonneg fun s' _ =>
    inv_nonneg.2 (Comparison.energyWeight_pos (p := p) (a := a) hb s').le
  set Kc : ℝ := 1 + Wsum / δ + 1 / δ with hKc
  refine ⟨Csum * Kc, ?_⟩
  intro c u y hu s hNs hsS hcs
  set E := sparseEnergy c p a b lam y u with hE
  set X : ℝ≥0∞ := massIntegral lam y u + E / (c s : ℝ≥0∞) with hX
  have hs1 : 1 ≤ s := by omega
  -- the finitely many individual bounds
  have hq : ∑ j ∈ Finset.range N, weight p a b j * weightedIntegral lam y u j ≤
      ENNReal.ofReal Csum * X := by
    have h1 : ∀ j ∈ Finset.range N, weight p a b j * weightedIntegral lam y u j ≤
        ENNReal.ofReal (if h : j < s then |Cf j s h| else 0) * X := by
      intro j hj
      have hjs : j < s := by have := Finset.mem_range.1 hj; omega
      rw [dif_pos hjs]
      exact (hCf j s hjs c u y hu hcs).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by
      split_ifs <;> positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hnn : ∀ s' ∈ Finset.range (Smax + 1), 0 ≤ ∑ j ∈ Finset.range N,
        (if h : j < s' then |Cf j s' h| else 0) := fun s' _ =>
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    exact Finset.single_le_sum (f := fun s' => ∑ j ∈ Finset.range N,
      (if h : j < s' then |Cf j s' h| else 0)) hnn (Finset.mem_range.2 (by omega))
  -- `X` in terms of the sparse energy and the mass
  have hmass := part2 c u y hu s hs1 hcs
  have hew := Comparison.energyWeight_pos (p := p) (a := a) hb s
  have hws : weight p a b s = ENNReal.ofReal (Comparison.energyWeight p a b s) := rfl
  have hB1 : E / ((c s : ℝ≥0∞) * weight p a b s) ≤ E * ENNReal.ofReal (Wsum / δ) := by
    rw [div_eq_mul_inv, hws]
    refine mul_le_mul' le_rfl ((inv_coe_mul_le hδ hew hcs).trans (ENNReal.ofReal_le_ofReal ?_))
    have : (Comparison.energyWeight p a b s)⁻¹ ≤ Wsum :=
      Finset.single_le_sum (f := fun s' => (Comparison.energyWeight p a b s')⁻¹)
        (fun s' _ => inv_nonneg.2 (Comparison.energyWeight_pos (p := p) (a := a) hb s').le)
        (Finset.mem_range.2 (by omega))
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.2 hδ.le)
  have hB2 : E / (c s : ℝ≥0∞) ≤ E * ENNReal.ofReal (1 / δ) := by
    rw [div_eq_mul_inv, one_div]
    exact mul_le_mul' le_rfl (inv_coe_le hδ hcs)
  have hXle : X ≤ ENNReal.ofReal Kc * (chiMass lam + E) := by
    have h1 : X ≤ chiMass lam + E * ENNReal.ofReal (Wsum / δ + 1 / δ) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
      calc X = massIntegral lam y u + E / (c s : ℝ≥0∞) := rfl
        _ ≤ (chiMass lam + E / ((c s : ℝ≥0∞) * weight p a b s)) + E / (c s : ℝ≥0∞) :=
            add_le_add hmass le_rfl
        _ ≤ (chiMass lam + E * ENNReal.ofReal (Wsum / δ)) + E * ENNReal.ofReal (1 / δ) :=
            add_le_add (add_le_add le_rfl hB1) hB2
        _ = _ := by ring
    refine h1.trans ?_
    have hK1 : (1 : ℝ) ≤ Kc := by
      have : 0 ≤ Wsum / δ := by positivity
      have : 0 ≤ 1 / δ := by positivity
      linarith
    have hK2 : Wsum / δ + 1 / δ ≤ Kc := by linarith
    calc chiMass lam + E * ENNReal.ofReal (Wsum / δ + 1 / δ)
        ≤ ENNReal.ofReal Kc * chiMass lam + ENNReal.ofReal Kc * E := by
          refine add_le_add ?_ ?_
          · calc chiMass lam = 1 * chiMass lam := (one_mul _).symm
              _ ≤ ENNReal.ofReal Kc * chiMass lam :=
                mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hK1) le_rfl
          · rw [mul_comm]; exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK2) le_rfl
      _ = _ := by ring
  calc ∑ j ∈ Finset.range N, weight p a b j * weightedIntegral lam y u j
      ≤ ENNReal.ofReal Csum * X := hq
    _ ≤ ENNReal.ofReal Csum * (ENNReal.ofReal Kc * (chiMass lam + E)) := mul_le_mul' le_rfl hXle
    _ = ENNReal.ofReal (Csum * Kc) * (chiMass lam + E) := by
        have hC0 : 0 ≤ Csum := Finset.sum_nonneg fun s' _ =>
          Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC0]

/-! ### The comparison -/

/-- **MO-08** (`thm:MO-08`): comparison with a positive spatial weight.  The constant is chosen after the
window parameters and before the coefficient sequence, the windows, `u` and `y`. -/
theorem positive_spatial_weight_comparison {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a)
    (hlam : 0 < lam) (D δ₀ δ ε : ℝ) (hD : 0 < D) (hδ₀ : 0 < δ₀) (hδ : 0 < δ) (hε : 0 < ε)
    (j₀ : ℕ) :
    ∃ C : ℝ, ∀ c : ℕ → ℝ≥0,
      (∀ j : ℕ, j₀ ≤ j → ∃ Sm Sp : Finset ℕ,
        (∀ k ∈ Sm, δ ≤ (c k : ℝ) ∧ (j : ℝ) - D * Real.sqrt j ≤ k ∧
          (k : ℝ) ≤ (j : ℝ) - δ₀ * Real.sqrt j) ∧ ε * Real.sqrt j ≤ (Sm.card : ℝ) ∧
        (∀ k ∈ Sp, δ ≤ (c k : ℝ) ∧ (j : ℝ) + δ₀ * Real.sqrt j ≤ k ∧
          (k : ℝ) ≤ (j : ℝ) + D * Real.sqrt j) ∧ ε * Real.sqrt j ≤ (Sp.card : ℝ)) →
      ∀ (u : ℝ → ℂ) (y : ℝ), ContDiff ℝ ∞ u →
        completedSum p a b lam y u ≤
          ENNReal.ofReal C * (chiMass lam + sparseEnergy c p a b lam y u) := by
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨L₀, C₀, hL₀, hC₀⟩ := sqrt_window_endpoint_control (D₀ := 2 * Real.sqrt 2 * D) hp hb hlam
    (by positivity)
  set N : ℕ := j₀ + 2 * L₀ + ⌈4 * D ^ 2⌉₊ + 1 with hNdef
  set Smax : ℕ := N + ⌈D * Real.sqrt N⌉₊ with hSmax
  obtain ⟨K, hK⟩ := low_part hp hb ha hlam hδ N Smax
  set Chigh : ℝ := |C₀| * (4 * D + 5) / (ε * δ) with hChigh
  have hChigh0 : 0 ≤ Chigh := by positivity
  refine ⟨|K| + Chigh + 1, ?_⟩
  intro c hwin u y hu
  have hCpos : 0 < |K| + Chigh + 1 := by positivity
  set E := sparseEnergy c p a b lam y u with hE
  by_cases hEtop : E = ⊤
  · rw [hEtop, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  have hElt : E < ⊤ := lt_top_iff_ne_top.2 hEtop
  have hN4 : 4 * D ^ 2 ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (4 * D ^ 2)
    have h2 : ⌈4 * D ^ 2⌉₊ ≤ N := by omega
    have h3 : (⌈4 * D ^ 2⌉₊ : ℝ) ≤ N := by exact_mod_cast h2
    linarith
  have hN1 : 1 ≤ N := by omega
  have hj0N : j₀ ≤ N := by omega
  -- the window witnesses
  have hwin' : ∀ j : ℕ, ∃ Sm Sp : Finset ℕ, j₀ ≤ j →
      ((∀ k ∈ Sm, δ ≤ (c k : ℝ) ∧ (j : ℝ) - D * Real.sqrt j ≤ k ∧
          (k : ℝ) ≤ (j : ℝ) - δ₀ * Real.sqrt j) ∧ ε * Real.sqrt j ≤ (Sm.card : ℝ) ∧
        (∀ k ∈ Sp, δ ≤ (c k : ℝ) ∧ (j : ℝ) + δ₀ * Real.sqrt j ≤ k ∧
          (k : ℝ) ≤ (j : ℝ) + D * Real.sqrt j) ∧ ε * Real.sqrt j ≤ (Sp.card : ℝ)) := by
    intro j
    by_cases h : j₀ ≤ j
    · obtain ⟨Sm, Sp, hh⟩ := hwin j h
      exact ⟨Sm, Sp, fun _ => hh⟩
    · exact ⟨∅, ∅, fun h' => absurd h' h⟩
  choose Sm Sp hS using hwin'
  -- every `Sp j` (j ≥ j₀, j ≥ 1) is nonempty
  have hSpne : ∀ j : ℕ, j₀ ≤ j → 1 ≤ j → ∃ k ∈ Sp j, δ ≤ (c k : ℝ) ∧ j ≤ k := by
    intro j hj hj1
    obtain ⟨_, _, hSp, hcp⟩ := hS j hj
    have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 (by exact_mod_cast hj1)
    have hcard : 0 < (Sp j).card := by
      have : (0 : ℝ) < ((Sp j).card : ℝ) := lt_of_lt_of_le (by positivity) hcp
      exact_mod_cast this
    obtain ⟨k, hk⟩ := Finset.card_pos.1 hcard
    obtain ⟨h1, h2, _⟩ := hSp k hk
    refine ⟨k, hk, h1, ?_⟩
    have : (j : ℝ) ≤ k := by nlinarith [mul_pos hδ₀ hsj]
    exact_mod_cast this
  have hstrong : ∀ N' : ℕ, ∃ s : ℕ, N' ≤ s ∧ δ ≤ (c s : ℝ) := by
    intro N'
    obtain ⟨k, _, h1, h2⟩ := hSpne (max N' N) (by omega) (by omega)
    exact ⟨k, le_trans (le_max_left _ _) h2, h1⟩
  obtain ⟨part1, _, _⟩ := individual_weighted_norms hp hb ha hlam δ hδ
  have hfin := part1 c u y hu hstrong hElt
  -- a strong index in `S_N^+`
  obtain ⟨s, hcs, hsN1, hsN2⟩ : ∃ s : ℕ, δ ≤ (c s : ℝ) ∧ (N : ℝ) + δ₀ * Real.sqrt N ≤ s ∧
      (s : ℝ) ≤ (N : ℝ) + D * Real.sqrt N := by
    obtain ⟨k, hk, _, _⟩ := hSpne N hj0N hN1
    obtain ⟨h1, h2, h3⟩ := (hS N hj0N).2.2.1 k hk
    exact ⟨k, h1, h2, h3⟩
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN1)
  have hNs : N < s := by
    have : (N : ℝ) < s := by nlinarith [mul_pos hδ₀ hsqN]
    exact_mod_cast this
  have hsS' : s ≤ Smax := by
    have h1 : (s : ℝ) ≤ (Smax : ℝ) := by
      have := Nat.le_ceil (D * Real.sqrt N)
      simp only [hSmax]; push_cast; linarith
    exact_mod_cast h1
  have hlow := hK c u y hu s hNs hsS' hcs
  -- the high indices
  set q : ℕ → ℝ≥0∞ := fun j => weight p a b j * weightedIntegral lam y u j with hq
  have hbd : ∀ j, N ≤ j → q j ≤ ENNReal.ofReal (|C₀| / (ε * Real.sqrt j)) *
      ∑ k ∈ Sm j ∪ Sp j, q k := by
    intro j hj
    have hj0 : j₀ ≤ j := by omega
    have hj1 : 1 ≤ j := by omega
    have hj4 : 4 * D ^ 2 ≤ (j : ℝ) := by
      have : (N : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    have hj2 : 2 * L₀ ≤ j := by omega
    obtain ⟨hSm, hcm, hSp, hcp⟩ := hS j hj0
    have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 (by exact_mod_cast hj1)
    set Qf : ℕ → ℝ := fun i => weightedQFin p a b lam y u i (hfin i) with hQf
    have hQ0 : ∀ i, 0 ≤ Qf i := fun i => ENNReal.toReal_nonneg
    have hpair : ∀ l ∈ Sm j, ∀ r ∈ Sp j, Qf j ≤ |C₀| * (Qf l + Qf r) := by
      intro l hl r hr
      obtain ⟨_, hl1, hl2⟩ := hSm l hl
      obtain ⟨_, hr1, hr2⟩ := hSp r hr
      obtain ⟨c1, c2, c3, c4, c5⟩ := pair_cond hD hδ₀ (L₀ := L₀) hj4 hj2 hj1 hl1 hl2 hr1 hr2
      have := hC₀ a ha u y hu hfin l r c1 c2 c3 j c4 c5
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self C₀) (add_nonneg (hQ0 l) (hQ0 r))
    have havg := avg_bound hQ0 (abs_nonneg C₀) (j := j) (Sm := Sm j) (Sp := Sp j)
      (e := ε * Real.sqrt j) (by positivity) hcm hcp hpair
    have hdisj : Disjoint (Sm j) (Sp j) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (hSm k hk1).2.2
      have h2 := (hSp k hk2).2.1
      nlinarith [mul_pos hδ₀ hsj]
    rw [Finset.sum_union hdisj]
    have hqj : q j = ENNReal.ofReal (Qf j) := (ofReal_weightedQFin p a b lam y u j (hfin j)).symm
    have hqk : ∀ k, q k = ENNReal.ofReal (Qf k) := fun k =>
      (ofReal_weightedQFin p a b lam y u k (hfin k)).symm
    rw [hqj]
    calc ENNReal.ofReal (Qf j) ≤ ENNReal.ofReal ((|C₀| / (ε * Real.sqrt j)) *
          (∑ k ∈ Sm j, Qf k + ∑ k ∈ Sp j, Qf k)) := ENNReal.ofReal_le_ofReal havg
      _ = ENNReal.ofReal (|C₀| / (ε * Real.sqrt j)) *
          (∑ k ∈ Sm j, q k + ∑ k ∈ Sp j, q k) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
          (Finset.sum_nonneg fun k _ => hQ0 k) (Finset.sum_nonneg fun k _ => hQ0 k),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => hQ0 k),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => hQ0 k)]
        simp only [hqk]
  have hT : ∀ j, N ≤ j → ∀ k ∈ Sm j ∪ Sp j, δ ≤ (c k : ℝ) ∧ |(j : ℝ) - k| ≤ D * Real.sqrt j := by
    intro j hj k hk
    have hj0 : j₀ ≤ j := by omega
    have hj1 : 1 ≤ j := by omega
    have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 (by exact_mod_cast hj1)
    obtain ⟨hSm, _, hSp, _⟩ := hS j hj0
    rcases Finset.mem_union.1 hk with hk | hk
    · obtain ⟨h1, h2, h3⟩ := hSm k hk
      refine ⟨h1, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith [mul_pos hδ₀ hsj]
    · obtain ⟨h1, h2, h3⟩ := hSp k hk
      refine ⟨h1, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith [mul_pos hδ₀ hsj]
  have hhigh := high_sum_bound hD hε (abs_nonneg C₀) hδ N hN4 hN1 c q (fun j => Sm j ∪ Sp j) hT hbd
  have hEeq : E = ∑' k : ℕ, (c k : ℝ≥0∞) * q k := by
    simp only [hE, sparseEnergy, hq]
    exact tsum_congr fun k => mul_assoc _ _ _
  -- split the completed sum
  have hsplit : completedSum p a b lam y u ≤
      ∑ j ∈ Finset.range N, q j + ∑' j : ℕ, (if N ≤ j then q j else 0) := by
    have h1 : completedSum p a b lam y u ≤
        ∑' j : ℕ, ((if j < N then q j else 0) + (if N ≤ j then q j else 0)) := by
      unfold completedSum
      refine ENNReal.tsum_le_tsum fun j => ?_
      by_cases hj : j < N
      · rw [if_pos hj, if_neg (by omega), add_zero]
      · rw [if_neg hj, if_pos (by omega), zero_add]
    refine h1.trans (le_of_eq ?_)
    rw [ENNReal.tsum_add]
    congr 1
    rw [tsum_eq_sum (s := Finset.range N)]
    · exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.1 hj)
    · intro j hj; exact if_neg (by simpa using hj)
  have hlow' : ∑ j ∈ Finset.range N, q j ≤ ENNReal.ofReal K * (chiMass lam + E) := hlow
  have hhigh' : ∑' j : ℕ, (if N ≤ j then q j else 0) ≤ ENNReal.ofReal Chigh * E := by
    rw [hEeq]; exact hhigh
  calc completedSum p a b lam y u
      ≤ ∑ j ∈ Finset.range N, q j + ∑' j : ℕ, (if N ≤ j then q j else 0) := hsplit
    _ ≤ ENNReal.ofReal |K| * (chiMass lam + E) + ENNReal.ofReal Chigh * (chiMass lam + E) :=
        add_le_add (hlow'.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self K)) le_rfl))
          (hhigh'.trans (mul_le_mul' le_rfl le_add_self))
    _ = ENNReal.ofReal (|K| + Chigh) * (chiMass lam + E) := by
        rw [← add_mul, ← ENNReal.ofReal_add (abs_nonneg K) hChigh0]
    _ ≤ ENNReal.ofReal (|K| + Chigh + 1) * (chiMass lam + E) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl

end NlsGge.InfiniteVolume.PositiveEnergy
