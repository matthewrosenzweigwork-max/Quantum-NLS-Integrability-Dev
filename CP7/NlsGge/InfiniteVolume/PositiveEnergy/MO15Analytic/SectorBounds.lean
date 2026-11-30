import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.Sector

set_option autoImplicit false

/-!
# MO-15, block W4: sector sums over the full lattice at a fixed multiplier mode

Two bounds for `∑_{n : m + Σ n_i = 0, P n} K_{J,k}(H) ∏ β_i(n_i)`:
* `sector_bound_pred`: through the normalized kernel, for any gain bound `G` valid on `P`
  (used with `P = True, G = 1` and with `P = (R < H), G = R^{−g₁}`), cost `(2k+2)²` for the pair partition;
* `sector_bound_compact`: on `H ≤ R` directly, `K_{J,k}(H) ≤ K_{J,k}(R)` and the weights are bounded below
  on `[−R, R]`; the same decaying factors are inserted at one constant cost per slot.
Both end with `pair_lattice_bound`: `M² (√L (C₁+M²)/2)^{2k}`.
-/

noncomputable section
open Finset NlsGge.Signed
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

open NlsGge.InfiniteVolume

theorem ite_const_mul (P : Prop) [Decidable P] (K x : ℝ≥0∞) :
    (if P then K * x else 0) = K * (if P then x else 0) := by
  split_ifs <;> simp

/-- Sector bound through the normalized kernel, on a decidable subset `P` of tuples. -/
theorem sector_bound_pred {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    {s Cs c : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) {J k : ℕ} {L C₁ M : ℝ} (hL : 0 < L)
    (hC₁ : 0 ≤ C₁)
    (hker : ∀ (q : ℝ) (r : Fin (2 * k + 2) → ℝ), q + ∑ i, r i = 0 →
        ∃ i₁ i₂ : Fin (2 * k + 2), i₁ ≠ i₂ ∧
          hierKernel a J k ((|q| + ∑ i, |r i|) / 2) *
              ∏ i, (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (r i)))⁻¹ ≤
            Cs ^ (k + 1) / (k.factorial : ℝ) *
              (if 1 ≤ (|q| + ∑ i, |r i|) / 2 then
                ((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) *
              Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
              ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p)))
    (hCs : 0 ≤ Cs)
    (hE : ∑' t : ℤ, ENNReal.ofReal (Real.exp (-c * |freq L t| ^ (2 / p)) ^ 2) ≤
      ENNReal.ofReal (C₁ * L))
    (m : ℤ) (P : (Fin (2 * k + 2) → ℤ) → Prop) [DecidablePred P] (G : ℝ)
    (hG : ∀ n : Fin (2 * k + 2) → ℤ, ∑ i, n i = -m → P n →
      (if 1 ≤ Hfreq L m n then Hfreq L m n ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) ≤ G)
    (β bb : Fin (2 * k + 2) → ℤ → ℝ) (hbb : ∀ i t, 0 ≤ bb i t)
    (hβ : ∀ i t, β i t =
      (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L t)))⁻¹ * bb i t)
    (hB : ∀ i, ∑' t : ℤ, ENNReal.ofReal (bb i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ P n then
        ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) else 0) ≤
      ((2 * k + 2 : ℕ) : ℝ≥0∞) ^ 2 *
        (ENNReal.ofReal (Cs ^ (k + 1) / (k.factorial : ℝ) * G *
          Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) *
        (ENNReal.ofReal (M ^ 2) *
          ENNReal.ofReal (Real.sqrt L * ((C₁ + M ^ 2) / 2)) ^ (2 * k))) := by
  set e : ℤ → ℝ := fun t => Real.exp (-c * |freq L t| ^ (2 / p)) with he
  set K : ℝ≥0∞ := ENNReal.ofReal (Cs ^ (k + 1) / (k.factorial : ℝ) * G *
    Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) with hK
  refine tsum_le_pairs _ (fun i₁ i₂ n => if ∑ i, n i = -m then
      K * ∏ i, ENNReal.ofReal (pairSlot i₁ i₂ e bb i (n i)) else 0) _ (fun n => ?_)
    (fun i₁ i₂ hne => ?_)
  · by_cases hn : ∑ i, n i = -m ∧ P n
    · rw [if_pos hn]
      have h := pointwise_pairs hp hS ha0 (L := L) hker hCs G m n hn.1 (hG n hn.1 hn.2) β bb hbb hβ
      refine h.trans (le_of_eq (Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl
        fun i₂ _ => ?_))
      beta_reduce
      rw [if_pos hn.1]
    · rw [if_neg hn]; exact zero_le
  · beta_reduce
    refine le_trans (le_of_eq ((tsum_congr fun n => ite_const_mul _ _ _).trans
      ENNReal.tsum_mul_left)) ?_
    exact mul_le_mul_of_nonneg_left (pair_lattice_bound hL hC₁ e (fun t => (Real.exp_pos _).le) hE bb
      hbb hB hne (-m)) zero_le

/-- Compact-frequency sector bound on `H ≤ R`. -/
theorem sector_bound_compact {p b B : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    {s κ c : ℝ} (hκ0 : 0 < κ) (hs : 0 ≤ s)
    (hκ : ∀ r : ℝ, (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun r))⁻¹ ≤
        κ * ((1 + |r|) ^ ((p - 1) / p / 2 + s) *
          Real.exp (-(p * b ^ (2 / p) / 2) * |r| ^ (2 / p))))
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) {J k : ℕ} {L C₁ M R : ℝ}
    (hL : 0 < L) (hC₁ : 0 ≤ C₁) (hR : 0 < R) (hc : 0 ≤ c) (hb : 0 < b)
    (hE : ∑' t : ℤ, ENNReal.ofReal (Real.exp (-c * |freq L t| ^ (2 / p)) ^ 2) ≤
      ENNReal.ofReal (C₁ * L))
    (m : ℤ) (β bb : Fin (2 * k + 2) → ℤ → ℝ) (hbb : ∀ i t, 0 ≤ bb i t)
    (hβ : ∀ i t, β i t =
      (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L t)))⁻¹ * bb i t)
    (hB : ∀ i, ∑' t : ℤ, ENNReal.ofReal (bb i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ Hfreq L m n ≤ R then
        ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) else 0) ≤
      ENNReal.ofReal (hierKernel a J k R *
          (κ * (1 + R) ^ ((p - 1) / p / 2 + s) * Real.exp (c * R ^ (2 / p))) ^ (2 * k + 2)) *
        (ENNReal.ofReal (M ^ 2) *
          ENNReal.ofReal (Real.sqrt L * ((C₁ + M ^ 2) / 2)) ^ (2 * k)) := by
  have hp0 : 0 < p := by linarith
  set e : ℤ → ℝ := fun t => Real.exp (-c * |freq L t| ^ (2 / p)) with he
  set Q : ℝ := κ * (1 + R) ^ ((p - 1) / p / 2 + s) * Real.exp (c * R ^ (2 / p)) with hQ
  have hγ0 : 0 ≤ (p - 1) / p / 2 + s := by
    have : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
    positivity
  have hQ0 : 0 ≤ Q := by positivity
  have h01 : (0 : Fin (2 * k + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have hKR0 : 0 ≤ hierKernel a J k R := hierKernel_nonneg (fun j => (ha j).1) J k hR.le
  calc ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ Hfreq L m n ≤ R then
        ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) else 0)
      ≤ ∑' n : Fin (2 * k + 2) → ℤ, ENNReal.ofReal (hierKernel a J k R * Q ^ (2 * k + 2)) *
          (if ∑ i, n i = -m then ∏ i, ENNReal.ofReal (pairSlot 0 1 e bb i (n i)) else 0) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        by_cases hn : ∑ i, n i = -m ∧ Hfreq L m n ≤ R
        · rw [if_pos hn, if_pos hn.1]
          have hH0 : 0 ≤ Hfreq L m n := by unfold Hfreq; positivity
          have hr : ∀ i, |freq L (n i)| ≤ R := by
            intro i
            have := abs_le_half_of_balanced (freq L m) (fun i => freq L (n i))
              (freq_balanced m n hn.1) i
            unfold Hfreq at hn; linarith [hn.2]
          have hslot : ∀ i, β i (n i) ≤ Q * pairSlot 0 1 e bb i (n i) := by
            intro i
            rw [hβ]
            have hw := hκ (freq L (n i))
            have hpoly : (1 + |freq L (n i)|) ^ ((p - 1) / p / 2 + s) ≤
                (1 + R) ^ ((p - 1) / p / 2 + s) :=
              Real.rpow_le_rpow (by positivity) (by linarith [hr i]) hγ0
            have hexp1 : Real.exp (-(p * b ^ (2 / p) / 2) * |freq L (n i)| ^ (2 / p)) ≤ 1 := by
              apply Real.exp_le_one_iff.2
              have : 0 ≤ p * b ^ (2 / p) / 2 * |freq L (n i)| ^ (2 / p) := by positivity
              linarith
            have hw' : (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun
                (freq L (n i))))⁻¹ ≤ κ * (1 + R) ^ ((p - 1) / p / 2 + s) := by
              refine hw.trans (mul_le_mul_of_nonneg_left ?_ hκ0.le)
              calc (1 + |freq L (n i)|) ^ ((p - 1) / p / 2 + s) *
                    Real.exp (-(p * b ^ (2 / p) / 2) * |freq L (n i)| ^ (2 / p))
                  ≤ (1 + R) ^ ((p - 1) / p / 2 + s) * 1 :=
                    mul_le_mul hpoly hexp1 (Real.exp_pos _).le (by positivity)
                _ = _ := mul_one _
            have hins : 1 ≤ Real.exp (c * R ^ (2 / p)) * e (n i) := by
              simp only [he]
              rw [← Real.exp_add]
              apply Real.one_le_exp
              have : |freq L (n i)| ^ (2 / p) ≤ R ^ (2 / p) :=
                Real.rpow_le_rpow (abs_nonneg _) (hr i) (by positivity)
              nlinarith
            have hbi := hbb i (n i)
            have hP : κ * (1 + R) ^ ((p - 1) / p / 2 + s) ≤ Q := by
              rw [hQ]; exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
            unfold pairSlot
            split_ifs with h
            · calc (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L (n i))))⁻¹ *
                    bb i (n i) ≤ (κ * (1 + R) ^ ((p - 1) / p / 2 + s)) * bb i (n i) :=
                    mul_le_mul_of_nonneg_right hw' hbi
                _ ≤ Q * bb i (n i) := mul_le_mul_of_nonneg_right hP hbi
            · calc (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L (n i))))⁻¹ *
                    bb i (n i) ≤ (κ * (1 + R) ^ ((p - 1) / p / 2 + s)) * bb i (n i) :=
                    mul_le_mul_of_nonneg_right hw' hbi
                _ ≤ (κ * (1 + R) ^ ((p - 1) / p / 2 + s)) * (Real.exp (c * R ^ (2 / p)) * e (n i)) *
                    bb i (n i) :=
                    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hins) hbi
                _ = Q * (e (n i) * bb i (n i)) := by rw [hQ]; ring
          have hβ0 : ∀ i, 0 ≤ β i (n i) := fun i => by rw [hβ]; exact mul_nonneg (by positivity) (hbb i _)
          have hps0 : ∀ i, 0 ≤ pairSlot 0 1 e bb i (n i) := by
            intro i; unfold pairSlot; split_ifs
            · exact hbb i _
            · exact mul_nonneg (Real.exp_pos _).le (hbb i _)
          have hprod : ∏ i, β i (n i) ≤ Q ^ (2 * k + 2) * ∏ i, pairSlot 0 1 e bb i (n i) := by
            calc ∏ i, β i (n i) ≤ ∏ i, (Q * pairSlot 0 1 e bb i (n i)) :=
                  Finset.prod_le_prod₀ (fun i _ => hβ0 i) (fun i _ => hslot i)
              _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          have hmono := hierKernel_mono hp0 ha J k hH0 hn.2 hR
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hβ0 i),
            ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hps0 i),
            ← ENNReal.ofReal_mul (hierKernel_nonneg (fun j => (ha j).1) J k hH0),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc hierKernel a J k (Hfreq L m n) * ∏ i, β i (n i)
              ≤ hierKernel a J k R * (Q ^ (2 * k + 2) * ∏ i, pairSlot 0 1 e bb i (n i)) :=
                mul_le_mul hmono hprod (prod_nonneg fun i _ => hβ0 i) hKR0
            _ = _ := by ring
        · rw [if_neg hn]; exact zero_le
    _ = ENNReal.ofReal (hierKernel a J k R * Q ^ (2 * k + 2)) *
          ∑' n : Fin (2 * k + 2) → ℤ,
            (if ∑ i, n i = -m then ∏ i, ENNReal.ofReal (pairSlot 0 1 e bb i (n i)) else 0) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_lattice_bound hL hC₁ e (fun t => (Real.exp_pos _).le)
        hE bb hbb hB h01 (-m)) zero_le

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
