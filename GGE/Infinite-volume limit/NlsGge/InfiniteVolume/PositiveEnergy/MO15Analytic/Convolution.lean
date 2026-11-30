import Mathlib

set_option autoImplicit false

/-!
# MO-15, block W4 (combinatorial core): momentum-constrained lattice sums

Source: `proof:MO-15`, paragraph "The physical lattice sums and the multiplier": "With the `2k`
unselected indices fixed, momentum determines one selected index from the other by an integer
translation and possibly reflection.  Cauchy–Schwarz bounds the selected sum by `‖b_a‖₂‖b_b‖₂`."
Here, in `ℝ≥0∞` (no totalized real sums), for nonnegative slot functions `F_i : ℤ → ℝ`:
`2 ∑_{n : Σ n_i = x} ∏_i F_i(n_i) ≤ (‖F_{i₁}‖₂² + ‖F_{i₂}‖₂²) ∏_{i ≠ i₁,i₂} ∑_t F_i(t)`.
LOCAL ROUTE (recorded in log.md): the selected-pair Cauchy–Schwarz is replaced by the pointwise AM–GM
`2fg ≤ f² + g²`, which suffices since all slots are bounded by the same ball radius.
-/

noncomputable section
open Finset
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

/-- `∑_{n : Fin m → ℤ} ∏_i G_i(n_i) = ∏_i ∑_t G_i(t)` in `ℝ≥0∞`. -/
theorem tsum_pi_prod : ∀ (m : ℕ) (G : Fin m → ℤ → ℝ≥0∞),
    ∑' n : Fin m → ℤ, ∏ i, G i (n i) = ∏ i, ∑' t, G i t
  | 0, G => by simp
  | m + 1, G => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℤ)).tsum_eq]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_pi_prod m (fun i => G i.succ), ENNReal.tsum_mul_right]

/-- AM–GM for a lattice convolution: `2 ∑_t f(t) g(y−t) ≤ ‖f‖² + ‖g‖²`. -/
theorem two_mul_conv_le (f g : ℤ → ℝ) (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 ≤ g t) (y : ℤ) :
    2 * ∑' t : ℤ, ENNReal.ofReal (f t) * ENNReal.ofReal (g (y - t)) ≤
      ∑' t : ℤ, ENNReal.ofReal (f t ^ 2) + ∑' t : ℤ, ENNReal.ofReal (g t ^ 2) := by
  have hshift : ∑' t : ℤ, ENNReal.ofReal (g (y - t) ^ 2) = ∑' t : ℤ, ENNReal.ofReal (g t ^ 2) :=
    (Equiv.subLeft y).tsum_eq (fun t => ENNReal.ofReal (g t ^ 2))
  rw [← hshift, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun t => ?_
  rw [← ENNReal.ofReal_mul (hf t), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := two_mul_le_add_sq (f t) (g (y - t))
  linarith

/-- Flattening the constrained sum at the first two slots. -/
theorem constrained_sum_eq (m : ℕ) (F : Fin (m + 2) → ℤ → ℝ≥0∞) (x : ℤ) :
    ∑' n : Fin (m + 2) → ℤ, (if ∑ i, n i = x then ∏ i, F i (n i) else 0) =
      ∑' n'' : Fin m → ℤ, (∏ j, F j.succ.succ (n'' j)) *
        ∑' t : ℤ, F 0 t * F 1 (x - t - ∑ j, n'' j) := by
  set e : ℤ × (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 2) → ℤ) :=
    (Equiv.prodCongr (Equiv.refl ℤ) (Fin.consEquiv (fun _ : Fin (m + 1) => ℤ))).trans
      (Fin.consEquiv (fun _ : Fin (m + 2) => ℤ)) with he
  rw [← e.tsum_eq, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_prod']
  simp only [he, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map,
    id, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.succ_zero_eq_one]
  have hcond : ∀ (t u : ℤ) (n'' : Fin m → ℤ),
      (t + (u + ∑ j, n'' j) = x) ↔ u = x - t - ∑ j, n'' j := by
    intro t u n''; constructor <;> intro h <;> omega
  calc ∑' t : ℤ, ∑' u : ℤ, ∑' n'' : Fin m → ℤ, (if t + (u + ∑ j, n'' j) = x then
          F 0 t * (F 1 u * ∏ j, F j.succ.succ (n'' j)) else 0)
      = ∑' t : ℤ, ∑' n'' : Fin m → ℤ, ∑' u : ℤ, (if t + (u + ∑ j, n'' j) = x then
          F 0 t * (F 1 u * ∏ j, F j.succ.succ (n'' j)) else 0) :=
        tsum_congr fun t => ENNReal.tsum_comm
    _ = ∑' t : ℤ, ∑' n'' : Fin m → ℤ,
          F 0 t * (F 1 (x - t - ∑ j, n'' j) * ∏ j, F j.succ.succ (n'' j)) := by
        refine tsum_congr fun t => tsum_congr fun n'' => ?_
        simp_rw [hcond t _ n'']
        exact tsum_ite_eq (x - t - ∑ j, n'' j)
          (fun u => F 0 t * (F 1 u * ∏ j, F j.succ.succ (n'' j)))
    _ = ∑' n'' : Fin m → ℤ, ∑' t : ℤ,
          F 0 t * (F 1 (x - t - ∑ j, n'' j) * ∏ j, F j.succ.succ (n'' j)) := ENNReal.tsum_comm
    _ = _ := by
        refine tsum_congr fun n'' => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun t => ?_
        ring

/-- The two-slot AM–GM convolution bound with all other slots summed freely. -/
theorem conv_bound (m : ℕ) (F : Fin (m + 2) → ℤ → ℝ) (hF : ∀ i t, 0 ≤ F i t) (x : ℤ) :
    2 * ∑' n : Fin (m + 2) → ℤ,
        (if ∑ i, n i = x then ∏ i, ENNReal.ofReal (F i (n i)) else 0) ≤
      (∑' t : ℤ, ENNReal.ofReal (F 0 t ^ 2) + ∑' t : ℤ, ENNReal.ofReal (F 1 t ^ 2)) *
        ∏ j : Fin m, ∑' t : ℤ, ENNReal.ofReal (F j.succ.succ t) := by
  rw [constrained_sum_eq m (fun i t => ENNReal.ofReal (F i t)) x, ← ENNReal.tsum_mul_left]
  calc ∑' n'' : Fin m → ℤ, 2 * ((∏ j, ENNReal.ofReal (F j.succ.succ (n'' j))) *
          ∑' t : ℤ, ENNReal.ofReal (F 0 t) * ENNReal.ofReal (F 1 (x - t - ∑ j, n'' j)))
      ≤ ∑' n'' : Fin m → ℤ, (∏ j, ENNReal.ofReal (F j.succ.succ (n'' j))) *
          (∑' t : ℤ, ENNReal.ofReal (F 0 t ^ 2) + ∑' t : ℤ, ENNReal.ofReal (F 1 t ^ 2)) := by
        refine ENNReal.tsum_le_tsum fun n'' => ?_
        rw [mul_left_comm]
        gcongr
        have h := two_mul_conv_le (F 0) (F 1) (hF 0) (hF 1) (x - ∑ j, n'' j)
        have e : ∀ t : ℤ, x - ∑ j, n'' j - t = x - t - ∑ j, n'' j := fun t => by ring
        simp_rw [e] at h
        exact h
    _ = _ := by
        rw [ENNReal.tsum_mul_right, tsum_pi_prod m (fun j t => ENNReal.ofReal (F j.succ.succ t)),
          mul_comm]

/-- A permutation sending `0 ↦ i₁`, `1 ↦ i₂`. -/
theorem exists_perm_zero_one {m : ℕ} {i₁ i₂ : Fin (m + 2)} (hne : i₁ ≠ i₂) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = i₁ ∧ σ 1 = i₂ := by
  set τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i₁ with hτ
  have h01 : (1 : Fin (m + 2)) ≠ 0 := by simp
  have hτ1 : τ 1 ≠ i₁ := by
    intro h
    have : τ (τ 1) = τ i₁ := by rw [h]
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    exact h01 this
  refine ⟨τ.trans (Equiv.swap (τ 1) i₂), ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [show τ 0 = i₁ from Equiv.swap_apply_left 0 i₁]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτ1) hne
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]

/-- **Momentum-constrained lattice sum** for an arbitrary selected pair `i₁ ≠ i₂`:
if both selected slots have `‖F‖₂² ≤ A` and every other slot has `∑ F ≤ K`, then
`∑_{n : Σ n_i = x} ∏_i F_i(n_i) ≤ A · K^m` (`m + 2` slots). -/
theorem pair_conv_bound (m : ℕ) (F : Fin (m + 2) → ℤ → ℝ) (hF : ∀ i t, 0 ≤ F i t)
    {i₁ i₂ : Fin (m + 2)} (hne : i₁ ≠ i₂) (A K : ℝ≥0∞)
    (hA₁ : ∑' t : ℤ, ENNReal.ofReal (F i₁ t ^ 2) ≤ A)
    (hA₂ : ∑' t : ℤ, ENNReal.ofReal (F i₂ t ^ 2) ≤ A)
    (hK : ∀ i, i ≠ i₁ → i ≠ i₂ → ∑' t : ℤ, ENNReal.ofReal (F i t) ≤ K) (x : ℤ) :
    ∑' n : Fin (m + 2) → ℤ, (if ∑ i, n i = x then ∏ i, ENNReal.ofReal (F i (n i)) else 0) ≤
      A * K ^ m := by
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hne
  -- reindex by `n = n' ∘ σ⁻¹`
  have hre : ∑' n : Fin (m + 2) → ℤ, (if ∑ i, n i = x then ∏ i, ENNReal.ofReal (F i (n i)) else 0) =
      ∑' n' : Fin (m + 2) → ℤ,
        (if ∑ i, n' i = x then ∏ i, ENNReal.ofReal (F (σ i) (n' i)) else 0) := by
    rw [← (Equiv.arrowCongr σ (Equiv.refl ℤ)).tsum_eq]
    refine tsum_congr fun n' => ?_
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
    have hs : ∑ i, n' (σ.symm i) = ∑ i, n' i := Equiv.sum_comp σ.symm n'
    have hp : ∏ i, ENNReal.ofReal (F i (n' (σ.symm i))) = ∏ i, ENNReal.ofReal (F (σ i) (n' i)) := by
      rw [← Equiv.prod_comp σ (fun i => ENNReal.ofReal (F i (n' (σ.symm i))))]
      simp
    rw [hs, hp]
  rw [hre]
  have hb := conv_bound m (fun i t => F (σ i) t) (fun i t => hF (σ i) t) x
  simp only [hσ0, hσ1] at hb
  have hprod : ∏ j : Fin m, ∑' t : ℤ, ENNReal.ofReal (F (σ j.succ.succ) t) ≤ K ^ m := by
    calc ∏ j : Fin m, ∑' t : ℤ, ENNReal.ofReal (F (σ j.succ.succ) t) ≤ ∏ _j : Fin m, K := by
          refine Finset.prod_le_prod fun j _ => hK _ ?_ ?_
          · rw [← hσ0]; intro h; exact Fin.succ_ne_zero _ (σ.injective h)
          · rw [← hσ1]; intro h
            have := σ.injective h
            exact Fin.succ_ne_zero _ (Fin.succ_injective _ (this.trans Fin.succ_zero_eq_one.symm))
      _ = K ^ m := by rw [prod_const, card_univ, Fintype.card_fin]
  have h2 : 2 * ∑' n' : Fin (m + 2) → ℤ,
      (if ∑ i, n' i = x then ∏ i, ENNReal.ofReal (F (σ i) (n' i)) else 0) ≤ 2 * (A * K ^ m) := by
    refine hb.trans ?_
    calc (∑' t : ℤ, ENNReal.ofReal (F i₁ t ^ 2) + ∑' t : ℤ, ENNReal.ofReal (F i₂ t ^ 2)) *
          ∏ j : Fin m, ∑' t : ℤ, ENNReal.ofReal (F (σ j.succ.succ) t) ≤ (A + A) * K ^ m := by
          gcongr
      _ = 2 * (A * K ^ m) := by rw [← two_mul, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
