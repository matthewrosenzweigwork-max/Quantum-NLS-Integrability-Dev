import NlsGge.InfiniteVolume.Hierarchy.UniquenessAdaptive

/-!
# HI-01 helpers (hard-chain, round 51): the low-order bound `B_L ≤ C L^ε`


... Their cell integrals are therefore bounded ... by a number `B_L ≥ 1` with `B_L ≤ C_{J,ε} L^ε`
for every `ε > 0`. This uses only finitely many polynomial factors and `h_L ≤ 1`."

Input: certified IN-POSITIVE-DENSITIES clause (1) (`positive_density_charge_identity.1`: `ρ_{2k}` is a real
polynomial in `Re/Im u^{(n)}`, `n ≤ k`).
* `abs_eval_le`: `|R(y)| ≤ ‖R‖₁ (1 + M)^{deg R}` when `|y_v| ≤ M`.
* `lowOrder_le`: `Σ_{k<d} energyCoeff_h(k) ρ_{2k}(u)(x) ≤ A (1+M)^D` when `‖u^{(m)}(x)‖ ≤ M` for `m < d`, `h ≤ 1`.
* `one_add_pow_le_of_subpoly`, `growth_on_cells`: the growth hypothesis `|∂^m u| ≤ C_ε ⟨x⟩^ε` on
  `|x| ≤ 2L + 1` gives `M ≤ C 10^{ε/2} L^ε`, hence `A(1+M)^D ≤ C' L^ε` for every `ε > 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

theorem abs_eval_le {σ : Type*} (R : MvPolynomial σ ℝ) (y : σ → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hy : ∀ v, |y v| ≤ M) :
    |MvPolynomial.eval y R| ≤ (∑ m ∈ R.support, |R.coeff m|) * (1 + M) ^ R.totalDegree := by
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : ∀ i ∈ m.support, |y i ^ m i| ≤ (1 + M) ^ m i := by
    intro i _
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hy i]) _
  calc ∏ i ∈ m.support, |y i ^ m i| ≤ ∏ i ∈ m.support, (1 + M) ^ m i := by
        gcongr with i hi
        exact h1 i hi
    _ = (1 + M) ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + M) ^ R.totalDegree :=
        pow_le_pow_right₀ (by linarith) (MvPolynomial.le_totalDegree hm)

/-- the density polynomials of IN-POSITIVE-DENSITIES (certified), chosen once -/
theorem density_poly_bound (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ D : ℕ, ∀ (u : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) u → ∀ (x M : ℝ), 0 ≤ M →
      (∀ m ≤ k, ‖iteratedDeriv m u x‖ ≤ M) →
        NlsGge.Hierarchy.Positive.density k u x ≤ A * (1 + M) ^ D := by
  obtain ⟨R, -, hR⟩ := NlsGge.Hierarchy.Positive.positive_density_charge_identity.1 k
  refine ⟨∑ m ∈ R.support, |R.coeff m|, Finset.sum_nonneg fun _ _ => abs_nonneg _, R.totalDegree,
    fun u hu x M hM hb => ?_⟩
  rw [hR u hu x]
  refine (le_abs_self _).trans (abs_eval_le R _ hM fun v => ?_)
  have hv := hb v.1 (Nat.lt_succ_iff.mp v.1.2)
  split_ifs
  · exact (Complex.abs_im_le_norm _).trans hv
  · exact (Complex.abs_re_le_norm _).trans hv

/-- the low-order energy terms are polynomially bounded in the jet size -/
theorem lowOrder_le (d : ℕ) {aH : ℝ} (haH : 0 ≤ aH) (cmax : ℝ≥0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ D : ℕ, ∀ (c : ℕ → ℝ≥0), (∀ k, c k ≤ cmax) → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ (u : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) u → ∀ (x M : ℝ), 0 ≤ M →
      (∀ m < d, ‖iteratedDeriv m u x‖ ≤ M) →
        ∑ k ∈ Finset.range d, energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x ≤
          A * (1 + M) ^ D := by
  choose A hA D hD using density_poly_bound
  refine ⟨∑ k ∈ Finset.range d, (cmax : ℝ) * A k, Finset.sum_nonneg fun k _ => mul_nonneg cmax.2 (hA k),
    ∑ k ∈ Finset.range d, D k, fun c hc h hh hh1 u hu x M hM hb => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hρ := hD k u hu x M hM fun m hm => hb m (by omega)
  have hρ0 := NlsGge.Hierarchy.Positive.density_nonneg k u x
  have hcoef : energyCoeff c aH h k ≤ cmax := by
    unfold energyCoeff
    have hD0 : 1 ≤ (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH := by
      have h1 : (1 : ℝ) ≤ (k.factorial : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos k)
      have h2 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ aH :=
        Real.one_le_rpow (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) haH
      nlinarith
    have hp : h ^ (2 * k) ≤ 1 := pow_le_one₀ hh.le hh1
    rw [div_le_iff₀ (by linarith)]
    have : (c k : ℝ) ≤ cmax := by exact_mod_cast hc k
    have hc0 : (0 : ℝ) ≤ c k := (c k).2
    nlinarith
  have hpow : (1 + M) ^ D k ≤ (1 + M) ^ (∑ k ∈ Finset.range d, D k) :=
    pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk)
  have hcoef0 : 0 ≤ energyCoeff c aH h k := by unfold energyCoeff; have := (c k).2; positivity
  calc energyCoeff c aH h k * NlsGge.Hierarchy.Positive.density k u x
      ≤ (cmax : ℝ) * (A k * (1 + M) ^ D k) := mul_le_mul hcoef hρ hρ0 cmax.2
    _ ≤ (cmax : ℝ) * A k * (1 + M) ^ (∑ k ∈ Finset.range d, D k) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg cmax.2 (hA k))

/-- `(1 + K L^{ε/D})^D ≤ (1 + K)^D L^ε` for `L ≥ 1` -/
theorem one_add_pow_le_of_subpoly {K L ε : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L) (hε : 0 ≤ ε) (D : ℕ) :
    (1 + K * L ^ (ε / D)) ^ D ≤ (1 + K) ^ D * L ^ ε := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD; simp; exact Real.one_le_rpow hL hε
  have hL0 : 0 < L := by linarith
  have h1 : 1 ≤ L ^ (ε / D) := Real.one_le_rpow hL (by positivity)
  have hb : 1 + K * L ^ (ε / D) ≤ (1 + K) * L ^ (ε / D) := by nlinarith
  calc (1 + K * L ^ (ε / D)) ^ D ≤ ((1 + K) * L ^ (ε / D)) ^ D :=
        pow_le_pow_left₀ (by positivity) hb _
    _ = (1 + K) ^ D * L ^ ε := by
        rw [mul_pow, ← Real.rpow_mul_natCast hL0.le]
        congr 2
        field_simp

/-- the growth hypothesis on the cells `|x| ≤ 2L + 1` -/
theorem growth_on_cells {C x L η : ℝ} (hL : 1 ≤ L) (hx : |x| ≤ 2 * L + 1) (hη : 0 ≤ η) (hC : 0 ≤ C) :
    C * (1 + x ^ 2) ^ (η / 2) ≤ C * 10 ^ (η / 2) * L ^ η := by
  have hL0 : 0 < L := by linarith
  have h1 : 1 + x ^ 2 ≤ 10 * L ^ 2 := by
    have : x ^ 2 ≤ (2 * L + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    nlinarith
  calc C * (1 + x ^ 2) ^ (η / 2) ≤ C * (10 * L ^ 2) ^ (η / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by positivity)) hC
    _ = C * 10 ^ (η / 2) * L ^ η := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        push_cast; ring_nf

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
