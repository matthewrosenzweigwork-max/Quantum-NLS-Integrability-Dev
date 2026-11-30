import NlsGge.InfiniteVolume.Hierarchy.LocalizationTail

/-! CP7 HI-14 (static): derivative bounds for the weight `a_S(x) = e^{-⟨x/S⟩/2}`: for `m ≥ 1`, `S ≥ 1`,
`|a_S^{(m)}(x)| ≤ D_m a_S(x)/S`.  (i) all derivatives of `φ(y) = √(1+y²)` of order `≥ 1` are bounded (from `φ φ' = y`);
(ii) `b(x) = −φ(x/S)/2` has `|b^{(m)}| ≤ c_m/S`; (iii) `a' = b' a` and Leibniz. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

/-- `φ(y) = √(1+y²)` -/
def phiS (y : ℝ) : ℝ := Real.sqrt (1 + y ^ 2)

theorem phiS_pos (y : ℝ) : 1 ≤ phiS y := by
  unfold phiS
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg y])

theorem phiS_smooth : ContDiff ℝ ∞ phiS := by
  unfold phiS
  refine ContDiff.sqrt (by fun_prop) (fun y => by positivity)

theorem phiS_deriv (y : ℝ) : deriv phiS y = y / phiS y := by
  have h : HasDerivAt phiS (y / phiS y) y := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add 1)
    have h2 : HasDerivAt phiS (2 * y / (2 * Real.sqrt (1 + y ^ 2))) y := h1.sqrt (by positivity)
    refine h2.congr_deriv ?_
    have e : phiS y = Real.sqrt (1 + y ^ 2) := rfl
    have : (0 : ℝ) < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [e]
    field_simp
  exact h.deriv

theorem phiS_mul_deriv : (fun y => phiS y * deriv phiS y) = fun y => y := by
  funext y
  rw [phiS_deriv]
  have : 0 < phiS y := lt_of_lt_of_le one_pos (phiS_pos y)
  field_simp

theorem phiS_iter_bound : ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |iteratedDeriv m phiS y| ≤ C := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.lt_or_ge m 2 with h1 | h2
    · have hm1 : m = 1 := by omega
      subst hm1
      refine ⟨1, zero_le_one, fun y => ?_⟩
      rw [iteratedDeriv_one, phiS_deriv, abs_div]
      have : 0 < phiS y := lt_of_lt_of_le one_pos (phiS_pos y)
      rw [abs_of_pos this, div_le_one this]
      unfold phiS
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hk : 1 ≤ k := by omega
      have hex : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (1 ≤ i → i ≤ k → ∀ y : ℝ, |iteratedDeriv i phiS y| ≤ C) := by
        intro i
        by_cases hi : 1 ≤ i ∧ i ≤ k
        · obtain ⟨C, hC, h⟩ := ih i (by omega) hi.1
          exact ⟨C, hC, fun _ _ => h⟩
        · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
      choose C hC hb using hex
      have hS0 : 0 ≤ ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) * C (i + 1) * C (k - i) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _)) (hC _)
      refine ⟨1 + ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) * C (i + 1) * C (k - i), by positivity, fun y => ?_⟩
      have hs := phiS_smooth
      have hs' : ContDiff ℝ ∞ (deriv phiS) := (contDiff_infty_iff_deriv.mp hs).2
      have hmul := iteratedDeriv_mul (n := k) (x := y) (f := phiS) (g := deriv phiS)
        (hs.contDiffAt.of_le (by exact_mod_cast le_top)) (hs'.contDiffAt.of_le (by exact_mod_cast le_top))
      have hL : iteratedDeriv k (phiS * deriv phiS) y = if k = 1 then 1 else 0 := by
        have e : phiS * deriv phiS = id := by
          funext z; simpa using congrFun phiS_mul_deriv z
        rw [e, iteratedDeriv_id]
        simp [show k ≠ 0 by omega]
      rw [hL, Finset.sum_range_succ'] at hmul
      simp only [Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, one_mul, Nat.sub_zero] at hmul
      have hd : ∀ n, iteratedDeriv n (deriv phiS) y = iteratedDeriv (n + 1) phiS y := fun n => by
        rw [iteratedDeriv_succ']
      simp only [hd] at hmul
      have hpos := phiS_pos y
      have hmain : phiS y * iteratedDeriv (k + 1) phiS y =
          (if k = 1 then 1 else 0) - ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) *
            iteratedDeriv (i + 1) phiS y * iteratedDeriv (k - (i + 1) + 1) phiS y := by
        linarith [hmul]
      have h1 : |iteratedDeriv (k + 1) phiS y| ≤ |phiS y * iteratedDeriv (k + 1) phiS y| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < phiS y)]
        nlinarith [abs_nonneg (iteratedDeriv (k + 1) phiS y)]
      rw [hmain] at h1
      refine h1.trans ?_
      refine (abs_sub _ _).trans ?_
      have h2 : |(if k = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
      have h3 : |∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) * iteratedDeriv (i + 1) phiS y *
          iteratedDeriv (k - (i + 1) + 1) phiS y| ≤
          ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) * C (i + 1) * C (k - i) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hi' : i < k := Finset.mem_range.mp hi
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have e1 := hb (i + 1) (by omega) (by omega) y
        have e2 := hb (k - i) (by omega) (by omega) y
        have : k - (i + 1) + 1 = k - i := by omega
        rw [this]
        exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2 (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (hC _))
      linarith

#print axioms phiS_iter_bound

/-- `b_S(x) = −φ(x/S)/2` -/
def bS (S : ℝ) (x : ℝ) : ℝ := -(phiS (x / S)) / 2

theorem bS_smooth (S : ℝ) : ContDiff ℝ ∞ (bS S) := by
  unfold bS
  exact (phiS_smooth.comp (contDiff_id.div_const S)).neg.div_const 2

theorem weightA_eq (S x : ℝ) : weightA S x = Real.exp (bS S x) := rfl

theorem bS_iter_bound (m : ℕ) (hm : 1 ≤ m) : ∃ c : ℝ, 0 ≤ c ∧ ∀ S : ℝ, 1 ≤ S → ∀ x : ℝ,
    |iteratedDeriv m (bS S) x| ≤ c / S := by
  obtain ⟨C, hC, h⟩ := phiS_iter_bound m hm
  refine ⟨C, hC, fun S hS x => ?_⟩
  have hS0 : 0 < S := by linarith
  have hcomp : (fun y => phiS (y / S)) = fun y => phiS (S⁻¹ * y) := by funext y; rw [div_eq_inv_mul]
  have e : iteratedDeriv m (bS S) x = -(1 / 2) * ((S⁻¹) ^ m * iteratedDeriv m phiS (S⁻¹ * x)) := by
    have hb : bS S = fun y => (-(1 / 2 : ℝ)) * phiS (S⁻¹ * y) := by
      funext y; unfold bS; rw [div_eq_inv_mul]; ring
    have hsm : ContDiff ℝ ∞ (fun y => phiS (S⁻¹ * y)) := phiS_smooth.comp (contDiff_const.mul contDiff_id)
    rw [hb, iteratedDeriv_const_mul _ (hsm.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_comp_const_mul (phiS_smooth.of_le (by exact_mod_cast le_top))]
  rw [e, abs_mul, abs_mul, abs_neg, abs_pow, abs_of_pos (inv_pos.mpr hS0)]
  have h1 := h (S⁻¹ * x)
  have hpow : (S⁻¹) ^ m ≤ S⁻¹ := by
    have : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS
    calc (S⁻¹) ^ m ≤ (S⁻¹) ^ 1 := pow_le_pow_of_le_one (inv_pos.mpr hS0).le this hm
      _ = S⁻¹ := pow_one _
  have : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num [abs_of_pos]
  rw [this]
  have h2 : (S⁻¹) ^ m * |iteratedDeriv m phiS (S⁻¹ * x)| ≤ S⁻¹ * C :=
    mul_le_mul hpow h1 (abs_nonneg _) (inv_nonneg.mpr hS0.le)
  have h3 : 0 ≤ S⁻¹ * C := mul_nonneg (inv_nonneg.mpr hS0.le) hC
  calc 1 / 2 * ((S⁻¹) ^ m * |iteratedDeriv m phiS (S⁻¹ * x)|) ≤ S⁻¹ * C := by nlinarith
    _ = C / S := by rw [div_eq_inv_mul]

theorem weight_iter_bound : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ S : ℝ, 1 ≤ S → ∀ x : ℝ,
    |iteratedDeriv m (weightA S) x| ≤ D * weightA S x ∧
      (1 ≤ m → |iteratedDeriv m (weightA S) x| ≤ D * weightA S x / S) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      refine ⟨1, zero_le_one, fun S hS x => ⟨?_, fun h => absurd h (by norm_num)⟩⟩
      simp only [iteratedDeriv_zero]
      have : 0 < weightA S x := Real.exp_pos _
      rw [abs_of_pos this, one_mul]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hexD : ∀ i : ℕ, ∃ D : ℝ, 0 ≤ D ∧ (i ≤ k → ∀ S : ℝ, 1 ≤ S → ∀ x : ℝ,
          |iteratedDeriv i (weightA S) x| ≤ D * weightA S x) := by
        intro i
        by_cases hi : i ≤ k
        · obtain ⟨D, hD, h⟩ := ih i (by omega)
          exact ⟨D, hD, fun _ S hS x => (h S hS x).1⟩
        · exact ⟨0, le_rfl, fun h => absurd h hi⟩
      have hexc : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧ (1 ≤ i → ∀ S : ℝ, 1 ≤ S → ∀ x : ℝ, |iteratedDeriv i (bS S) x| ≤ c / S) := by
        intro i
        by_cases hi : 1 ≤ i
        · obtain ⟨c, hc, h⟩ := bS_iter_bound i hi
          exact ⟨c, hc, fun _ => h⟩
        · exact ⟨0, le_rfl, fun h => absurd h hi⟩
      choose D hD hDb using hexD
      choose c hc hcb using hexc
      have hE0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c (i + 1) * D (k - i) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _)) (hD _)
      refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c (i + 1) * D (k - i), hE0, fun S hS x => ?_⟩
      have hS0 : 0 < S := by linarith
      have hder : deriv (weightA S) = fun y => deriv (bS S) y * weightA S y := by
        funext y
        have hb := (((bS_smooth S).differentiable (by simp)) y).hasDerivAt
        have := hb.exp
        have e : weightA S = fun z => Real.exp (bS S z) := by funext z; rfl
        rw [e]
        rw [this.deriv]
        ring
      have hbs := bS_smooth S
      have hbs' : ContDiff ℝ ∞ (deriv (bS S)) := (contDiff_infty_iff_deriv.mp hbs).2
      have ha : ContDiff ℝ ∞ (weightA S) := by
        have e : weightA S = fun z => Real.exp (bS S z) := by funext z; rfl
        rw [e]; exact Real.contDiff_exp.comp hbs
      have hleib : iteratedDeriv (k + 1) (weightA S) x = ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv (i + 1) (bS S) x * iteratedDeriv (k - i) (weightA S) x := by
        rw [iteratedDeriv_succ', hder]
        have := iteratedDeriv_mul (n := k) (x := x) (f := deriv (bS S)) (g := weightA S)
          (hbs'.contDiffAt.of_le (by exact_mod_cast le_top)) (ha.contDiffAt.of_le (by exact_mod_cast le_top))
        have h2 : iteratedDeriv k (fun y => deriv (bS S) y * weightA S y) x = iteratedDeriv k (deriv (bS S) * weightA S) x := rfl
        rw [h2, this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [iteratedDeriv_succ']
      have hterm : ∀ i ∈ Finset.range (k + 1),
          |(k.choose i : ℝ) * iteratedDeriv (i + 1) (bS S) x * iteratedDeriv (k - i) (weightA S) x| ≤
            ((k.choose i : ℝ) * c (i + 1) * D (k - i)) * weightA S x / S := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have e1 := hcb (i + 1) (by omega) S hS x
        have e2 := hDb (k - i) (by omega) S hS x
        calc (k.choose i : ℝ) * |iteratedDeriv (i + 1) (bS S) x| * |iteratedDeriv (k - i) (weightA S) x|
            ≤ (k.choose i : ℝ) * (c (i + 1) / S) * (D (k - i) * weightA S x) :=
              mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2 (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hc _) hS0.le))
          _ = ((k.choose i : ℝ) * c (i + 1) * D (k - i)) * weightA S x / S := by ring
      have hmain : |iteratedDeriv (k + 1) (weightA S) x| ≤
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c (i + 1) * D (k - i)) * weightA S x / S := by
        rw [hleib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
        rw [← Finset.sum_div, ← Finset.sum_mul]
      refine ⟨?_, fun _ => hmain⟩
      refine hmain.trans ?_
      have hw : 0 ≤ weightA S x := (Real.exp_pos _).le
      rw [div_le_iff₀ hS0]
      have : 1 ≤ S := hS
      nlinarith [mul_nonneg hE0 hw]

#print axioms weight_iter_bound

end NlsGge.InfiniteVolume.Hierarchy
