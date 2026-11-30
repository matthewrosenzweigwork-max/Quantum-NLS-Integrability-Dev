import NlsGge.InfiniteVolume.Hierarchy.LocalizationWeight

/-! CP7 HI-14 (static): the inverse weight `1/a_S(x) = e^{+⟨x/S⟩/2}`: `|∂^m (1/a_S)| ≤ D/a_S`, and `≤ D/(a_S S)` for `m ≥ 1`
(same proof as `weight_iter_bound` with `b ↦ −b`). -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

/-- `1/a_S` -/
def iwA (S x : ℝ) : ℝ := Real.exp (-(bS S x))

/-- `−b_S` -/
def nbS (S : ℝ) (x : ℝ) : ℝ := -(bS S x)

theorem nbS_smooth (S : ℝ) : ContDiff ℝ ∞ (nbS S) := (bS_smooth S).neg

theorem iwA_eq (S x : ℝ) : iwA S x = Real.exp (nbS S x) := rfl

theorem iwA_mul_weightA (S x : ℝ) : iwA S x * weightA S x = 1 := by
  rw [weightA_eq, iwA, ← Real.exp_add]; simp

theorem nbS_iter_bound (m : ℕ) (hm : 1 ≤ m) : ∃ c : ℝ, 0 ≤ c ∧ ∀ S : ℝ, 1 ≤ S → ∀ x : ℝ,
    |iteratedDeriv m (nbS S) x| ≤ c / S := by
  obtain ⟨c, hc, h⟩ := bS_iter_bound m hm
  refine ⟨c, hc, fun S hS x => ?_⟩
  have : iteratedDeriv m (nbS S) x = -iteratedDeriv m (bS S) x := by
    have e : nbS S = -(bS S) := rfl
    rw [e, iteratedDeriv_neg]
  rw [this, abs_neg]; exact h S hS x

theorem invweight_iter_bound : ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ S : ℝ, 1 ≤ S → ∀ x : ℝ,
    |iteratedDeriv m (iwA S) x| ≤ D * iwA S x ∧
      (1 ≤ m → |iteratedDeriv m (iwA S) x| ≤ D * iwA S x / S) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      refine ⟨1, zero_le_one, fun S hS x => ⟨?_, fun h => absurd h (by norm_num)⟩⟩
      simp only [iteratedDeriv_zero]
      have : 0 < iwA S x := Real.exp_pos _
      rw [abs_of_pos this, one_mul]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have hexD : ∀ i : ℕ, ∃ D : ℝ, 0 ≤ D ∧ (i ≤ k → ∀ S : ℝ, 1 ≤ S → ∀ x : ℝ,
          |iteratedDeriv i (iwA S) x| ≤ D * iwA S x) := by
        intro i
        by_cases hi : i ≤ k
        · obtain ⟨D, hD, h⟩ := ih i (by omega)
          exact ⟨D, hD, fun _ S hS x => (h S hS x).1⟩
        · exact ⟨0, le_rfl, fun h => absurd h hi⟩
      have hexc : ∀ i : ℕ, ∃ c : ℝ, 0 ≤ c ∧ (1 ≤ i → ∀ S : ℝ, 1 ≤ S → ∀ x : ℝ, |iteratedDeriv i (nbS S) x| ≤ c / S) := by
        intro i
        by_cases hi : 1 ≤ i
        · obtain ⟨c, hc, h⟩ := nbS_iter_bound i hi
          exact ⟨c, hc, fun _ => h⟩
        · exact ⟨0, le_rfl, fun h => absurd h hi⟩
      choose D hD hDb using hexD
      choose c hc hcb using hexc
      have hE0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c (i + 1) * D (k - i) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hc _)) (hD _)
      refine ⟨∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c (i + 1) * D (k - i), hE0, fun S hS x => ?_⟩
      have hS0 : 0 < S := by linarith
      have hder : deriv (iwA S) = fun y => deriv (nbS S) y * iwA S y := by
        funext y
        have hb := (((nbS_smooth S).differentiable (by simp)) y).hasDerivAt
        have := hb.exp
        have e : iwA S = fun z => Real.exp (nbS S z) := by funext z; rfl
        rw [e]
        rw [this.deriv]
        ring
      have hbs := nbS_smooth S
      have hbs' : ContDiff ℝ ∞ (deriv (nbS S)) := (contDiff_infty_iff_deriv.mp hbs).2
      have ha : ContDiff ℝ ∞ (iwA S) := by
        have e : iwA S = fun z => Real.exp (nbS S z) := by funext z; rfl
        rw [e]; exact Real.contDiff_exp.comp hbs
      have hleib : iteratedDeriv (k + 1) (iwA S) x = ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv (i + 1) (nbS S) x * iteratedDeriv (k - i) (iwA S) x := by
        rw [iteratedDeriv_succ', hder]
        have := iteratedDeriv_mul (n := k) (x := x) (f := deriv (nbS S)) (g := iwA S)
          (hbs'.contDiffAt.of_le (by exact_mod_cast le_top)) (ha.contDiffAt.of_le (by exact_mod_cast le_top))
        have h2 : iteratedDeriv k (fun y => deriv (nbS S) y * iwA S y) x = iteratedDeriv k (deriv (nbS S) * iwA S) x := rfl
        rw [h2, this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [iteratedDeriv_succ']
      have hterm : ∀ i ∈ Finset.range (k + 1),
          |(k.choose i : ℝ) * iteratedDeriv (i + 1) (nbS S) x * iteratedDeriv (k - i) (iwA S) x| ≤
            ((k.choose i : ℝ) * c (i + 1) * D (k - i)) * iwA S x / S := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have e1 := hcb (i + 1) (by omega) S hS x
        have e2 := hDb (k - i) (by omega) S hS x
        calc (k.choose i : ℝ) * |iteratedDeriv (i + 1) (nbS S) x| * |iteratedDeriv (k - i) (iwA S) x|
            ≤ (k.choose i : ℝ) * (c (i + 1) / S) * (D (k - i) * iwA S x) :=
              mul_le_mul (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _)) e2 (abs_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hc _) hS0.le))
          _ = ((k.choose i : ℝ) * c (i + 1) * D (k - i)) * iwA S x / S := by ring
      have hmain : |iteratedDeriv (k + 1) (iwA S) x| ≤
          (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * c (i + 1) * D (k - i)) * iwA S x / S := by
        rw [hleib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
        rw [← Finset.sum_div, ← Finset.sum_mul]
      refine ⟨?_, fun _ => hmain⟩
      refine hmain.trans ?_
      have hw : 0 ≤ iwA S x := (Real.exp_pos _).le
      rw [div_le_iff₀ hS0]
      have : 1 ≤ S := hS
      nlinarith [mul_nonneg hE0 hw]

#print axioms invweight_iter_bound

end NlsGge.InfiniteVolume.Hierarchy
