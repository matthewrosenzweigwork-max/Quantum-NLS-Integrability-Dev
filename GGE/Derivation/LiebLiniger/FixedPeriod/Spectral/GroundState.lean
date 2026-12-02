import LiebLiniger.FixedPeriod.Spectral.Localization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Archimedean.Basic
import Lean.Elab.Tactic.Omega

/-! Ground-state moment estimates for actual strictly ordered zero-label Bethe solutions. -/
namespace LiebLiniger.FixedPeriod.Spectral

open scoped BigOperators

noncomputable section

/-- Reversing an interaction pair negates its arctangent, including the zero diagonal. -/
theorem interaction_swap {N : ℕ} (ε : ℝ) (x : Fin N → ℝ) (a b : Fin N) :
    Real.arctan (ε / (x b - x a)) = -Real.arctan (ε / (x a - x b)) := by
  rw [show x b - x a = -(x a - x b) by ring, div_neg, Real.arctan_neg]

/-- Weighted pair identity before restricting to either triangular half of the index square. -/
theorem ground_weighted_pairing {N : ℕ} (L ε : ℝ) (x : Fin N → ℝ)
    (hxroot : ∀ a, betheResidual L ε (fun _ => 0) x a = 0) (m : ℕ) :
    L * (∑ a, (x a) ^ (m + 1)) =
      ∑ a, ∑ b, ((x a) ^ m - (x b) ^ m) * Real.arctan (ε / (x a - x b)) := by
  classical
  have heq (a : Fin N) : L * x a = 2 * ∑ b, Real.arctan (ε / (x a - x b)) := by
    have hz := hxroot a
    dsimp only [betheResidual] at hz
    rw [sub_zero, Finset.sum_erase Finset.univ (by simp)] at hz
    linarith only [hz]
  have hweighted : L * (∑ a, (x a) ^ (m + 1)) =
      2 * ∑ a, ∑ b, (x a) ^ m * Real.arctan (ε / (x a - x b)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _ha
    calc
      L * (x a) ^ (m + 1) = (x a) ^ m * (L * x a) := by rw [pow_succ]; ring
      _ = (x a) ^ m * (2 * ∑ b, Real.arctan (ε / (x a - x b))) := by rw [heq a]
      _ = 2 * ∑ b, (x a) ^ m * Real.arctan (ε / (x a - x b)) := by
        rw [← Finset.mul_sum]
        ring
  have htranspose :
      (∑ a, ∑ b, (x b) ^ m * Real.arctan (ε / (x a - x b))) =
        -(∑ a, ∑ b, (x a) ^ m * Real.arctan (ε / (x a - x b))) := by
    calc
      _ = ∑ a, ∑ b, (x a) ^ m * Real.arctan (ε / (x b - x a)) := Finset.sum_comm
      _ = ∑ a, ∑ b, -((x a) ^ m * Real.arctan (ε / (x a - x b))) := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro b _hb
        rw [interaction_swap, mul_neg]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [htranspose]
  linarith only [hweighted]

/-- A symmetric array with zero diagonal has twice its lower-triangle sum. -/
theorem sum_symmetric_eq_twice_triangle {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsym : ∀ a b, f a b = f b a) (hdiag : ∀ a, f a a = 0) :
    (∑ a, ∑ b, f a b) = 2 * ∑ a, ∑ b ∈ Finset.univ.filter (fun b => b < a), f a b := by
  classical
  have hsplit : (∑ a, ∑ b, f a b) =
      (∑ a, ∑ b, if b < a then f a b else 0) +
        (∑ a, ∑ b, if a < b then f a b else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _hb
    rcases lt_trichotomy b a with h | h | h
    · simp only [h, not_lt_of_ge h.le, ite_true, ite_false, add_zero]
    · subst b
      simp only [lt_self_iff_false, ite_false, hdiag, zero_add]
    · simp only [h, not_lt_of_ge h.le, ite_true, ite_false, zero_add]
  have hswap : (∑ a, ∑ b, if a < b then f a b else 0) =
      ∑ a, ∑ b, if b < a then f a b else 0 := by
    calc
      _ = ∑ a, ∑ b, if b < a then f b a else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _ha
        apply Finset.sum_congr rfl
        intro b _hb
        rw [hsym b a]
  rw [hswap] at hsplit
  simp_rw [Finset.sum_filter]
  linarith only [hsplit]

/-- S1-016. The source weighted Bethe identity, with the strict lower triangular index set. -/
theorem ground_moment_pairing {N : ℕ} (L ε : ℝ) (x : Fin N → ℝ)
    (hxroot : ∀ a, betheResidual L ε (fun _ => 0) x a = 0)
    (r : ℕ) (hr : 1 ≤ r) :
    L * (∑ a, (x a) ^ (2 * r)) =
      2 * ∑ a, ∑ b ∈ Finset.univ.filter (fun b => b < a),
        ((x a) ^ (2 * r - 1) - (x b) ^ (2 * r - 1)) *
          Real.arctan (ε / (x a - x b)) := by
  have h := ground_weighted_pairing L ε x hxroot (2 * r - 1)
  rw [show 2 * r - 1 + 1 = 2 * r by omega] at h
  rw [h]
  apply sum_symmetric_eq_twice_triangle
  · intro a b
    rw [interaction_swap ε x a b]
    ring
  · intro a
    rw [sub_self, zero_mul]

/-- A finite power moment; all powers and all indices are retained. -/
def groundMoment {N : ℕ} (x : Fin N → ℝ) (j : ℕ) : ℝ := ∑ a, (x a) ^ j

/-- The polynomial extension of the divided difference, including its diagonal value. -/
def powerDivDiff (u v : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j)

theorem powerDivDiff_symm (u v : ℝ) (m : ℕ) : powerDivDiff u v m = powerDivDiff v u m :=
  geom_sum₂_comm u v m

/-- The exact positive-half-line arctangent bound against its divided-difference polynomial. -/
theorem weighted_interaction_le_of_lt {ε u v : ℝ} (hε : 0 < ε) (huv : v < u)
    {m : ℕ} (hm : Odd m) :
    (u ^ m - v ^ m) * Real.arctan (ε / (u - v)) ≤ ε * powerDivDiff u v m := by
  have hpow : 0 ≤ u ^ m - v ^ m := sub_nonneg.mpr (hm.strictMono_pow.monotone huv.le)
  have hbound := mul_le_mul_of_nonneg_left
    (Real.arctan_le_self (div_nonneg hε.le (sub_pos.mpr huv).le)) hpow
  have hpoly : (u ^ m - v ^ m) / (u - v) = powerDivDiff u v m := by
    apply (div_eq_iff (sub_ne_zero.mpr huv.ne')).2
    exact (geom_sum₂_mul u v m).symm
  calc
    _ ≤ (u ^ m - v ^ m) * (ε / (u - v)) := hbound
    _ = ε * ((u ^ m - v ^ m) / (u - v)) := by ring
    _ = _ := by rw [hpoly]

/-- The polynomial majorant holds for both off-diagonal orientations and the genuine diagonal. -/
theorem weighted_interaction_le {ε : ℝ} (hε : 0 < ε) (u v : ℝ)
    (r : ℕ) (hr : 1 ≤ r) :
    (u ^ (2 * r - 1) - v ^ (2 * r - 1)) * Real.arctan (ε / (u - v)) ≤
      ε * powerDivDiff u v (2 * r - 1) := by
  have hm : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
  rcases lt_trichotomy v u with h | h | h
  · exact weighted_interaction_le_of_lt hε h hm
  · subst v
    simp only [sub_self, zero_mul]
    rw [powerDivDiff, geom_sum₂_self]
    apply mul_nonneg hε.le
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [show 2 * r - 1 - 1 = 2 * (r - 1) by omega, pow_mul]
    exact pow_nonneg (sq_nonneg u) _
  · have hb := weighted_interaction_le_of_lt hε h hm
    rw [powerDivDiff_symm v u, show v ^ (2 * r - 1) - u ^ (2 * r - 1) =
      -(u ^ (2 * r - 1) - v ^ (2 * r - 1)) by ring,
      show v - u = -(u - v) by ring, div_neg, Real.arctan_neg, neg_mul_neg] at hb
    exact hb

/-- Finite factorization of the full divided-difference polynomial sum. -/
theorem sum_powerDivDiff {N : ℕ} (x : Fin N → ℝ) (m : ℕ) :
    (∑ a, ∑ b, powerDivDiff (x a) (x b) m) =
      ∑ j ∈ Finset.range m, groundMoment x j * groundMoment x (m - 1 - j) := by
  unfold powerDivDiff groundMoment
  calc
    _ = ∑ a, ∑ j ∈ Finset.range m, ∑ b, (x a) ^ j * (x b) ^ (m - 1 - j) := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact Finset.sum_comm
    _ = ∑ j ∈ Finset.range m, ∑ a, ∑ b, (x a) ^ j * (x b) ^ (m - 1 - j) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _ha
      rw [Finset.mul_sum]

/-- Removing the odd terms happens only after complete moments have been factored. -/
theorem ground_convolution_even {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε (fun _ => 0) x a = 0) (r : ℕ) (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (2 * r - 1), groundMoment x j * groundMoment x (2 * r - 2 - j)) =
      ∑ j ∈ Finset.range r, groundMoment x (2 * j) * groundMoment x (2 * r - 2 - 2 * j) := by
  classical
  let evenIndices := (Finset.range r).image (fun j => 2 * j)
  have hsubset : evenIndices ⊆ Finset.range (2 * r - 1) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_range] at hk ⊢
    omega
  have heq :
      (∑ j ∈ evenIndices, groundMoment x j * groundMoment x (2 * r - 2 - j)) =
        ∑ j ∈ Finset.range (2 * r - 1), groundMoment x j * groundMoment x (2 * r - 2 - j) := by
    apply Finset.sum_subset hsubset
    intro j hj hjnot
    have hjodd : j = 2 * (j / 2) + 1 := by
      have hjrange := Finset.mem_range.mp hj
      have hjmod := Nat.mod_two_eq_zero_or_one j
      rcases hjmod with hzero | hone
      · exfalso
        apply hjnot
        apply Finset.mem_image.mpr
        refine ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
      · omega
    rw [hjodd]
    change (∑ a, (x a) ^ (2 * (j / 2) + 1)) * _ = 0
    rw [ground_odd_moment hL hε x hx hxroot, zero_mul]
  rw [← heq]
  unfold evenIndices
  rw [Finset.sum_image]
  intro a _ha b _hb hab
  dsimp only at hab
  omega

/-- S1-017. The genuine zero-label solution satisfies the Catalan-type moment recurrence. -/
theorem ground_even_moment_recurrence {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε (fun _ => 0) x a = 0) (r : ℕ) (hr : 1 ≤ r) :
    L * groundMoment x (2 * r) ≤
      ε * ∑ j ∈ Finset.range r, groundMoment x (2 * j) * groundMoment x (2 * r - 2 - 2 * j) := by
  have hpair := ground_weighted_pairing L ε x hxroot (2 * r - 1)
  rw [show 2 * r - 1 + 1 = 2 * r by omega] at hpair
  change L * (∑ a, (x a) ^ (2 * r)) ≤ _
  rw [hpair]
  calc
    _ ≤ ∑ a, ∑ b, ε * powerDivDiff (x a) (x b) (2 * r - 1) := by
      apply Finset.sum_le_sum
      intro a _ha
      apply Finset.sum_le_sum
      intro b _hb
      exact weighted_interaction_le hε (x a) (x b) r hr
    _ = ε * ∑ a, ∑ b, powerDivDiff (x a) (x b) (2 * r - 1) := by
      simp_rw [← Finset.mul_sum]
    _ = _ := by
      rw [sum_powerDivDiff, show 2 * r - 1 - 1 = 2 * r - 2 by omega,
        ground_convolution_even hL hε x hx hxroot r hr]

theorem ground_even_moment_nonneg {N : ℕ} (x : Fin N → ℝ) (r : ℕ) :
    0 ≤ groundMoment x (2 * r) := by
  apply Finset.sum_nonneg
  intro a _ha
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg (x a)) r

/-- S1-019. Strong induction gives the exact Catalan majorant for every even moment. -/
theorem ground_moment_bound {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε (fun _ => 0) x a = 0) (r : ℕ) :
    groundMoment x (2 * r) ≤ (N : ℝ) * (catalan r : ℝ) * (ε * N / L) ^ r := by
  let t : ℝ := ε * N / L
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hε.le (Nat.cast_nonneg _)) hL.le
  have hbound_nonneg (j : ℕ) : 0 ≤ (N : ℝ) * (catalan j : ℝ) * t ^ j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg ht _)
  change groundMoment x (2 * r) ≤ (N : ℝ) * (catalan r : ℝ) * t ^ r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => simp only [groundMoment, mul_zero, pow_zero, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin, mul_one, catalan_zero, Nat.cast_one, le_refl]
    | succ n =>
      have hrec := ground_even_moment_recurrence hL hε x hx hxroot (n + 1) (by omega)
      have hterms :
          (∑ j ∈ Finset.range (n + 1), groundMoment x (2 * j) *
            groundMoment x (2 * (n + 1) - 2 - 2 * j)) ≤
            (N : ℝ) ^ 2 * t ^ n *
              ∑ j ∈ Finset.range (n + 1), (catalan j : ℝ) * (catalan (n - j) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [show 2 * (n + 1) - 2 - 2 * j = 2 * (n - j) by omega]
        calc
          _ ≤ ((N : ℝ) * (catalan j : ℝ) * t ^ j) *
              ((N : ℝ) * (catalan (n - j) : ℝ) * t ^ (n - j)) :=
            mul_le_mul (ih j (by omega)) (ih (n - j) (by omega))
              (ground_even_moment_nonneg x (n - j)) (hbound_nonneg j)
          _ = (N : ℝ) ^ 2 * (t ^ j * t ^ (n - j)) *
              ((catalan j : ℝ) * (catalan (n - j) : ℝ)) := by ring
          _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjn]
      have hcat : (∑ j ∈ Finset.range (n + 1),
          (catalan j : ℝ) * (catalan (n - j) : ℝ)) = (catalan (n + 1) : ℝ) := by
        rw [catalan_succ, Nat.cast_sum, Finset.sum_range]
        apply Finset.sum_congr rfl
        intro j _hj
        exact (Nat.cast_mul _ _).symm
      rw [hcat] at hterms
      have hLt : L * t = ε * N := by
        dsimp only [t]
        exact mul_div_cancel₀ _ hL.ne'
      have hscaled : L * groundMoment x (2 * (n + 1)) ≤
          L * ((N : ℝ) * (catalan (n + 1) : ℝ) * t ^ (n + 1)) := by
        calc
          _ ≤ ε * ((N : ℝ) ^ 2 * t ^ n * (catalan (n + 1) : ℝ)) :=
            hrec.trans (mul_le_mul_of_nonneg_left hterms hε.le)
          _ = (ε * N) * ((N : ℝ) * (catalan (n + 1) : ℝ) * t ^ n) := by ring
          _ = (L * t) * ((N : ℝ) * (catalan (n + 1) : ℝ) * t ^ n) := by rw [hLt]
          _ = _ := by rw [pow_succ]; ring
      exact (mul_le_mul_iff_right₀ hL).mp hscaled

/-- The geometric-growth form of the high-moment limiting step. -/
theorem le_of_all_pow_le_mul_pow {u t C : ℝ} (ht : 0 < t)
    (hpow : ∀ r : ℕ, u ^ r ≤ C * t ^ r) : u ≤ t := by
  by_contra h
  have hut : t < u := lt_of_not_ge h
  have hratio : 1 < u / t := (lt_div_iff₀ ht).2 (by simpa only [one_mul] using hut)
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt C hratio
  have hle : (u / t) ^ r ≤ C := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos ht r)).2 (hpow r)
  exact (not_lt_of_ge hle) hr

/-- S1-020. The exact ordered zero-label solution satisfies the source ground-root bound. -/
theorem ground_root_bound {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε (fun _ => 0) x a = 0) (a : Fin N) :
    |x a| ≤ 2 * Real.sqrt (ε * N / L) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt a.isLt)
  have ht : 0 < ε * N / L := div_pos (mul_pos hε hN) hL
  have hpow (r : ℕ) : ((x a) ^ 2) ^ r ≤ (N : ℝ) * (4 * (ε * N / L)) ^ r := by
    calc
      _ = (x a) ^ (2 * r) := (pow_mul _ _ _).symm
      _ ≤ groundMoment x (2 * r) :=
        Finset.single_le_sum (f := fun b : Fin N => (x b) ^ (2 * r)) (fun b _hb => by
          rw [pow_mul]
          exact pow_nonneg (sq_nonneg (x b)) r) (Finset.mem_univ a)
      _ ≤ (N : ℝ) * (catalan r : ℝ) * (ε * N / L) ^ r :=
        ground_moment_bound hL hε x hx hxroot r
      _ ≤ (N : ℝ) * (4 : ℝ) ^ r * (ε * N / L) ^ r := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le r)
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact_mod_cast catalan_le_four_pow r
      _ = _ := by rw [mul_pow]; ring
  have hsq := le_of_all_pow_le_mul_pow (mul_pos (by norm_num) ht) hpow
  have hsqrt := Real.sq_sqrt ht.le
  have hsqrtnonneg := Real.sqrt_nonneg (ε * N / L)
  have habs := abs_nonneg (x a)
  have habssq := sq_abs (x a)
  nlinarith only [hsq, hsqrt, hsqrtnonneg, habs, habssq]

/-- S1-020's translated conclusion for any actual ordered constant-label solution. -/
theorem constant_label_root_bound {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (c : ℝ) (x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε (fun _ => c) x a = 0) (a : Fin N) :
    |x a - c| ≤ 2 * Real.sqrt (ε * N / L) := by
  have hy : StrictMono (fun b : Fin N => x b - c) := by
    intro b d hbd
    dsimp only
    linarith only [hx hbd]
  have hyroot (b : Fin N) :
      betheResidual L ε (fun _ => 0) (fun d => x d - c) b = 0 := by
    have heq := (betheResidual_add_const L ε (-c) (fun _ => c) x b).trans (hxroot b)
    simpa only [add_neg_cancel, ← sub_eq_add_neg] using heq
  exact ground_root_bound hL hε (fun b => x b - c) hy hyroot a

end

end LiebLiniger.FixedPeriod.Spectral
