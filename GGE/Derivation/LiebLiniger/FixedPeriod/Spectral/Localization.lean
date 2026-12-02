import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith

/-! Local comparison and moment estimates for the exact fixed-period Bethe equations. -/
namespace LiebLiniger.FixedPeriod.Spectral

open scoped BigOperators

noncomputable section

/-- S1-011. The exact interaction is strictly decreasing separately on both half-lines.
The reciprocal order identities prove the same sign calculation as its negative derivative. -/
theorem arctan_inv_antitoneOn {ε : ℝ} (hε : 0 < ε) :
    StrictAntiOn (fun r : ℝ => Real.arctan (ε / r)) (Set.Ioi 0) ∧
      StrictAntiOn (fun r : ℝ => Real.arctan (ε / r)) (Set.Iio 0) := by
  constructor
  · intro x hx y hy hxy
    exact Real.arctan_strictMono (div_lt_div_of_pos_left hε hx hxy)
  · intro x hx y hy hxy
    apply Real.arctan_strictMono
    simpa only [div_eq_mul_inv, one_mul] using
      mul_lt_mul_of_pos_left (one_div_lt_one_div_of_neg_of_lt hy hxy) hε

/-- S1-018. Mathlib's Catalan sequence has exactly the source convolution recurrence. -/
theorem catalan_le_four_pow (r : ℕ) : catalan r ≤ 4 ^ r := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow r)

/-- The real sequence specified by the source convolution is exactly the natural Catalan sequence. -/
theorem eq_catalan_of_recurrence (C : ℕ → ℝ) (hzero : C 0 = 1)
    (hsucc : ∀ n, C (n + 1) = ∑ j ∈ Finset.range (n + 1), C j * C (n - j)) :
    ∀ r, C r = (catalan r : ℝ) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    cases r with
    | zero => simpa only [catalan_zero, Nat.cast_one] using hzero
    | succ n =>
      rw [hsucc n, Finset.sum_range, catalan_succ, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      rw [Nat.cast_mul, ih j j.isLt,
        ih (n - j) (Nat.lt_succ_of_le (Nat.sub_le n j))]

/-- S1-018 in the exact source recurrence form, including its nonnegativity assertion. -/
theorem catalan_recurrence_bounds (C : ℕ → ℝ) (hzero : C 0 = 1)
    (hsucc : ∀ n, C (n + 1) = ∑ j ∈ Finset.range (n + 1), C j * C (n - j))
    (r : ℕ) : 0 ≤ C r ∧ C r ≤ (4 : ℝ) ^ r := by
  rw [eq_catalan_of_recurrence C hzero hsucc r]
  constructor
  · exact Nat.cast_nonneg _
  · exact_mod_cast catalan_le_four_pow r

/-- S1-028. The original labels, restricted to indices at most `i`, control the upper count. -/
theorem upper_count_le_second_moment {N : ℕ} (ε : ℝ) (hε : 0 < ε)
    (labels : Fin N → ℝ) (i : Fin N) (hp : 0 < labels i) :
    ε * ((Finset.univ.filter (fun a : Fin N => a ≤ i ∧ labels i / 2 < labels a)).card : ℝ) ≤
      4 * (ε * ∑ a, (labels a) ^ 2) / (labels i) ^ 2 := by
  classical
  let upper := Finset.univ.filter (fun a : Fin N => a ≤ i ∧ labels i / 2 < labels a)
  have hterm (a : Fin N) (ha : a ∈ upper) : (labels i) ^ 2 / 4 ≤ (labels a) ^ 2 := by
    have hpa : labels i / 2 < labels a := (Finset.mem_filter.mp ha).2.2
    nlinarith only [hp, hpa, sq_nonneg (labels a - labels i / 2)]
  have hsum : (upper.card : ℝ) * ((labels i) ^ 2 / 4) ≤ ∑ a, (labels a) ^ 2 := by
    calc
      (upper.card : ℝ) * ((labels i) ^ 2 / 4) = ∑ _a ∈ upper, (labels i) ^ 2 / 4 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ upper, (labels a) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ a, (labels a) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ upper)
          (fun a _ _ => sq_nonneg (labels a))
  change ε * (upper.card : ℝ) ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos hp)).2
  have hmul := mul_le_mul_of_nonneg_left hsum hε.le
  nlinarith only [hmul]

/-- The exact arctangent residual, with all other finite indices retained. -/
def betheResidual {N : ℕ} (L ε : ℝ) (labels x : Fin N → ℝ) (a : Fin N) : ℝ :=
  L * (x a - labels a) -
    2 * ∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (x a - x b))

/-- S1-012. Componentwise residual comparison forces componentwise root comparison. -/
theorem residual_comparison {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x y : Fin N → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hB : ∀ a, betheResidual L ε labels x a ≤ betheResidual L ε labels y a) :
    ∀ a, x a ≤ y a := by
  classical
  by_contra h
  simp only [not_forall, not_le] at h
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, _hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun a => x a - y a) ⟨j, Finset.mem_univ j⟩
  have hshift : 0 < x i - y i := by
    have hjmax := hmax j (Finset.mem_univ j)
    linarith only [hj, hjmax]
  have hterm (b : Fin N) (hb : b ∈ Finset.univ.erase i) :
      Real.arctan (ε / (x i - x b)) ≤ Real.arctan (ε / (y i - y b)) := by
    have hdiff : y i - y b ≤ x i - x b := by
      have hbmax := hmax b (Finset.mem_univ b)
      linarith only [hbmax]
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hb).1 with hbi | hib
    · exact (arctan_inv_antitoneOn hε).1.antitoneOn
        (sub_pos.mpr (hy hbi)) (sub_pos.mpr (hx hbi)) hdiff
    · exact (arctan_inv_antitoneOn hε).2.antitoneOn
        (sub_neg.mpr (hy hib)) (sub_neg.mpr (hx hib)) hdiff
  have hsum := Finset.sum_le_sum hterm
  have hBi := hB i
  dsimp only [betheResidual] at hBi
  have hstrict : 0 < L * (x i - y i) := mul_pos hL hshift
  nlinarith only [hBi, hsum, hstrict]

/-- S1-013's comparison implication for any two supplied strictly ordered solutions.
Existence of the auxiliary solutions remains a separate source obligation. -/
theorem ordered_solutions_mono_labels {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels labels' x y : Fin N → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hlabels : ∀ a, labels a ≤ labels' a)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (hyroot : ∀ a, betheResidual L ε labels' y a = 0) :
    ∀ a, x a ≤ y a := by
  apply residual_comparison hL hε labels' x y hx hy
  intro a
  rw [hyroot a]
  have hp := hlabels a
  have hz := hxroot a
  have hmul := mul_le_mul_of_nonneg_left hp hL.le
  dsimp only [betheResidual] at hz ⊢
  linarith only [hz, hmul]

/-- Comparison gives uniqueness among strictly ordered exact solutions. -/
theorem ordered_solution_unique {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x y : Fin N → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (hyroot : ∀ a, betheResidual L ε labels y a = 0) : x = y := by
  have hxy := residual_comparison hL hε labels x y hx hy (fun a => by rw [hxroot a, hyroot a])
  have hyx := residual_comparison hL hε labels y x hy hx (fun a => by rw [hyroot a, hxroot a])
  funext a
  exact le_antisymm (hxy a) (hyx a)

/-- Translating labels and coordinates together leaves the literal residual unchanged. -/
theorem betheResidual_add_const {N : ℕ} (L ε c : ℝ) (labels x : Fin N → ℝ)
    (a : Fin N) :
    betheResidual L ε (fun b => labels b + c) (fun b => x b + c) a =
      betheResidual L ε labels x a := by
  simp only [betheResidual, add_sub_add_right_eq_sub]

/-- Reversing and negating labels and coordinates negates the exact residual. -/
theorem betheResidual_reflect {N : ℕ} (L ε : ℝ) (labels x : Fin N → ℝ)
    (a : Fin N) :
    betheResidual L ε (fun b => -labels b.rev) (fun b => -x b.rev) a =
      -betheResidual L ε labels x a.rev := by
  classical
  have hsum :
      (∑ b ∈ Finset.univ.erase a, Real.arctan (ε / (-x a.rev - -x b.rev))) =
        -(∑ b ∈ Finset.univ.erase a.rev, Real.arctan (ε / (x a.rev - x b))) := by
    calc
      _ = ∑ b ∈ Finset.univ.erase a.rev, -Real.arctan (ε / (x a.rev - x b)) := by
        apply Finset.sum_equiv Fin.revPerm
        · intro b
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Fin.revPerm_apply]
          exact Fin.rev_injective.ne_iff.symm
        · intro b _hb
          change Real.arctan (ε / (-x a.rev - -x b.rev)) =
            -Real.arctan (ε / (x a.rev - x b.rev))
          rw [show -x a.rev - -x b.rev = -(x a.rev - x b.rev) by ring,
            div_neg, Real.arctan_neg]
      _ = _ := Finset.sum_neg_distrib _
  dsimp only [betheResidual]
  rw [hsum]
  ring

/-- Reversed negation preserves the strictly ordered chamber. -/
theorem strictMono_reflect {N : ℕ} {x : Fin N → ℝ} (hx : StrictMono x) :
    StrictMono (fun a : Fin N => -x a.rev) := by
  intro a b hab
  exact neg_lt_neg (hx (Fin.rev_lt_rev.mpr hab))

/-- S1-014's translation assertion for any two actual ordered solutions. -/
theorem ordered_solutions_add_const {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x y : Fin N → ℝ) (c : ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (hyroot : ∀ a, betheResidual L ε (fun b => labels b + c) y a = 0) :
    y = fun a => x a + c := by
  have hxc : StrictMono (fun a : Fin N => x a + c) := by
    intro a b hab
    dsimp only
    linarith only [hx hab]
  have hxcroot (a : Fin N) :
      betheResidual L ε (fun b => labels b + c) (fun b => x b + c) a = 0 := by
    rw [betheResidual_add_const, hxroot a]
  exact ordered_solution_unique hL hε (fun b => labels b + c) y (fun b => x b + c)
    hy hxc hyroot hxcroot

/-- S1-014's reflection assertion for any two actual ordered solutions. -/
theorem ordered_solutions_reflect {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (labels x y : Fin N → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (hyroot : ∀ a, betheResidual L ε (fun b => -labels b.rev) y a = 0) :
    y = fun a => -x a.rev := by
  have hxrroot (a : Fin N) :
      betheResidual L ε (fun b => -labels b.rev) (fun b => -x b.rev) a = 0 := by
    rw [betheResidual_reflect, hxroot a.rev, neg_zero]
  exact ordered_solution_unique hL hε (fun b => -labels b.rev) y (fun b => -x b.rev)
    hy (strictMono_reflect hx) hyroot hxrroot

/-- The zero-label exact solution is antisymmetric under index reversal. -/
theorem ground_solution_reflect {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε (fun _ => 0) x a = 0) :
    ∀ a, x a = -x a.rev := by
  have hreflect (a : Fin N) :
      betheResidual L ε (fun _ => 0) (fun b => -x b.rev) a = 0 := by
    have heq := betheResidual_reflect L ε (fun _ => 0) x a
    simpa only [neg_zero, hxroot a.rev] using heq
  have heq := ordered_solution_unique hL hε (fun _ => 0) x (fun b => -x b.rev)
    hx (strictMono_reflect hx) hxroot hreflect
  exact fun a => congrFun heq a

/-- S1-015. Every odd moment of an exact ordered zero-label solution vanishes. -/
theorem ground_odd_moment {N : ℕ} {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (x : Fin N → ℝ) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε (fun _ => 0) x a = 0) (r : ℕ) :
    ∑ a, (x a) ^ (2 * r + 1) = 0 := by
  have hsym := ground_solution_reflect hL hε x hx hxroot
  have hsum : (∑ a, (x a) ^ (2 * r + 1)) = -(∑ a, (x a) ^ (2 * r + 1)) := by
    calc
      _ = ∑ a : Fin N, (x a.rev) ^ (2 * r + 1) := (Equiv.sum_comp Fin.revPerm _).symm
      _ = ∑ a, -(x a) ^ (2 * r + 1) := by
        apply Finset.sum_congr rfl
        intro a _ha
        rw [hsym a.rev, Fin.rev_rev]
        exact Odd.neg_pow ⟨r, rfl⟩ (x a)
      _ = _ := Finset.sum_neg_distrib _
  linarith only [hsum]

end

end LiebLiniger.FixedPeriod.Spectral
