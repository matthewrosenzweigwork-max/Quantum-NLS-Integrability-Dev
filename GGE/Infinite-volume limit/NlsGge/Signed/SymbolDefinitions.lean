import Mathlib

/-!
# DEF-SYMBOL: factorial reference symbol and admissible physical coefficients


(`spec/DEFINITION_REGISTRY.md`, role B01).

* `ω_j = b^{2j} / (j!)^p` with a REAL exponent `p` (rpow on the factorial);
  the statements assume `2 < p`, `0 < b` as explicit hypotheses.
* `F_{p,b}(r) = ∑' j, ω_j r^{2j}` and `W(r) = ∑' j, β_j r^{2j}` are totalized
  `tsum`s.  Summability is proved (`factorialSymbol_summable`,
  `evenSeries_summable_of_bound`) before the series is used, and the
  admissibility predicate carries the coefficient bound `|β_j| ≤ B ω_j`
  in the same conjunction as the `W ≥ κ F` bound, so the totalized value of `W`
  is the genuine sum in every use.
* No sign condition and no gap condition on `β` is imposed; `β_j` may be
  negative or zero.
-/
set_option autoImplicit false

noncomputable section

namespace NlsGge.Signed

open Filter Topology

/-- `ω_j = b^{2j} / (j!)^p`, real exponent `p`. -/
def factorialWeight (p b : ℝ) (j : ℕ) : ℝ :=
  b ^ (2 * j) / ((j.factorial : ℝ) ^ p)

/-- The even power series `∑_j c_j r^{2j}` (totalized `tsum` over `ℕ`). -/
def evenSeries (c : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' j : ℕ, c j * r ^ (2 * j)

/-- `F_{p,b}(r) = ∑_j ω_j r^{2j}`. -/
def factorialSymbol (p b r : ℝ) : ℝ :=
  evenSeries (factorialWeight p b) r

/-- Admissibility with explicit constants `B, κ, R`:
`|β_j| ≤ B ω_j` for all `j`, and `W(r) ≥ κ F_{p,b}(r)` for `|r| ≥ R`,
where `W(r) = evenSeries β r`.  Parameters `p>2`, `b>0` are hypotheses of the
theorems, not of this predicate. -/
def IsAdmissibleWith (p b : ℝ) (β : ℕ → ℝ) (B κ R : ℝ) : Prop :=
  0 < B ∧ 0 < κ ∧ 0 ≤ R ∧
    (∀ j : ℕ, |β j| ≤ B * factorialWeight p b j) ∧
    (∀ r : ℝ, R ≤ |r| → κ * factorialSymbol p b r ≤ evenSeries β r)

/-- An admissible physical coefficient sequence: some constants `B, κ > 0`,
`R ≥ 0` as in `IsAdmissibleWith`. -/
def IsAdmissible (p b : ℝ) (β : ℕ → ℝ) : Prop :=
  ∃ B κ R : ℝ, IsAdmissibleWith p b β B κ R

/-- The complex extension `z ↦ ∑_j c_j z^{2j}` of the even series. -/
def complexEvenSeries (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (c j : ℂ) * z ^ (2 * j)

/-! ### Elementary facts -/

lemma factorialWeight_zero (p b : ℝ) : factorialWeight p b 0 = 1 := by
  simp [factorialWeight]

lemma factorialWeight_one (p b : ℝ) : factorialWeight p b 1 = b ^ 2 := by
  simp [factorialWeight]

lemma factorialWeight_nonneg (p b : ℝ) (j : ℕ) : 0 ≤ factorialWeight p b j := by
  unfold factorialWeight
  have h : 0 ≤ b ^ (2 * j) := by rw [pow_mul]; positivity
  positivity

lemma factorialWeight_pos {p b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < factorialWeight p b j := by
  unfold factorialWeight
  have : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  positivity

lemma evenSeries_even (c : ℕ → ℝ) (r : ℝ) : evenSeries c (-r) = evenSeries c r := by
  simp [evenSeries, pow_mul]

lemma summable_pow_div_factorial_rpow {p : ℝ} (hp : 0 < p) (y : ℝ) :
    Summable (fun j : ℕ => y ^ j / ((j.factorial : ℝ) ^ p)) := by
  by_cases hy : y = 0
  · subst hy
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro j hj
    have hj0 : j ≠ 0 := by simpa using hj
    simp [hj0]
  · have hfac : ∀ j : ℕ, (0 : ℝ) < (j.factorial : ℝ) ^ p := fun j =>
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos j) p
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one ?_ ?_
    · exact Eventually.of_forall fun j => div_ne_zero (pow_ne_zero _ hy) (hfac j).ne'
    · have key : ∀ j : ℕ, ‖y ^ (j + 1) / (((j + 1).factorial : ℝ) ^ p)‖ /
          ‖y ^ j / ((j.factorial : ℝ) ^ p)‖ = |y| / (((j : ℝ) + 1) ^ p) := by
        intro j
        have h1 : (((j + 1).factorial : ℕ) : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_pow, abs_pow,
          abs_of_pos (hfac (j + 1)), abs_of_pos (hfac j), h1,
          Real.mul_rpow hj1.le (Nat.cast_nonneg _)]
        have hj2 : (0 : ℝ) < (j.factorial : ℝ) ^ p := hfac j
        have hj3 : (0 : ℝ) < ((j : ℝ) + 1) ^ p := Real.rpow_pos_of_pos hj1 p
        have hy' : 0 < |y| := abs_pos.2 hy
        field_simp
        ring
      simp_rw [key]
      have hT : Tendsto (fun j : ℕ => (((j : ℝ) + 1) ^ p)) atTop atTop :=
        (tendsto_rpow_atTop hp).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact hT.const_div_atTop |y|

/-- `F_{p,b}(r)` converges for every real `r` (`p > 0`). -/
lemma factorialSymbol_summable {p : ℝ} (hp : 0 < p) (b r : ℝ) :
    Summable (fun j : ℕ => factorialWeight p b j * r ^ (2 * j)) := by
  have h := summable_pow_div_factorial_rpow hp ((b * r) ^ 2)
  refine h.congr fun j => ?_
  simp only [factorialWeight]
  rw [← pow_mul, mul_pow]
  ring

/-- Under the coefficient majorant the series for `W` converges absolutely. -/
lemma evenSeries_summable_of_bound {p b B : ℝ} (hp : 0 < p) {β : ℕ → ℝ}
    (hβ : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j) (r : ℝ) :
    Summable (fun j : ℕ => β j * r ^ (2 * j)) := by
  refine Summable.of_norm_bounded
    ((factorialSymbol_summable hp b |r|).mul_left B) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |β j| * |r| ^ (2 * j) ≤ (B * factorialWeight p b j) * |r| ^ (2 * j) :=
        mul_le_mul_of_nonneg_right (hβ j) (by positivity)
    _ = B * (factorialWeight p b j * |r| ^ (2 * j)) := by ring

end NlsGge.Signed
