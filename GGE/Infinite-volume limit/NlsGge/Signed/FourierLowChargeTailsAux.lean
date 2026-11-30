import NlsGge.Signed.WeightedBirkhoffRate
import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# FP-15 generic helpers: Gaussian product ratio for a small mass-plus-fourth-charge polynomial

* `exp_neg_two_mul_le_one_sub`, `exp_neg_two_sum_le_prod_one_sub`: `exp(-2∑x_i) ≤ ∏(1-x_i)` for `0 ≤ x_i ≤ 1/2`.
* `summable_poly_div_convex`: `∑_n (1+ξ_n^{2k})/S(ξ_n) < ∞`, `ξ_n = 2πn/L`, for a convex reference `S`.
* `product_ratio_lower_bound`: if `δ(1+r⁴) ≤ S(r)/2`, the products `∏_{n∈Λ}(1 - δ(1+ξ_n⁴)/S(ξ_n))` over ALL finite
  `Λ` are bounded below by a positive constant (the unit-ball analogue of the spec's `D_N` having a positive limit).
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.FourierTailAux

open NlsGge.Signed

theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h2]
  have hp : 0 < 1 + 2 * x := by linarith
  calc (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ := inv_anti₀ hp h1
    _ ≤ 1 - x := by
      rw [inv_eq_one_div, div_le_iff₀ hp]
      nlinarith

theorem exp_neg_two_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ s, x i) ≤ ∏ i ∈ s, (1 - x i) := by
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
    (fun i _ => exp_neg_two_mul_le_one_sub (h0 i) (h1 i))

theorem summable_inv_one_add_pow_four (a : ℝ) (ha : 0 < a) :
    Summable fun n : ℤ => 1 / (1 + a * (n : ℝ) ^ 4) := by
  have hs : Summable fun n : ℤ => |(n : ℝ)| ^ (-(2 : ℝ)) :=
    Real.summable_abs_int_rpow (by norm_num)
  refine Summable.of_norm_bounded_eventually (g := fun n : ℤ => a⁻¹ * |(n : ℝ)| ^ (-(2 : ℝ)))
    (hs.mul_left _) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast this
  have hpos : 0 < 1 + a * (n : ℝ) ^ 4 := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h2 : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
  have h4 : (n : ℝ) ^ 4 = |(n : ℝ)| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, h2]
  have hr : |(n : ℝ)| ^ (-(2 : ℝ)) = (|(n : ℝ)| ^ 2)⁻¹ := by
    rw [Real.rpow_neg (abs_nonneg _), show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr, h4]
  have hn2 : 1 ≤ |(n : ℝ)| ^ 2 := one_le_pow₀ hn1
  have hapos : 0 < |(n : ℝ)| ^ 2 := by linarith
  rw [show a⁻¹ * (|(n : ℝ)| ^ 2)⁻¹ = 1 / (a * |(n : ℝ)| ^ 2) by field_simp]
  have h4' : |(n : ℝ)| ^ 4 = |(n : ℝ)| ^ 2 * |(n : ℝ)| ^ 2 := by ring
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [h4']
  nlinarith [mul_pos ha hapos, mul_nonneg ha.le (mul_nonneg hapos.le (by linarith : (0:ℝ) ≤ |(n : ℝ)| ^ 2 - 1))]

theorem summable_poly_div_convex {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    Summable fun n : ℤ => (1 + (2 * Real.pi * n / L) ^ (2 * k)) / evenSeries σ (2 * Real.pi * n / L) := by
  have hpi := Real.pi_pos
  obtain ⟨η, hη, hηS⟩ := WeightedAux.convex_lower_const hp hσ
  obtain ⟨C0, hC0, hg⟩ := NlsGge.InfiniteVolume.convex_growth hp hb hσ (k + 2)
  set c : ℝ := min η C0 / 2 with hc
  have hc0 : 0 < c := by positivity
  have hSr : ∀ r : ℝ, c * (1 + r ^ (2 * (k + 2))) ≤ evenSeries σ r := by
    intro r
    have h1 := hηS r
    have h2 := hg r
    have hr : 0 ≤ r ^ (2 * (k + 2)) := by rw [pow_mul]; positivity
    have hm1 : min η C0 ≤ η := min_le_left _ _
    have hm2 : min η C0 ≤ C0 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hm2 hr]
  set a : ℝ := (2 * Real.pi / L) ^ 4 with ha
  have ha0 : 0 < a := by positivity
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_inv_one_add_pow_four a ha0).mul_left (2 / c))
  · have hS0 : 0 < evenSeries σ (2 * Real.pi * n / L) := by
      have hr0 : 0 ≤ (2 * Real.pi * n / L) ^ (2 * (k + 2)) := by rw [pow_mul]; positivity
      exact lt_of_lt_of_le (mul_pos hc0 (by linarith)) (hSr _)
    have : 0 ≤ (2 * Real.pi * n / L) ^ (2 * k) := by rw [pow_mul]; positivity
    positivity
  · set r : ℝ := 2 * Real.pi * n / L with hr
    have hS1 := hSr r
    have hpos : 0 < c * (1 + r ^ (2 * (k + 2))) := by
      have : 0  ≤ r ^ (2 * (k + 2)) := by rw [pow_mul]; positivity
      positivity
    have hr4 : 0 ≤ r ^ 4 := by positivity
    have hrk : 0 ≤ r ^ (2 * k) := by rw [pow_mul]; positivity
    have hrk4 : 0 ≤ r ^ (2 * (k + 2)) := by rw [pow_mul]; positivity
    have hprod : (1 + r ^ (2 * k)) * (1 + r ^ 4) ≤ 2 * (1 + r ^ (2 * (k + 2))) := by
      have e : r ^ (2 * (k + 2)) = r ^ (2 * k) * r ^ 4 := by
        rw [show 2 * (k + 2) = 2 * k + 4 by ring, pow_add]
      rw [e]
      have hsq : 0 ≤ (1 - r ^ 4) * (1 - r ^ (2 * k)) := by
        have h1 : r ^ 4 = (r ^ 2) ^ 2 := by ring
        have h2 : r ^ (2 * k) = (r ^ 2) ^ k := by rw [pow_mul]
        rw [h1, h2]
        have hx : 0 ≤ r ^ 2 := sq_nonneg r
        rcases le_total (r ^ 2) 1 with h | h
        · exact mul_nonneg (by nlinarith) (by have := pow_le_one₀ hx h (n := k); linarith)
        · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by
            have := one_le_pow₀ h (n := k); linarith)
      nlinarith
    have hden : (1 + r ^ 4) ≥ 1 + a * (n : ℝ) ^ 4 := by
      have : r ^ 4 = a * (n : ℝ) ^ 4 := by
        have e : 2 * Real.pi * (n : ℝ) / L = (2 * Real.pi / L) * n := by ring
        rw [hr, e, ha, mul_pow]
      linarith
    have hpos2 : 0 < 1 + a * (n : ℝ) ^ 4 := by positivity
    calc (1 + r ^ (2 * k)) / evenSeries σ r
        ≤ (1 + r ^ (2 * k)) / (c * (1 + r ^ (2 * (k + 2)))) :=
          div_le_div_of_nonneg_left (by positivity) hpos hS1
      _ ≤ 2 / c * (1 / (1 + a * (n : ℝ) ^ 4)) := by
          rw [div_le_iff₀ hpos]
          have h5 : 2 / c * (1 / (1 + a * (n : ℝ) ^ 4)) * (c * (1 + r ^ (2 * (k + 2)))) =
              2 * (1 + r ^ (2 * (k + 2))) / (1 + a * (n : ℝ) ^ 4) := by
            field_simp
          rw [h5, le_div_iff₀ hpos2]
          nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 1 + r ^ (2 * k))]

theorem product_ratio_lower_bound {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : ∀ r : ℝ, δ * (1 + r ^ 4) ≤ evenSeries σ r / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ Λ : Finset ℤ,
      c ≤ ∏ n ∈ Λ, (1 - δ * (1 + (2 * Real.pi * n / L) ^ 4) / evenSeries σ (2 * Real.pi * n / L)) := by
  have hS0 : ∀ r, 0 < evenSeries σ r := fun r => IsConvexReference.evenSeries_pos hp hσ r
  set x : ℤ → ℝ := fun n => δ * (1 + (2 * Real.pi * n / L) ^ 4) / evenSeries σ (2 * Real.pi * n / L) with hx
  have hx0 : ∀ n, 0 ≤ x n := fun n => by
    have : 0 ≤ (2 * Real.pi * n / L) ^ 4 := by positivity
    have := hS0 (2 * Real.pi * n / L)
    positivity
  have hx1 : ∀ n, x n ≤ 1 / 2 := fun n => by
    have := hsmall (2 * Real.pi * n / L)
    have h0 := hS0 (2 * Real.pi * n / L)
    rw [hx]; dsimp only
    rw [div_le_iff₀ h0]; linarith
  have hsum : Summable x := by
    have := (summable_poly_div_convex hp hb hσ L hL 2).mul_left δ
    refine this.congr fun n => ?_
    simp only [hx]; ring_nf
  refine ⟨Real.exp (-2 * ∑' n, x n), Real.exp_pos _, fun Λ => ?_⟩
  have h1 := exp_neg_two_sum_le_prod_one_sub Λ x hx0 hx1
  have h2 : ∑ n ∈ Λ, x n ≤ ∑' n, x n := hsum.sum_le_tsum Λ (fun n _ => hx0 n)
  refine le_trans (Real.exp_le_exp.2 (by linarith)) h1

end NlsGge.Signed.FourierTailAux
