import Mathlib
import NlsGge.Hierarchy.Positive.GradedSymmetry

/-!
# MO-09 stage 2 (A, B): cut-off Hermitian symmetry and the commutator of the ONE-BASED operator


`eq:C07-energy-commutator`.  The one-based recursion operator `A_u` of DEF-GRADED-CHARGES
(`oneBasedOperator`) is symmetric for the pairing `∑_m ∫_α^β \bar Y_m (A X)_m` as soon as the
first argument `Y` vanishes at the two endpoints (the cut-off multipliers of the proof vanish on
`∂J_n`); the commutator with a scalar multiplier `f` is `-i f' B_0`, `B_0 = diag(1/m)`.
No `sorry`.
-/
set_option autoImplicit false

namespace NlsGge.InfiniteVolume.PositiveEnergy.Comparison

open scoped ComplexConjugate ContDiff
open NlsGge.Hierarchy.Positive

noncomputable section

/-- **Commutator** `[A_u, f] = -i f' B_0` (spec `eq:C07-energy-commutator`), componentwise for `m ≥ 1`. -/
theorem oneBased_commutator (u : ℝ → ℂ) (f : ℝ → ℂ) (X : GradedField)
    (hf : Differentiable ℝ f) (hX : ∀ m, Differentiable ℝ (X m)) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    oneBasedOperator u (fun m y => f y * X m y) m x =
      f x * oneBasedOperator u X m x - (Complex.I / (m : ℂ)) * deriv f x * X m x := by
  have hm0 : m ≠ 0 := by omega
  have hd : deriv (fun y => f y * X m y) x = deriv f x * X m x + f x * deriv (X m) x :=
    deriv_mul (hf x) (hX m x)
  simp only [oneBasedOperator, hm0, ite_false, hd]
  ring

/-- `‖B_0 c‖ ≤ ‖c‖`: the factor `1/m` has modulus at most one for `m ≥ 1`. -/
theorem norm_commutator_factor_le {m : ℕ} (hm : 1 ≤ m) (c : ℂ) :
    ‖(Complex.I / (m : ℂ)) * c‖ ≤ ‖c‖ := by
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_natCast, one_div]
  have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  calc (m : ℝ)⁻¹ * ‖c‖ ≤ 1 * ‖c‖ :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ this) (norm_nonneg _)
    _ = ‖c‖ := one_mul _

/-- Integration by parts on `[α, β]` when the first factor vanishes at both endpoints. -/
theorem interval_integral_mul_deriv {α β : ℝ} {f g : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hα : f α = 0) (hβ : f β = 0) :
    ∫ x in α..β, f x * deriv g x = -∫ x in α..β, deriv f x * g x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := α) (b := β)
    (fun x _ => hasDerivAt_deriv_of_contDiff hf x) (fun x _ => hasDerivAt_deriv_of_contDiff hg x)
    ((contDiff_deriv_of_contDiff hf).continuous.intervalIntegrable _ _)
    ((contDiff_deriv_of_contDiff hg).continuous.intervalIntegrable _ _)
  rw [h, hα, hβ]
  ring

/-- Linearity of the interval integral on continuous integrands. -/
theorem intΦ_lin {α β : ℝ} (c : ℂ) {A B C : ℝ → ℂ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) :
    (∫ x in α..β, (c * A x + B x + C x)) =
      c * (∫ x in α..β, A x) + (∫ x in α..β, B x) + ∫ x in α..β, C x := by
  have h1 : IntervalIntegrable (fun x => c * A x) MeasureTheory.volume α β :=
    (continuous_const.mul hA).intervalIntegrable _ _
  have h2 : IntervalIntegrable B MeasureTheory.volume α β := hB.intervalIntegrable _ _
  have h3 : IntervalIntegrable C MeasureTheory.volume α β := hC.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul]

/-- Linearity with three constants. -/
theorem intΦ_lin3 {α β : ℝ} (c₁ c₂ c₃ : ℂ) {A B C : ℝ → ℂ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) :
    (∫ x in α..β, (c₁ * A x + c₂ * B x + c₃ * C x)) =
      c₁ * (∫ x in α..β, A x) + c₂ * (∫ x in α..β, B x) + c₃ * ∫ x in α..β, C x := by
  have h1 : IntervalIntegrable (fun x => c₁ * A x) MeasureTheory.volume α β :=
    (continuous_const.mul hA).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => c₂ * B x) MeasureTheory.volume α β :=
    (continuous_const.mul hB).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun x => c₃ * C x) MeasureTheory.volume α β :=
    (continuous_const.mul hC).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- **Cut-off Hermitian symmetry** of the one-based operator (spec `eq:C07-energy-gradedoperator`):
if `Y` vanishes at `α` and `β` and both grade vectors have no component of index `> N`, then
`⟨Y, A_u X⟩ = ⟨A_u Y, X⟩` for the pairing `∑_m ∫_α^β \bar Y_m (·)_m`. -/
theorem oneBased_symmetric_interval {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) {α β : ℝ} (N : ℕ)
    {Y X : GradedField} (hY : ∀ m, ContDiff ℝ ∞ (Y m)) (hX : ∀ m, ContDiff ℝ ∞ (X m))
    (hY0 : Y 0 = fun _ => 0) (hX0 : X 0 = fun _ => 0)
    (hYN : ∀ m, N < m → Y m = fun _ => 0) (hXN : ∀ m, N < m → X m = fun _ => 0)
    (hα : ∀ m, Y m α = 0) (hβ : ∀ m, Y m β = 0) :
    ∑ m ∈ Finset.range (N + 2), ∫ x in α..β, conj (Y m x) * oneBasedOperator u X m x =
      ∑ m ∈ Finset.range (N + 2), ∫ x in α..β, conj (oneBasedOperator u Y m x) * X m x := by
  have cu : Continuous u := hu.continuous
  have cuc : Continuous (fun x => conj (u x)) := (contDiff_conj_comp hu).continuous
  have cX : ∀ m, Continuous (X m) := fun m => (hX m).continuous
  have cYc : ∀ m, Continuous (fun x => conj (Y m x)) := fun m =>
    (contDiff_conj_comp (hY m)).continuous
  have cdX : ∀ m, Continuous (deriv (X m)) := fun m =>
    (contDiff_deriv_of_contDiff (hX m)).continuous
  have cdYc : ∀ m, Continuous (fun x => conj (deriv (Y m) x)) := fun m =>
    (contDiff_conj_comp (contDiff_deriv_of_contDiff (hY m))).continuous
  set a : ℕ → ℂ := fun k => ∫ x in α..β, conj (Y (k + 1) x) * deriv (X (k + 1)) x with ha
  set a' : ℕ → ℂ := fun k => ∫ x in α..β, conj (deriv (Y (k + 1)) x) * X (k + 1) x with ha'
  set b : ℕ → ℂ := fun k => ∫ x in α..β, conj (Y (k + 1) x) * (conj (u x) * X k x) with hb
  set c : ℕ → ℂ := fun k => ∫ x in α..β, conj (Y (k + 1) x) * (u x * X (k + 2) x) with hc
  set b' : ℕ → ℂ := fun k => ∫ x in α..β, u x * conj (Y k x) * X (k + 1) x with hb'
  set c' : ℕ → ℂ := fun k => ∫ x in α..β, conj (u x) * conj (Y (k + 2) x) * X (k + 1) x with hc'
  have hLterm : ∀ k, (∫ x in α..β, conj (Y (k + 1) x) * oneBasedOperator u X (k + 1) x) =
      -(Complex.I / ((k : ℂ) + 1)) * a k + Complex.I * b k + (-Complex.I) * c k := by
    intro k
    have : (fun x => conj (Y (k + 1) x) * oneBasedOperator u X (k + 1) x) =
        fun x => -(Complex.I / ((k : ℂ) + 1)) * (conj (Y (k + 1) x) * deriv (X (k + 1)) x)
          + Complex.I * (conj (Y (k + 1) x) * (conj (u x) * X k x))
          + (-Complex.I) * (conj (Y (k + 1) x) * (u x * X (k + 2) x)) := by
      funext x
      simp only [oneBasedOperator, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
      push_cast
      ring
    have hA : Continuous (fun x => conj (Y (k + 1) x) * deriv (X (k + 1)) x) := (cYc _).mul (cdX _)
    have hB : Continuous (fun x => conj (Y (k + 1) x) * (conj (u x) * X k x)) :=
      (cYc _).mul (cuc.mul (cX _))
    have hC : Continuous (fun x => conj (Y (k + 1) x) * (u x * X (k + 2) x)) :=
      (cYc _).mul (cu.mul (cX _))
    rw [this, intΦ_lin3 _ _ _ hA hB hC]
  have hRterm : ∀ k, (∫ x in α..β, conj (oneBasedOperator u Y (k + 1) x) * X (k + 1) x) =
      (Complex.I / ((k : ℂ) + 1)) * a' k + (-Complex.I) * b' k + Complex.I * c' k := by
    intro k
    have : (fun x => conj (oneBasedOperator u Y (k + 1) x) * X (k + 1) x) =
        fun x => (Complex.I / ((k : ℂ) + 1)) * (conj (deriv (Y (k + 1)) x) * X (k + 1) x)
          + (-Complex.I) * (u x * conj (Y k x) * X (k + 1) x)
          + Complex.I * (conj (u x) * conj (Y (k + 2) x) * X (k + 1) x) := by
      funext x
      simp only [oneBasedOperator, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, map_add, map_sub,
        map_mul, map_neg, map_div₀, Complex.conj_conj, Complex.conj_I, map_natCast, map_one]
      push_cast
      ring
    have hA : Continuous (fun x => conj (deriv (Y (k + 1)) x) * X (k + 1) x) := (cdYc _).mul (cX _)
    have hB : Continuous (fun x => u x * conj (Y k x) * X (k + 1) x) := (cu.mul (cYc _)).mul (cX _)
    have hC : Continuous (fun x => conj (u x) * conj (Y (k + 2) x) * X (k + 1) x) :=
      (cuc.mul (cYc _)).mul (cX _)
    rw [this, intΦ_lin3 _ _ _ hA hB hC]
  have hibp : ∀ k, a k = -a' k := by
    intro k
    have h := interval_integral_mul_deriv (f := fun x => conj (Y (k + 1) x)) (g := X (k + 1))
      (contDiff_conj_comp (hY (k + 1))) (hX (k + 1))
      (by show conj (Y (k + 1) α) = 0; rw [hα, map_zero])
      (by show conj (Y (k + 1) β) = 0; rw [hβ, map_zero])
    have hd : ∀ x, deriv (fun y => conj (Y (k + 1) y)) x = conj (deriv (Y (k + 1)) x) := fun x => by
      simpa using deriv.star (f := Y (k + 1)) (x := x)
    simp only [ha, ha']
    rw [h]
    congr 1
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp only [hd]
  have hb_shift : ∑ k ∈ Finset.range (N + 1), b k = ∑ k ∈ Finset.range (N + 1), c' k := by
    refine sum_range_shift N b c' ?_ ?_ ?_
    · simp [hb, hX0]
    · intro k
      simp only [hb, hc']
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      ring
    · simp [hc', hYN (N + 2) (by omega)]
  have hc_shift : ∑ k ∈ Finset.range (N + 1), b' k = ∑ k ∈ Finset.range (N + 1), c k := by
    refine sum_range_shift N b' c ?_ ?_ ?_
    · simp [hb', hY0]
    · intro k
      simp only [hb', hc]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      ring
    · simp [hc, hXN (N + 2) (by omega)]
  have e1 : ∀ k : ℕ, -(Complex.I / ((k : ℂ) + 1)) * a k = (Complex.I / ((k : ℂ) + 1)) * a' k := by
    intro k; rw [hibp k]; ring
  have hsL := Finset.sum_range_succ' (fun m => ∫ x in α..β, conj (Y m x) * oneBasedOperator u X m x) (N + 1)
  have hsR := Finset.sum_range_succ' (fun m => ∫ x in α..β, conj (oneBasedOperator u Y m x) * X m x) (N + 1)
  rw [hsL, hsR]
  have h0L : (∫ x in α..β, conj (Y 0 x) * oneBasedOperator u X 0 x) = 0 := by
    simp [oneBasedOperator]
  have h0R : (∫ x in α..β, conj (oneBasedOperator u Y 0 x) * X 0 x) = 0 := by
    simp [oneBasedOperator]
  rw [h0L, h0R, add_zero, add_zero, Finset.sum_congr rfl (fun k _ => hLterm k),
    Finset.sum_congr rfl (fun k _ => hRterm k), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_congr rfl (fun k _ => e1 k), hb_shift,
    ← hc_shift]
  ring

end

end NlsGge.InfiniteVolume.PositiveEnergy.Comparison
