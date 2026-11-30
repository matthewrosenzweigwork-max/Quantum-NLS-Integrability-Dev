import Mathlib
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.Positive.TopGrades
import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms

set_option autoImplicit false

/-!
# IN-POSITIVE-INVERSE, stage E: the grade cancellation on an interval


"The grade cancellation on an interval".  With `G_j = ∑_{m ≥ 1} |F_{j,m}|²/m`, the graded recursion
gives `G_j' = 2 Re(i ∑_m conj F_{j,m} F_{j+1,m})` (the two multiplication sums cancel after a grade
shift), hence `|G_j'| ≤ ρ_{2j} + ρ_{2j+2}`.  The finite partial sums `S_J = ∑_{j<J} θ^{2j} w_j G_j`
satisfy `R_θ²-partial ≤ S_J ≤ e` and `|S_J'| ≤ C e`; the elementary bound
`f(x) ≤ |I|^{-1} ∫_I f + ∫_I |f'|` for each smooth `S_J` and a monotone limit in `J` give
`sup_I R_θ² ≤ (|I|^{-1} + C) E_I`.  (The source's `W^{1,1}` convergence of the partial sums is used
there only to identify a continuous representative; the inequality itself follows from the uniform
bound on the partial sums.)
-/

namespace NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse

open scoped ComplexConjugate ContDiff ENNReal NNReal Nat
open Finset NlsGge.Hierarchy.Positive MeasureTheory

noncomputable section

/-! ### Derivatives of the graded components -/

theorem hasDerivAt_gradedComponent {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => gradedComponent j m u y)
      (deriv (fun y => gradedComponent j m u y) x) x := by
  have heq : (fun y => gradedComponent j m u y) = fun y => cjEval u y (fPoly j m) := by
    funext y
    simp only [gradedComponent]
    rw [gradedVector_eq_fPoly hu j m]
  rw [heq]
  exact (hasDerivAt_cjEval hu (fPoly j m) x).differentiableAt.hasDerivAt

theorem continuous_gradedComponent {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j m : ℕ) :
    Continuous (fun y => gradedComponent j m u y) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gradedComponent hu j m x).continuousAt

/-- `F_{j,m}' = i m F_{j+1,m} + m ū F_{j,m-1} - m u F_{j,m+1}` for `m ≥ 1`. -/
theorem deriv_gradedComponent (u : ℝ → ℂ) (j m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    deriv (fun y => gradedComponent j m u y) x =
      Complex.I * m * gradedComponent (j + 1) m u x + m * conj (u x) * gradedComponent j (m - 1) u x
        - m * u x * gradedComponent j (m + 1) u x := by
  have h := gradedComponent_succ j m hm u x
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  set D := deriv (fun y => gradedComponent j m u y) x
  have hsolve : (-(Complex.I / m)) * D = gradedComponent (j + 1) m u x
      - Complex.I * conj (u x) * gradedComponent j (m - 1) u x
      + Complex.I * u x * gradedComponent j (m + 1) u x := by
    rw [h]; ring
  have hI : Complex.I * m * (-(Complex.I / m)) = 1 := by
    have : Complex.I * m * (-(Complex.I / m)) = -(Complex.I * Complex.I) * (m * (m : ℂ)⁻¹) := by
      ring
    rw [this, mul_inv_cancel₀ hm0, Complex.I_mul_I]
    norm_num
  calc D = (Complex.I * m * (-(Complex.I / m))) * D := by rw [hI, one_mul]
    _ = Complex.I * m * ((-(Complex.I / m)) * D) := by ring
    _ = _ := by
      rw [hsolve]
      linear_combination (-(m : ℂ) * conj (u x) * gradedComponent j (m - 1) u x
        + m * u x * gradedComponent j (m + 1) u x) * Complex.I_mul_I

/-! ### The cancelling functional `G_j` -/

/-- `G_j = ∑_{m=1}^{j+1} |F_{j,m}|² / m`. -/
def Gj (u : ℝ → ℂ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (j + 1), ‖gradedComponent j (k + 1) u x‖ ^ 2 / ((k : ℝ) + 1)

/-- `G_j' = 2 Re(i ∑_m conj F_{j,m} F_{j+1,m})`. -/
def Gj' (u : ℝ → ℂ) (j : ℕ) (x : ℝ) : ℝ :=
  2 * ∑ k ∈ range (j + 1),
    (Complex.I * conj (gradedComponent j (k + 1) u x) * gradedComponent (j + 1) (k + 1) u x).re

theorem density_eq_sum_range (u : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    density j u x = ∑ k ∈ range (j + 1), ‖gradedComponent j (k + 1) u x‖ ^ 2 := by
  rw [density, range_eq_Ico, sum_Ico_add' (fun m => ‖gradedComponent j m u x‖ ^ 2) 0 (j + 1) 1,
    zero_add, Finset.Ico_add_one_right_eq_Icc]

/-- The grade-cancellation identity (source `eq:C07-grade-cancellation`). -/
theorem hasDerivAt_Gj {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (x : ℝ) :
    HasDerivAt (Gj u j) (Gj' u j x) x := by
  set F : ℕ → ℝ → ℂ := fun m y => gradedComponent j m u y
  set a : ℕ → ℝ := fun k => (conj (u x) * F k x * conj (F (k + 1) x)).re
  have hterm : ∀ k ∈ range (j + 1), HasDerivAt
      (fun y => ‖F (k + 1) y‖ ^ 2 / ((k : ℝ) + 1))
      (2 * (Complex.I * conj (F (k + 1) x) * gradedComponent (j + 1) (k + 1) u x).re
        + 2 * a k - 2 * a (k + 1)) x := by
    intro k _
    have h := ((hasDerivAt_gradedComponent hu j (k + 1) x).norm_sq).div_const ((k : ℝ) + 1)
    convert h using 1
    rw [deriv_gradedComponent u j (k + 1) (by omega) x, Complex.inner]
    simp only [a, F, Nat.add_sub_cancel]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  have hsum := HasDerivAt.sum hterm
  have hfun : (∑ k ∈ range (j + 1), fun y => ‖F (k + 1) y‖ ^ 2 / ((k : ℝ) + 1)) = Gj u j := by
    funext y; simp only [Finset.sum_apply]; rfl
  rw [hfun] at hsum
  convert hsum using 1
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, Gj']
  have htel : ∑ k ∈ range (j + 1), a k - ∑ k ∈ range (j + 1), a (k + 1) = 0 := by
    rw [← sum_sub_distrib, sum_range_sub']
    have h0 : F 0 x = 0 := gradedComponent_grade_zero j u x
    have h1 : F (j + 1 + 1) x = 0 := by
      show gradedVector u j (j + 1 + 1) x = 0
      rw [gradedVector_eq_zero_of_lt u j (j + 1 + 1) (by omega)]
      rfl
    simp [a, h0, h1]
  linear_combination (-2 : ℝ) * htel

theorem Gj_le_density (u : ℝ → ℂ) (j : ℕ) (x : ℝ) : Gj u j x ≤ density j u x := by
  rw [density_eq_sum_range, Gj]
  refine sum_le_sum fun k _ => ?_
  exact div_le_self (sq_nonneg _) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

theorem Gj_nonneg (u : ℝ → ℂ) (j : ℕ) (x : ℝ) : 0 ≤ Gj u j x :=
  sum_nonneg fun k _ => by positivity

theorem riccati_sq_le_Gj {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (x : ℝ) :
    ‖riccatiCoefficient u (j + 1) x‖ ^ 2 ≤ Gj u j x := by
  have h := riccati_first_component hu j x
  have hn : ‖riccatiCoefficient u (j + 1) x‖ = ‖gradedComponent j 1 u x‖ := by
    have := congrArg norm h
    simpa [norm_mul, norm_pow] using this
  rw [hn, Gj]
  have := single_le_sum (f := fun k => ‖gradedComponent j (k + 1) u x‖ ^ 2 / ((k : ℝ) + 1))
    (fun k _ => by positivity) (mem_range.mpr (Nat.succ_pos j))
  simpa using this

theorem abs_Gj'_le (u : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    |Gj' u j x| ≤ density j u x + density (j + 1) u x := by
  have hpt : ∀ k ∈ range (j + 1),
      |2 * (Complex.I * conj (gradedComponent j (k + 1) u x) *
        gradedComponent (j + 1) (k + 1) u x).re| ≤
      ‖gradedComponent j (k + 1) u x‖ ^ 2 + ‖gradedComponent (j + 1) (k + 1) u x‖ ^ 2 := by
    intro k _
    set A := gradedComponent j (k + 1) u x
    set B := gradedComponent (j + 1) (k + 1) u x
    have h1 : |(Complex.I * conj A * B).re| ≤ ‖A‖ * ‖B‖ := by
      refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
      simp [norm_mul]
    have h2 : 2 * (‖A‖ * ‖B‖) ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
    rw [abs_mul, abs_two]
    linarith
  have hB : ∑ k ∈ range (j + 1), ‖gradedComponent (j + 1) (k + 1) u x‖ ^ 2 ≤ density (j + 1) u x := by
    rw [density_eq_sum_range]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      (fun _ _ _ => by positivity)
  rw [Gj', mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← density_eq_sum_range]
  linarith

theorem continuous_Gj' {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) : Continuous (Gj' u j) := by
  unfold Gj'
  refine continuous_const.mul (continuous_finset_sum _ fun k _ => ?_)
  exact Complex.continuous_re.comp ((continuous_const.mul
    (Complex.continuous_conj.comp (continuous_gradedComponent hu j (k + 1)))).mul
    (continuous_gradedComponent hu (j + 1) (k + 1)))

/-! ### Weights and the shifted coefficient ratio -/

/-- The real reference coefficient `w_j`; `weight = ofReal w_j`. -/
def wR (p a b : ℝ) (j : ℕ) : ℝ := b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a)

theorem weight_eq_ofReal (p a b : ℝ) (j : ℕ) : weight p a b j = ENNReal.ofReal (wR p a b j) := rfl

theorem wR_pos {p a b : ℝ} (hb : 0 < b) (j : ℕ) : 0 < wR p a b j := by unfold wR; positivity

theorem summable_succ_pow_mul_geometric (N : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ N * ρ ^ k := by
  have h0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) N (r := ρ)
    (by rwa [Real.norm_of_nonneg hρ0.le])
  have h1 := ((summable_nat_add_iff 1).mpr h0).mul_left ρ⁻¹
  refine h1.congr fun k => ?_
  push_cast
  rw [pow_succ]
  field_simp

/-- `sup_k θ^{2k-2} w_{k-1}/w_k < ∞` (source, shifted coefficient ratio). -/
theorem shift_weight_bound {p a b θ : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ j : ℕ, θ ^ (2 * j) * wR p a b j ≤ C₀ * wR p a b (j + 1) := by
  set N := ⌈p⌉₊
  have hρ0 : 0 < θ ^ 2 := by positivity
  have hρ1 : θ ^ 2 < 1 := pow_lt_one₀ hθ0.le hθ1 two_ne_zero
  have hs := summable_succ_pow_mul_geometric N hρ0 hρ1
  set M := ∑' k : ℕ, ((k : ℝ) + 1) ^ N * (θ ^ 2) ^ k
  have hM : ∀ j : ℕ, ((j : ℝ) + 1) ^ N * (θ ^ 2) ^ j ≤ M :=
    fun j => hs.le_tsum j fun k _ => by positivity
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ((0 : ℕ) + 1 : ℝ) ^ N * (θ ^ 2) ^ 0).trans (hM 0)
  refine ⟨2 ^ a * M / b ^ 2, by positivity, fun j => ?_⟩
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hid : wR p a b j = wR p a b (j + 1) *
      (((j : ℝ) + 1) ^ p * ((j : ℝ) + 1 + 1) ^ a / ((j : ℝ) + 1) ^ a / b ^ 2) := by
    unfold wR
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.mul_rpow hj1.le (by positivity)]
    have : (0 : ℝ) < (j.factorial : ℝ) ^ p := by positivity
    have : (0 : ℝ) < ((j : ℝ) + 1) ^ p := by positivity
    have : (0 : ℝ) < ((j : ℝ) + 1) ^ a := by positivity
    have : (0 : ℝ) < ((j : ℝ) + 1 + 1) ^ a := by positivity
    field_simp
    ring
  have hpN : ((j : ℝ) + 1) ^ p ≤ ((j : ℝ) + 1) ^ N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      (Nat.le_ceil p)
  have h2a : ((j : ℝ) + 1 + 1) ^ a / ((j : ℝ) + 1) ^ a ≤ 2 ^ a := by
    rw [div_le_iff₀ (by positivity), ← Real.mul_rpow (by norm_num) hj1.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) ha
  have hW := wR_pos (p := p) (a := a) hb (j + 1)
  rw [hid]
  calc θ ^ (2 * j) * (wR p a b (j + 1) *
        (((j : ℝ) + 1) ^ p * ((j : ℝ) + 1 + 1) ^ a / ((j : ℝ) + 1) ^ a / b ^ 2))
      = wR p a b (j + 1) * ((θ ^ 2) ^ j * ((j : ℝ) + 1) ^ p *
          (((j : ℝ) + 1 + 1) ^ a / ((j : ℝ) + 1) ^ a) / b ^ 2) := by rw [← pow_mul]; ring
    _ ≤ wR p a b (j + 1) * ((θ ^ 2) ^ j * ((j : ℝ) + 1) ^ N * 2 ^ a / b ^ 2) := by
        gcongr
    _ ≤ wR p a b (j + 1) * (M * 2 ^ a / b ^ 2) := by
        gcongr
        rw [mul_comm]; exact hM j
    _ = 2 ^ a * M / b ^ 2 * wR p a b (j + 1) := by ring

/-! ### The partial sums `S_J` -/

def SJ (p a b θ : ℝ) (u : ℝ → ℂ) (J : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range J, θ ^ (2 * j) * wR p a b j * Gj u j x

def SJ' (p a b θ : ℝ) (u : ℝ → ℂ) (J : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range J, θ ^ (2 * j) * wR p a b j * Gj' u j x

theorem hasDerivAt_SJ {p a b θ : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (J : ℕ) (x : ℝ) :
    HasDerivAt (SJ p a b θ u J) (SJ' p a b θ u J x) x := by
  have h := HasDerivAt.sum (u := range J) (A := fun j y => θ ^ (2 * j) * wR p a b j * Gj u j y)
    (fun j _ => (hasDerivAt_Gj hu j x).const_mul (θ ^ (2 * j) * wR p a b j))
  have hfun : (∑ j ∈ range J, fun y => θ ^ (2 * j) * wR p a b j * Gj u j y) = SJ p a b θ u J := by
    funext y; simp only [Finset.sum_apply]; rfl
  rw [hfun] at h
  exact h

theorem continuous_SJ' {p a b θ : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (J : ℕ) :
    Continuous (SJ' p a b θ u J) := by
  unfold SJ'
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_Gj' hu j)

theorem SJ_le {p a b θ : ℝ} (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (u : ℝ → ℂ) (J : ℕ)
    (x : ℝ) : SJ p a b θ u J x ≤ ∑ j ∈ range J, wR p a b j * density j u x := by
  refine sum_le_sum fun j _ => ?_
  have hw := wR_pos (p := p) (a := a) hb j
  have hθj : θ ^ (2 * j) ≤ 1 := pow_le_one₀ hθ0 hθ1
  calc θ ^ (2 * j) * wR p a b j * Gj u j x ≤ 1 * wR p a b j * density j u x := by
        gcongr
        · exact Gj_nonneg u j x
        · exact Gj_le_density u j x
    _ = wR p a b j * density j u x := by ring

theorem SJ_nonneg {p a b θ : ℝ} (hb : 0 < b) (u : ℝ → ℂ) (J : ℕ) (x : ℝ) :
    0 ≤ SJ p a b θ u J x :=
  sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by rw [pow_mul]; positivity) (wR_pos hb j).le) (Gj_nonneg u j x)

theorem abs_SJ'_le {p a b θ C₀ : ℝ} (hb : 0 < b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hC₀ : 0 ≤ C₀)
    (hshift : ∀ j : ℕ, θ ^ (2 * j) * wR p a b j ≤ C₀ * wR p a b (j + 1)) (u : ℝ → ℂ) (J : ℕ)
    (x : ℝ) :
    |SJ' p a b θ u J x| ≤ (1 + C₀) * ∑ j ∈ range (J + 1), wR p a b j * density j u x := by
  have hd : ∀ j, 0 ≤ wR p a b j * density j u x :=
    fun j => mul_nonneg (wR_pos hb j).le (density_nonneg j u x)
  have hpt : ∀ j ∈ range J, |θ ^ (2 * j) * wR p a b j * Gj' u j x| ≤
      wR p a b j * density j u x + C₀ * (wR p a b (j + 1) * density (j + 1) u x) := by
    intro j _
    have hw := wR_pos (p := p) (a := a) hb j
    have hθj : θ ^ (2 * j) ≤ 1 := pow_le_one₀ hθ0 hθ1
    have hθj0 : 0 ≤ θ ^ (2 * j) := by positivity
    rw [abs_mul, abs_of_nonneg (mul_nonneg hθj0 hw.le)]
    calc θ ^ (2 * j) * wR p a b j * |Gj' u j x|
        ≤ θ ^ (2 * j) * wR p a b j * (density j u x + density (j + 1) u x) := by
          gcongr; exact abs_Gj'_le u j x
      _ = θ ^ (2 * j) * wR p a b j * density j u x +
          θ ^ (2 * j) * wR p a b j * density (j + 1) u x := by ring
      _ ≤ 1 * wR p a b j * density j u x + C₀ * wR p a b (j + 1) * density (j + 1) u x := by
          have h1 : θ ^ (2 * j) * wR p a b j * density j u x ≤ 1 * wR p a b j * density j u x := by
            gcongr; exact density_nonneg j u x
          have h2 := mul_le_mul_of_nonneg_right (hshift j) (density_nonneg (j + 1) u x)
          linarith
      _ = _ := by ring
  have hS1 : ∑ j ∈ range J, wR p a b j * density j u x ≤
      ∑ j ∈ range (J + 1), wR p a b j * density j u x :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.le_succ J)) (fun j _ _ => hd j)
  have hS2 : ∑ j ∈ range J, wR p a b (j + 1) * density (j + 1) u x ≤
      ∑ j ∈ range (J + 1), wR p a b j * density j u x := by
    rw [sum_range_succ' (fun j => wR p a b j * density j u x)]
    linarith [hd 0]
  unfold SJ'
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  nlinarith

theorem riccati_partial_le_SJ {p a b θ : ℝ} (hb : 0 < b) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (J : ℕ) (x : ℝ) :
    ∑ j ∈ range J, wR p a b j * θ ^ (2 * j) * ‖riccatiCoefficient u (j + 1) x‖ ^ 2 ≤
      SJ p a b θ u J x := by
  refine sum_le_sum fun j _ => ?_
  have hw := wR_pos (p := p) (a := a) hb j
  have h := riccati_sq_le_Gj hu j x
  have : 0 ≤ θ ^ (2 * j) := by rw [pow_mul]; positivity
  calc wR p a b j * θ ^ (2 * j) * ‖riccatiCoefficient u (j + 1) x‖ ^ 2
      ≤ wR p a b j * θ ^ (2 * j) * Gj u j x := by gcongr
    _ = θ ^ (2 * j) * wR p a b j * Gj u j x := by ring

/-! ### The one-dimensional Sobolev bound and the interval estimate -/

/-- `f(x) ≤ |I|^{-1} ∫_I f + ∫_I |f'|` for a `C¹` function on a bounded interval. -/
theorem le_avg_add_integral_abs_deriv {f f' : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {x : ℝ} (hx : x ∈ Set.Icc α β) :
    f x ≤ (β - α)⁻¹ * (∫ y in Set.Icc α β, f y) + ∫ y in Set.Icc α β, |f' y| := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).continuousAt
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hαβ.le)
    hfc.continuousOn
  have hL : 0 < β - α := sub_pos.mpr hαβ
  have h1 : f y₀ * (β - α) ≤ ∫ y in Set.Icc α β, f y := by
    have := setIntegral_ge_of_const_le_real (μ := volume) (f := f) (c := f y₀) measurableSet_Icc
      (by simp [Real.volume_Icc]) (fun y hy => hmin hy) hfc.integrableOn_Icc
    rwa [Real.volume_real_Icc_of_le hαβ.le] at this
  have h2 : f x - f y₀ ≤ ∫ y in Set.Icc α β, |f' y| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y)
      (hf'.intervalIntegrable _ _)]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
    simp only [Real.norm_eq_abs]
    refine setIntegral_mono_set hf'.abs.integrableOn_Icc
      (Filter.Eventually.of_forall fun y => abs_nonneg _) (Filter.Eventually.of_forall ?_)
    intro y hy
    exact Set.uIcc_subset_Icc hy₀ hx (Set.uIoc_subset_uIcc hy)
  have h3 : f y₀ ≤ (β - α)⁻¹ * ∫ y in Set.Icc α β, f y := by
    rw [le_inv_mul_iff₀ hL]; linarith
  calc f x = f y₀ + (f x - f y₀) := by ring
    _ ≤ _ := add_le_add h3 h2

theorem riccatiNormSq_one_le_energy {p a b : ℝ} (v : SmoothLocal) (x : ℝ) :
    riccatiNormSq p a b 1 v x ≤ energy p a b v x := by
  have hu : ContDiff ℝ ∞ v.toFun := contDiffOn_univ.mp (by simpa using v.contDiffOn)
  refine ENNReal.tsum_le_tsum fun j => ?_
  simp only [one_pow, ENNReal.ofReal_one, mul_one]
  gcongr
  exact riccati_sq_le_density hu j x

/-- **Interval estimate** (source: `sup_I R_θ² ≤ (|I|^{-1} + C) E_I`). The constant depends only on
`p, a, b, θ` and the interval. -/
theorem riccatiNormSq_le_interval_energy {p a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {α β : ℝ} (hαβ : α < β) :
    ∃ C : ℝ≥0, ∀ (v : SmoothLocal) (x : ℝ), x ∈ Set.Icc α β →
      riccatiNormSq p a b θ v x ≤ C * ∫⁻ y in Set.Icc α β, energy p a b v y := by
  obtain ⟨C₀, hC₀, hshift⟩ := shift_weight_bound (p := p) hb ha hθ0 hθ1
  have hL : 0 < β - α := sub_pos.mpr hαβ
  refine ⟨((β - α)⁻¹ + (1 + C₀)).toNNReal, fun v x hx => ?_⟩
  have hu : ContDiff ℝ ∞ v.toFun := contDiffOn_univ.mp (by simpa using v.contDiffOn)
  set E := ∫⁻ y in Set.Icc α β, energy p a b v y
  -- pointwise bounds by the energy
  have hpart : ∀ (J : ℕ) (y : ℝ),
      ENNReal.ofReal (∑ j ∈ range J, wR p a b j * density j v.toFun y) ≤ energy p a b v y := by
    intro J y
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (wR_pos hb j).le
      (density_nonneg j _ y))]
    refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum (range J))
    refine sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (wR_pos hb j).le]
    rfl
  refine ENNReal.tsum_le_of_sum_range_le fun J => ?_
  set f := SJ p a b θ v.toFun J
  set f' := SJ' p a b θ v.toFun J
  have hfd : ∀ y, HasDerivAt f (f' y) y := fun y => hasDerivAt_SJ hu J y
  have hf'c : Continuous f' := continuous_SJ' hu J
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hfd y).continuousAt
  have hf0 : ∀ y, 0 ≤ f y := fun y => SJ_nonneg hb _ J y
  have hint1 : ENNReal.ofReal (∫ y in Set.Icc α β, f y) ≤ E := by
    rw [ofReal_integral_eq_lintegral_ofReal hfc.integrableOn_Icc
      (Filter.Eventually.of_forall hf0)]
    refine lintegral_mono fun y => ?_
    exact (ENNReal.ofReal_le_ofReal (SJ_le hb hθ0.le hθ1.le _ J y)).trans (hpart J y)
  have hint2 : ENNReal.ofReal (∫ y in Set.Icc α β, |f' y|) ≤ ENNReal.ofReal (1 + C₀) * E := by
    rw [ofReal_integral_eq_lintegral_ofReal hf'c.abs.integrableOn_Icc
      (Filter.Eventually.of_forall fun y => abs_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    calc ENNReal.ofReal |f' y|
        ≤ ENNReal.ofReal ((1 + C₀) * ∑ j ∈ range (J + 1), wR p a b j * density j v.toFun y) :=
          ENNReal.ofReal_le_ofReal (abs_SJ'_le hb hθ0.le hθ1.le hC₀ hshift _ J y)
      _ = ENNReal.ofReal (1 + C₀) *
          ENNReal.ofReal (∑ j ∈ range (J + 1), wR p a b j * density j v.toFun y) :=
          ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal (1 + C₀) * energy p a b v y := by gcongr; exact hpart (J + 1) y
  have hsob := le_avg_add_integral_abs_deriv hαβ hfd hf'c hx
  have hpartR : ∑ j ∈ range J, weight p a b j * ENNReal.ofReal (θ ^ (2 * j)) *
      ENNReal.ofReal (‖riccatiCoefficient v.toFun (j + 1) x‖ ^ 2) =
      ENNReal.ofReal (∑ j ∈ range J, wR p a b j * θ ^ (2 * j) *
        ‖riccatiCoefficient v.toFun (j + 1) x‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
      have := wR_pos (p := p) (a := a) hb j
      have : 0 ≤ θ ^ (2 * j) := by positivity
      positivity)]
    refine sum_congr rfl fun j _ => ?_
    have := wR_pos (p := p) (a := a) hb j
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    rfl
  rw [hpartR]
  have hB0 : 0 ≤ ∫ y in Set.Icc α β, |f' y| :=
    setIntegral_nonneg measurableSet_Icc fun y _ => abs_nonneg _
  calc ENNReal.ofReal (∑ j ∈ range J, wR p a b j * θ ^ (2 * j) *
        ‖riccatiCoefficient v.toFun (j + 1) x‖ ^ 2)
      ≤ ENNReal.ofReal ((β - α)⁻¹ * (∫ y in Set.Icc α β, f y) + ∫ y in Set.Icc α β, |f' y|) :=
        ENNReal.ofReal_le_ofReal ((riccati_partial_le_SJ hb hu J x).trans hsob)
    _ = ENNReal.ofReal (β - α)⁻¹ * ENNReal.ofReal (∫ y in Set.Icc α β, f y) +
        ENNReal.ofReal (∫ y in Set.Icc α β, |f' y|) := by
        have hA0 : 0 ≤ ∫ y in Set.Icc α β, f y :=
          setIntegral_nonneg measurableSet_Icc fun y _ => hf0 y
        rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hL.le) hA0) hB0,
          ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
    _ ≤ ENNReal.ofReal (β - α)⁻¹ * E + ENNReal.ofReal (1 + C₀) * E := by gcongr
    _ = (((β - α)⁻¹ + (1 + C₀)).toNNReal : ℝ≥0∞) * E := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by linarith)]
        rfl

theorem contDiff_smoothLocal (v : SmoothLocal) : ContDiff ℝ ∞ v.toFun :=
  contDiffOn_univ.mp (by simpa using v.contDiffOn)

theorem continuous_iteratedDeriv_smoothLocal (v : SmoothLocal) (j : ℕ) :
    Continuous (iteratedDeriv j v.toFun) :=
  (contDiff_smoothLocal v).continuous_iteratedDeriv j (by exact_mod_cast le_top)

end

end NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
