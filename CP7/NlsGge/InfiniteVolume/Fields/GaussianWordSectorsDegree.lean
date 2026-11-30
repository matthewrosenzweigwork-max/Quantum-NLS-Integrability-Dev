import NlsGge.InfiniteVolume.Fields.GaussianWordSectorsAux

/-!
# DEF-GAUSSIAN-WORD-SECTORS, step (a): the ε-expansion of the graded densities

For a smooth `V : ℝ → ℂ` and real `ε`, the one-based operator of `u = εV` is
`A_{εV} = D + εB` with `(D h)_m = -(i/m) ∂ₓ h_m` and `(B h)_m = i V̄ h_{m-1} - i V h_{m+1}`.
Hence `F_j(εV) = (D+εB)^j (ε V̄ e₁)` is `∑_{i} ε^i wordCoeff V j i`, and the coefficient
functions are produced by the explicit recursion `wordCoeff` below (a ContDiff induction, since
`deriv` is totalized).  Consequently `ρ_{2n}(εV)(x)` is the value at `ε` of a real polynomial
`densityPoly V n x` of degree `≤ 2n+2` whose `ε^0` and `ε^1` coefficients vanish, and whose
`ε^2` coefficient is `|∂ⁿV̄(x)|²`.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace NlsGge.Signed.Periodic

open NlsGge.Hierarchy.Positive

/-- `wordCoeff V j i m x` is the coefficient of `ε^i` in the `m`-th component of
`F_j(εV)(x)` (real `ε`, `u = εV`, `ū = ε V̄`), by the recursion of `oneBasedOperator`. -/
def wordCoeff (V : ℝ → ℂ) : ℕ → ℕ → ℕ → ℝ → ℂ
  | 0, i, m, x => if i = 1 ∧ m = 1 then conj (V x) else 0
  | j + 1, i, m, x =>
      if m = 0 then 0 else
        -(Complex.I / (m : ℂ)) * deriv (fun y => wordCoeff V j i m y) x
          + (if i = 0 then 0 else Complex.I * conj (V x) * wordCoeff V j (i - 1) (m - 1) x)
          - (if i = 0 then 0 else Complex.I * V x * wordCoeff V j (i - 1) (m + 1) x)

theorem wordCoeff_zero_index (V : ℝ → ℂ) (j : ℕ) : ∀ m x, wordCoeff V j 0 m x = 0 := by
  induction j with
  | zero => intro m x; simp [wordCoeff]
  | succ j ih =>
    intro m x
    by_cases hm : m = 0
    · simp [wordCoeff, hm]
    · have hf : (fun y => wordCoeff V j 0 m y) = fun _ => 0 := funext fun y => ih m y
      simp [wordCoeff, hm, hf]

theorem wordCoeff_vanish (V : ℝ → ℂ) (j : ℕ) :
    ∀ i, j + 2 ≤ i → ∀ m x, wordCoeff V j i m x = 0 := by
  induction j with
  | zero =>
    intro i hi m x
    simp only [wordCoeff]
    rw [if_neg (show ¬(i = 1 ∧ m = 1) by omega)]
  | succ j ih =>
    intro i hi m x
    have hi0 : i ≠ 0 := by omega
    have hf : (fun y => wordCoeff V j i m y) = fun _ => 0 :=
      funext fun y => ih i (by omega) m y
    by_cases hm : m = 0
    · simp [wordCoeff, hm]
    · simp [wordCoeff, hm, hf, hi0, ih (i - 1) (by omega) (m + 1) x,
        ih (i - 1) (by omega) (m - 1) x]

theorem contDiff_conj_comp {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun x => conj (V x)) :=
  (RCLike.conjCLE (K := ℂ)).contDiff.comp hV

theorem contDiff_wordCoeff (V : ℝ → ℂ) (hV : ContDiff ℝ ∞ V) :
    ∀ (j i m : ℕ), ContDiff ℝ ∞ (fun x => wordCoeff V j i m x) := by
  intro j
  induction j with
  | zero =>
    intro i m
    by_cases h : i = 1 ∧ m = 1
    · simp only [wordCoeff, if_pos h]
      exact contDiff_conj_comp hV
    · simp only [wordCoeff, if_neg h]
      exact contDiff_const
  | succ j ih =>
    intro i m
    by_cases hm : m = 0
    · simp only [wordCoeff, if_pos hm]
      exact contDiff_const
    · have hd : ContDiff ℝ ∞ (fun x => deriv (fun y => wordCoeff V j i m y) x) :=
        (contDiff_infty_iff_deriv.1 (ih i m)).2
      have hC : ContDiff ℝ ∞ (fun x => -(Complex.I / (m : ℂ)) *
          deriv (fun y => wordCoeff V j i m y) x) := contDiff_const.mul hd
      simp only [wordCoeff, if_neg hm]
      by_cases hi : i = 0
      · simp only [if_pos hi, add_zero, sub_zero]
        exact hC
      · simp only [if_neg hi]
        refine (hC.add ?_).sub ?_
        · exact (contDiff_const.mul (contDiff_conj_comp hV)).mul (ih i m |> fun _ => ih (i - 1) (m - 1))
        · exact (contDiff_const.mul hV).mul (ih (i - 1) (m + 1))

theorem wordCoeff_one_index (V : ℝ → ℂ) (j : ℕ) :
    ∀ m x, wordCoeff V j 1 m x =
      if m = 1 then (-Complex.I) ^ j * iteratedDeriv j (fun y => conj (V y)) x else 0 := by
  induction j with
  | zero =>
    intro m x
    by_cases hm : m = 1 <;> simp [wordCoeff, hm]
  | succ j ih =>
    intro m x
    by_cases hm0 : m = 0
    · simp [wordCoeff, hm0]
    · by_cases hm1 : m = 1
      · subst hm1
        have hf : (fun y => wordCoeff V j 1 1 y) =
            fun y => (-Complex.I) ^ j * iteratedDeriv j (fun y => conj (V y)) y :=
          funext fun y => by simp [ih 1 y]
        have hd : deriv (fun y => wordCoeff V j 1 1 y) x =
            (-Complex.I) ^ j * deriv (iteratedDeriv j (fun y => conj (V y))) x := by
          rw [hf, deriv_const_mul_field']
        simp [wordCoeff, hd, iteratedDeriv_succ, wordCoeff_zero_index]
        ring
      · have hf : (fun y => wordCoeff V j 1 m y) = fun _ => 0 :=
          funext fun y => by simp [ih m y, hm1]
        simp [wordCoeff, hm0, hm1, hf, wordCoeff_zero_index]

/-- Shift of the `ε`-index: the term `ε^i · (c f_{i-1})` (zero at `i = 0`) sums to `ε c ∑ ε^i f_i`
provided the top term `f_B` vanishes. -/
theorem shift_sum (ε c : ℂ) (f : ℕ → ℂ) (B : ℕ) (hf : f B = 0) :
    ∑ i ∈ Finset.range (B + 1), ε ^ i * (if i = 0 then 0 else c * f (i - 1))
      = ε * c * ∑ i ∈ Finset.range (B + 1), ε ^ i * f i := by
  have h1 : ∑ i ∈ Finset.range (B + 1), ε ^ i * (if i = 0 then 0 else c * f (i - 1))
      = ∑ i ∈ Finset.range B, ε ^ (i + 1) * (c * f i) := by
    rw [Finset.sum_range_succ']
    simp
  have h2 : ∑ i ∈ Finset.range (B + 1), ε ^ i * f i = ∑ i ∈ Finset.range B, ε ^ i * f i := by
    rw [Finset.sum_range_succ, hf, mul_zero, add_zero]
  rw [h1, h2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Pointwise `ε`-expansion of the graded vector of `εV`, with any `B ≥ j+2` terms. -/
theorem gradedVector_expansion (V : ℝ → ℂ) (hV : ContDiff ℝ ∞ V) (ε : ℝ) (j : ℕ) :
    ∀ B, j + 2 ≤ B → ∀ m x,
      gradedVector (fun y => (ε : ℂ) * V y) j m x =
        ∑ i ∈ Finset.range B, (ε : ℂ) ^ i * wordCoeff V j i m x := by
  induction j with
  | zero =>
    intro B hB m x
    have hB1 : 1 ∈ Finset.range B := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single 1]
    · by_cases hm : m = 1 <;> simp [gradedVector_zero, oneBasedSeed, wordCoeff, hm]
    · intro i _ hi
      simp [wordCoeff, hi]
    · intro h; exact absurd hB1 h
  | succ j ih =>
    intro B hB m x
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    have hB' : j + 2 ≤ B' := by omega
    have hIH : ∀ m y, gradedVector (fun y => (ε : ℂ) * V y) j m y =
        ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i * wordCoeff V j i m y :=
      fun m y => ih (B' + 1) (by omega) m y
    have hdsum : ∀ m, deriv (fun y => ∑ i ∈ Finset.range (B' + 1),
        (ε : ℂ) ^ i * wordCoeff V j i m y) x =
        ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i *
          deriv (fun y => wordCoeff V j i m y) x := by
      intro m
      rw [deriv_fun_sum]
      · apply Finset.sum_congr rfl
        intro i _
        exact congrFun (deriv_const_mul_field' _) x
      · intro i _
        exact (((contDiff_wordCoeff V hV j i m).differentiable (by simp)).differentiableAt).const_mul _
    rw [gradedVector_succ]
    by_cases hm : m = 0
    · simp [oneBasedOperator, wordCoeff, hm]
    · simp only [oneBasedOperator, hm, if_false, hIH]
      simp only [wordCoeff, hm, if_false]
      have hG : gradedVector (fun y => (ε : ℂ) * V y) j m =
          fun y => ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i * wordCoeff V j i m y :=
        funext (hIH m)
      rw [hG, hdsum m]
      simp only [map_mul, Complex.conj_ofReal]
      have eD : ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i *
          (-(Complex.I / (m : ℂ)) * deriv (fun y => wordCoeff V j i m y) x)
          = -(Complex.I / (m : ℂ)) * ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i *
            deriv (fun y => wordCoeff V j i m y) x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have eS : ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i *
          (if i = 0 then 0 else Complex.I * conj (V x) * wordCoeff V j (i - 1) (m - 1) x)
          = (ε : ℂ) * (Complex.I * conj (V x)) *
            ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i * wordCoeff V j i (m - 1) x :=
        shift_sum (ε : ℂ) (Complex.I * conj (V x)) (fun i => wordCoeff V j i (m - 1) x) B'
          (wordCoeff_vanish V j B' hB' (m - 1) x)
      have eT : ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i *
          (if i = 0 then 0 else Complex.I * V x * wordCoeff V j (i - 1) (m + 1) x)
          = (ε : ℂ) * (Complex.I * V x) *
            ∑ i ∈ Finset.range (B' + 1), (ε : ℂ) ^ i * wordCoeff V j i (m + 1) x :=
        shift_sum (ε : ℂ) (Complex.I * V x) (fun i => wordCoeff V j i (m + 1) x) B'
          (wordCoeff_vanish V j B' hB' (m + 1) x)
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [eD, eS, eT]
      ring

theorem norm_sq_eq_re_mul_conj (s : ℂ) : ‖s‖ ^ 2 = (s * conj s).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The real polynomial in `ε` representing `ρ_{2n}(εV)(x)`:
`∑_{m=1}^{n+1} ∑_{i,k ≤ n+1} Re(W_{i,m} \overline{W_{k,m}}) ε^{i+k}`. -/
def densityPoly (V : ℝ → ℂ) (n : ℕ) (x : ℝ) : Polynomial ℝ :=
  ∑ m ∈ Finset.Icc 1 (n + 1), ∑ i ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 2),
    Polynomial.C ((wordCoeff V n i m x * conj (wordCoeff V n k m x)).re) * Polynomial.X ^ (i + k)

theorem densityPoly_eval (V : ℝ → ℂ) (hV : ContDiff ℝ ∞ V) (n : ℕ) (ε : ℝ) (x : ℝ) :
    (densityPoly V n x).eval ε = density n (fun y => (ε : ℂ) * V y) x := by
  unfold densityPoly density
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold gradedComponent
  rw [gradedVector_expansion V hV ε n (n + 2) le_rfl m x, norm_sq_eq_re_mul_conj]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  rw [show (ε : ℂ) ^ i * wordCoeff V n i m x * ((ε : ℂ) ^ k * conj (wordCoeff V n k m x))
      = ((ε ^ (i + k) : ℝ) : ℂ) * (wordCoeff V n i m x * conj (wordCoeff V n k m x)) by
    push_cast; ring, Complex.re_ofReal_mul]
  ring

theorem densityPoly_natDegree_le (V : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    (densityPoly V n x).natDegree ≤ 2 * n + 2 := by
  unfold densityPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m _
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  simp only [Finset.mem_range] at hi hk
  omega

theorem densityPoly_coeff (V : ℝ → ℂ) (n : ℕ) (x : ℝ) (j : ℕ) :
    (densityPoly V n x).coeff j = ∑ m ∈ Finset.Icc 1 (n + 1), ∑ i ∈ Finset.range (n + 2),
      ∑ k ∈ Finset.range (n + 2),
        if j = i + k then (wordCoeff V n i m x * conj (wordCoeff V n k m x)).re else 0 := by
  unfold densityPoly
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]

/-- Step (a), low orders: the `ε^0` and `ε^1` coefficients of `ρ_{2n}(εV)(x)` vanish. -/
theorem densityPoly_coeff_of_lt_two (V : ℝ → ℂ) (n : ℕ) (x : ℝ) (j : ℕ) (hj : j < 2) :
    (densityPoly V n x).coeff j = 0 := by
  rw [densityPoly_coeff]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun k _ => ?_
  split_ifs with h
  · rcases (show i = 0 ∨ k = 0 by omega) with rfl | rfl <;> simp [wordCoeff_zero_index]
  · rfl

/-- Step (a), the `ε^2` coefficient of `ρ_{2n}(εV)(x)` is `|∂ⁿV̄(x)|²` (only `m = 1` contributes). -/
theorem densityPoly_coeff_two (V : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    (densityPoly V n x).coeff 2 = ‖(-Complex.I) ^ n * iteratedDeriv n (fun y => conj (V y)) x‖ ^ 2 := by
  rw [densityPoly_coeff]
  have hm : ∀ m : ℕ, (∑ i ∈ Finset.range (n + 2), ∑ k ∈ Finset.range (n + 2),
      if 2 = i + k then (wordCoeff V n i m x * conj (wordCoeff V n k m x)).re else 0)
      = (wordCoeff V n 1 m x * conj (wordCoeff V n 1 m x)).re := by
    intro m
    have pw : ∀ i k, (if 2 = i + k then (wordCoeff V n i m x * conj (wordCoeff V n k m x)).re
        else 0) = if i = 1 ∧ k = 1 then (wordCoeff V n 1 m x * conj (wordCoeff V n 1 m x)).re
        else 0 := by
      intro i k
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [wordCoeff_zero_index]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [wordCoeff_zero_index]
      by_cases h : i = 1 ∧ k = 1
      · obtain ⟨rfl, rfl⟩ := h
        simp
      · rw [if_neg h]
        split_ifs with h2
        · exfalso
          exact h (by omega)
        · rfl
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => pw i k]
    simp [ite_and, Finset.sum_ite_eq', Finset.mem_range]
  rw [Finset.sum_congr rfl fun m _ => hm m, Finset.sum_eq_single 1]
  · rw [wordCoeff_one_index V n 1 x, if_pos rfl, norm_sq_eq_re_mul_conj]
  · intro m _ hm1
    rw [wordCoeff_one_index V n m x, if_neg hm1]
    simp
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩) h

end NlsGge.Signed.Periodic
