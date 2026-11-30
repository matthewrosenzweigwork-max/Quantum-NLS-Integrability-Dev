import NlsGge.InfiniteVolume.PositiveEnergy.InverseNorms

set_option autoImplicit false

/-!
# NS-19, part D(iv): the factorial norm of a difference and the logarithmic bookkeeping

Source: `proof:NS-19`, "Lemmas NS-10 and NS-16, and the triangle inequality, imply
`log₊ N(f_R) ≤ C(1 + E_R^{1/(p-2)})`", and the elementary inequalities
`log(M/√y) ≤ log₊ M + ½ log₊(1/y)` and `(r+s+t)^{p/2} ≤ C(r^{p/2}+s^{p/2}+t^{p/2})`.

The triangle inequality is used here in the elementary quadratic form
`N(u-v)² ≤ 2N(u)² + 2N(v)²`, i.e. `N(u-v) ≤ 2 max(N(u), N(v))`; it changes only the
numerical constant (the source constant `C` is not specified), not the argument.
-/

namespace NlsGge.InfiniteVolume.Nls.Difference

open MeasureTheory NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal ContDiff

theorem smoothLocal_contDiff' (v : SmoothLocal) : ContDiff ℝ ∞ v.toFun :=
  contDiffOn_univ.mp (by simpa using v.contDiffOn)

theorem iteratedDeriv_sub_fun {U V : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun y => U y - V y) x = iteratedDeriv j U x - iteratedDeriv j V x := by
  have e : (fun y => U y - V y) = fun y => U y + -(V y) := funext fun y => sub_eq_add_neg _ _
  have hV' : ContDiff ℝ ∞ (fun y => -(V y)) := hV.neg
  rw [e, iteratedDeriv_fun_add ((hU.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hV'.of_le (by exact_mod_cast le_top)).contDiffAt), iteratedDeriv_fun_neg, sub_eq_add_neg]

theorem measurable_ofReal_norm_sq_iteratedDeriv (v : SmoothLocal) (j : ℕ) :
    Measurable (fun x => ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) :=
  (ENNReal.continuous_ofReal.comp
    (((smoothLocal_contDiff' v).continuous_iteratedDeriv j
      (by exact_mod_cast le_top)).norm.pow 2)).measurable

/-- `N(u-v)² ≤ 2N(u)² + 2N(v)²` for the extended factorial derivative norm square. -/
theorem factorialDerivativeNormSq_sub_le (p a b : ℝ) (I : Set ℝ) (U V W : SmoothLocal)
    (hW : W.toFun = fun x => U.toFun x - V.toFun x) :
    factorialDerivativeNormSq p a b I W ≤
      2 * factorialDerivativeNormSq p a b I U + 2 * factorialDerivativeNormSq p a b I V := by
  unfold factorialDerivativeNormSq
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have hpt : ∀ x, ENNReal.ofReal (‖iteratedDeriv j W.toFun x‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖iteratedDeriv j U.toFun x‖ ^ 2) +
        2 * ENNReal.ofReal (‖iteratedDeriv j V.toFun x‖ ^ 2) := by
    intro x
    rw [hW, iteratedDeriv_sub_fun (smoothLocal_contDiff' U) (smoothLocal_contDiff' V)]
    set A := iteratedDeriv j U.toFun x
    set B := iteratedDeriv j V.toFun x
    have h : ‖A - B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
      have h1 := norm_sub_le A B
      have h2 : 0 ≤ ‖A - B‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖A‖ - ‖B‖), norm_nonneg A, norm_nonneg B]
    calc ENNReal.ofReal (‖A - B‖ ^ 2) ≤ ENNReal.ofReal (2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal h
      _ = 2 * ENNReal.ofReal (‖A‖ ^ 2) + 2 * ENNReal.ofReal (‖B‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat]
  calc weight p a b j * ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j W.toFun x‖ ^ 2)
      ≤ weight p a b j * ∫⁻ x in I, (2 * ENNReal.ofReal (‖iteratedDeriv j U.toFun x‖ ^ 2) +
          2 * ENNReal.ofReal (‖iteratedDeriv j V.toFun x‖ ^ 2)) := by
        gcongr with x; exact hpt x
    _ = 2 * (weight p a b j * ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j U.toFun x‖ ^ 2)) +
        2 * (weight p a b j * ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j V.toFun x‖ ^ 2)) := by
        rw [lintegral_add_left ((measurable_ofReal_norm_sq_iteratedDeriv U j).const_mul 2),
          lintegral_const_mul' 2 _ (by simp), lintegral_const_mul' 2 _ (by simp)]
        ring

/-- Real form: `N_I(u-v) ≤ 2 max(N_I(u), N_I(v))`, with finiteness of the left side. -/
theorem factorialDerivativeNorm_sub_le (p a b : ℝ) (I : Set ℝ) (U V W : SmoothLocal)
    (hW : W.toFun = fun x => U.toFun x - V.toFun x)
    (hU : factorialDerivativeNormSq p a b I U < ⊤) (hV : factorialDerivativeNormSq p a b I V < ⊤) :
    ∃ hWf : factorialDerivativeNormSq p a b I W < ⊤,
      factorialDerivativeNorm p a b I ⟨W, hWf⟩ ≤
        2 * max (factorialDerivativeNorm p a b I ⟨U, hU⟩)
          (factorialDerivativeNorm p a b I ⟨V, hV⟩) := by
  have hle := factorialDerivativeNormSq_sub_le p a b I U V W hW
  have hsum : 2 * factorialDerivativeNormSq p a b I U + 2 * factorialDerivativeNormSq p a b I V
      < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hU,
        ENNReal.mul_lt_top (by simp) hV⟩
  refine ⟨lt_of_le_of_lt hle hsum, ?_⟩
  simp only [factorialDerivativeNorm]
  set A := (factorialDerivativeNormSq p a b I U).toReal
  set B := (factorialDerivativeNormSq p a b I V).toReal
  have hA0 : 0 ≤ A := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hreal : (factorialDerivativeNormSq p a b I W).toReal ≤ 2 * A + 2 * B := by
    have := ENNReal.toReal_mono hsum.ne hle
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hU.ne)
      (ENNReal.mul_ne_top (by simp) hV.ne), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat] at this
  set m := max (Real.sqrt A) (Real.sqrt B)
  have hm0 : 0 ≤ m := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hAm : A ≤ m ^ 2 := by
    rw [← Real.sq_sqrt hA0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  have hBm : B ≤ m ^ 2 := by
    rw [← Real.sq_sqrt hB0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  rw [show 2 * m = Real.sqrt ((2 * m) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  apply Real.sqrt_le_sqrt
  nlinarith

/-- `log(M/d) ≤ log K + L + ½ log₊(1/d²)` and nonnegativity, for `d ≤ M ≤ K e^L`. -/
theorem log_ratio_bound {M d K L : ℝ} (hd : 0 < d) (hdM : d ≤ M) (hK : 1 ≤ K)
    (hM : M ≤ K * Real.exp L) :
    0 ≤ 1 + Real.log (M / d) ∧
      1 + Real.log (M / d) ≤ 1 + Real.log K + L + max 0 (Real.log (1 / d ^ 2)) / 2 := by
  have hM0 : 0 < M := lt_of_lt_of_le hd hdM
  have h1 : 0 ≤ Real.log (M / d) := Real.log_nonneg ((one_le_div hd).mpr hdM)
  refine ⟨by linarith, ?_⟩
  rw [Real.log_div hM0.ne' hd.ne']
  have h2 : Real.log M ≤ Real.log K + L := by
    have := Real.log_le_log hM0 hM
    rwa [Real.log_mul (by linarith) (Real.exp_pos L).ne', Real.log_exp] at this
  have h3 : Real.log (1 / d ^ 2) = -2 * Real.log d := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have h4 : Real.log (1 / d ^ 2) ≤ max 0 (Real.log (1 / d ^ 2)) := le_max_right _ _
  linarith

/-- `(1+s+l)^P ≤ 3^P (1 + s^P + l^P)` for nonnegative `s, l` and `P ≥ 0`. -/
theorem three_rpow_bound {P s l : ℝ} (hP : 0 ≤ P) (hs : 0 ≤ s) (hl : 0 ≤ l) :
    (1 + s + l) ^ P ≤ 3 ^ P * (1 + s ^ P + l ^ P) := by
  set m := max 1 (max s l) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hsm : s ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlm : l ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : (1 + s + l) ^ P ≤ (3 * m) ^ P :=
    Real.rpow_le_rpow (by positivity) (by linarith) hP
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsP : 0 ≤ s ^ P := Real.rpow_nonneg hs P
  have hlP : 0 ≤ l ^ P := Real.rpow_nonneg hl P
  have hcases : m = 1 ∨ m = s ∨ m = l := by
    rcases le_total s l with h | h
    · rcases le_total 1 l with h' | h'
      · right; right; simp [hm, max_eq_right h, max_eq_right h']
      · left; simp [hm, max_eq_right h, max_eq_left h']
    · rcases le_total 1 s with h' | h'
      · right; left; simp [hm, max_eq_left h, max_eq_right h']
      · left; simp [hm, max_eq_left h, max_eq_left h']
  rcases hcases with h | h | h
  · rw [h, Real.one_rpow]; linarith
  · rw [h]; linarith
  · rw [h]; linarith

end NlsGge.InfiniteVolume.Nls.Difference
