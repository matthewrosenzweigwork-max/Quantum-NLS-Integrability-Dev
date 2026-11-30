import Mathlib

/-!
# HI-01 helper (hard-chain, round 53): Cauchy estimate for the weight `a_S`


`1+(z/S)²` has positive real part; choose the square root with positive real part. The exponential has
modulus at most one there. Cauchy's estimate on disks of radius `S/4` gives `‖a_S^{(k)}‖_∞ ≤ k!(4/S)^k`."

Here for the unscaled profile `Φ(z) = exp(−(1+z²)^{1/2}/2)` (principal branch, `cpow`):
* `norm_Phi_le_one`: `‖Φ z‖ ≤ 1` (the principal square root has nonnegative real part);
* `differentiableAt_Phi`: holomorphic on the strip `|Im z| < 1/2`;
* `iteratedDeriv_Phi_ofReal`: the real derivatives of `y ↦ Φ(y)` are the complex derivatives;
* `norm_iteratedDeriv_Phi_le`: `‖(d/dy)^k Φ(y)‖ ≤ k! 4^k` for real `y` (Mathlib
  `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, radius `1/4`);
* `Phi_ofReal`: `Φ(y) = exp(−√(1+y²)/2)` for real `y` (the literal `weightA 1`).
The scaled bound `k!(4/S)^k` follows by the chain rule (`UniquenessCutoff`).
-/

set_option autoImplicit false
noncomputable section
open Complex Metric Set

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

/-- `Φ(z) = exp(−(1+z²)^{1/2}/2)` -/
def Phi (z : ℂ) : ℂ := Complex.exp (-((1 + z ^ 2) ^ (1 / 2 : ℂ)) / 2)

theorem re_cpow_half_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne w 0 with h | h
  · subst h; rw [Complex.zero_cpow (by norm_num)]; simp
  rw [Complex.cpow_def_of_ne_zero h, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
  · have : (Complex.log w * (1 / 2 : ℂ)).im = Complex.arg w / 2 := by
      simp [Complex.log_im, div_eq_mul_inv]
    rw [this]; linarith [Complex.neg_pi_lt_arg w]
  · have : (Complex.log w * (1 / 2 : ℂ)).im = Complex.arg w / 2 := by
      simp [Complex.log_im, div_eq_mul_inv]
    rw [this]; linarith [Complex.arg_le_pi w]

theorem norm_Phi_le_one (z : ℂ) : ‖Phi z‖ ≤ 1 := by
  rw [Phi, Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  have hn := re_cpow_half_nonneg (1 + z ^ 2)
  rw [show -((1 + z ^ 2) ^ (1 / 2 : ℂ)) / 2 = ((-1 / 2 : ℝ) : ℂ) * (1 + z ^ 2) ^ (1 / 2 : ℂ) by
    push_cast; ring, Complex.re_ofReal_mul]
  nlinarith

/-- the open strip `|Im z| < 1/2` -/
def strip : Set ℂ := {z | |z.im| < 1 / 2}

theorem isOpen_strip : IsOpen strip :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem slit_of_strip {z : ℂ} (hz : z ∈ strip) : 1 + z ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h : (1 + z ^ 2).re = 1 + z.re ^ 2 - z.im ^ 2 := by simp [sq]; ring
  rw [h]
  have : z.im ^ 2 < 1 / 4 := by
    have := hz; simp only [strip, mem_setOf_eq] at this
    have h0 := abs_nonneg z.im
    nlinarith [sq_abs z.im]
  nlinarith [sq_nonneg z.re]

theorem differentiableAt_Phi {z : ℂ} (hz : z ∈ strip) : DifferentiableAt ℂ Phi z := by
  unfold Phi
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 + z ^ 2) z := by fun_prop
  exact ((h1.cpow_const (slit_of_strip hz)).neg.div_const 2).cexp

theorem differentiableOn_Phi : DifferentiableOn ℂ Phi strip :=
  fun z hz => (differentiableAt_Phi hz).differentiableWithinAt

theorem analyticOnNhd_iteratedDeriv_Phi (k : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv k Phi) strip := by
  induction k with
  | zero => simpa using differentiableOn_Phi.analyticOnNhd isOpen_strip
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem ofReal_mem_strip (y : ℝ) : (y : ℂ) ∈ strip := by
  simp [strip]

/-- real derivatives of `y ↦ Φ(y)` are the complex derivatives -/
theorem iteratedDeriv_Phi_ofReal (k : ℕ) :
    iteratedDeriv k (fun y : ℝ => Phi y) = fun y : ℝ => iteratedDeriv k Phi (y : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have hd : HasDerivAt (iteratedDeriv k Phi) (iteratedDeriv (k + 1) Phi (y : ℂ)) (y : ℂ) := by
      rw [iteratedDeriv_succ]
      exact ((analyticOnNhd_iteratedDeriv_Phi k) _ (ofReal_mem_strip y)).differentiableAt.hasDerivAt
    exact hd.comp_ofReal.deriv

theorem closedBall_subset_strip (y : ℝ) : closedBall (y : ℂ) (1 / 4) ⊆ strip := by
  intro z hz
  simp only [strip, mem_setOf_eq]
  rw [mem_closedBall, Complex.dist_eq] at hz
  have h := Complex.abs_im_le_norm (z - y)
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
  linarith

/-- Cauchy: `‖Φ^{(k)}(y)‖ ≤ k! 4^k` on the real line -/
theorem norm_iteratedDeriv_Phi_le (k : ℕ) (y : ℝ) :
    ‖iteratedDeriv k Phi (y : ℂ)‖ ≤ k.factorial * 4 ^ k := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := (y : ℂ)) (R := 1 / 4)
    (C := 1) k (by norm_num) (differentiableOn_Phi.diffContOnCl_ball (closedBall_subset_strip y))
    (fun z _ => norm_Phi_le_one z)
  calc ‖iteratedDeriv k Phi (y : ℂ)‖ ≤ k.factorial * 1 / (1 / 4) ^ k := h
    _ = k.factorial * 4 ^ k := by rw [one_div, inv_pow, div_inv_eq_mul, mul_one]

/-- on the real line `Φ` is the literal real weight -/
theorem Phi_ofReal (y : ℝ) : Phi y = ((Real.exp (-(Real.sqrt (1 + y ^ 2)) / 2) : ℝ) : ℂ) := by
  unfold Phi
  have hpos : (0 : ℝ) ≤ 1 + y ^ 2 := by positivity
  have hs : ((1 : ℂ) + (y : ℂ) ^ 2) ^ (1 / 2 : ℂ) = ((Real.sqrt (1 + y ^ 2) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpos]
    push_cast; ring_nf
  rw [hs, Complex.ofReal_exp]
  push_cast; ring_nf

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
