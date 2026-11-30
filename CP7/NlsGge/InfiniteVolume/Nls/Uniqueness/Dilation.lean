import NlsGge.InfiniteVolume.Nls.Classes

set_option autoImplicit false

/-!
# NS-01, the space-time-amplitude dilation


For `b > 0`, `ũ(t,y) = b u(b²t, by)`.  The chain rule shows `ũ` solves the cubic NLS
(`isSolution_dilate`); induction in the finite graded recurrence gives
`F_{j,m}(ũ;t,y) = b^{j+1} F_{j,m}(u;b²t,by)` (`gradedVector_scale`), hence
`e_{p,a,1}(ũ;t,y) = b² e_{p,a,b}(u;b²t,by)` (`energy_dilate`).
-/

noncomputable section
open scoped ContDiff ENNReal ComplexConjugate

namespace NlsGge.InfiniteVolume.Nls.Uniqueness

open NlsGge.Hierarchy.Positive

/-- `F_{j,m}(b f(b·); y) = b^{j+1} F_{j,m}(f; by)`, for every raw field `f`. -/
theorem gradedVector_scale (b : ℝ) (f : ℝ → ℂ) (j : ℕ) :
    ∀ (m : ℕ) (y : ℝ), gradedVector (fun y => (b : ℂ) * f (b * y)) j m y =
      (b : ℂ) ^ (j + 1) * gradedVector f j m (b * y) := by
  induction j with
  | zero =>
    intro m y
    simp only [gradedVector, Function.iterate_zero, id, oneBasedSeed, zero_add, pow_one]
    split_ifs
    · simp [map_mul, Complex.conj_ofReal]
    · simp
  | succ j ih =>
    have hfun : ∀ k, gradedVector (fun y => (b : ℂ) * f (b * y)) j k =
        fun y => (b : ℂ) ^ (j + 1) * gradedVector f j k (b * y) := fun k => funext (ih k)
    intro m y
    simp only [gradedVector, Function.iterate_succ_apply'] at hfun ⊢
    simp only [oneBasedOperator]
    split_ifs with hm
    · simp
    · rw [hfun m, hfun (m - 1), hfun (m + 1), deriv_const_mul_field,
        deriv_comp_mul_left b ((oneBasedOperator f)^[j] (oneBasedSeed f) m) y,
        Complex.real_smul]
      simp only [map_mul, Complex.conj_ofReal]
      ring

/-- `ρ_{2j}(b f(b·); y) = b^{2j+2} ρ_{2j}(f; by)`. -/
theorem density_scale (b : ℝ) (f : ℝ → ℂ) (j : ℕ) (y : ℝ) :
    density j (fun y => (b : ℂ) * f (b * y)) y = b ^ (2 * j + 2) * density j f (b * y) := by
  simp only [density, gradedComponent, gradedVector_scale b f j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
    mul_comm (j + 1) 2, pow_mul, sq_abs]
  ring

theorem density_nonneg (j : ℕ) (f : ℝ → ℂ) (y : ℝ) : 0 ≤ density j f y :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The dilated path `ũ(t,y) = b u(b²t, by)`. -/
def dilate (b : ℝ) (u : SmoothNlsPath) : SmoothNlsPath where
  toFun z := (b : ℂ) * u.toFun (b ^ 2 * z.1, b * z.2)
  contDiff := by
    have hL : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (b ^ 2 * z.1, b * z.2)) :=
      (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    exact contDiff_const.mul (u.contDiff.comp hL)

theorem dilate_apply (b : ℝ) (u : SmoothNlsPath) (t y : ℝ) :
    (dilate b u).toFun (t, y) = (b : ℂ) * u.toFun (b ^ 2 * t, b * y) := rfl

/-- `e_{p,a,1}(ũ;t,y) = b² e_{p,a,b}(u;b²t,by)`. -/
theorem energy_dilate (p a b : ℝ) (u : SmoothNlsPath) (t y : ℝ) :
    PositiveEnergy.energy p a 1 (evaluate t (dilate b u)) y =
      ENNReal.ofReal (b ^ 2) * PositiveEnergy.energy p a b (evaluate (b ^ 2 * t) u) (b * y) := by
  unfold PositiveEnergy.energy
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hd : density j (evaluate t (dilate b u)).toFun y =
      b ^ (2 * j + 2) * density j (evaluate (b ^ 2 * t) u).toFun (b * y) :=
    density_scale b (evaluate (b ^ 2 * t) u).toFun j y
  rw [hd]
  have hden : 0 < (j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast j.factorial_pos) p)
      (Real.rpow_pos_of_pos (by positivity) a)
  have hρ := density_nonneg j (evaluate (b ^ 2 * t) u).toFun (b * y)
  unfold PositiveEnergy.weight
  have h1 : 0 ≤ (1 : ℝ) ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) :=
    div_nonneg (by positivity) hden.le
  have h2 : 0 ≤ b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) :=
    div_nonneg (by rw [pow_mul]; positivity) hden.le
  calc _ = ENNReal.ofReal ((1 : ℝ) ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) *
        (b ^ (2 * j + 2) * density j (evaluate (b ^ 2 * t) u).toFun (b * y))) :=
        (ENNReal.ofReal_mul h1).symm
    _ = ENNReal.ofReal (b ^ 2 * (b ^ (2 * j) / ((j.factorial : ℝ) ^ p * ((j : ℝ) + 1) ^ a) *
        density j (evaluate (b ^ 2 * t) u).toFun (b * y))) := by
        congr 1
        rw [one_pow]
        field_simp
        ring
    _ = _ := by rw [ENNReal.ofReal_mul (sq_nonneg b), ENNReal.ofReal_mul h2]

/-- The chain rule: dilation preserves the cubic NLS. -/
theorem isSolution_dilate {b : ℝ} {u : SmoothNlsPath} (hu : IsSolution u) :
    IsSolution (dilate b u) := by
  intro t x
  have h := hu (b ^ 2 * t) (b * x)
  -- time derivative
  have ht : deriv (fun s => (dilate b u).toFun (s, x)) t =
      (b : ℂ) * ((b ^ 2 : ℝ) : ℂ) * deriv (fun s => u.toFun (s, b * x)) (b ^ 2 * t) := by
    simp only [dilate_apply]
    rw [deriv_const_mul_field]
    have := deriv_comp_mul_left (b ^ 2) (fun s => u.toFun (s, b * x)) t
    rw [this, Complex.real_smul]
    ring
  -- second space derivative
  set U : ℝ → ℂ := fun y => u.toFun (b ^ 2 * t, y) with hU
  have hd1 : deriv (fun y => (dilate b u).toFun (t, y)) =
      fun y => (b : ℂ) * ((b : ℂ) * deriv U (b * y)) := by
    funext y
    simp only [dilate_apply]
    rw [deriv_const_mul_field]
    have := deriv_comp_mul_left b U y
    simp only [hU] at this ⊢
    rw [this, Complex.real_smul]
  have hx : iteratedDeriv 2 (fun y => (dilate b u).toFun (t, y)) x =
      (b : ℂ) * (b : ℂ) * (b : ℂ) * iteratedDeriv 2 U (b * x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, iteratedDeriv_succ, iteratedDeriv_one]
    rw [deriv_const_mul_field, deriv_const_mul_field]
    have := deriv_comp_mul_left b (deriv U) x
    rw [this, Complex.real_smul]
    ring
  rw [ht, hx, dilate_apply]
  have e : Complex.I * ((b : ℂ) * ((b ^ 2 : ℝ) : ℂ) *
        deriv (fun s => u.toFun (s, b * x)) (b ^ 2 * t)) +
      (b : ℂ) * (b : ℂ) * (b : ℂ) * iteratedDeriv 2 U (b * x) -
      2 * ((b : ℂ) * u.toFun (b ^ 2 * t, b * x)) ^ 2 *
        star ((b : ℂ) * u.toFun (b ^ 2 * t, b * x)) =
      (b : ℂ) ^ 3 * (Complex.I * deriv (fun s => u.toFun (s, b * x)) (b ^ 2 * t) +
        iteratedDeriv 2 (fun y => u.toFun (b ^ 2 * t, y)) (b * x) -
        2 * u.toFun (b ^ 2 * t, b * x) ^ 2 * star (u.toFun (b ^ 2 * t, b * x))) := by
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, hU]
    push_cast
    ring
  rw [e, h, mul_zero]

end NlsGge.InfiniteVolume.Nls.Uniqueness
