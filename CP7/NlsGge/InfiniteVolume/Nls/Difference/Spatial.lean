import Mathlib

set_option autoImplicit false

/-!
# NS-19, part C(b): the spatial flux identity and the pointwise flux bound

Source: `proof:NS-19`.  With `w = u - v`, `w_t = i w_xx - 2i((|u|²+|v|²)w + u v w̄)`.
Integrating the second derivative once by parts (compact support of the cutoff, so the
boundary term is the integral of an exact derivative and vanishes), the terms
`-i∫η²|w_x|²` and `-2i∫η²(|u|²+|v|²)|w|²` have zero real part.  In the part of
`η' = a'χ + aχ'` containing `a'`, `η w_x = f_x - η' w` with `f = η w`, and the correction is real.
This file proves, at one fixed time, the resulting bound of the integrated time derivative by
the three source terms (`a'/a`-flux, `χ'`-flux, retained conjugate cubic term).
-/

namespace NlsGge.InfiniteVolume.Nls.Difference

open MeasureTheory Set Complex
open scoped ContDiff ComplexConjugate

theorem integrable_of_vanish {K : ℝ} {φ : ℝ → ℝ} (hc : Continuous φ)
    (hv : ∀ x, x ∉ Icc (-K) K → φ x = 0) : Integrable φ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hv)

theorem deriv_eq_zero_of_vanish {K : ℝ} {φ : ℝ → ℝ} (hv : ∀ x, x ∉ Icc (-K) K → φ x = 0)
    {x : ℝ} (hx : x ∉ Icc (-K) K) : deriv φ x = 0 := by
  have hopen : IsOpen (Icc (-K) K)ᶜ := isClosed_Icc.isOpen_compl
  have hev : φ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hx] with y hy using hv y hy
  rw [hev.deriv_eq]; simp

theorem hasDerivAt_re {h : ℝ → ℂ} {h' : ℂ} {x : ℝ} (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y => (h y).re) h'.re x := by
  exact reCLM.hasFDerivAt.comp_hasDerivAt x hh

theorem re_I_mul_ofReal (r : ℝ) : (I * (r : ℂ)).re = 0 := by simp

/-- The conjugate cubic difference: only `u v w̄²` survives in `Re(i N w̄)`. -/
theorem re_I_cubic (U V : ℂ) :
    (I * (U ^ 2 * conj U - V ^ 2 * conj V) * conj (U - V)).re =
      (I * (U * V * conj (U - V) ^ 2)).re := by
  have hU : U * conj U = ((normSq U : ℝ) : ℂ) := mul_conj U
  have hV : V * conj V = ((normSq V : ℝ) : ℂ) := mul_conj V
  have hW : (U - V) * conj (U - V) = ((normSq (U - V) : ℝ) : ℂ) := mul_conj (U - V)
  have key : I * (U ^ 2 * conj U - V ^ 2 * conj V) * conj (U - V) =
      I * (((normSq U + normSq V) * normSq (U - V) : ℝ) : ℂ) +
        I * (U * V * conj (U - V) ^ 2) := by
    push_cast
    rw [← hU, ← hV, ← hW]
    simp only [map_sub]
    ring
  rw [key, add_re, re_I_mul_ofReal, zero_add]

theorem abs_re_I_cubic_le (U V : ℂ) :
    |(I * (U ^ 2 * conj U - V ^ 2 * conj V) * conj (U - V)).re| ≤
      ‖U‖ * ‖V‖ * ‖U - V‖ ^ 2 := by
  rw [re_I_cubic]
  refine (abs_re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_I]
  ring

/-- Fixed-time flux bound.  `a > 0` is the envelope, `χ` the cutoff with `|χ| ≤ 1` vanishing
outside `[-K,K]`, `η = aχ`, `w = U - V`, `f = η w`. -/
theorem spatial_flux_bound {U V : ℝ → ℂ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    {a χ : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hχ : ContDiff ℝ ∞ χ) (hapos : ∀ x, 0 < a x)
    (hχ1 : ∀ x, |χ x| ≤ 1) {K : ℝ} (hχK : ∀ x, x ∉ Icc (-K) K → χ x = 0) :
    |∫ x, 2 * (a x * χ x) ^ 2 *
        ((I * (deriv (deriv U) x - deriv (deriv V) x) -
          2 * I * (U x ^ 2 * conj (U x) - V x ^ 2 * conj (V x))) * conj (U x - V x)).re| ≤
      (∫ x, 4 * |deriv a x / a x| * ‖((a x * χ x : ℝ) : ℂ) * (U x - V x)‖ *
          ‖deriv (fun y => ((a y * χ y : ℝ) : ℂ) * (U y - V y)) x‖) +
        (∫ x, 4 * a x ^ 2 * |deriv χ x| * ‖U x - V x‖ * ‖deriv U x - deriv V x‖) +
        ∫ x, 4 * (a x * χ x) ^ 2 * ‖U x‖ * ‖V x‖ * ‖U x - V x‖ ^ 2 := by
  -- basic smoothness facts
  have hdU : ContDiff ℝ ∞ (deriv U) := hU.deriv'
  have hdV : ContDiff ℝ ∞ (deriv V) := hV.deriv'
  have hda : ContDiff ℝ ∞ (deriv a) := ha.deriv'
  have hdχ : ContDiff ℝ ∞ (deriv χ) := hχ.deriv'
  have hUd : ∀ x, HasDerivAt U (deriv U x) x := fun x =>
    ((hU.differentiable (by simp)) x).hasDerivAt
  have hVd : ∀ x, HasDerivAt V (deriv V x) x := fun x =>
    ((hV.differentiable (by simp)) x).hasDerivAt
  have hU2 : ∀ x, HasDerivAt (deriv U) (deriv (deriv U) x) x := fun x =>
    ((hdU.differentiable (by simp)) x).hasDerivAt
  have hV2 : ∀ x, HasDerivAt (deriv V) (deriv (deriv V) x) x := fun x =>
    ((hdV.differentiable (by simp)) x).hasDerivAt
  have had : ∀ x, HasDerivAt a (deriv a x) x := fun x =>
    ((ha.differentiable (by simp)) x).hasDerivAt
  have hχd : ∀ x, HasDerivAt χ (deriv χ x) x := fun x =>
    ((hχ.differentiable (by simp)) x).hasDerivAt
  have hdχK : ∀ x, x ∉ Icc (-K) K → deriv χ x = 0 := fun x hx => deriv_eq_zero_of_vanish hχK hx
  -- notation
  set w : ℝ → ℂ := fun x => U x - V x with hw
  set w' : ℝ → ℂ := fun x => deriv U x - deriv V x with hw'
  set w'' : ℝ → ℂ := fun x => deriv (deriv U) x - deriv (deriv V) x with hw''
  set η : ℝ → ℝ := fun x => a x * χ x with hη
  set η' : ℝ → ℝ := fun x => deriv a x * χ x + a x * deriv χ x with hη'
  have hwd : ∀ x, HasDerivAt w (w' x) x := fun x => (hUd x).sub (hVd x)
  have hw'd : ∀ x, HasDerivAt w' (w'' x) x := fun x => (hU2 x).sub (hV2 x)
  have hηd : ∀ x, HasDerivAt η (η' x) x := fun x => (had x).mul (hχd x)
  have hwc : Continuous w := hU.continuous.sub hV.continuous
  have hw'c : Continuous w' := hdU.continuous.sub hdV.continuous
  have hddU : ContDiff ℝ ∞ (deriv (deriv U)) := hdU.deriv'
  have hddV : ContDiff ℝ ∞ (deriv (deriv V)) := hdV.deriv'
  have hw''c : Continuous w'' := hddU.continuous.sub hddV.continuous
  have hηc : Continuous η := ha.continuous.mul hχ.continuous
  have hη'c : Continuous η' := (hda.continuous.mul hχ.continuous).add
    (ha.continuous.mul hdχ.continuous)
  have hηK : ∀ x, x ∉ Icc (-K) K → η x = 0 := fun x hx => by simp [hη, hχK x hx]
  have hη'K : ∀ x, x ∉ Icc (-K) K → η' x = 0 := fun x hx => by
    simp [hη', hχK x hx, hdχK x hx]
  -- the real flux density `g = Re(i w' w̄)` and its derivative
  set g : ℝ → ℝ := fun x => (I * w' x * conj (w x)).re with hg
  have hgd : ∀ x, HasDerivAt g ((I * w'' x * conj (w x)).re) x := by
    intro x
    have h1 : HasDerivAt (fun y => I * w' y * conj (w y))
        (I * w'' x * conj (w x) + I * w' x * conj (w' x)) x := by
      have hc : HasDerivAt (fun y => conj (w y)) (conj (w' x)) x := (hwd x).star
      have := ((hw'd x).const_mul I).mul hc
      convert this using 1
    have h2 := hasDerivAt_re h1
    have h0 : (I * w' x * conj (w' x)).re = 0 := by
      rw [mul_assoc, mul_conj]; exact re_I_mul_ofReal _
    rw [add_re, h0, add_zero] at h2
    exact h2
  have hgc : Continuous g := by
    simp only [hg]
    exact Complex.continuous_re.comp
      ((continuous_const.mul hw'c).mul (Complex.continuous_conj.comp hwc))
  -- `H = 2 η² g` is an exact derivative with compact support
  set H : ℝ → ℝ := fun x => 2 * η x ^ 2 * g x with hH
  set H' : ℝ → ℝ := fun x => 2 * (2 * η x * η' x) * g x +
      2 * η x ^ 2 * (I * w'' x * conj (w x)).re with hH'
  have hHd : ∀ x, HasDerivAt H (H' x) x := by
    intro x
    have := (((hηd x).pow 2).const_mul 2).mul (hgd x)
    convert this using 1
    simp only [hH', Pi.pow_apply]
    push_cast
    ring
  have hHint : Integrable H := integrable_of_vanish (K := K)
    (continuous_const.mul (hηc.pow 2) |>.mul hgc) (fun x hx => by simp [hH, hηK x hx])
  have hH'c : Continuous H' := by
    simp only [hH']
    exact ((continuous_const.mul (continuous_const.mul hηc |>.mul hη'c)).mul hgc).add
      ((continuous_const.mul (hηc.pow 2)).mul (Complex.continuous_re.comp
        ((continuous_const.mul hw''c).mul (Complex.continuous_conj.comp hwc))))
  have hH'int : Integrable H' := integrable_of_vanish (K := K) hH'c
    (fun x hx => by simp [hH', hηK x hx])
  have hH'zero : ∫ x, H' x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hHd hH'int hHint
  -- the remainder `B`
  set N : ℝ → ℂ := fun x => U x ^ 2 * conj (U x) - V x ^ 2 * conj (V x) with hN
  have hNc : Continuous N := by
    simp only [hN]
    exact ((hU.continuous.pow 2).mul (Complex.continuous_conj.comp hU.continuous)).sub
      ((hV.continuous.pow 2).mul (Complex.continuous_conj.comp hV.continuous))
  set B : ℝ → ℝ := fun x => -(4 * η x * η' x * g x) +
      2 * η x ^ 2 * (-2 * (I * N x * conj (w x)).re) with hB
  have hBc : Continuous B := by
    simp only [hB]
    exact (((continuous_const.mul hηc).mul hη'c).mul hgc).neg.add
      ((continuous_const.mul (hηc.pow 2)).mul (continuous_const.mul
        (Complex.continuous_re.comp ((continuous_const.mul hNc).mul
          (Complex.continuous_conj.comp hwc)))))
  have hBint : Integrable B := integrable_of_vanish (K := K) hBc
    (fun x hx => by simp [hB, hηK x hx])
  have hsplit : ∀ x, 2 * (a x * χ x) ^ 2 *
        ((I * (deriv (deriv U) x - deriv (deriv V) x) -
          2 * I * (U x ^ 2 * conj (U x) - V x ^ 2 * conj (V x))) * conj (U x - V x)).re =
      H' x + B x := by
    intro x
    have e1 : ((I * w'' x - 2 * I * N x) * conj (w x)).re =
        (I * w'' x * conj (w x)).re + (-2 * (I * N x * conj (w x)).re) := by
      have : (I * w'' x - 2 * I * N x) * conj (w x) =
          I * w'' x * conj (w x) + (-2 : ℝ) * (I * N x * conj (w x)) := by push_cast; ring
      rw [this, add_re, re_ofReal_mul]
    change 2 * η x ^ 2 * ((I * w'' x - 2 * I * N x) * conj (w x)).re = H' x + B x
    rw [e1]
    simp only [hH', hB]
    ring
  have hint_eq : ∫ x, 2 * (a x * χ x) ^ 2 *
        ((I * (deriv (deriv U) x - deriv (deriv V) x) -
          2 * I * (U x ^ 2 * conj (U x) - V x ^ 2 * conj (V x))) * conj (U x - V x)).re =
      ∫ x, B x := by
    simp_rw [hsplit]
    rw [integral_add hH'int hBint, hH'zero, zero_add]
  rw [hint_eq]
  -- pointwise bound on `B`
  set f : ℝ → ℂ := fun y => ((a y * χ y : ℝ) : ℂ) * (U y - V y) with hf
  have hfd : ∀ x, HasDerivAt f ((η' x : ℂ) * w x + (η x : ℂ) * w' x) x := by
    intro x
    have hηC : HasDerivAt (fun y => ((η y : ℝ) : ℂ)) ((η' x : ℝ) : ℂ) x := (hηd x).ofReal_comp
    exact hηC.mul (hwd x)
  set T1 : ℝ → ℝ := fun x => 4 * |deriv a x / a x| * ‖f x‖ * ‖deriv f x‖ with hT1
  set T2 : ℝ → ℝ := fun x => 4 * a x ^ 2 * |deriv χ x| * ‖U x - V x‖ * ‖deriv U x - deriv V x‖
    with hT2
  set T3 : ℝ → ℝ := fun x => 4 * (a x * χ x) ^ 2 * ‖U x‖ * ‖V x‖ * ‖U x - V x‖ ^ 2 with hT3
  have hfdc : Continuous (deriv f) := by
    have : deriv f = fun x => (η' x : ℂ) * w x + (η x : ℂ) * w' x := funext fun x => (hfd x).deriv
    rw [this]
    exact ((Complex.continuous_ofReal.comp hη'c).mul hwc).add
      ((Complex.continuous_ofReal.comp hηc).mul hw'c)
  have hT1i : Integrable T1 := by
    refine integrable_of_vanish (K := K) ?_ (fun x hx => ?_)
    · exact ((continuous_const.mul ((hda.continuous.div ha.continuous
        (fun x => (hapos x).ne')).abs)).mul ((Complex.continuous_ofReal.comp hηc).mul hwc).norm).mul
        hfdc.norm
    · simp [hT1, hf, hχK x hx]
  have hT2i : Integrable T2 := by
    refine integrable_of_vanish (K := K) ?_ (fun x hx => ?_)
    · exact (((continuous_const.mul (ha.continuous.pow 2)).mul hdχ.continuous.abs).mul
        hwc.norm).mul hw'c.norm
    · simp [hT2, hdχK x hx]
  have hT3i : Integrable T3 := by
    refine integrable_of_vanish (K := K) ?_ (fun x hx => ?_)
    · exact (((continuous_const.mul (hηc.pow 2)).mul hU.continuous.norm).mul
        hV.continuous.norm).mul (hwc.norm.pow 2)
    · simp [hT3, hχK x hx]
  have hpt : ∀ x, ‖B x‖ ≤ T1 x + T2 x + T3 x := by
    intro x
    have hax := hapos x
    -- `η² g = Re(i f' f̄)`
    have hfg : η x ^ 2 * g x = (I * deriv f x * conj (f x)).re := by
      rw [(hfd x).deriv]
      have : I * ((η' x : ℂ) * w x + (η x : ℂ) * w' x) * conj (f x) =
          I * ((η x * η' x * normSq (w x) : ℝ) : ℂ) + ((η x ^ 2 : ℝ) : ℂ) * (I * w' x * conj (w x)) := by
        simp only [hf, hη, hw, map_mul, Complex.conj_ofReal]
        push_cast
        rw [← mul_conj]
        ring
      rw [this, add_re, re_I_mul_ofReal, zero_add, re_ofReal_mul]
    have hgle : |g x| ≤ ‖w x‖ * ‖w' x‖ := by
      refine (abs_re_le_norm _).trans (le_of_eq ?_)
      simp [norm_mul, Complex.norm_conj]; ring
    have hT1x : |4 * (deriv a x * χ x ^ 2 * a x) * g x| ≤ T1 x := by
      have e : 4 * (deriv a x * χ x ^ 2 * a x) * g x = 4 * (deriv a x / a x) * (η x ^ 2 * g x) := by
        simp only [hη]; field_simp
      rw [e, hfg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      have h1 : |(I * deriv f x * conj (f x)).re| ≤ ‖f x‖ * ‖deriv f x‖ := by
        refine (abs_re_le_norm _).trans (le_of_eq ?_)
        simp [norm_mul, Complex.norm_conj]; ring
      calc 4 * |deriv a x / a x| * |(I * deriv f x * conj (f x)).re|
          ≤ 4 * |deriv a x / a x| * (‖f x‖ * ‖deriv f x‖) := by gcongr
        _ = T1 x := by simp only [hT1]; ring
    have hT2x : |4 * (a x ^ 2 * χ x * deriv χ x) * g x| ≤ T2 x := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
        abs_of_nonneg (sq_nonneg _)]
      calc 4 * (a x ^ 2 * |χ x| * |deriv χ x|) * |g x|
          ≤ 4 * (a x ^ 2 * 1 * |deriv χ x|) * (‖w x‖ * ‖w' x‖) := by
            gcongr
            · exact hχ1 x
        _ = T2 x := by simp only [hT2]; ring
    have hT3x : |2 * η x ^ 2 * (-2 * (I * N x * conj (w x)).re)| ≤ T3 x := by
      have hc := abs_re_I_cubic_le (U x) (V x)
      have e : 2 * η x ^ 2 * (-2 * (I * N x * conj (w x)).re) =
          -(4 * η x ^ 2 * (I * (U x ^ 2 * conj (U x) - V x ^ 2 * conj (V x)) *
            conj (U x - V x)).re) := by
        simp only [hN, hw]; ring_nf
      rw [e, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
        abs_of_nonneg (sq_nonneg _)]
      calc 4 * η x ^ 2 * |(I * (U x ^ 2 * conj (U x) - V x ^ 2 * conj (V x)) *
            conj (U x - V x)).re| ≤ 4 * η x ^ 2 * (‖U x‖ * ‖V x‖ * ‖U x - V x‖ ^ 2) := by gcongr
        _ = T3 x := by simp only [hT3, hη]; ring
    have eB : B x = -(4 * (deriv a x * χ x ^ 2 * a x) * g x) +
        -(4 * (a x ^ 2 * χ x * deriv χ x) * g x) +
        2 * η x ^ 2 * (-2 * (I * N x * conj (w x)).re) := by
      simp only [hB, hη, hη']; ring
    rw [Real.norm_eq_abs, eB]
    calc _ ≤ |-(4 * (deriv a x * χ x ^ 2 * a x) * g x)| +
          |-(4 * (a x ^ 2 * χ x * deriv χ x) * g x)| +
          |2 * η x ^ 2 * (-2 * (I * N x * conj (w x)).re)| := abs_add_three _ _ _
      _ ≤ T1 x + T2 x + T3 x := by
        rw [abs_neg, abs_neg]
        exact add_le_add_three hT1x hT2x hT3x
  calc |∫ x, B x| = ‖∫ x, B x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖B x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (T1 x + T2 x + T3 x) :=
        integral_mono hBint.norm ((hT1i.add hT2i).add hT3i) hpt
    _ = (∫ x, T1 x) + (∫ x, T2 x) + ∫ x, T3 x := by
        have h12 := integral_add (hT1i.add hT2i) hT3i
        simp only [Pi.add_apply] at h12
        rw [h12, integral_add hT1i hT2i]

end NlsGge.InfiniteVolume.Nls.Difference
