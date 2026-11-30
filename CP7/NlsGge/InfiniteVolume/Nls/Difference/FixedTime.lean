import NlsGge.InfiniteVolume.Nls.Classes
import NlsGge.InfiniteVolume.Nls.Difference.TimeDerivative
import NlsGge.InfiniteVolume.Nls.Difference.Spatial
import NlsGge.InfiniteVolume.Nls.Difference.NormBounds
import NlsGge.InfiniteVolume.Nls.Localization
import NlsGge.InfiniteVolume.Nls.Interpolation
import NlsGge.InfiniteVolume.Nls.LocalNormsLog
import NlsGge.InfiniteVolume.Nls.Amplitude

set_option autoImplicit false

/-!
# NS-19, part D: the localized difference inequality at one time with finite window energy

Source: `proof:NS-19`.  The derivative of `y_R` is computed by differentiating under the
integral (`TimeDerivative`), the NLS equation is substituted, the flux identity and pointwise
bounds (`Spatial`) give the three source terms, which are then estimated by the cutoff
properties (NS-16), the energy densities `ρ₀, ρ₂`, the amplitude bound (NS-18), and the
logarithmic chain NS-10 → NS-16 → NS-17.
-/

namespace NlsGge.InfiniteVolume.Nls.Difference

open MeasureTheory Set Complex NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy
open NlsGge.InfiniteVolume.Nls
open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace

theorem smooth_one {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f :=
  hf.of_le (by exact_mod_cast le_top)

/-- The NLS equation solved for the time derivative. -/
theorem solution_deriv_time {u : SmoothNlsPath} (hu : IsSolution u) (t x : ℝ) :
    deriv (fun s => u.toFun (s, x)) t =
      I * deriv (deriv (fun y => u.toFun (t, y))) x -
        2 * I * (u.toFun (t, x) ^ 2 * conj (u.toFun (t, x))) := by
  have h := hu t x
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  have hstar : star (u.toFun (t, x)) = conj (u.toFun (t, x)) := rfl
  rw [hstar] at h
  linear_combination (-I) * h + (deriv (fun s => u.toFun (s, x)) t) * Complex.I_sq

/-- The differentiated integrand after substituting the equation for both solutions. -/
theorem integrand_eq {u v : SmoothNlsPath} (hu : IsSolution u) (hv : IsSolution v)
    (η : ℝ → ℝ) (t x : ℝ) :
    2 * ⟪((η x : ℝ) : ℂ) * (u.toFun (t, x) - v.toFun (t, x)),
        ((η x : ℝ) : ℂ) * deriv (fun s => u.toFun (s, x) - v.toFun (s, x)) t⟫_ℝ =
      2 * (η x) ^ 2 *
        ((I * (deriv (deriv (fun y => u.toFun (t, y))) x -
            deriv (deriv (fun y => v.toFun (t, y))) x) -
          2 * I * (u.toFun (t, x) ^ 2 * conj (u.toFun (t, x)) -
            v.toFun (t, x) ^ 2 * conj (v.toFun (t, x)))) *
          conj (u.toFun (t, x) - v.toFun (t, x))).re := by
  have hdu : DifferentiableAt ℝ (fun s => u.toFun (s, x)) t :=
    (hasDerivAt_time (smooth_one u.contDiff) t x).differentiableAt
  have hdv : DifferentiableAt ℝ (fun s => v.toFun (s, x)) t :=
    (hasDerivAt_time (smooth_one v.contDiff) t x).differentiableAt
  rw [deriv_fun_sub hdu hdv, solution_deriv_time hu, solution_deriv_time hv, Complex.inner]
  have e : ∀ A W : ℂ, ((η x : ℂ) * A) * conj ((η x : ℂ) * W) =
      ((η x ^ 2 : ℝ) : ℂ) * (A * conj W) := fun A W => by
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  rw [e, re_ofReal_mul]
  ring_nf

theorem ofReal_sq_le_energy (p a : ℝ) (V : SmoothLocal) (x : ℝ) :
    ENNReal.ofReal (‖V.toFun x‖ ^ 2) ≤
      ENNReal.ofReal (1 / RiccatiInverse.wR p a 1 0) * energy p a 1 V x := by
  have := ofReal_density_le_energy (p := p) (a := a) one_pos 0 V x
  rwa [NlsGge.Hierarchy.Positive.density_zero] at this

theorem ofReal_deriv_sq_le_energy (p a : ℝ) (V : SmoothLocal) (x : ℝ) :
    ENNReal.ofReal (‖deriv V.toFun x‖ ^ 2) ≤
      ENNReal.ofReal (1 / RiccatiInverse.wR p a 1 1) * energy p a 1 V x := by
  have := ofReal_density_le_energy (p := p) (a := a) one_pos 1 V x
  rw [NlsGge.Hierarchy.Positive.density_one] at this
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) this
  have : 0 ≤ ‖V.toFun x‖ ^ 4 := by positivity
  linarith

theorem le_exp_max_log {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.exp (max 0 (Real.log x)) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log h).symm
      _ ≤ Real.exp (max 0 (Real.log x)) := Real.exp_le_exp.mpr (le_max_right _ _)

/-- A nonnegative continuous function dominated by `c` times an extended density on a compact
interval has integral at most `c` times the real value of the finite window integral. -/
theorem setIntegral_le_window {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) {c : ℝ}
    (hc0 : 0 ≤ c) {D : ℝ → ℝ≥0∞} {lo hi : ℝ}
    (hD : ∀ x ∈ Icc lo hi, ENNReal.ofReal (h x) ≤ ENNReal.ofReal c * D x)
    (hfin : (∫⁻ x in Icc lo hi, D x) < ⊤) :
    ∫ x in Icc lo hi, h x ≤ c * (∫⁻ x in Icc lo hi, D x).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0)
    hc.aestronglyMeasurable]
  have hle : ∫⁻ x in Icc lo hi, ENNReal.ofReal (h x) ≤
      ∫⁻ x in Icc lo hi, ENNReal.ofReal c * D x :=
    lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall hD))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
  have hne : ENNReal.ofReal c * ∫⁻ x in Icc lo hi, D x ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  calc (∫⁻ x in Icc lo hi, ENNReal.ofReal (h x)).toReal
      ≤ (ENNReal.ofReal c * ∫⁻ x in Icc lo hi, D x).toReal := ENNReal.toReal_mono hne hle
    _ = c * (∫⁻ x in Icc lo hi, D x).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0]

/-- The cutoff on the scale `R²` vanishes outside `[-2R², 2R²]`. -/
theorem scaledCutoff_vanish {χ : ℝ → ℝ} (hχs : ∀ x, x ∉ Icc (-2 : ℝ) 2 → χ x = 0) {R : ℝ}
    (hR : 0 < R) (x : ℝ) (hx : x ∉ Icc (-(2 * R ^ 2)) (2 * R ^ 2)) : scaledCutoff χ R x = 0 := by
  apply hχs
  intro hmem
  apply hx
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := hmem
  constructor
  · have := (le_div_iff₀ hR2).mp h1; linarith
  · have := (div_le_iff₀ hR2).mp h2; linarith

/-- Differentiation under the integral, substitution of the equation, and the flux bound. -/
theorem deriv_flux_bound {u v : SmoothNlsPath} (hu : IsSolution u) (hv : IsSolution v)
    {a χ : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hχ : ContDiff ℝ ∞ χ) (hapos : ∀ x, 0 < a x)
    (hχ1 : ∀ x, |χ x| ≤ 1) {K : ℝ} (hχK : ∀ x, x ∉ Icc (-K) K → χ x = 0) (t : ℝ) :
    |deriv (fun s => ∫ x, ‖((a x * χ x : ℝ) : ℂ) * (u.toFun (s, x) - v.toFun (s, x))‖ ^ 2) t| ≤
      (∫ x, 4 * |deriv a x / a x| * ‖((a x * χ x : ℝ) : ℂ) * (u.toFun (t, x) - v.toFun (t, x))‖ *
          ‖deriv (fun y => ((a y * χ y : ℝ) : ℂ) * (u.toFun (t, y) - v.toFun (t, y))) x‖) +
        (∫ x, 4 * a x ^ 2 * |deriv χ x| * ‖u.toFun (t, x) - v.toFun (t, x)‖ *
          ‖deriv (fun y => u.toFun (t, y)) x - deriv (fun y => v.toFun (t, y)) x‖) +
        ∫ x, 4 * (a x * χ x) ^ 2 * ‖u.toFun (t, x)‖ * ‖v.toFun (t, x)‖ *
          ‖u.toFun (t, x) - v.toFun (t, x)‖ ^ 2 := by
  have hηc : Continuous (fun x => a x * χ x) := ha.continuous.mul hχ.continuous
  have hηv : ∀ x, x ∉ Icc (-K) K → a x * χ x = 0 := fun x hx => by simp [hχK x hx]
  obtain ⟨-, hder⟩ := weighted_sq_integral_C1 (smooth_one (u.contDiff.sub v.contDiff)) hηc hηv
  have hU : ContDiff ℝ ∞ (fun y => u.toFun (t, y)) :=
    u.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hV : ContDiff ℝ ∞ (fun y => v.toFun (t, y)) :=
    v.contDiff.comp (contDiff_const.prodMk contDiff_id)
  refine le_trans (le_of_eq ?_) (spatial_flux_bound hU hV ha hχ hapos hχ1 hχK)
  have hd := (hder t).deriv
  beta_reduce at hd ⊢
  rw [hd]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    integrand_eq hu hv (fun x => a x * χ x) t x)

end NlsGge.InfiniteVolume.Nls.Difference
