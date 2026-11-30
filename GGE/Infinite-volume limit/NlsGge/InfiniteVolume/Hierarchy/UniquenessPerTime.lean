import NlsGge.InfiniteVolume.Hierarchy.UniquenessChain
import NlsGge.InfiniteVolume.Hierarchy.UniquenessMeasurability
import NlsGge.InfiniteVolume.Hierarchy.UniquenessRegularize

/-!
# HI-01 per-time chain, part B (hard-chain, round 56): `|y'| ≤ λ_L z`



* `per_time_deriv_bound`: numeric combination of HI-14's derivative bound (with `L/S = H`), the HI-15
  interpolation inequality (as an implication `0 < b → b ≤ M → ...`, exactly its conclusion shape), the norm
  comparisons `c_j b² ≤ y ≤ C_L b²` (`b² =` HI-14's `lineSobolevNormSq j f`) and the logarithmic inputs:
  `|y'| ≤ C_L(1+C')[1 + √X/S((1+log X)^{2d} + H^{2d}) + L^{-1}e^{-(1−κ)H}](y + e^{−κH})`.
  The case `b = 0` (then `y = 0`) is handled separately, as in the source ("If `y_L = 0` ...").
* `sobolevBaseline_le_finiteNormSqrt`: `b ≤ M` holds automatically (the order-0 weight is `1`), so HI-15's
  side condition is discharged.
* `positiveEnergy_mono_radius`: `e^H_r ≤ e^H_{r'}` for `0 ≤ r ≤ r'` (radius reduction `r_H ≤ 1`).
* `log_M_le_affine`: from the weight-shift bound and `−log h ≤ k₂ + log X/(2d)`, `log Q ≤ k₃ + 2 log X`,
  `log M ≤ A(1 + log X)`.
* `rho_zpow_le`: for `h = r X^{−1/(2d)}`, `ρ = h/2`: `ρ^{−d} = 2^d r^{−d} √X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

open NlsGge.InfiniteVolume.Hierarchy

theorem per_time_deriv_bound (d : ℕ) {y yd N3 b M X CL cj S L H κ rho A C : ℝ}
    (hy : 0 ≤ y) (hylo : cj * b ^ 2 ≤ y) (hyhi : y ≤ CL * b ^ 2) (hb0 : 0 ≤ b)
    (hcj : 0 < cj) (hCL : 1 ≤ CL) (hS : 0 < S) (hL : 0 < L) (hLS : L / S = H)
    (hderiv : |yd| ≤ CL * y + CL / S * Real.sqrt y * Real.sqrt N3 + CL * L⁻¹ * Real.exp (-(L / S)))
    (hinterp : 0 < b → b ≤ M → Real.sqrt N3 ≤ C * rho ^ (-(d : ℤ)) * b * (1 + Real.log (M / b)) ^ (2 * d))
    (hbM : b ≤ M) (hC : 0 ≤ C) (hA : 0 ≤ A) (hrho : 0 < rho) (hX : 1 ≤ X)
    (hrhoX : rho ^ (-(d : ℤ)) ≤ A * Real.sqrt X)
    (hMX : Real.log M ≤ A * (1 + Real.log X)) (hCLX : Real.log CL ≤ A * (1 + Real.log X))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hH0 : 0 ≤ H) (hκH : 2 * (d : ℝ) ≤ κ * H) :
    |yd| ≤ CL * (1 + C * A / Real.sqrt cj * ((1 + 2 * A) ^ (2 * d) * 2 ^ (2 * d))) *
      (1 + Real.sqrt X / S * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) +
        L⁻¹ * Real.exp (-(1 - κ) * H)) * (y + Real.exp (-κ * H)) := by
  have hC' : 0 ≤ C * A / Real.sqrt cj * ((1 + 2 * A) ^ (2 * d) * 2 ^ (2 * d)) := by positivity
  have hderiv' : |yd| ≤ CL * y + CL / S * (Real.sqrt y * Real.sqrt N3) + CL * L⁻¹ * Real.exp (-H) := by
    rw [← hLS]; linarith [hderiv]
  have hcomp : Real.sqrt y * Real.sqrt N3 ≤ C * A / Real.sqrt cj * ((1 + 2 * A) ^ (2 * d) * 2 ^ (2 * d)) *
      y * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) + (max 0 (-Real.log y)) ^ (2 * d)) := by
    rcases hb0.eq_or_lt with hb | hb
    · -- `b = 0 ⇒ y = 0`
      have hy0 : y = 0 := by
        rw [← hb] at hyhi; simp at hyhi; linarith
      rw [hy0, Real.sqrt_zero, zero_mul]
      have : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
      simp
    · exact comparison_of_interpolation_bound d (hinterp hb hbM) hb hbM hC hA hrho hX hcj hylo hyhi hCL
        hrhoX hMX hCLX
  exact regularized_deriv_bound d hy hX (by linarith) hC' hS (inv_nonneg.mpr hL.le) hκ0 hκ1 hH0 hκH
    hderiv' hcomp

/-- `b ≤ M`: the order-zero term of the shifted factorial norm is the `L²` Sobolev square -/
theorem sobolevBaseline_le_finiteNormSqrt (j : ℕ) (aH rho : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hM : shiftedFactorialNormSq j aH rho f hf < ⊤) :
    sobolevBaseline j f ≤ finiteNormSqrt ⟨shiftedFactorialNormSq j aH rho f hf, hM⟩ := by
  rw [sobolevBaseline_eq_sqrt, finiteNormSqrt]
  apply Real.sqrt_le_sqrt
  have hcs : ∀ a, HasCompactSupport (iteratedDeriv a f) := by
    intro a
    induction a with
    | zero => simpa using hc
    | succ a ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hint : ∀ a, Integrable (fun x => ‖iteratedDeriv a f x‖ ^ 2) := fun a =>
    ((hf.continuous_iteratedDeriv a (by exact_mod_cast le_top)).norm.pow 2).integrable_of_hasCompactSupport
      ((hcs a).mono fun x hx h0 => hx (by simp [h0]))
  have hterm : ∀ a, ENNReal.ofReal (∫ x, ‖iteratedDeriv a f x‖ ^ 2) ≤
      factorialNormSq aH rho Set.univ (differentiatedField f hf a) := by
    intro a
    rw [factorialNormSq_eq, ofReal_integral_eq_lintegral_ofReal (hint a)
      (Filter.Eventually.of_forall fun x => by positivity)]
    refine le_trans ?_ (ENNReal.le_tsum 0)
    simp [NlsGge.InfiniteVolume.PositiveEnergy.weight, differentiatedField, SmoothField.ofContDiff]
  have hsum : ENNReal.ofReal (∑ a ∈ Finset.range (j + 1), ∫ x, ‖iteratedDeriv a f x‖ ^ 2) ≤
      shiftedFactorialNormSq j aH rho f hf := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => integral_nonneg fun x => by positivity]
    exact Finset.sum_le_sum fun a _ => hterm a
  exact (ENNReal.ofReal_le_iff_le_toReal hM.ne).mp hsum

/-- radius monotonicity of the positive energy -/
theorem positiveEnergy_mono_radius (c : ℕ → ℝ≥0) (aH : ℝ) {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r')
    (u : ℝ → ℂ) (x : ℝ) : positiveEnergy c aH r u x ≤ positiveEnergy c aH r' u x := by
  rw [positiveEnergy_eq, positiveEnergy_eq]
  refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
  have hρ := NlsGge.Hierarchy.Positive.density_nonneg k u x
  refine mul_le_mul_of_nonneg_right ?_ hρ
  unfold energyCoeff
  have hD : 0 < (k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH := by positivity
  have hc : (0 : ℝ) ≤ c k := (c k).2
  gcongr

/-- the logarithmic weight-shift input -/
theorem log_M_le_affine {M K h Q X k2 k3 : ℝ} (j d : ℕ) (hd : 1 ≤ d) (hX : 1 ≤ X)
    (hM : Real.log M ≤ (1 / 2) * Real.log K + j * (-Real.log h) + (1 / 2) * Real.log Q)
    (hh : -Real.log h ≤ k2 + Real.log X / (2 * d)) (hQ : Real.log Q ≤ k3 + 2 * Real.log X) :
    Real.log M ≤ (|Real.log K| + j * |k2| + |k3| + j + 1) * (1 + Real.log X) := by
  have hl : 0 ≤ Real.log X := Real.log_nonneg hX
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : Real.log X / (2 * d) ≤ Real.log X := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 : (1 / 2) * Real.log K ≤ |Real.log K| := by
    have := le_abs_self (Real.log K); have := abs_nonneg (Real.log K); linarith
  have e2 : j * (-Real.log h) ≤ j * |k2| + j * Real.log X := by
    have : -Real.log h ≤ |k2| + Real.log X := by linarith [le_abs_self k2]
    nlinarith
  have e3 : (1 / 2) * Real.log Q ≤ |k3| + Real.log X := by
    have := le_abs_self k3; have := abs_nonneg k3; linarith
  have hsum : 0 ≤ |Real.log K| + j * |k2| + |k3| + j + 1 := by positivity
  nlinarith [abs_nonneg (Real.log K), abs_nonneg k2, abs_nonneg k3, mul_nonneg hj (abs_nonneg k2),
    mul_nonneg hsum hl]

/-- `ρ^{−d} = 2^d r^{−d} √X` for `ρ = r X^{−1/(2d)}/2` -/
theorem rho_zpow_eq {r X : ℝ} (hr : 0 < r) (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    (r * X ^ (-(1 / (2 * (d : ℝ)))) / 2) ^ (-(d : ℤ)) = 2 ^ d * (r ^ d)⁻¹ * Real.sqrt X := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [zpow_neg, zpow_natCast, div_pow, mul_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX.le]
  have he : -(1 / (2 * (d : ℝ))) * (d : ℝ) = -(1 / 2) := by field_simp
  rw [he, Real.rpow_neg hX.le, Real.sqrt_eq_rpow]
  have hX12 : 0 < X ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hX _
  field_simp

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
