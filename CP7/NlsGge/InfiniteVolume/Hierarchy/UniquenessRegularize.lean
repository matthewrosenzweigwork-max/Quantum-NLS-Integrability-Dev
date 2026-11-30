import NlsGge.InfiniteVolume.Hierarchy.UniquenessGronwall

/-!
# HI-01 generic helper (hard-chain, round 49): the regularization `z_L = y_L + ε_L`


`|y'| ≤ C y + (C/S)√y N + C L^{-1} e^{-L/S}` (with `L/S = H`) and the HI-15/HI-14 comparison
`√y N ≤ C' y √X ((1+log X)^{2d} + log_+^{2d}(1/y))`, the regularized `z = y + e^{-κH}` (`κH ≥ 2d`,
`κ ≤ 1`) satisfies `|y'| ≤ λ z` with
`λ = C(1+C')[1 + √X/S((1+log X)^{2d} + H^{2d}) + L^{-1}e^{-(1−κ)H}]`.
Both inputs enter as explicit numerical hypotheses at one time; no HI-14/HI-15 statement is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric

theorem regularized_deriv_bound (d : ℕ) {y yd N X C C' S H κ Linv : ℝ}
    (hy : 0 ≤ y) (hX : 1 ≤ X) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hS : 0 < S) (hL : 0 ≤ Linv)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hH0 : 0 ≤ H) (hκH : 2 * (d : ℝ) ≤ κ * H)
    (hderiv : |yd| ≤ C * y + C / S * (Real.sqrt y * N) + C * Linv * Real.exp (-H))
    (hcomp : Real.sqrt y * N ≤
      C' * y * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) + (max 0 (-Real.log y)) ^ (2 * d))) :
    |yd| ≤ C * (1 + C') * (1 + Real.sqrt X / S * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) +
      Linv * Real.exp (-(1 - κ) * H)) * (y + Real.exp (-κ * H)) := by
  set ε := Real.exp (-κ * H) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  set z := y + ε with hz
  have hyz : y ≤ z := by linarith
  have hεz : ε ≤ z := by linarith
  have hl0 : 0 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  have hsX : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  -- `y log_+^{2d}(1/y) ≤ (κH)^{2d} z ≤ H^{2d} z`
  have hlog := mul_log_pow_le d hκH hy
  have hκH0 : 0 ≤ κ * H := le_trans (by positivity) hκH
  have hpow : (κ * H) ^ (2 * d) ≤ H ^ (2 * d) := by
    exact pow_le_pow_left₀ hκH0 (mul_le_of_le_one_left hH0 hκ1) _
  have hm : y * (max 0 (-Real.log y)) ^ (2 * d) ≤ H ^ (2 * d) * z := by
    calc y * (max 0 (-Real.log y)) ^ (2 * d) ≤ (κ * H) ^ (2 * d) * (y + Real.exp (-(κ * H))) := hlog
      _ ≤ H ^ (2 * d) * z := by
          rw [hz, hε, neg_mul]
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hA : Real.sqrt y * N ≤ C' * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) * z := by
    calc Real.sqrt y * N ≤ C' * y * Real.sqrt X *
          ((1 + Real.log X) ^ (2 * d) + (max 0 (-Real.log y)) ^ (2 * d)) := hcomp
      _ = C' * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) * y + y * (max 0 (-Real.log y)) ^ (2 * d)) := by
          ring
      _ ≤ C' * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) * z + H ^ (2 * d) * z) := by
          gcongr
      _ = _ := by ring
  have hE : Real.exp (-H) = Real.exp (-(1 - κ) * H) * ε := by
    rw [hε, ← Real.exp_add]; ring_nf
  have hEz : C * Linv * Real.exp (-H) ≤ C * Linv * Real.exp (-(1 - κ) * H) * z := by
    rw [hE, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hεz (by positivity)
  have hP : 0 ≤ (1 + Real.log X) ^ (2 * d) + H ^ (2 * d) := by positivity
  calc |yd| ≤ C * y + C / S * (Real.sqrt y * N) + C * Linv * Real.exp (-H) := hderiv
    _ ≤ C * z + C / S * (C' * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) * z) +
          C * Linv * Real.exp (-(1 - κ) * H) * z := by
        gcongr
    _ ≤ C * (1 + C') * (1 + Real.sqrt X / S * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) +
          Linv * Real.exp (-(1 - κ) * H)) * z := by
        have hz0 : 0 ≤ z := by linarith
        have h1 : 0 ≤ Real.sqrt X / S * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) := by positivity
        have h2 : 0 ≤ Linv * Real.exp (-(1 - κ) * H) := by positivity
        have e : C / S * (C' * Real.sqrt X * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d)) * z) =
            C * C' * (Real.sqrt X / S * ((1 + Real.log X) ^ (2 * d) + H ^ (2 * d))) * z := by
          field_simp
        rw [e]
        nlinarith [mul_nonneg hC hC', mul_nonneg (mul_nonneg hC hC') hz0, mul_nonneg hC hz0,
          mul_nonneg (mul_nonneg (mul_nonneg hC hC') h1) hz0, mul_nonneg (mul_nonneg (mul_nonneg hC hC') h2) hz0]

end NlsGge.InfiniteVolume.Hierarchy.UniquenessGeneric
