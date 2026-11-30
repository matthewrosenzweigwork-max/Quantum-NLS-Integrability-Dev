import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Auxiliary analytic lemmas for FP-16 (`covariance_convolution_bound`)

Helper file for the FP-16 proof (crosswalk `NlsGge/Signed/CovarianceConvolution.lean`).
Contains only generic real-analysis facts: no measure theory, no DEF-GAUSSIAN objects.

* `rpow_add_sub_le_of_le`: for `0 < ρ < 1` and `0 < x ≤ y`,
  `(y + x)^ρ - y^ρ ≤ (x + x)^ρ - x^ρ` (increments of the concave power decrease).
* `stretchQ`, `stretchG`: the source profile `q(x) = (1+bx)^α e^{-p(bx)^ρ}` and its comparison
  function `g(x) = (1+bx)^α e^{-δ(bx)^ρ}`, with `ρ = 2/p`, `α = (p-1)/p`, `δ = p(2-2^ρ)`.
* `stretchQ_mul_le`: for `2 < p`, `0 < b`, `0 ≤ x ≤ y`:
  `q(x) q(y) ≤ g(x) q(x+y)` (the product form of `q(x)q(y)/q(x+y) ≤ g(x)`).
-/

open Set

noncomputable section

namespace NlsGge.Signed.CovarianceAux

/-- Increments of the concave power `t ↦ t^ρ` decrease: for `0 < ρ < 1` and `0 < x ≤ y`,
`(y + x)^ρ - y^ρ ≤ (x + x)^ρ - x^ρ`. -/
theorem rpow_add_sub_le_of_le {ρ x y : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hx : 0 < x)
    (hxy : x ≤ y) :
    (y + x) ^ ρ - y ^ ρ ≤ (x + x) ^ ρ - x ^ ρ := by
  set f : ℝ → ℝ := fun t => (t + x) ^ ρ - t ^ ρ with hf
  have hderiv : ∀ t ∈ Ioi x,
      HasDerivAt f (1 * ρ * (t + x) ^ (ρ - 1) - ρ * t ^ (ρ - 1)) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans hx ht
    have h1 : HasDerivAt (fun s : ℝ => (s + x) ^ ρ) (1 * ρ * (t + x) ^ (ρ - 1)) t := by
      have hne : t + x ≠ 0 := (by linarith : (0:ℝ) < t + x).ne'
      have := ((hasDerivAt_id t).add_const x).rpow_const (p := ρ) (Or.inl hne)
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => s ^ ρ) (ρ * t ^ (ρ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    exact h1.sub h2
  have hanti : AntitoneOn f (Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x)
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx ht
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.sub
      · have hne : t + x ≠ 0 := (by linarith : (0:ℝ) < t + x).ne'
        exact (continuousAt_id.add continuousAt_const).rpow_const (Or.inl hne)
      · exact Real.continuousAt_rpow_const t ρ (Or.inl ht0.ne')
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := lt_trans hx ht
      rw [(hderiv t ht).deriv]
      have hle : (t + x) ^ (ρ - 1) ≤ t ^ (ρ - 1) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hle hρ0.le]
  exact hanti (le_refl x) (show y ∈ Ici x from hxy) hxy

/-- Source profile `q(x) = (1+bx)^α e^{-p(bx)^ρ}` with `ρ = 2/p`, `α = (p-1)/p`. -/
def stretchQ (p b x : ℝ) : ℝ :=
  (1 + b * x) ^ ((p - 1) / p) * Real.exp (-(p * (b * x) ^ (2 / p)))

/-- Comparison profile `g(x) = (1+bx)^α e^{-δ(bx)^ρ}` with `δ = p(2-2^ρ)`. -/
def stretchG (p b x : ℝ) : ℝ :=
  (1 + b * x) ^ ((p - 1) / p) * Real.exp (-((p * (2 - 2 ^ (2 / p))) * (b * x) ^ (2 / p)))

/-- Product form of `q(x)q(y)/q(x+y) ≤ g(x)` for `0 ≤ x ≤ y`. -/
theorem stretchQ_mul_le {p b x y : ℝ} (hp : 2 < p) (hb : 0 < b) (hx : 0 ≤ x) (hxy : x ≤ y) :
    stretchQ p b x * stretchQ p b y ≤ stretchG p b x * stretchQ p b (x + y) := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 < 2 / p := by positivity
  have hρ1 : 2 / p < 1 := by rw [div_lt_one hp0]; linarith
  have hα : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hX0 : 0 ≤ b * x := mul_nonneg hb.le hx
  have hXY0 : b * x ≤ b * y := mul_le_mul_of_nonneg_left hxy hb.le
  have hY0 : 0 ≤ b * y := le_trans hX0 hXY0
  have hsum : b * (x + y) = b * x + b * y := by ring
  unfold stretchQ stretchG
  rw [hsum]
  set X := b * x with hX
  set Y := b * y with hY
  -- the concavity estimate, for `0 ≤ X ≤ Y`
  have key : (X + Y) ^ (2 / p) - Y ^ (2 / p) ≤ (2 ^ (2 / p) - 1) * X ^ (2 / p) := by
    rcases eq_or_lt_of_le hX0 with h0 | hpos
    · rw [← h0]
      simp [Real.zero_rpow hρ0.ne']
    · have h := rpow_add_sub_le_of_le hρ0 hρ1 hpos hXY0
      rw [show X + X = 2 * X by ring, Real.mul_rpow (by norm_num) hX0] at h
      have hfac : (2 ^ (2 / p) - 1) * X ^ (2 / p) = 2 ^ (2 / p) * X ^ (2 / p) - X ^ (2 / p) := by
        ring
      rw [add_comm X Y, hfac]
      linarith
  have hA : (1 + Y) ^ ((p - 1) / p) ≤ (1 + (X + Y)) ^ ((p - 1) / p) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hα
  have hE : -(p * X ^ (2 / p)) + -(p * Y ^ (2 / p)) ≤
      -((p * (2 - 2 ^ (2 / p))) * X ^ (2 / p)) + -(p * (X + Y) ^ (2 / p)) := by
    have hdiff : 0 ≤ p * ((2 ^ (2 / p) - 1) * X ^ (2 / p) - ((X + Y) ^ (2 / p) - Y ^ (2 / p))) :=
      mul_nonneg hp0.le (by linarith)
    nlinarith [hdiff]
  have hexp := Real.exp_le_exp.2 hE
  have h1X : 0 ≤ 1 + X := by linarith
  have h1Y : 0 ≤ 1 + Y := by linarith
  calc (1 + X) ^ ((p - 1) / p) * Real.exp (-(p * X ^ (2 / p))) *
          ((1 + Y) ^ ((p - 1) / p) * Real.exp (-(p * Y ^ (2 / p))))
      = (1 + X) ^ ((p - 1) / p) *
          ((1 + Y) ^ ((p - 1) / p) * Real.exp (-(p * X ^ (2 / p)) + -(p * Y ^ (2 / p)))) := by
        rw [Real.exp_add]; ring
    _ ≤ (1 + X) ^ ((p - 1) / p) *
          ((1 + (X + Y)) ^ ((p - 1) / p) *
            Real.exp (-((p * (2 - 2 ^ (2 / p))) * X ^ (2 / p)) + -(p * (X + Y) ^ (2 / p)))) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h1X _)
        exact mul_le_mul hA hexp (Real.exp_nonneg _)
          (Real.rpow_nonneg (by linarith) _)
    _ = (1 + X) ^ ((p - 1) / p) * Real.exp (-((p * (2 - 2 ^ (2 / p))) * X ^ (2 / p))) *
          ((1 + (X + Y)) ^ ((p - 1) / p) * Real.exp (-(p * (X + Y) ^ (2 / p)))) := by
        rw [Real.exp_add]; ring

end NlsGge.Signed.CovarianceAux

end
