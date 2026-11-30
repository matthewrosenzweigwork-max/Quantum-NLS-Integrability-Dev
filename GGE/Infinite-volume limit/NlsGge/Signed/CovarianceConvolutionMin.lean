import NlsGge.Signed.CovarianceConvolutionAux

/-!
# FP-16 helper, step (B): symmetric (min-index) form of the stretched-exponential bound

Helper file for `covariance_convolution_bound` (crosswalk `NlsGge/Signed/CovarianceConvolution.lean`).
Generic real analysis only. Builds on `NlsGge.Signed.CovarianceAux` (step (A)).

* `stretchQ_pos`: `q(t) > 0` for `0 ≤ t`, `0 < b`.
* `stretchQ_mul_le_min`: for `2 < p`, `0 < b`, `0 ≤ x`, `0 ≤ y`:
  `q(x) q(y) ≤ g(min x y) q(x+y)`.
* `stretchQ_div_le_min`: the division form `q(x) q(y) / q(x+y) ≤ g(min x y)`.
-/

noncomputable section

namespace NlsGge.Signed.CovarianceAux

/-- Positivity of the source profile on the nonnegative half-line. -/
theorem stretchQ_pos {p b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) : 0 < stretchQ p b t := by
  unfold stretchQ
  have h1 : 0 < 1 + b * t := by nlinarith [mul_nonneg hb.le ht]
  exact mul_pos (Real.rpow_pos_of_pos h1 _) (Real.exp_pos _)

/-- Min-index form of the product bound. -/
theorem stretchQ_mul_le_min {p b x y : ℝ} (hp : 2 < p) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stretchQ p b x * stretchQ p b y ≤ stretchG p b (min x y) * stretchQ p b (x + y) := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy]
    exact stretchQ_mul_le hp hb hx hxy
  · have h := stretchQ_mul_le hp hb hy hyx
    rw [add_comm y x] at h
    rw [min_eq_right hyx, mul_comm (stretchQ p b x) (stretchQ p b y)]
    exact h

/-- Division form: `q(x) q(y) / q(x+y) ≤ g(min x y)`. -/
theorem stretchQ_div_le_min {p b x y : ℝ} (hp : 2 < p) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    stretchQ p b x * stretchQ p b y / stretchQ p b (x + y) ≤ stretchG p b (min x y) := by
  have hpos : 0 < stretchQ p b (x + y) := stretchQ_pos hb (by linarith)
  rw [div_le_iff₀ hpos]
  exact stretchQ_mul_le_min hp hb hx hy

end NlsGge.Signed.CovarianceAux

end
