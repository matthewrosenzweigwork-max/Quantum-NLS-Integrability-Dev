import NlsGge.Signed.SymbolEstimates
import NlsGge.Signed.CovarianceConvolutionMin

/-!
# FP-16 helper, steps (E1)-(E2): series upper bound and weight comparison

Helper file for `covariance_convolution_bound` (crosswalk `NlsGge/Signed/CovarianceConvolution.lean`).
Depends only on the admitted `SymbolDefinitions` / `SymbolEstimates` and the generic profile
`stretchQ` of `CovarianceConvolutionAux`.

* `evenSeries_le_mul_factorialSymbol` (E1): `|c_j| ≤ B ω_j` implies `∑ c_j r^{2j} ≤ B F(r)`.
* `factorialSymbol_bounds` (E2a): `c q(|r|)^{-1} ≤ F(r) ≤ C q(|r|)^{-1}` from `factorialSymbol_two_sided`,
  with `q = stretchQ p b`.
* `evenSeries_inv_bounds` (E2b): under `|c_j| ≤ B ω_j` and `η F ≤ ∑ c_j r^{2j}`,
  `(B C)⁻¹ q(|x|) ≤ (S x)⁻¹ ≤ (η c)⁻¹ q(|x|)` with `S = evenSeries c`.
-/

noncomputable section

namespace NlsGge.Signed.CovarianceAux

/-- (E1) Series comparison: the coefficient bound `|c_j| ≤ B ω_j` gives `S(r) ≤ B F(r)`. -/
theorem evenSeries_le_mul_factorialSymbol {p b B : ℝ} (hp : 0 < p) {sc : ℕ → ℝ}
    (hsc : ∀ j : ℕ, |sc j| ≤ B * factorialWeight p b j) (r : ℝ) :
    evenSeries sc r ≤ B * factorialSymbol p b r := by
  simp only [evenSeries, factorialSymbol]
  rw [← tsum_mul_left]
  have hsq : ∀ j : ℕ, 0 ≤ r ^ (2 * j) := fun j => by rw [pow_mul]; positivity
  refine Summable.tsum_le_tsum (fun j => ?_) (evenSeries_summable_of_bound hp hsc r)
    ((factorialSymbol_summable hp b r).mul_left B)
  calc sc j * r ^ (2 * j) ≤ |sc j| * r ^ (2 * j) := mul_le_mul_of_nonneg_right (le_abs_self _) (hsq j)
    _ ≤ (B * factorialWeight p b j) * r ^ (2 * j) := mul_le_mul_of_nonneg_right (hsc j) (hsq j)
    _ = B * (factorialWeight p b j * r ^ (2 * j)) := by ring

/-- The reciprocal of the two-sided symbol profile: `(1+bt)^{-α} e^{p(bt)^ρ} = q(t)^{-1}`. -/
theorem inv_stretchQ_eq {p b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (1 + b * t) ^ (-((p - 1) / p)) * Real.exp (p * (b * t) ^ (2 / p)) = (stretchQ p b t)⁻¹ := by
  have hx : 0 < 1 + b * t := by nlinarith [mul_nonneg hb.le ht]
  unfold stretchQ
  rw [Real.rpow_neg hx.le, mul_inv, Real.exp_neg, inv_inv]

/-- (E2a) Two-sided symbol bounds in the profile `q`: `c q(|r|)^{-1} ≤ F(r) ≤ C q(|r|)^{-1}`. -/
theorem factorialSymbol_bounds {p b : ℝ} (hp : 2 < p) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ,
      c * (stretchQ p b |r|)⁻¹ ≤ factorialSymbol p b r ∧
        factorialSymbol p b r ≤ C * (stretchQ p b |r|)⁻¹ := by
  obtain ⟨c, C, hc, hC, hF⟩ := factorialSymbol_two_sided hp hb
  refine ⟨c, C, hc, hC, fun r => ?_⟩
  have h := hF r
  rw [inv_stretchQ_eq hb (abs_nonneg r)] at h
  exact h

/-- (E2b) Reciprocal comparison of the physical precision `S = evenSeries sc`:
`(B C)⁻¹ q(|x|) ≤ (S x)⁻¹ ≤ (η c)⁻¹ q(|x|)`. -/
theorem evenSeries_inv_bounds {p b B η c C : ℝ} {sc : ℕ → ℝ} (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hF : ∀ r : ℝ, c * (stretchQ p b |r|)⁻¹ ≤ factorialSymbol p b r ∧
        factorialSymbol p b r ≤ C * (stretchQ p b |r|)⁻¹)
    (hsc : ∀ j : ℕ, |sc j| ≤ B * factorialWeight p b j)
    (hlow : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) (x : ℝ) :
    (B * C)⁻¹ * stretchQ p b |x| ≤ (evenSeries sc x)⁻¹ ∧
      (evenSeries sc x)⁻¹ ≤ (η * c)⁻¹ * stretchQ p b |x| := by
  have hq : 0 < stretchQ p b |x| := stretchQ_pos hb (abs_nonneg x)
  have hqi : 0 < (stretchQ p b |x|)⁻¹ := inv_pos.2 hq
  obtain ⟨hF1, hF2⟩ := hF x
  have hFpos : 0 < factorialSymbol p b x := lt_of_lt_of_le (mul_pos hc hqi) hF1
  have hSup := evenSeries_le_mul_factorialSymbol (by linarith : (0:ℝ) < p) hsc x
  have hSlow := hlow x
  have hSpos : 0 < evenSeries sc x := lt_of_lt_of_le (mul_pos hη hFpos) hSlow
  constructor
  · -- (B C)⁻¹ q ≤ (B F)⁻¹ ≤ S⁻¹
    have h1 : (B * C * (stretchQ p b |x|)⁻¹) ≥ B * factorialSymbol p b x := by
      have := mul_le_mul_of_nonneg_left hF2 hB.le
      linarith [show B * (C * (stretchQ p b |x|)⁻¹) = B * C * (stretchQ p b |x|)⁻¹ by ring]
    have h2 : (B * C * (stretchQ p b |x|)⁻¹)⁻¹ ≤ (B * factorialSymbol p b x)⁻¹ :=
      inv_anti₀ (mul_pos hB hFpos) h1
    have h3 : (B * C * (stretchQ p b |x|)⁻¹)⁻¹ = (B * C)⁻¹ * stretchQ p b |x| := by
      rw [mul_inv, inv_inv]
    have h4 : (B * factorialSymbol p b x)⁻¹ ≤ (evenSeries sc x)⁻¹ :=
      inv_anti₀ hSpos (le_trans hSup le_rfl)
    rw [h3] at h2
    exact le_trans h2 h4
  · -- S⁻¹ ≤ (η F)⁻¹ ≤ (η c)⁻¹ q
    have h1 : η * (c * (stretchQ p b |x|)⁻¹) ≤ η * factorialSymbol p b x :=
      mul_le_mul_of_nonneg_left hF1 hη.le
    have h2 : (η * factorialSymbol p b x)⁻¹ ≤ (η * (c * (stretchQ p b |x|)⁻¹))⁻¹ :=
      inv_anti₀ (mul_pos hη (mul_pos hc hqi)) h1
    have h3 : (η * (c * (stretchQ p b |x|)⁻¹))⁻¹ = (η * c)⁻¹ * stretchQ p b |x| := by
      rw [mul_inv, mul_inv, inv_inv]
      ring
    have h4 : (evenSeries sc x)⁻¹ ≤ (η * factorialSymbol p b x)⁻¹ :=
      inv_anti₀ (mul_pos hη hFpos) hSlow
    rw [h3] at h2
    exact le_trans h4 h2

end NlsGge.Signed.CovarianceAux

end
