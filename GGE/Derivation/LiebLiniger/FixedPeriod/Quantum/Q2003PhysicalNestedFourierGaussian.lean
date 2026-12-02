import LiebLiniger.FixedPeriod.Quantum.IntrinsicCoherentCore

/-! Exact source Gaussian normalization, including the zero-dimensional case. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Squaring the actual source coherent prefactor yields the literal
(π ε)^(-d) factor and the ordinary coherent Gaussian; ε is positive. -/
theorem q2003_scaledCoherentGaussian_norm_sq {d : ℕ}
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (z : Fin d → ℂ) :
    ‖scaledCoherentGaussian epsilon z‖ ^ 2 =
      ((Real.pi * epsilon)⁻¹) ^ d *
        Real.exp (∑ i : Fin d, -‖z i‖ ^ 2 / epsilon) := by
  have hconst : 0 ≤ (Real.pi * epsilon)⁻¹ := by positivity
  have hfactor (i : Fin d) :
      ‖((Real.sqrt ((Real.pi * epsilon)⁻¹) *
        Real.exp (-‖z i‖ ^ 2 / (2 * epsilon)) : ℝ) : ℂ)‖ ^ 2 =
      (Real.pi * epsilon)⁻¹ * Real.exp (-‖z i‖ ^ 2 / epsilon) := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
      mul_pow, Real.sq_sqrt hconst, pow_two, ← Real.exp_add]
    congr 1
    congr 1
    ring
  unfold scaledCoherentGaussian
  rw [Complex.norm_prod, ← Finset.prod_pow]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]


/-- Literal source amplitude: one (π ε)^(-1/2) per coordinate and the
ordinary normalized coherent exponential. -/
theorem q2003_scaledCoherentGaussian_factor {d : ℕ}
    (epsilon : ℝ) (z : Fin d → ℂ) :
    scaledCoherentGaussian epsilon z =
      ((Real.sqrt ((Real.pi * epsilon)⁻¹) ^ d *
        Real.exp (-(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * epsilon)) : ℝ) : ℂ) := by
  have hsum : (∑ i : Fin d, -‖z i‖ ^ 2 / (2 * epsilon)) =
      -(∑ i : Fin d, ‖z i‖ ^ 2) / (2 * epsilon) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  unfold scaledCoherentGaussian
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hsum]

end LiebLiniger.FixedPeriod.Quantum
end
