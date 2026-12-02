import LiebLiniger.FixedPeriod.Quantum.IntrinsicCoherentCore

/-! The actual scaled physical finite-mode point has the source coordinate
norm, for the existing orthonormal physical Fourier frame. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The actual scaled finite-mode point has squared norm Σ|z_i|²/ε. -/
theorem q2003_scaledFiniteModePoint_norm_sq {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (z : Fin d → ℂ) :
    ‖(scaledFiniteModePoint μ e epsilon z : Lp ℂ 2 μ)‖ ^ 2 =
      (∑ i : Fin d, ‖z i‖ ^ 2) / epsilon := by
  let a : Fin d → ℂ := fun i => z i / (Real.sqrt epsilon : ℂ)
  have hi := he.inner_sum a a Finset.univ
  have hs : ‖∑ i, a i • e i‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hi]
    change (∑ i, (starRingEnd ℂ) (a i) * a i : ℂ).re = _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  change ‖∑ i, a i • e i‖ ^ 2 = _
  rw [hs]
  simp only [a, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hepsilon), div_pow, Real.sq_sqrt hepsilon.le]
  rw [Finset.sum_div]

end LiebLiniger.FixedPeriod.Quantum
end
