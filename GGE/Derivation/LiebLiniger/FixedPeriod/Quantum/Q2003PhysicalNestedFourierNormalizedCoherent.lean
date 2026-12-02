import LiebLiniger.FixedPeriod.Quantum.IntrinsicCoherentCore

/-! Actual source spatial exponential in the intrinsic finite-mode Fock
carrier, with its independently normalized coherent scalar. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The unnormalized intrinsic exponential has squared norm exp(||u||²),
earned by the actual spatial sector Gram formula and the exponential sum. -/
theorem q2003_intrinsicModeExponential_norm_sq {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (u : oneParticleModeSpace μ e) :
    ‖intrinsicModeExponentialVector μ e u‖ ^ 2 =
      Real.exp (‖(u : Lp ℂ 2 μ)‖ ^ 2) := by
  have hinner : inner ℂ (intrinsicModeExponentialVector μ e u)
      (intrinsicModeExponentialVector μ e u) =
      Complex.exp (inner ℂ (u : Lp ℂ 2 μ) (u : Lp ℂ 2 μ)) := by
    rw [lp.inner_eq_tsum]
    simp_rw [intrinsicModeExponentialVector_apply]
    change (∑' n : ℕ, inner ℂ (exponentialSector μ n (u : Lp ℂ 2 μ))
      (exponentialSector μ n (u : Lp ℂ 2 μ))) = _
    simp_rw [inner_exponentialSector]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq
  have hi : inner ℂ (u : Lp ℂ 2 μ) (u : Lp ℂ 2 μ) =
      ((‖(u : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u : Lp ℂ 2 μ))
  calc
    _ = (inner ℂ (intrinsicModeExponentialVector μ e u)
      (intrinsicModeExponentialVector μ e u)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (Complex.exp (inner ℂ (u : Lp ℂ 2 μ) (u : Lp ℂ 2 μ))).re := congrArg Complex.re hinner
    _ = _ := by rw [hi, Complex.exp_ofReal_re]

/-- The ordinary normalized coherent vector at the actual scaled finite-mode
point has norm one, including zero modes and the zero-dimensional frame. -/
theorem q2003_intrinsicNormalizedCoherent_norm {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (epsilon : ℝ) (z : Fin d → ℂ) :
    ‖((Real.exp (-‖(scaledFiniteModePoint μ e epsilon z : Lp ℂ 2 μ)‖ ^ 2 / 2) : ℝ) : ℂ) •
      intrinsicModeExponentialVector μ e (scaledFiniteModePoint μ e epsilon z)‖ = 1 := by
  let u := scaledFiniteModePoint μ e epsilon z
  have hs : ‖((Real.exp (-‖(u : Lp ℂ 2 μ)‖ ^ 2 / 2) : ℝ) : ℂ) •
      intrinsicModeExponentialVector μ e u‖ ^ 2 = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, q2003_intrinsicModeExponential_norm_sq,
      pow_two, ← Real.exp_add, ← Real.exp_add]
    have h : -‖(u : Lp ℂ 2 μ)‖ ^ 2 / 2 +
        -‖(u : Lp ℂ 2 μ)‖ ^ 2 / 2 + ‖(u : Lp ℂ 2 μ)‖ ^ 2 = 0 := by ring
    rw [h, Real.exp_zero]
  have hn : 0 ≤ ‖((Real.exp (-‖(u : Lp ℂ 2 μ)‖ ^ 2 / 2) : ℝ) : ℂ) •
      intrinsicModeExponentialVector μ e u‖ := norm_nonneg _
  nlinarith
end LiebLiniger.FixedPeriod.Quantum
end
