import NlsGge.InfiniteVolume.Fields.LogGaussianSupportGevreyFourier
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportMoments

/-! Exact entries of the localized logarithmic Gaussian trace.
These are deterministic identities and scalar bounds. Equality of the Gaussian
second moment with the full double sum is a separate probabilistic obligation. -/
set_option autoImplicit false
noncomputable section

namespace NlsGge.Thermodynamic.LogGaussianLocalization
open NlsGge.InfiniteVolume LogWeightComparison

/-- The SAME input precision cancels into the physical logarithmic density.
The remaining factor is precisely the squared conjugated Fourier entry. -/
theorem log_trace_entry_factorization (S : ℝ → ℝ) (hS : ∀ x, 0 < S x)
    (q x y : ℝ) (z : ℂ) :
    (logSobolevWeight S hS q).toFun x / S y * ‖z‖ ^ 2 =
      LogLattice.density q y *
        ((Real.sqrt ((logSobolevWeight S hS q).toFun x) /
          Real.sqrt ((logSobolevWeight S hS q).toFun y)) * ‖z‖) ^ 2 := by
  rw [← logWeight_div_precision S hS q y, mul_pow, div_pow,
    Real.sq_sqrt ((logSobolevWeight S hS q).pos x).le,
    Real.sq_sqrt ((logSobolevWeight S hS q).pos y).le]
  field_simp [((logSobolevWeight S hS q).pos y).ne', (hS y).ne']

/-- A pointwise conjugated-kernel estimate bounds the corresponding trace entry.
This generic scalar implication will be instantiated with the concrete Gevrey
envelope; it does not assume or assert a complete Gaussian trace theorem. -/
theorem log_trace_entry_le (S : ℝ → ℝ) (hS : ∀ x, 0 < S x)
    (q x y : ℝ) (z : ℂ) {K c β : ℝ} (hK : 0 ≤ K)
    (hentry : (Real.sqrt ((logSobolevWeight S hS q).toFun x) /
      Real.sqrt ((logSobolevWeight S hS q).toFun y)) * ‖z‖ ≤
        K * Real.exp (-c * |x - y| ^ β)) :
    (logSobolevWeight S hS q).toFun x / S y * ‖z‖ ^ 2 ≤
      LogLattice.density q y * K ^ 2 * Real.exp (-(2 * c) * |x - y| ^ β) := by
  rw [log_trace_entry_factorization]
  have hs : ((Real.sqrt ((logSobolevWeight S hS q).toFun x) /
      Real.sqrt ((logSobolevWeight S hS q).toFun y)) * ‖z‖) ^ 2 ≤
        (K * Real.exp (-c * |x - y| ^ β)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hentry
  have he : (Real.exp (-c * |x - y| ^ β)) ^ 2 =
      Real.exp (-(2 * c) * |x - y| ^ β) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ LogLattice.density q y * (K * Real.exp (-c * |x - y| ^ β)) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (LogLattice.density_pos q y).le
    _ = _ := by rw [mul_pow, he]; ring

/-- Physical orthonormal matrix normalization contributes exactly 1/(LT),
and the translation phase disappears from the squared norm. -/
theorem physical_matrix_trace_entry (S : ℝ → ℝ) (hS : ∀ x, 0 < S x)
    (q : ℝ) (χ : ℝ → ℝ) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (h : ℝ) (m n : ℤ) :
    (logSobolevWeight S hS q).toFun (freq T m) / S (freq L n) *
      ‖(((Real.sqrt (L * T) : ℝ) : ℂ)⁻¹) *
        cutoffFourier χ (freq T m - freq L n) *
          Complex.exp (Complex.I * ((freq L n * h : ℝ) : ℂ))‖ ^ 2 =
      (L * T)⁻¹ * ((logSobolevWeight S hS q).toFun (freq T m) / S (freq L n) *
        ‖cutoffFourier χ (freq T m - freq L n)‖ ^ 2) := by
  rw [norm_mul, norm_physical_phase, mul_one, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt (mul_pos hL hT).le]
  ring

/-- The precise logarithmic tail modulus holds entry by entry, before any
infinite summation or Gaussian integration. -/
theorem log_trace_entry_tail_le (S : ℝ → ℝ) (hS : ∀ x, 0 < S x)
    {q₀ q R x : ℝ} (hq : q₀ ≤ q) (hR : 0 ≤ R) (hx : R ≤ |x|)
    (y : ℝ) (z : ℂ) :
    (logSobolevWeight S hS q).toFun x / S y * ‖z‖ ^ 2 ≤
      logWeightL R ^ (-(q - q₀)) *
        ((logSobolevWeight S hS q₀).toFun x / S y * ‖z‖ ^ 2) := by
  have hw := weight_tail_le S hS hq hR hx
  calc
    _ ≤ (logWeightL R ^ (-(q - q₀)) * (logSobolevWeight S hS q₀).toFun x) /
        S y * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw (hS y).le) (sq_nonneg _)
    _ = _ := by ring

end NlsGge.Thermodynamic.LogGaussianLocalization
