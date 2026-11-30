import NlsGge.InfiniteVolume.PositiveEnergy.GaussianWeightedSeries

/-! Physical derivative Fourier kernels, retaining 1/√L and every integer mode.
Their l² representing vectors make derivative evaluation a continuous linear image
of the same admitted weighted coefficient carrier. -/
open MeasureTheory ProbabilityTheory NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume
open scoped ENNReal ComplexConjugate
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

def physicalDerivativeKernel (L : ℝ) (k : ℕ) (x : ℝ) (n : ℤ) : ℂ :=
  (Real.sqrt L : ℂ)⁻¹ * ((Complex.I * (freq L n : ℂ)) ^ k *
    Complex.exp ((Complex.I * (freq L n : ℂ)) * (x : ℂ)))

theorem physicalDerivativeKernel_norm_sq (L : ℝ) (hL : 0 < L)
    (k : ℕ) (x : ℝ) (n : ℤ) :
    ‖physicalDerivativeKernel L k x n‖ ^ 2 = L⁻¹ * freq L n ^ (2 * k) := by
  have hpow : (|freq L n| ^ k) ^ 2 = freq L n ^ (2 * k) := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, sq_abs, pow_mul]
  simp only [physicalDerivativeKernel, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), norm_pow, Complex.norm_I,
    Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    Real.exp_zero, mul_one, mul_pow, inv_pow, Real.sq_sqrt hL.le]
  simp only [one_pow, one_mul, hpow]

theorem physicalDerivativeKernel_weighted_summable {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    Summable (fun n : ℤ => ‖physicalDerivativeKernel L k x n‖ ^ 2 /
      (convexSobolevWeight hp hsc s).toFun (freq L n)) := by
  convert (summable_pow_div_convexWeight hp hb hsc s hL k).mul_left L⁻¹ using 1
  funext n
  rw [physicalDerivativeKernel_norm_sq L hL]
  change L⁻¹ * freq L n ^ (2 * k) /
    (evenSeries sc (freq L n) * (1 + freq L n ^ 2) ^ (-s)) = _
  ring

def physicalDerivativeFunctional {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    WeightedCircle (convexSobolevWeight hp hsc s) L →L[ℂ] ℂ :=
  weightedSeriesFunctional (fun n => (convexSobolevWeight hp hsc s).toFun (freq L n))
    (physicalDerivativeKernel L k x)
    (physicalDerivativeKernel_weighted_summable hp hb hsc s hL k x)

theorem physicalDerivativeFunctional_uniform_bound {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ)
      (c : WeightedCircle (convexSobolevWeight hp hsc s) L),
      ‖physicalDerivativeFunctional hp hb hsc s hL k x c‖ ≤ C * ‖c‖ := by
  let w := fun n => (convexSobolevWeight hp hsc s).toFun (freq L n)
  let q (x : ℝ) := weightedSeriesDualVector w (physicalDerivativeKernel L k x)
    (physicalDerivativeKernel_weighted_summable hp hb hsc s hL k x)
  have he (x : ℝ) : ‖q x‖ ^ 2 = ‖q 0‖ ^ 2 := by
    have h (y : ℝ) : ‖q y‖ ^ 2 = ∑' n : ℤ, ‖physicalDerivativeKernel L k y n‖ ^ 2 / w n := by
      have hsum := (lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (q y)).tsum_eq
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, q, weightedSeriesDualVector,
        weightedSeries_dual_norm_sq] using hsum.symm
    rw [h x, h 0]
    simp_rw [physicalDerivativeKernel_norm_sq L hL]
  refine ⟨‖q 0‖, norm_nonneg _, ?_⟩
  intro x c
  have hq : ‖q x‖ = ‖q 0‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (he x)
  change ‖inner ℂ (q x) (NlsGge.Pilot.weightedIsometry w c)‖ ≤ _
  simpa only [hq, LinearIsometryEquiv.norm_map] using
    norm_inner_le_norm (q x) (NlsGge.Pilot.weightedIsometry w c)

theorem physicalDerivativeFunctional_reconstruction {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ)
    (c : WeightedCircle (convexSobolevWeight hp hsc s) L) :
    physicalDerivativeFunctional hp hb hsc s hL k x c =
      iteratedDeriv k (smoothFromCoefficients hp hb hsc s hL c).val.toFun x := by
  rw [smoothFromCoefficients_derivative_series hp hb hsc s hL]
  change weightedSeriesFunctional _ _ _ c = _
  rw [weightedSeriesFunctional_apply]
  apply tsum_congr
  intro n
  rw [derivative_fourierTerm_formula]
  dsimp only [physicalDerivativeKernel]
  ring

/-- Same-coefficient reconstruction gives the same actual smooth field. -/
theorem smoothFromCoefficients_eq_of_fourier {p b : ℝ}
    (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (c : WeightedCircle (convexSobolevWeight hp hsc s) L) (u : SmoothPeriodic L)
    (hcoeff : (c : ℤ → ℂ) = smoothFourierCoefficients L u) :
    smoothFromCoefficients hp hb hsc s hL c = u := by
  apply smoothFourierCoefficients_injective L hL
  exact (smoothFromCoefficients_fourier hp hb hsc s hL c).trans hcoeff

end NlsGge.InfiniteVolume.PositiveEnergy
