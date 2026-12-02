import LiebLiniger.FixedPeriod.Quantum.KernelPolynomialRealDerivatives
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientKernelBounds
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientOperator
import LiebLiniger.FixedPeriod.Quantum.FactorialSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Literal physical transfer-symbol terms and their derivative majorant.
This defines the source value series without identifying it with a monodromy.
The latter is the separate L¹-time Volterra/Dyson obligation Q1-007. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ContDiff Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The source vacuum coefficient is scalar; positive degrees use the same
physical torus operator constructed from the literal transfer kernels. -/
def transferSymbolCoefficient (ζ : ℂ) (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) : ℂ :=
  if r = 0 then transferVacuumScalar L ζ else
    wickKernelPolynomial (volume : Measure (AddCircle L))
      (transferCoefficientOperator L ζ r) u

@[simp] theorem transferSymbolCoefficient_zero (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferSymbolCoefficient L ζ 0 u = transferVacuumScalar L ζ := by
  rfl

theorem transferSymbolCoefficient_contDiff_real (ζ : ℂ) (r : ℕ) :
    ContDiff ℝ ⊤ (transferSymbolCoefficient L ζ r) := by
  by_cases hr : r = 0
  · subst r
    have hc : transferSymbolCoefficient L ζ 0 =
        fun _ => transferVacuumScalar L ζ := by funext u; rfl
    rw [hc]
    exact contDiff_const
  · have hc : transferSymbolCoefficient L ζ r =
        wickKernelPolynomial (volume : Measure (AddCircle L))
          (transferCoefficientOperator L ζ r) := by
      funext u
      simp only [transferSymbolCoefficient, if_neg hr]
    rw [hc]
    exact wickKernelPolynomial_contDiff_real (volume : Measure (AddCircle L))
      (transferCoefficientOperator L ζ r)

/-- Uniform scalar majorant on a field ball and a bounded imaginary spectral strip. -/
def transferSymbolDerivativeMajorant (d : ℕ) (R Z : ℝ) (r : ℕ) : ℝ :=
  (2 : ℝ) ^ d * (2 * Real.exp (L * Z / 2)) *
    ((1 + (r : ℝ)) ^ d * (L * (1 + R) ^ 2) ^ r /
      Real.sqrt (((2 * r).factorial : ℕ) : ℝ))

/-- Actual physical operator norm, obtained from the checked literal kernel
bound and the unscaled circle/interval unitary. -/
theorem norm_transferCoefficientOperator_le_factorial (ζ : ℂ) (r : ℕ) :
    ‖transferCoefficientOperator L ζ r‖ ≤
      2 * Real.exp (L * |ζ.im| / 2) * L ^ r /
        Real.sqrt (((2 * r).factorial : ℕ) : ℝ) :=
  (norm_transferCoefficientOperator_le_kernel L ζ r).trans
    (norm_transferCoefficientKernelL2_le_factorial (Fact.out : 0 < L).le ζ r)

/-- Source derivative estimate specialized to the SAME physical coefficient,
including the separate constant vacuum term. -/
theorem norm_iteratedFDeriv_transferSymbolCoefficient_le
    (d r : ℕ) (ζ : ℂ) {R Z : ℝ} (hR : 0 ≤ R) (hζ : |ζ.im| ≤ Z)
    {u : Lp ℂ 2 (volume : Measure (AddCircle L))} (hu : ‖u‖ ≤ R) :
    ‖iteratedFDeriv ℝ d (transferSymbolCoefficient L ζ r) u‖ ≤
      transferSymbolDerivativeMajorant L d R Z r := by
  have hL : 0 ≤ L := (Fact.out : 0 < L).le
  have he : Real.exp (L * |ζ.im| / 2) ≤ Real.exp (L * Z / 2) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hζ hL) (by norm_num)
  by_cases hr : r = 0
  · subst r
    have hc : transferSymbolCoefficient L ζ 0 =
        fun _ => transferVacuumScalar L ζ := by funext x; rfl
    rw [hc]
    cases d with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hv := transferVacuumScalar_norm_le hL ζ
      calc
        _ ≤ 2 * Real.exp (L * |ζ.im| / 2) := hv
        _ ≤ 2 * Real.exp (L * Z / 2) := by gcongr
        _ = _ := by simp [transferSymbolDerivativeMajorant]
    | succ d =>
      rw [iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply, norm_zero]
      unfold transferSymbolDerivativeMajorant
      positivity
  · have hc : transferSymbolCoefficient L ζ r =
        wickKernelPolynomial (volume : Measure (AddCircle L))
          (transferCoefficientOperator L ζ r) := by
      funext x
      simp only [transferSymbolCoefficient, if_neg hr]
    rw [hc]
    calc
      _ ≤ kernelPolynomialDerivativeConstant d * (1 + (r : ℝ)) ^ d *
          (1 + R) ^ (2 * r) * ‖transferCoefficientOperator L ζ r‖ :=
        kernelPolynomial_iteratedFDeriv_bound (volume : Measure (AddCircle L))
          d r (transferCoefficientOperator L ζ r) hR hu
      _ ≤ kernelPolynomialDerivativeConstant d * (1 + (r : ℝ)) ^ d *
          (1 + R) ^ (2 * r) *
          (2 * Real.exp (L * Z / 2) * L ^ r /
            Real.sqrt (((2 * r).factorial : ℕ) : ℝ)) := by
        have hA : ‖transferCoefficientOperator L ζ r‖ ≤
            2 * Real.exp (L * Z / 2) * L ^ r /
              Real.sqrt (((2 * r).factorial : ℕ) : ℝ) :=
          (norm_transferCoefficientOperator_le_factorial L ζ r).trans
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left he (by norm_num)) (pow_nonneg hL r))
              (Real.sqrt_nonneg _))
        exact mul_le_mul_of_nonneg_left hA (by
          unfold kernelPolynomialDerivativeConstant
          positivity)
      _ = _ := by
        unfold transferSymbolDerivativeMajorant kernelPolynomialDerivativeConstant
        rw [mul_pow, ←pow_mul]
        ring


/-- The scalar majorant is summable before any totalized value-series identity. -/
theorem summable_transferSymbolDerivativeMajorant (d : ℕ) (R Z : ℝ) :
    Summable (transferSymbolDerivativeMajorant L d R Z) := by
  have hL : 0 ≤ L := (Fact.out : 0 < L).le
  exact (summable_factorial_transfer_bound (L * (1 + R) ^ 2)
    (mul_nonneg hL (sq_nonneg _)) d).mul_left
      ((2 : ℝ) ^ d * (2 * Real.exp (L * Z / 2)))

/-- Absolute convergence for every genuine real derivative at every physical field. -/
theorem summable_iteratedFDeriv_transferSymbolCoefficient
    (d : ℕ) (ζ : ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Summable (fun r => iteratedFDeriv ℝ d (transferSymbolCoefficient L ζ r) u) :=
  Summable.of_norm_bounded
    (summable_transferSymbolDerivativeMajorant L d ‖u‖ |ζ.im|)
    (fun r => norm_iteratedFDeriv_transferSymbolCoefficient_le L d r ζ
      (norm_nonneg u) le_rfl le_rfl)

/-- Scalar value summability is explicit before defining the source value sum. -/
theorem summable_transferSymbolCoefficient
    (ζ : ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Summable (fun r : ℕ => transferSymbolCoefficient L ζ r u) := by
  apply Summable.of_norm_bounded
    (summable_transferSymbolDerivativeMajorant L 0 ‖u‖ |ζ.im|)
  intro r
  simpa only [norm_iteratedFDeriv_zero] using
    norm_iteratedFDeriv_transferSymbolCoefficient_le L 0 r ζ
      (norm_nonneg u) le_rfl (u := u) le_rfl

/-- The literal source transfer series. Q1-007 is the separate assertion that
this already-convergent series equals the AC Volterra monodromy trace. -/
def transferSymbolSeries (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) : ℂ :=
  ∑' r : ℕ, transferSymbolCoefficient L ζ r u

/-- Uniform convergence on an infinite-dimensional field ball and a bounded
imaginary spectral strip; no compactness of the field ball is assumed. -/
theorem tendstoUniformlyOn_transferSymbol_derivativeSeries
    (d : ℕ) {R Z : ℝ} (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun N (z : ℂ × Lp ℂ 2 (volume : Measure (AddCircle L))) =>
        ∑ r ∈ Finset.range N, iteratedFDeriv ℝ d (transferSymbolCoefficient L z.1 r) z.2)
      (fun z => ∑' r : ℕ, iteratedFDeriv ℝ d (transferSymbolCoefficient L z.1 r) z.2)
      atTop {z | |z.1.im| ≤ Z ∧ ‖z.2‖ ≤ R} := by
  apply tendstoUniformlyOn_tsum_nat (summable_transferSymbolDerivativeMajorant L d R Z)
  intro r z hz
  exact norm_iteratedFDeriv_transferSymbolCoefficient_le L d r z.1 hR hz.1 hz.2

/-- Exact local spectral uniformity on every compact K, with the field radius
still independent of the field and of the coefficient index. -/
theorem tendstoUniformlyOn_transferSymbol_derivativeSeries_compact
    (d : ℕ) {R : ℝ} (hR : 0 ≤ R) (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N (z : ℂ × Lp ℂ 2 (volume : Measure (AddCircle L))) =>
        ∑ r ∈ Finset.range N, iteratedFDeriv ℝ d (transferSymbolCoefficient L z.1 r) z.2)
      (fun z => ∑' r : ℕ, iteratedFDeriv ℝ d (transferSymbolCoefficient L z.1 r) z.2)
      atTop (K ×ˢ Metric.closedBall 0 R) := by
  obtain ⟨Z, hZ⟩ := hK.isBounded.exists_norm_le
  apply (tendstoUniformlyOn_transferSymbol_derivativeSeries L d hR (Z := Z)).mono
  intro z hz
  exact ⟨(Complex.abs_im_le_norm z.1).trans (hZ z.1 hz.1),
    by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2⟩


/-- An actual, summable series in the Banach space of d-linear real derivatives. -/
def transferSymbolDerivativeSeries (d : ℕ) (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ContinuousMultilinearMap ℝ
      (fun _ : Fin d => Lp ℂ 2 (volume : Measure (AddCircle L))) ℂ :=
  ∑' r : ℕ, iteratedFDeriv ℝ d (transferSymbolCoefficient L ζ r) u

private theorem transferSymbolCoefficient_differentiable_iteratedFDeriv
    (d : ℕ) (ζ : ℂ) (r : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ d (transferSymbolCoefficient L ζ r)) := by
  have hc : ContDiff ℝ (d + 1) (transferSymbolCoefficient L ζ r) :=
    (transferSymbolCoefficient_contDiff_real L ζ r).of_le le_top
  exact hc.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self d)

/-- Termwise differentiation is justified locally on an open field ball,
using the next derivative majorant and actual value convergence at zero. -/
theorem transferSymbolDerivativeSeries_hasFDerivAt
    (d : ℕ) (ζ : ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    HasFDerivAt (transferSymbolDerivativeSeries L d ζ)
      (∑' r : ℕ, fderiv ℝ
        (iteratedFDeriv ℝ d (transferSymbolCoefficient L ζ r)) u) u := by
  let R : ℝ := ‖u‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hbase : (0 : Lp ℂ 2 (volume : Measure (AddCircle L))) ∈ Metric.ball 0 R := by
    simpa only [Metric.mem_ball, dist_self] using hR
  have hu : u ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  apply hasFDerivAt_tsum_of_isPreconnected
    (summable_transferSymbolDerivativeMajorant L (d + 1) R |ζ.im|)
    Metric.isOpen_ball (convex_ball (0 : Lp ℂ 2 (volume : Measure (AddCircle L))) R).isPreconnected
    (fun r x _ => (transferSymbolCoefficient_differentiable_iteratedFDeriv L d ζ r x).hasFDerivAt)
    ?_ hbase (summable_iteratedFDeriv_transferSymbolCoefficient L d ζ 0) hu
  intro r x hx
  rw [norm_fderiv_iteratedFDeriv]
  apply norm_iteratedFDeriv_transferSymbolCoefficient_le L (d + 1) r ζ hR.le le_rfl
  exact (show ‖x‖ < R by simpa only [Metric.mem_ball, dist_zero_right] using hx).le

/-- Every finite real derivative of the sum is the summable derivative series. -/
theorem transferSymbolSeries_iteratedFDeriv (d : ℕ) (ζ : ℂ) :
    iteratedFDeriv ℝ d (transferSymbolSeries L ζ) = transferSymbolDerivativeSeries L d ζ := by
  induction d with
  | zero =>
    funext u
    simp only [transferSymbolSeries, transferSymbolDerivativeSeries,
      iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ
      (Lp ℂ 2 (volume : Measure (AddCircle L))) ℂ).symm.toContinuousLinearEquiv.map_tsum
  | succ d hd =>
    simp only [iteratedFDeriv_succ_eq_comp_left, hd]
    funext u
    simp only [Function.comp_apply]
    rw [(transferSymbolDerivativeSeries_hasFDerivAt L d ζ u).fderiv]
    change _ = ∑' r : ℕ,
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (d + 1) => Lp ℂ 2 (volume : Measure (AddCircle L))) ℂ).symm
        (fderiv ℝ (iteratedFDeriv ℝ d (transferSymbolCoefficient L ζ r)) u)
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (d + 1) => Lp ℂ 2 (volume : Measure (AddCircle L))) ℂ).symm.toContinuousLinearEquiv.map_tsum

/-- The series is C∞ as a real function on the whole physical one-body space. -/
theorem transferSymbolSeries_contDiff_real (ζ : ℂ) :
    ContDiff ℝ ∞ (transferSymbolSeries L ζ) := by
  apply contDiff_of_differentiable_iteratedFDeriv
  intro d _
  rw [transferSymbolSeries_iteratedFDeriv]
  intro u
  exact (transferSymbolDerivativeSeries_hasFDerivAt L d ζ u).differentiableAt

/-- Actual derivative convergence, locally uniformly in the spectral parameter
and uniformly on every infinite-dimensional physical field ball. -/
theorem transferSymbolSeries_uniform_derivatives
    (d : ℕ) {R : ℝ} (hR : 0 ≤ R) (K : Set ℂ) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun N (z : ℂ × Lp ℂ 2 (volume : Measure (AddCircle L))) =>
        ∑ r ∈ Finset.range N, iteratedFDeriv ℝ d (transferSymbolCoefficient L z.1 r) z.2)
      (fun z => iteratedFDeriv ℝ d (transferSymbolSeries L z.1) z.2)
      atTop (K ×ˢ Metric.closedBall 0 R) := by
  simpa only [transferSymbolSeries_iteratedFDeriv, transferSymbolDerivativeSeries] using
    tendstoUniformlyOn_transferSymbol_derivativeSeries_compact L d hR K hK

end LiebLiniger.FixedPeriod.Quantum
