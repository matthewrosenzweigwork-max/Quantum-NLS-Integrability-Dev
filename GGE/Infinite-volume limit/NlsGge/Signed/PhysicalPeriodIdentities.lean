import NlsGge.Signed.PhysicalPeriodScaling
import NlsGge.InfiniteVolume.PositiveEnergy.Comparison

/-! Generic identities for the literal scaling `v(y) = L u(Ly)`.
The charge proof follows the defining one-based recursion, as in
`proof:IN-PHYSICAL-PERIOD`; the momentum factor is `L²` as in
`proof:IN-MOMENTUM-TRACE`. No spectral or Birkhoff input is used. -/
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff ComplexConjugate
noncomputable section
namespace NlsGge.Signed.Periodic
open NlsGge.Hierarchy.Positive
open NlsGge.InfiniteVolume.PositiveEnergy.Comparison

/-- Scaling of every component, including grade zero. -/
theorem gradedComponent_unit_scaling (L : ℝ) (u : ℝ → ℂ) (j m : ℕ) (y : ℝ) :
    gradedComponent j m (fun x => (L : ℂ) * u (L * x)) y =
      (L : ℂ) ^ (j + 1) * gradedComponent j m u (L * y) := by
  induction j generalizing m y with
  | zero =>
      by_cases hm : m = 1
      · subst m
        simp only [gradedComponent_zero_one, map_mul, Complex.conj_ofReal, Nat.zero_add, pow_one]
      · simp only [gradedComponent_zero_of_ne _ m hm, mul_zero]
  | succ j ih =>
      by_cases hm : m = 0
      · subst m
        simp only [gradedComponent_grade_zero, mul_zero]
      · rw [gradedComponent_succ j m (by omega), gradedComponent_succ j m (by omega)]
        have heq : (fun x => gradedComponent j m (fun x => (L : ℂ) * u (L * x)) x) =
            fun x => (L : ℂ) ^ (j + 1) * gradedComponent j m u (L * x) := funext (ih m)
        rw [heq, deriv_const_mul_field, deriv_comp_mul_left]
        simp only [ih, Complex.real_smul, map_mul, Complex.conj_ofReal, pow_succ]
        ring

/-- Pointwise density scaling, valid before integrating. -/
theorem density_unit_scaling (L : ℝ) (hL : 0 < L) (u : ℝ → ℂ) (j : ℕ) (y : ℝ) :
    density j (fun x => (L : ℂ) * u (L * x)) y =
      L ^ (2 * j + 2) * density j u (L * y) := by
  unfold density
  simp only [gradedComponent_unit_scaling, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hL, mul_pow, ← pow_mul]
  rw [← Finset.mul_sum]
  congr 1
  congr 1
  omega

/-- Exact charge factor for every hierarchy index; both integrands are integrable. -/
theorem periodCharge_unit_scaling (L : ℝ) (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    IntervalIntegrable (density j u) volume 0 L ∧
    IntervalIntegrable (density j (fun y => (L : ℂ) * u (L * y))) volume 0 1 ∧
    periodCharge j 1 (fun y => (L : ℂ) * u (L * y)) =
      L ^ (2 * j + 1) * periodCharge j L u := by
  have hv : ContDiff ℝ ∞ (fun y => (L : ℂ) * u (L * y)) :=
    contDiff_const.mul (hu.comp (contDiff_const.mul contDiff_id))
  refine ⟨(density_continuous hu j).intervalIntegrable _ _,
    (density_continuous hv j).intervalIntegrable _ _, ?_⟩
  unfold periodCharge
  simp_rw [density_unit_scaling L hL u j]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (density j u) hL.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ]
  field_simp

/-- Smooth-period carrier form of the exact charge identity. -/
theorem periodCharge_periodUnitize (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (j : ℕ) :
    periodCharge j 1 (periodUnitize L u).val.toFun =
      L ^ (2 * j + 1) * periodCharge j L u.val.toFun :=
  (periodCharge_unit_scaling L hL u.val.toFun (smoothPeriodic_contDiff L u) j).2.2

/-- Translation on a smooth periodic field, using the existing whole-line translation. -/
def periodTranslate (L t : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic L :=
  ⟨u.val.translate t, by
    intro x
    change u.val.toFun (x + L + t) = u.val.toFun (x + t)
    rw [show x + L + t = (x + t) + L by ring, u.property]⟩

/-- Constant phase rotation, using the existing smooth-field rotation. -/
def periodPhaseRotate (L θ : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic L :=
  ⟨u.val.phaseRotate θ, by
    intro x
    change Complex.exp (θ * Complex.I) * u.val.toFun (x + L) =
      Complex.exp (θ * Complex.I) * u.val.toFun x
    rw [u.property]⟩

theorem periodUnitize_translate (L : ℝ) (hL : 0 < L) (t : ℝ) (u : SmoothPeriodic L) :
    periodUnitize L (periodTranslate L t u) =
      periodTranslate 1 (t / L) (periodUnitize L u) := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext y
  change (L : ℂ) * u.val.toFun (L * y + t) =
    (L : ℂ) * u.val.toFun (L * (y + t / L))
  rw [mul_add, mul_div_cancel₀ t hL.ne']

theorem periodUnitize_phaseRotate (L θ : ℝ) (u : SmoothPeriodic L) :
    periodUnitize L (periodPhaseRotate L θ u) =
      periodPhaseRotate 1 θ (periodUnitize L u) := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext y
  change (L : ℂ) * (Complex.exp (θ * Complex.I) * u.val.toFun (L * y)) =
    Complex.exp (θ * Complex.I) * ((L : ℂ) * u.val.toFun (L * y))
  ring

/-- Complex momentum integral scaling; its imaginary part gives the real momentum. -/
theorem momentum_integral_periodUnitize (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    IntervalIntegrable (fun x => conj (u.val.toFun x) * deriv u.val.toFun x) volume 0 L ∧
    IntervalIntegrable (fun y => conj ((periodUnitize L u).val.toFun y) *
      deriv (periodUnitize L u).val.toFun y) volume 0 1 ∧
    (∫ y in (0 : ℝ)..1, conj ((periodUnitize L u).val.toFun y) *
      deriv (periodUnitize L u).val.toFun y) =
      (L : ℂ) ^ 2 * ∫ x in (0 : ℝ)..L, conj (u.val.toFun x) * deriv u.val.toFun x := by
  have hu := smoothPeriodic_contDiff L u
  have hv := smoothPeriodic_contDiff 1 (periodUnitize L u)
  have hc : Continuous (fun x => conj (u.val.toFun x) * deriv u.val.toFun x) :=
    (contDiff_conj_comp hu).continuous.mul (contDiff_deriv_of_contDiff hu).continuous
  have hcv : Continuous (fun y => conj ((periodUnitize L u).val.toFun y) *
      deriv (periodUnitize L u).val.toFun y) :=
    (contDiff_conj_comp hv).continuous.mul (contDiff_deriv_of_contDiff hv).continuous
  refine ⟨hc.intervalIntegrable _ _, hcv.intervalIntegrable _ _, ?_⟩
  have heq : (fun y => conj ((periodUnitize L u).val.toFun y) *
      deriv (periodUnitize L u).val.toFun y) = fun y =>
      (L : ℂ) ^ 2 * ((L : ℂ) * (conj (u.val.toFun (L * y)) * deriv u.val.toFun (L * y))) := by
    funext y
    change conj ((L : ℂ) * u.val.toFun (L * y)) *
      deriv (fun y => (L : ℂ) * u.val.toFun (L * y)) y = _
    rw [deriv_const_mul_field, deriv_comp_mul_left]
    simp only [map_mul, Complex.conj_ofReal, Complex.real_smul]
    ring
  rw [heq, intervalIntegral.integral_const_mul,
    (continuous_integral_unit_scaling _ hc L hL).2.2]

theorem momentum_periodUnitize (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    (∫ y in (0 : ℝ)..1, conj ((periodUnitize L u).val.toFun y) *
      deriv (periodUnitize L u).val.toFun y).im =
      L ^ 2 * (∫ x in (0 : ℝ)..L, conj (u.val.toFun x) * deriv u.val.toFun x).im := by
  rw [(momentum_integral_periodUnitize L hL u).2.2, ← Complex.ofReal_pow]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

end NlsGge.Signed.Periodic
