import NlsGge.Signed.PeriodicGaussian

/-!
Generic smooth-period and Fourier scaling for CP7 IN-PHYSICAL-PERIOD.
No spectral or Birkhoff property is assumed. This is supporting work only.
-/
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace NlsGge.Signed.Periodic

/-- The literal period-one field `v(y) = L u(L y)`. -/
def periodUnitize (L : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic 1 :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
    (fun y => (L : ℂ) * u.val.toFun (L * y))
    (contDiff_const.mul ((smoothPeriodic_contDiff L u).comp
      (contDiff_const.mul contDiff_id))), by
    intro y
    change (L : ℂ) * u.val.toFun (L * (y + 1)) = (L : ℂ) * u.val.toFun (L * y)
    rw [mul_add, mul_one, u.property (L * y)]⟩

/-- Return a unit-period field to physical period `L`. -/
def periodPhysicalize (L : ℝ) (hL : 0 < L) (v : SmoothPeriodic 1) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
    (fun x => (L : ℂ)⁻¹ * v.val.toFun (x / L))
    (contDiff_const.mul ((smoothPeriodic_contDiff 1 v).comp
      (contDiff_id.div_const L))), by
    intro x
    change (L : ℂ)⁻¹ * v.val.toFun ((x + L) / L) = (L : ℂ)⁻¹ * v.val.toFun (x / L)
    rw [add_div, div_self hL.ne', v.property (x / L)]⟩

theorem periodPhysicalize_unitize (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) :
    periodPhysicalize L hL (periodUnitize L u) = u := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext x
  change (L : ℂ)⁻¹ * ((L : ℂ) * u.val.toFun (L * (x / L))) = u.val.toFun x
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [mul_div_cancel₀ x hL.ne', inv_mul_cancel_left₀ hLC]

theorem periodUnitize_physicalize (L : ℝ) (hL : 0 < L) (v : SmoothPeriodic 1) :
    periodUnitize L (periodPhysicalize L hL v) = v := by
  apply Subtype.ext
  apply NlsGge.InfiniteVolume.SmoothField.ext
  funext y
  change (L : ℂ) * ((L : ℂ)⁻¹ * v.val.toFun (L * y / L)) = v.val.toFun y
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [mul_div_cancel_left₀ y hL.ne', mul_inv_cancel_left₀ hLC]

/-- Continuous functions have genuine interval integrals on both sides of scaling. -/
theorem continuous_integral_unit_scaling (f : ℝ → ℂ) (hf : Continuous f)
    (L : ℝ) (_hL : 0 < L) :
    IntervalIntegrable f volume 0 L ∧
    IntervalIntegrable (fun y => (L : ℂ) * f (L * y)) volume 0 1 ∧
    (∫ y in (0 : ℝ)..1, (L : ℂ) * f (L * y)) = ∫ x in (0 : ℝ)..L, f x := by
  refine ⟨hf.intervalIntegrable _ _,
    (continuous_const.mul (hf.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  simpa only [mul_zero, mul_one, Complex.real_smul] using
    intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) f L

/-- Orthonormal Fourier coefficients acquire `sqrt L`, with the zero mode retained. -/
theorem smoothFourierCoefficients_periodUnitize (L : ℝ) (hL : 0 < L)
    (u : SmoothPeriodic L) (n : ℤ) :
    smoothFourierCoefficients 1 (periodUnitize L u) n =
      (Real.sqrt L : ℂ) * smoothFourierCoefficients L u n := by
  let f : ℝ → ℂ := fun x => u.val.toFun x *
    Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)
  have hf : Continuous f := (smoothPeriodic_contDiff L u).continuous.mul (by fun_prop)
  have hphase (y : ℝ) : physicalFrequency L n * (L * y) = physicalFrequency 1 n * y := by
    dsimp only [physicalFrequency]
    field_simp
  have htransform :
      (∫ y in (0 : ℝ)..1, (L : ℂ) * u.val.toFun (L * y) *
        Complex.exp (-((physicalFrequency 1 n * y : ℝ) : ℂ) * Complex.I)) =
        ∫ x in (0 : ℝ)..L, f x := by
    rw [← (continuous_integral_unit_scaling f hf L hL).2.2]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only [f]
    rw [hphase]
    ring
  change (Real.sqrt 1 : ℂ)⁻¹ *
    (∫ y in (0 : ℝ)..1, (L : ℂ) * u.val.toFun (L * y) *
      Complex.exp (-((physicalFrequency 1 n * y : ℝ) : ℂ) * Complex.I)) = (Real.sqrt L : ℂ) *
    ((Real.sqrt L : ℂ)⁻¹ * ∫ x in (0 : ℝ)..L, f x)
  rw [htransform]
  have hs : (Real.sqrt L : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hL).ne'
  simp only [Real.sqrt_one, Complex.ofReal_one, inv_one, one_mul,
    mul_inv_cancel_left₀ hs]

end NlsGge.Signed.Periodic
