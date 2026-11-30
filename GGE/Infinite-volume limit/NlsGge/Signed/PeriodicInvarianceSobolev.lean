import NlsGge.Signed.PeriodicInvarianceDefinitions

/-! Physical Fourier phases on every H^m, preserving the physical Sobolev norm.
The source Fourier sign is retained: translation multiplies the nth coefficient
by exp(+i ξ_n y). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.InfiniteVolume
open scoped ComplexConjugate ContDiff
namespace NlsGge.Signed.Periodic.Invariance
open CP7FP08Probe NlsGge.Pilot

/-- Unit diagonal phases act on the actual physical Sobolev carrier. -/
def sobolevRotate (L : ℝ) (m : ℕ) (θ : ℤ → ℝ) (v : PeriodicSobolev L m) :
    PeriodicSobolev L m :=
  ⟨fun n => Complex.exp ((θ n : ℂ) * Complex.I) * v.val n, by
    apply (weightedCoordinates_mem_l2_iff _ (fun n => (physicalSobolevWeight_pos L m).out n |>.le) _).mpr
    have hs := (weightedHilbert_hasSum (physicalSobolevWeight L m)
      (show WeightedHilbert (physicalSobolevWeight L m) from v)).summable
    simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] using hs⟩

theorem sobolevRotate_norm (L : ℝ) (m : ℕ) (θ : ℤ → ℝ) (v : PeriodicSobolev L m) :
    ‖sobolevRotate L m θ v‖ = ‖v‖ := by
  have hsq : ‖sobolevRotate L m θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    change ‖(show WeightedHilbert (physicalSobolevWeight L m) from sobolevRotate L m θ v)‖ ^ 2 =
      ‖(show WeightedHilbert (physicalSobolevWeight L m) from v)‖ ^ 2
    rw [weightedHilbert_norm_sq, weightedHilbert_norm_sq]
    apply tsum_congr
    intro n
    simp only [sobolevRotate, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  nlinarith [norm_nonneg (sobolevRotate L m θ v), norm_nonneg v]

def sobolevRotateLinear (L : ℝ) (m : ℕ) (θ : ℤ → ℝ) :
    PeriodicSobolev L m →ₗ[ℝ] PeriodicSobolev L m where
  toFun := sobolevRotate L m θ
  map_add' u v := by
    apply Subtype.ext; funext n
    change _ * (u.val n + v.val n) = _ * u.val n + _ * v.val n
    ring
  map_smul' c v := by
    apply Subtype.ext; funext n
    change _ * ((c : ℂ) * v.val n) = (c : ℂ) * (_ * v.val n)
    ring

theorem continuous_sobolevRotate (L : ℝ) (m : ℕ) (θ : ℤ → ℝ) :
    Continuous (sobolevRotate L m θ) :=
  ((sobolevRotateLinear L m θ).mkContinuous 1 (by
    intro v
    change ‖sobolevRotate L m θ v‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact (sobolevRotate_norm L m θ v).le)).continuous

/-- Exact orthonormal Fourier action of a constant physical phase. -/
theorem smoothFourierCoefficients_phase (L α : ℝ) (u : SmoothPeriodic L) (n : ℤ) :
    smoothFourierCoefficients L (phaseRotate L α u) n =
      Complex.exp ((α : ℂ) * Complex.I) * smoothFourierCoefficients L u n := by
  have hi : IntervalIntegrable (fun x => u.val.toFun x *
      Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) volume 0 L :=
    ((smoothPeriodic_contDiff L u).continuous.mul (by fun_prop)).intervalIntegrable 0 L
  unfold smoothFourierCoefficients
  change _ * (∫ x in (0 : ℝ)..L, (Complex.exp ((α : ℂ) * Complex.I) * u.val.toFun x) * _) = _
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The continuous Sobolev phase map restricts to the actual smooth phase map. -/
theorem sobolevRotate_phase_embedding (L : ℝ) (hL : 0 < L) (m : ℕ) (α : ℝ)
    (u : SmoothPeriodic L) :
    sobolevRotate L m (fun _ => α) (physicalSobolevEmbedding L hL m u) =
      physicalSobolevEmbedding L hL m (phaseRotate L α u) := by
  apply Subtype.ext; funext n
  exact (smoothFourierCoefficients_phase L α u n).symm

/-- The physical exponential has the period of its integer Fourier mode. -/
theorem frequency_exp_periodic (L : ℝ) (hL : 0 < L) (n : ℤ) :
    Function.Periodic (fun x : ℝ =>
      Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)) L := by
  intro x
  dsimp only
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [show -((physicalFrequency L n * (x + L) : ℝ) : ℂ) * Complex.I =
      -((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I +
        (-n : ℤ) * (2 * Real.pi * Complex.I) by
    unfold physicalFrequency; push_cast; field_simp; ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact positive translation phase for the negative-sign Fourier transform. -/
theorem smoothFourierCoefficients_translate (L : ℝ) (hL : 0 < L) (y : ℝ)
    (u : SmoothPeriodic L) (n : ℤ) :
    smoothFourierCoefficients L (periodTranslate L y u) n =
      Complex.exp (((physicalFrequency L n * y : ℝ) : ℂ) * Complex.I) *
        smoothFourierCoefficients L u n := by
  let f : ℝ → ℂ := fun x => u.val.toFun x *
    Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I)
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b =>
    ((smoothPeriodic_contDiff L u).continuous.mul (by fun_prop)).intervalIntegrable a b
  have hp : Function.Periodic f L := by
    intro x
    exact congrArg₂ (· * ·) (u.property x) (frequency_exp_periodic L hL n x)
  have hshift : (∫ x in (0 : ℝ)..L, f (x + y)) = ∫ x in (0 : ℝ)..L, f x := by
    have _h := (hi y (L + y)).comp_add_right y
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm L y] using hp.intervalIntegral_add_eq y 0
  have he (x : ℝ) : u.val.toFun (x + y) *
      Complex.exp (-((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((physicalFrequency L n * y : ℝ) : ℂ) * Complex.I) * f (x + y) := by
    dsimp [f]
    rw [show -((physicalFrequency L n * ((x + y) : ℝ) : ℝ) : ℂ) * Complex.I =
        -((physicalFrequency L n * x : ℝ) : ℂ) * Complex.I -
          ((physicalFrequency L n * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub]
    have hne := Complex.exp_ne_zero (((physicalFrequency L n * y : ℝ) : ℂ) * Complex.I)
    field_simp
  unfold smoothFourierCoefficients
  change _ * (∫ x in (0 : ℝ)..L, u.val.toFun (x + y) * _) = _
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, hshift]
  ring

/-- Every H^m translation is continuous and agrees with physical translation. -/
theorem sobolevRotate_translate_embedding (L : ℝ) (hL : 0 < L) (m : ℕ) (y : ℝ)
    (u : SmoothPeriodic L) :
    sobolevRotate L m (fun n => physicalFrequency L n * y) (physicalSobolevEmbedding L hL m u) =
      physicalSobolevEmbedding L hL m (periodTranslate L y u) := by
  apply Subtype.ext; funext n
  exact (smoothFourierCoefficients_translate L hL y u n).symm
end NlsGge.Signed.Periodic.Invariance
