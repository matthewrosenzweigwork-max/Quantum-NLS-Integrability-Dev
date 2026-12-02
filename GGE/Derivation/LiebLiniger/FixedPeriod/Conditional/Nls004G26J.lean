import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention
import NlsGge.Sobolev.FiniteFourier

/-!
# NLS-004 G26J: coefficient map and real Jacobian (SUPPORT-ONLY, author Nls004G26J)

Coefficient-map and volume-scaling sublemma of the G26 Fourier-volume transport
(`nls004-gap/TASKS.md`, G26). Nothing here is a raw-integral identity: those need
G01/G05/G06 and are NOT proved in this file.

Existing names used (no new hypothesis, no new axiom):

* `NlsGge.Pilot.FourierPlane N = Fin (2N+1) → ℂ`, `NlsGge.Pilot.modeIndex`,
  `NlsGge.Pilot.planeVolume N` (ordinary product complex volume),
  `NlsGge.Pilot.planeField`, `NlsGge.Pilot.planeL2 N z` (the period-one finite Fourier
  field, i.e. the literal `FourierField 1 N z` of the plan).
* `LiebLiniger.FixedPeriod.Quantum.physicalFourierMode L m`: the normalized physical mode
  `L^(-1/2) exp(2π i m x / L)` in length-`L` volume (with `physicalFourierMode_coeFn`).
* `LiebLiniger.FixedPeriod.Quantum.periodRescaledPhysicalPotential L`: the literal
  unit-period rescaling `S_L u(y) = L * u(L * y)` (with `periodRescaledPhysicalPotential_coeFn`).
  The Lp-CLM `periodPhysicalRescalingCLM L` is NOT imported here: its source file imports
  `LiebLiniger.FixedPeriod.Quantum.PeriodPotentialMassScaling`, which is absent from git.

New definition (this file only): `periodFourierFieldL2 L N z`, the period-`L` finite
Fourier field `∑ i, z i • physicalFourierMode L (modeIndex N i)`.

Main statements:

* `periodRescaledPhysicalPotential_periodFourierFieldL2`:
  `S_L (periodFourierFieldL2 L N z) = planeL2 N (fun i => √L * z i)` for `0 < L`.
* `planeVolume_map_sqrt_mul`:
  `Measure.map (fun z i => √L * z i) (planeVolume N) = ENNReal.ofReal (L^(-(2N+1))) • planeVolume N`.
* `lintegral_planeVolume_comp_sqrt_mul`: the lintegral form of the same change of variables.
* `planeVolume_map_sqrt_mul_zero`: the `N = 0` regression case.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge.Pilot LiebLiniger.FixedPeriod.Quantum

/-- The period-`L` finite Fourier field `∑ i, z i • e_{m_i}` with `m_i = modeIndex N i` and
`e_m = physicalFourierMode L m` the normalized physical mode in length-`L` volume. -/
def periodFourierFieldL2 (L : ℝ) [Fact (0 < L)] (N : ℕ) (z : FourierPlane N) :
    Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  ∑ i : Fin (2 * N + 1), z i • physicalFourierMode L (modeIndex N i)

/-- Pointwise (a.e.) formula for the period-`L` finite Fourier field:
`x ↦ ∑ i, z i * (√L⁻¹ * exp(2π i m_i x / L))`. -/
theorem periodFourierFieldL2_coeFn_ae (L : ℝ) [Fact (0 < L)] (N : ℕ) (z : FourierPlane N) :
    periodFourierFieldL2 L N z =ᵐ[(volume : Measure (AddCircle L))]
      fun x : AddCircle L => ∑ i : Fin (2 * N + 1),
        z i * ((Real.sqrt L : ℂ)⁻¹ * fourier (T := L) (modeIndex N i) x) := by
  have hterm : ∀ᵐ x ∂(volume : Measure (AddCircle L)), ∀ i : Fin (2 * N + 1),
      ⇑(z i • physicalFourierMode L (modeIndex N i)) x =
        z i * ((Real.sqrt L : ℂ)⁻¹ * fourier (T := L) (modeIndex N i) x) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_smul (z i) (physicalFourierMode L (modeIndex N i)),
      physicalFourierMode_coeFn L (modeIndex N i)] with x h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (2 * N + 1)))
    (fun i : Fin (2 * N + 1) => z i • physicalFourierMode L (modeIndex N i)), hterm] with x hx1 hx2
  rw [periodFourierFieldL2, hx1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx2 i

/-- Scalar cancellation used in the coefficient-map identity: `(√L)² · (√L⁻¹ · c)`-type term. -/
private theorem sqrt_scalar_cancel (a b c : ℂ) (ha : a ≠ 0) :
    a * a * (b * (a⁻¹ * c)) = a * b * c := by
  calc a * a * (b * (a⁻¹ * c)) = a * b * c * (a * a⁻¹) := by ring
    _ = a * b * c := by rw [mul_inv_cancel₀ ha, mul_one]

/-- **G26J coefficient-map identity.** For `0 < L`, all `N` and all coefficients `z`, the
unit-period rescaling `S_L u = L * u(L · )` of the period-`L` finite Fourier field equals the
period-one finite Fourier field with coefficients `√L * z`. -/
theorem periodRescaledPhysicalPotential_periodFourierFieldL2 (L : ℝ) [Fact (0 < L)]
    (N : ℕ) (z : FourierPlane N) :
    periodRescaledPhysicalPotential L (periodFourierFieldL2 L N z) =
      planeL2 N (fun i => (Real.sqrt L : ℂ) * z i) := by
  have hL : 0 < L := Fact.out
  have hsq : (L : ℂ) = (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  have hsqrt : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  -- Pointwise identity after the dilation `y ↦ L y`; the period-`L` Fourier phase equals
  -- the unit-period phase at the same point of the circle.
  have key : ∀ y : AddCircle (1 : ℝ),
      (L : ℂ) * (∑ i : Fin (2 * N + 1), z i *
        ((Real.sqrt L : ℂ)⁻¹ * fourier (T := L) (modeIndex N i) (periodDilationEquiv L y))) =
      ∑ i : Fin (2 * N + 1), ((Real.sqrt L : ℂ) * z i) * fourier (modeIndex N i) y := by
    intro y
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [periodDilationEquiv_apply_coe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : fourier (T := L) (modeIndex N i) ((L * t : ℝ) : AddCircle L) =
        fourier (T := (1 : ℝ)) (modeIndex N i) (t : AddCircle (1 : ℝ)) := by
      rw [fourier_coe_apply, fourier_coe_apply]
      congr 1
      have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      push_cast
      field_simp
    rw [hexp, hsq]
    exact sqrt_scalar_cancel _ _ _ hsqrt
  -- Almost everywhere on the length-`L` circle, then transported by the dilation.
  have hU : periodFourierFieldL2 L N z =ᵐ[(AddCircle.haarAddCircle : Measure (AddCircle L))]
      fun x : AddCircle L => ∑ i : Fin (2 * N + 1),
        z i * ((Real.sqrt L : ℂ)⁻¹ * fourier (T := L) (modeIndex N i) x) := by
    have hae : MeasureTheory.ae (volume : Measure (AddCircle L)) =
        MeasureTheory.ae (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle,
        Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hL).ne']
    have h := periodFourierFieldL2_coeFn_ae L N z
    rw [hae] at h
    exact h
  have hae : ∀ᵐ y ∂(AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))),
      periodRescaledPhysicalPotential L (periodFourierFieldL2 L N z) y =
        planeL2 N (fun i => (Real.sqrt L : ℂ) * z i) y := by
    filter_upwards [periodRescaledPhysicalPotential_coeFn L (periodFourierFieldL2 L N z),
      (periodDilationEquiv_measurePreserving_haar L).quasiMeasurePreserving.ae_eq_comp hU,
      planeL2_ae N (fun i => (Real.sqrt L : ℂ) * z i)] with y hy1 hy2 hy3
    rw [hy1, hy3]
    simp only [Function.comp_apply] at hy2
    rw [hy2]
    simp only [planeField]
    exact key y
  exact Lp.ext hae

/-- The real dimension of the finite Fourier plane is `2 (2N+1)`. -/
theorem finrank_fourierPlane (N : ℕ) : Module.finrank ℝ (FourierPlane N) = 2 * (2 * N + 1) := by
  rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  simp [mul_comm]

/-- The product complex volume on the finite Fourier plane is an additive Haar measure. -/
instance planeVolume_isAddHaarMeasure (N : ℕ) : (planeVolume N).IsAddHaarMeasure := by
  unfold planeVolume
  infer_instance

/-- **G26J real Jacobian (form proved).** For `L > 0`, the linear map `z ↦ √L · z` on the
finite Fourier plane (real dimension `2(2N+1)`) pushes the ordinary product complex volume
forward to `L^(-(2N+1))` times itself. Scalars are complex: `z ↦ (√L : ℂ) · z i` coordinatewise.
The exponent is the integer `-(2N+1)`; the factor is `ENNReal.ofReal` of a positive real. -/
theorem planeVolume_map_sqrt_mul (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measure.map (fun z : FourierPlane N => fun i : Fin (2 * N + 1) => (Real.sqrt L : ℂ) * z i)
      (planeVolume N) =
      ENNReal.ofReal (L ^ (-(2 * (N : ℤ) + 1))) • planeVolume N := by
  have hr : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hfun : (fun z : FourierPlane N => fun i : Fin (2 * N + 1) => (Real.sqrt L : ℂ) * z i) =
      fun z : FourierPlane N => Real.sqrt L • z := by
    funext z i
    rw [Pi.smul_apply, Complex.real_smul]
  have hpow : Real.sqrt L ^ (2 * (2 * N + 1)) = L ^ (2 * N + 1) := by
    rw [pow_mul, Real.sq_sqrt hL.le]
  have hzpow : L ^ (-(2 * (N : ℤ) + 1)) = (L ^ (2 * N + 1))⁻¹ := by
    rw [show -(2 * (N : ℤ) + 1) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
  rw [hfun, Measure.map_addHaar_smul (planeVolume N) hr, finrank_fourierPlane, hpow, hzpow,
    abs_of_pos (inv_pos.mpr (pow_pos hL _))]

/-- Lintegral form of the same change of variables: for measurable `f ≥ 0`,
`∫⁻ f(√L·z) dz = L^(-(2N+1)) ∫⁻ f dz` over the ordinary product complex volume. -/
theorem lintegral_planeVolume_comp_sqrt_mul (L : ℝ) (hL : 0 < L) (N : ℕ)
    (f : FourierPlane N → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f (fun i : Fin (2 * N + 1) => (Real.sqrt L : ℂ) * z i) ∂(planeVolume N) =
      ENNReal.ofReal (L ^ (-(2 * (N : ℤ) + 1))) * ∫⁻ z, f z ∂(planeVolume N) := by
  have hg : Measurable (fun z : FourierPlane N => fun i : Fin (2 * N + 1) =>
      (Real.sqrt L : ℂ) * z i) := by
    fun_prop
  rw [← lintegral_map hf hg, planeVolume_map_sqrt_mul L hL N, lintegral_smul_measure,
    smul_eq_mul]

/-- `N = 0` regression case of the real Jacobian: the single-mode plane (real dimension `2`)
scales by `L⁻¹`. -/
theorem planeVolume_map_sqrt_mul_zero (L : ℝ) (hL : 0 < L) :
    Measure.map (fun z : FourierPlane 0 => fun i : Fin (2 * 0 + 1) => (Real.sqrt L : ℂ) * z i)
      (planeVolume 0) = ENNReal.ofReal L⁻¹ • planeVolume 0 := by
  rw [planeVolume_map_sqrt_mul L hL 0]
  norm_num

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
