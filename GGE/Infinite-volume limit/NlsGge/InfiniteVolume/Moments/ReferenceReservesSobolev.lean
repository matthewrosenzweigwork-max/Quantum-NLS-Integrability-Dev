import NlsGge.InfiniteVolume.Moments.ReferenceReservesPhysical
import NlsGge.InfiniteVolume.Moments.ReferenceReservesMoments
import NlsGge.Spectral.ChargeJensenSobolev38

/-!
# Physical Sobolev continuity of fixed charges


polynomials extend continuously to a sufficiently high physical Sobolev norm.
The extension below transports the already checked unit-period charge through
literal Fourier coefficient scaling. It agrees with the positive graded charge
on EVERY smooth periodic field. No canonical law or convergence is assumed.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Pilot NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic
open NlsGge.HierarchyRiccati.Core
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

local instance : IsProbabilityMeasure spatialMeasure := by
  unfold spatialMeasure
  infer_instance

/-- A physical-period Sobolev norm controls the unit-frequency Sobolev norm.
The comparison constant depends only on the fixed period and Sobolev order. -/
theorem unit_sobolev_weight_le (L : ℝ) (hL : 0 < L) (m : ℕ) (n : ℤ) :
    sobolevModeWeight (m : ℝ) n ≤
      (1 + (L / (2 * Real.pi)) ^ 2) ^ m * physicalSobolevWeight L m n := by
  rw [sobolevModeWeight_nat38, physicalSobolevWeight, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hn : (n : ℝ) = L / (2 * Real.pi) * physicalFrequency L n := by
    unfold physicalFrequency
    field_simp
  have hn2 := congrArg (fun x : ℝ => x ^ 2) hn
  rw [mul_pow] at hn2
  rw [hn2]
  nlinarith only [sq_nonneg (L / (2 * Real.pi)), sq_nonneg (physicalFrequency L n)]

/-- Exact unitization on Sobolev Fourier coefficients, with amplitude sqrt L. -/
def unitSobolev (L : ℝ) (hL : 0 < L) (m : ℕ)
    (x : PeriodicSobolev L m) : SobolevHilbert (m : ℝ) :=
  Real.sqrt L • weightedRealComparisonContinuous
    (physicalSobolevWeight L m) (sobolevModeWeight (m : ℝ))
    ((1 + (L / (2 * Real.pi)) ^ 2) ^ m) (by positivity)
    (unit_sobolev_weight_le L hL m) x

@[simp] theorem unitSobolev_apply (L : ℝ) (hL : 0 < L) (m : ℕ)
    (x : PeriodicSobolev L m) (n : ℤ) :
    (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from unitSobolev L hL m x) n =
      (Real.sqrt L : ℂ) * (show WeightedHilbert (physicalSobolevWeight L m) from x) n := rfl

theorem continuous_unitSobolev (L : ℝ) (hL : 0 < L) (m : ℕ) :
    Continuous (unitSobolev L hL m) :=
  (continuous_const_smul (Real.sqrt L)).comp
    (weightedRealComparisonContinuous (physicalSobolevWeight L m) (sobolevModeWeight (m : ℝ))
      ((1 + (L / (2 * Real.pi)) ^ 2) ^ m) (by positivity)
      (unit_sobolev_weight_le L hL m)).continuous

/-- Ordinary unit-period Fourier coefficients of a smooth field. This also
pins the representative used by the older Sobolev charge extension. -/
theorem smooth_unit_fourier (v : SmoothPeriodic 1) (n : ℤ) :
    physicalFourier (ContinuousMap.toLp 2 spatialMeasure ℂ
      (riccatiSmoothPeriodicLiftContinuousMapRecovery30First v.val.toFun
        (smoothPeriodic_contDiff 1 v).continuous v.property)) n =
      smoothFourierCoefficients 1 v n := by
  rw [physicalFourier_liftContinuousMap_eq_fourierCoeffOnRecovery30First,
    fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smoothFourierCoefficients, Real.sqrt_one,
    Complex.ofReal_one, inv_one, one_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [fourier_coe_apply, physicalFrequency, div_one, smul_eq_mul]
  rw [mul_comm (v.val.toFun x)]
  congr 2
  push_cast
  ring

/-- Unitization preserves the actual smooth field coefficients. -/
theorem unitSobolev_smooth_coefficients (L : ℝ) (hL : 0 < L) (m : ℕ)
    (u : SmoothPeriodic L) (n : ℤ) :
    (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from
      unitSobolev L hL m (physicalSobolevEmbedding L hL m u)) n =
      physicalFourier (ContinuousMap.toLp 2 spatialMeasure ℂ
        (riccatiSmoothPeriodicLiftContinuousMapRecovery30First
          (periodUnitize L u).val.toFun
          (smoothPeriodic_contDiff 1 (periodUnitize L u)).continuous
          (periodUnitize L u).property)) n := by
  rw [smooth_unit_fourier, smoothFourierCoefficients_periodUnitize L hL, unitSobolev_apply]
  rfl

/-- The older local Riccati charge equals the literal positive graded charge
on every smooth period-one field, without a spectral or Birkhoff assumption. -/
theorem localCharge_eq_positive (v : SmoothPeriodic 1) (j : ℕ) :
    localCharge38 v.val.toFun j = periodCharge j 1 v.val.toFun := by
  unfold localCharge38
  simp_rw [NlsGge.Signed.CIProof.charge_integrand_eq]
  rw [intervalIntegral.integral_const_mul,
    ← periodCharge_eq_riccati one_pos (smoothPeriodic_contDiff 1 v) v.property,
    Complex.ofReal_re]

/-- The continuous charge extension at physical period L. Its total body uses
only the already realized Sobolev charge; agreement is proved below. -/
def physicalChargeSobolev (L : ℝ) (hL : 0 < L) (m j : ℕ)
    (_hm : 1 ≤ m) (_hj : j ≤ m) (x : PeriodicSobolev L m) : ℝ :=
  chargeSobolev38 (m + 1) j (unitSobolev L hL m x) / L ^ (2 * j + 1)

theorem continuous_physicalChargeSobolev (L : ℝ) (hL : 0 < L) (m j : ℕ)
    (hm : 1 ≤ m) (hj : j ≤ m) : Continuous (physicalChargeSobolev L hL m j hm hj) :=
  ((continuous_chargeSobolev38 (m + 1) j (by omega)).comp
    (continuous_unitSobolev L hL m)).div_const _

/-- Exact realization on the physical smooth carrier, with the charge's
L^(2j+1) scaling and no coefficient or frequency normalization change. -/
theorem physicalChargeSobolev_smooth (L : ℝ) (hL : 0 < L) (m j : ℕ)
    (hm : 1 ≤ m) (hj : j ≤ m) (u : SmoothPeriodic L) :
    physicalChargeSobolev L hL m j hm hj (physicalSobolevEmbedding L hL m u) =
      periodCharge j L u.val.toFun := by
  have hcharge := chargeSobolev38_smooth (m + 1) j (by omega) (by omega)
    (periodUnitize L u).val.toFun (smoothPeriodic_contDiff 1 (periodUnitize L u))
    (periodUnitize L u).property
    (unitSobolev L hL m (physicalSobolevEmbedding L hL m u))
    (unitSobolev_smooth_coefficients L hL m u)
  unfold physicalChargeSobolev
  rw [hcharge, localCharge_eq_positive, periodCharge_periodUnitize L hL,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hL.ne')]

/-- Every fixed finite charge exponential is continuous in a common high
Sobolev space. Repeated indices and the empty list are included. -/
theorem continuous_exp_physicalCharges (L : ℝ) (hL : 0 < L) (m r : ℕ)
    (J : Fin r → ℕ) (t : Fin r → ℝ) (hm : 1 ≤ m) (hJ : ∀ i, J i ≤ m) :
    Continuous (fun x : PeriodicSobolev L m =>
      Real.exp (∑ i, t i * physicalChargeSobolev L hL m (J i) hm (hJ i) x)) :=
  Real.continuous_exp.comp (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_physicalChargeSobolev L hL m (J i) hm (hJ i)))

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
