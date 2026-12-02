import LiebLiniger.FixedPeriod.Conditional.Nls004G26Defs
import LiebLiniger.FixedPeriod.Conditional.Nls004G01

/-!
# NLS-004 G26a, G26b, G26c: representative, coefficients and energy equality (SUPPORT-ONLY, author Nls004G26Core)

* G26a: `planeRealL` is smooth, `L`-periodic, represents `periodFourierFieldL2 L N z`, and
  `L * planeRealL L N z (L y) = planeReal N (√L z) y`; `localCharge38 = localCharge`.
* G26b: `geom (1/L) (c/L) = NLS003.rescaledCoeff L c`, with the corresponding `alpha`, `V`, `rate` identities.
* G26c: `geomEnergy (1/L) (c/L) N (√L z) = energyL L c N z`, termwise, with no bound on `c`.

No new hypothesis; no integral is involved.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.HierarchyRiccati.Core
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ContDiff

/-! ### G26a -/

theorem contDiff_planeRealL (L : ℝ) (N : ℕ) (z : FourierPlane N) :
    ContDiff ℝ ∞ (planeRealL L N z) := by
  unfold planeRealL
  apply ContDiff.sum
  intro i _
  apply contDiff_const.mul
  apply contDiff_const.mul
  apply ContDiff.cexp
  apply ContDiff.div_const
  exact contDiff_const.mul Complex.ofRealCLM.contDiff

theorem periodic_planeRealL (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierPlane N) :
    Function.Periodic (planeRealL L N z) L := by
  intro x
  unfold planeRealL
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have h : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (modeIndex N i : ℂ) * ((x + L : ℝ) : ℂ) / (L : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (modeIndex N i : ℂ) * (x : ℂ) / (L : ℂ)) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (modeIndex N i : ℂ) * ((x + L : ℝ) : ℂ) / (L : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (modeIndex N i : ℂ) * (x : ℂ) / (L : ℂ) +
          (modeIndex N i : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h]

theorem periodFourierFieldL2_eq_smooth (L : ℝ) [Fact (0 < L)] (N : ℕ) (z : FourierPlane N) :
    periodFourierFieldL2 L N z =
      smoothPeriodL2 L (planeRealL L N z) (contDiff_planeRealL L N z)
        (periodic_planeRealL L Fact.out N z) := by
  apply Lp.ext
  filter_upwards [periodFourierFieldL2_coeFn_ae L N z,
    smoothPeriodL2_coeFn L (planeRealL L N z) (contDiff_planeRealL L N z)
      (periodic_planeRealL L Fact.out N z)] with x h1 h2
  rw [h1, h2]
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [LLFPCond_aux_F7_liftIoc_coe L (planeRealL L N z) (periodic_planeRealL L Fact.out N z) t]
  unfold planeRealL
  simp only [fourier_coe_apply]

theorem planeRealL_scaled (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierPlane N) (y : ℝ) :
    (L : ℂ) * planeRealL L N z (L * y) =
      planeReal N (fun i => (Real.sqrt L : ℂ) * z i) y := by
  have hsq : (L : ℂ) = (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  have hsqrt : (Real.sqrt L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  unfold planeRealL planeReal planeField
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (modeIndex N i : ℂ) * ((L * y : ℝ) : ℂ) / (L : ℂ)) =
      fourier (modeIndex N i) (y : PhysicalCircle) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  rw [hexp, hsq]
  have : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) * (z i * ((Real.sqrt L : ℂ)⁻¹ *
      fourier (modeIndex N i) (y : PhysicalCircle))) =
      (Real.sqrt L : ℂ) * z i * fourier (modeIndex N i) (y : PhysicalCircle) := by
    field_simp
  exact this

theorem localCharge38_eq (u : ℝ → ℂ) (j : ℕ) :
    localCharge38 u j = LiebLiniger.FixedPeriod.TraceIdentities.localCharge u j := rfl

/-! ### G26b -/

theorem geom_inv_eq (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) :
    geom (1 / L) (fun j => c j / L) = NLS003.rescaledCoeff L c := by
  funext j
  rw [NLS003.rescaledCoeff_eq_inv_pow L hL]
  simp only [geom, one_div, inv_pow]
  rw [pow_succ]
  have hL0 : L ≠ 0 := hL.ne'
  have hp : L ^ (2 * j) ≠ 0 := pow_ne_zero _ hL0
  field_simp

theorem alpha_inv_eq (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (j : ℕ) :
    alpha (1 / L) (fun j => c j / L) j = coefficient (NLS003.rescaledCoeff L c) j := by
  have h := geom_inv_eq L hL c
  have hj : alpha (1 / L) (fun j => c j / L) j =
      geom (1 / L) (fun j => c j / L) j / ((Nat.factorial j : ℝ)) ^ 4 := rfl
  rw [hj, h]
  rfl

theorem V_inv_eq (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (r : ℝ) :
    V (1 / L) (fun j => c j / L) r = weight c (r / L) / L := by
  rw [V_def, ← weight_geom_eq_dilated, geom_inv_eq L hL, NLS003.weight_rescaled L hL,
    inv_mul_eq_div]

theorem rate_inv_eq (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (n : ℤ) :
    rate (1 / L) (fun j => c j / L) n = weight c (2 * Real.pi * (n : ℝ) / L) / L :=
  V_inv_eq L hL c _

/-! ### G26c -/

theorem geomEnergy_scale (L : ℝ) (hL : 0 < L) (c : ℕ → ℝ) (N : ℕ) (z : FourierPlane N) :
    geomEnergy (1 / L) (fun j => c j / L) N (fun i => (Real.sqrt L : ℂ) * z i) =
      energyL L c N z := by
  have hfun : planeReal N (fun i => (Real.sqrt L : ℂ) * z i) =
      fun y => (L : ℂ) * planeRealL L N z (L * y) :=
    funext fun y => (planeRealL_scaled L hL N z y).symm
  have hterm : ∀ j : ℕ, geomEnergyTerm (1 / L) (fun j => c j / L) N
        (fun i => (Real.sqrt L : ℂ) * z i) j =
      coefficient (NLS003.rescaledCoeff L c) j *
        LiebLiniger.FixedPeriod.TraceIdentities.localCharge
          (fun y : ℝ => (L : ℂ) * planeRealL L N z (L * y)) j := by
    intro j
    rw [geomEnergyTerm_def, alpha_inv_eq L hL, hfun]
    rfl
  unfold geomEnergy
  rw [tsum_congr hterm, NLS003.exponent_tsum_eq L hL c _ (contDiff_planeRealL L N z)]
  rfl

end LiebLiniger.FixedPeriod.Conditional.Nls004

end
