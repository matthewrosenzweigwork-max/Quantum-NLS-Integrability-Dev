/-
CONDITIONAL `LLFP-Q1-024`, contract-free core (support-only, no ledger credit): the transfer symbol on the nonreal plane in terms of
the full-plane quasimomentum.  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.980-984 (end of the proof of `fld:lem:transferlimit`): "Equations `fld:eq:kclass` and `fld:eq:tauDelta`, and evenness of cosine".

* Q1-009 (EXACT, `transferSymbolSeries_eq_rawDiscriminant`): `tau_zeta(u) = Delta_u(-zeta/2)` (`fld:eq:tauDelta`), with the literal source
  transfer symbol `transferSymbolSeries L zeta u`.
* F0-011 / EXT-QUASIMOMENTUM (EXACT, `rescaledPeriodQuasimomentum_full_trace` for `Im > 0` and `rescaledPeriodQuasimomentum_lower_full_trace`
  for `Im < 0`): `Delta_u(lam) = 2 cos(L k_u(lam))`, `k_u = q1024QuasimomentumFull L u` (Q1-023).
* Evenness of the cosine, with Q1-023's `L k_u(-zeta/2) = -L zeta/2 + C_u(zeta)`, gives `tau_zeta(u) = 2 cos(L zeta/2 - C_u(zeta))`.
No contract field enters this module (the Q1-023 identity is used in its `H^1`-domain form `LLFPQ1024_Q1023copy_of_H1`).
-/
import LiebLiniger.FixedPeriod.Conditional.Q1020Core
import LiebLiniger.FixedPeriod.Conditional.Q1023Domain
import LiebLiniger.FixedPeriod.Spectral.PeriodQuasimomentumCauchyAndLabelsWhole
import LiebLiniger.FixedPeriod.Quantum.TransferSymbolRawDiscriminant
import LiebLiniger.FixedPeriod.Spectral.PeriodQuasimomentumLowerCauchy

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ComplexConjugate

 






section Defs

variable (L : ℝ) [Fact (0 < L)]

/-- The period-`L` quasimomentum `k_u` on `C \ R`: the F0-005 branch on the upper half-plane and its Schwarz reflection
on the lower half-plane (source l.252 "the corresponding lower half-plane representation is obtained by reflection"). -/
def q1024QuasimomentumFull (u : LLFPPeriodPhysicalL2 L) (lam : ℂ) : ℂ :=
  if 0 < lam.im then rescaledPeriodQuasimomentum L u lam
  else conj (rescaledPeriodQuasimomentum L u (conj lam))

end Defs

section Main

variable (L : ℝ) [Fact (0 < L)] (u : LLFPPeriodPhysicalL2 L)

/-- The F0-011 Cauchy representation of the full-plane quasimomentum at any nonreal point (upper branch directly, lower
branch by the reflection clause of F0-011). -/
theorem LLFPCond_aux_Q1024copy_full_cauchy
    (hu : SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)))
    (z : ℂ) (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) ∧
    q1024QuasimomentumFull L u z = z +
      (1 / Real.pi : ℂ) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z) := by
  rcases lt_or_gt_of_ne hz with h | h
  · have hn : ¬ (0 < z.im) := not_lt.2 h.le
    unfold q1024QuasimomentumFull
    rw [if_neg hn]
    exact rescaledPeriodQuasimomentum_lower_cauchy L u hu z h
  · unfold q1024QuasimomentumFull
    rw [if_pos h]
    exact rescaledPeriodQuasimomentum_upper_cauchy L u hu z h

/-- The density of `sigma_u` is a continuous nonnegative function: `ofReal` is the identity on it. -/
theorem LLFPCond_aux_Q1024copy_density_measurable :
    Measurable (fun r : ℝ => ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2))) := by
  have hc : Continuous (fun r : ℝ => (L / Real.pi) * rescaledPeriodHeight L u (-r / 2)) :=
    continuous_const.mul ((LLFPCond_aux_F12_height_continuous L u).comp (continuous_neg.div_const 2))
  exact hc.measurable.ennreal_ofReal

theorem LLFPCond_aux_Q1024copy_density_nonneg (r : ℝ) :
    0 ≤ (L / Real.pi) * rescaledPeriodHeight L u (-r / 2) := by
  have hL : 0 < L := Fact.out
  exact mul_nonneg (div_nonneg hL.le Real.pi_pos.le) (LLFPCond_aux_F12_height_nonneg L u _)

/-- Pointwise algebra of the change of variables: `(L/pi) v(t) (zeta + 2t)^(-1) * 2 = (L/pi) v(t)/(t - (-zeta/2))`. -/
theorem LLFPCond_aux_Q1024copy_pointwise (ζ : ℂ) (t : ℝ) :
    ((((L / Real.pi) * rescaledPeriodHeight L u (-(-2 * t) / 2) : ℝ) : ℂ) *
        (ζ - ((-2 * t : ℝ) : ℂ))⁻¹) =
      (1 / 2 : ℂ) * (((L : ℂ) / Real.pi) * ((rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - (-ζ / 2)))) := by
  have h1 : -(-2 * t) / 2 = t := by ring
  have h2 : (ζ - ((-2 * t : ℝ) : ℂ)) = 2 * ((t : ℂ) - (-ζ / 2)) := by push_cast; ring
  rw [h1, h2, mul_inv, div_eq_mul_inv]
  push_cast
  ring

/-- The Cauchy transform of the reflected root measure is `(L/pi)` times the `F0-011` Cauchy integral at `-zeta/2`:
the real change of variables `r = -2 t` (no hypothesis on `zeta`, no integrability needed). -/
theorem LLFPCond_aux_Q1024copy_cauchy_eq (ζ : ℂ) :
    cauchyTransform (reflectedGapMeasure L u) ζ =
      ((L : ℂ) / Real.pi) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - (-ζ / 2)) := by
  unfold cauchyTransform reflectedGapMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (LLFPCond_aux_Q1024copy_density_measurable L u)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hG : (fun r : ℝ => (ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2))).toReal •
        (ζ - (r : ℂ))⁻¹) =
      fun r : ℝ => ((((L / Real.pi) * rescaledPeriodHeight L u (-r / 2) : ℝ) : ℂ) * (ζ - (r : ℂ))⁻¹) := by
    funext r
    rw [ENNReal.toReal_ofReal (LLFPCond_aux_Q1024copy_density_nonneg L u r), Complex.real_smul]
  rw [hG]
  set G : ℝ → ℂ := fun r : ℝ => ((((L / Real.pi) * rescaledPeriodHeight L u (-r / 2) : ℝ) : ℂ) *
    (ζ - (r : ℂ))⁻¹) with hGdef
  have hscale : ∫ x : ℝ, G (-2 * x) = |(-2 : ℝ)⁻¹| • ∫ y : ℝ, G y := Measure.integral_comp_mul_left G (-2)
  have hint : ∫ x : ℝ, G (-2 * x) =
      (1 / 2 : ℂ) * (((L : ℂ) / Real.pi) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - (-ζ / 2))) := by
    have : (fun x : ℝ => G (-2 * x)) = fun x : ℝ =>
        (1 / 2 : ℂ) * (((L : ℂ) / Real.pi) * ((rescaledPeriodHeight L u x : ℂ) / ((x : ℂ) - (-ζ / 2)))) := by
      funext x
      exact LLFPCond_aux_Q1024copy_pointwise L u ζ x
    rw [this, integral_const_mul, integral_const_mul]
  have habs : |(-2 : ℝ)⁻¹| = (1 / 2 : ℝ) := by
    rw [abs_inv, abs_neg, abs_two]; norm_num
  rw [hint, habs] at hscale
  have hs : ∫ y : ℝ, G y = 2 * (∫ x : ℝ, G (-2 * x)) := by
    rw [hint]
    have h3 : ((1 / 2 : ℝ) • ∫ y : ℝ, G y) =
        (1 / 2 : ℂ) * ∫ y : ℝ, G y := by
      rw [Complex.real_smul]; push_cast; ring
    rw [h3] at hscale
    have h4 := hscale.symm
    linear_combination (2 : ℂ) * h4
  rw [hs, hint]
  ring

/-- **LLFP-Q1-023, contract-free form**: on the explicit `H^1` domain of F0-011, for nonreal `zeta`,
`L k_u(-zeta/2) = -L zeta/2 + C(zeta)` with `C(zeta) = int (zeta - r)^(-1) sigma_u(dr)`,
`sigma_u(dr) = (L/pi) v_u(-r/2) dr`. -/
theorem LLFPQ1024_Q1023copy_of_H1
    (hu : SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)))
    (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    (L : ℂ) * q1024QuasimomentumFull L u (-ζ / 2) =
      -(L : ℂ) * ζ / 2 + cauchyTransform (reflectedGapMeasure L u) ζ := by
  have hz : (-ζ / 2).im ≠ 0 := by
    simpa only [Complex.div_ofNat_im, Complex.neg_im, neg_div, neg_ne_zero] using
      (div_ne_zero hζ two_ne_zero : ζ.im / 2 ≠ 0)
  rw [(LLFPCond_aux_Q1024copy_full_cauchy L u hu _ hz).2, LLFPCond_aux_Q1024copy_cauchy_eq]
  ring

end Main

section Core

variable (L : ℝ) [Fact (0 < L)]

/-- `Delta_u(lam) = 2 cos(L k_u(lam))` on all of `C \ R`, for the full-plane quasimomentum (upper half-plane: F0-011; lower: reflection). -/
theorem periodRawDiscriminant_eq_two_cos_full (u : LLFPPeriodPhysicalL2 L) {lam : ℂ} (hlam : lam.im ≠ 0) :
    periodRawDiscriminant L u lam = 2 * Complex.cos ((L : ℂ) * q1024QuasimomentumFull L u lam) := by
  rcases lt_or_gt_of_ne hlam with h | h
  · have h' : ¬ 0 < lam.im := not_lt.2 h.le
    rw [q1024QuasimomentumFull, if_neg h']
    exact rescaledPeriodQuasimomentum_lower_full_trace L u lam h
  · rw [q1024QuasimomentumFull, if_pos h]
    exact rescaledPeriodQuasimomentum_full_trace L u lam h

/-- Q1-009 + F0-011: `tau_zeta(u) = 2 cos(L k_u(-zeta/2))` for nonreal `zeta`. -/
theorem transferSymbolSeries_eq_two_cos_full (u : LLFPPeriodPhysicalL2 L) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    transferSymbolSeries L ζ u = 2 * Complex.cos ((L : ℂ) * q1024QuasimomentumFull L u (-ζ / 2)) := by
  have hne : (-ζ / 2).im ≠ 0 := by
    simpa only [Complex.div_ofNat_im, Complex.neg_im, neg_div, ne_eq, neg_eq_zero, div_eq_zero_iff,
      OfNat.ofNat_ne_zero, or_false] using hζ
  rw [transferSymbolSeries_eq_rawDiscriminant L ζ u]
  exact periodRawDiscriminant_eq_two_cos_full L u hne

/-- **Evenness step** (contract-free, on the explicit `H^1` domain of F0-011): `tau_zeta(u) = 2 cos(L zeta/2 - C_u(zeta))`,
`C_u(zeta) = int (zeta - r)^(-1) d sigma_u(r)`. -/
theorem transferSymbolSeries_eq_two_cos_of_H1 (u : LLFPPeriodPhysicalL2 L)
    (hu : SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)))
    {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    transferSymbolSeries L ζ u =
      2 * Complex.cos ((L : ℂ) * ζ / 2 - cauchyTransform (reflectedGapMeasure L u) ζ) := by
  rw [transferSymbolSeries_eq_two_cos_full L u hζ, LLFPQ1024_Q1023copy_of_H1 L u hu ζ hζ]
  have : -(L : ℂ) * ζ / 2 + cauchyTransform (reflectedGapMeasure L u) ζ =
      -((L : ℂ) * ζ / 2 - cauchyTransform (reflectedGapMeasure L u) ζ) := by ring
  rw [this, Complex.cos_neg]

end Core

end LiebLiniger.FixedPeriod.Conditional
