/-
LLFP-Q1-023, CONDITIONAL on `LLFP-EXT-BIRKHOFF` through the `H^1` domain only (support-only, no ledger credit).

Source l.979-983 (proof of `fld:lem:transferlimit`, last display) with `fld:eq:kclass` (l.248) and `fld:eq:rootmeasure`
(l.822): for nonreal `zeta` and `sigma_E(dr) = (L/pi) v_E(-r/2) dr`,
`L k_E(-zeta/2) = -L zeta/2 + C_E(zeta)`, `C_E(zeta) = int (zeta - r)^(-1) sigma_E(dr)`, "using reflection in the lower
half-plane".

Objects.
* `k_E = periodQuasimomentumFull L u` is the period-`L` quasimomentum on all of `C \ R`: the F0-005/F0-011 branch
  `rescaledPeriodQuasimomentum L u` on `Im > 0` and its Schwarz reflection `conj (k (conj lambda))` on `Im < 0`
  (the "lower half-plane representation obtained by reflection" of source l.252; F0-011 states the Cauchy formula
  for exactly this reflected value).
* `sigma_E = reflectedGapMeasure L u` (F0-012, `sp:eq:sigma`), `v_E = rescaledPeriodHeight L u`.
* `C_E = cauchyTransform sigma_E` is the Bochner integral of `r |-> (zeta - r)^(-1)` against `sigma_E`;
  `LLFPQ1023_integrable` proves that the integrand is `sigma_E`-integrable (so the value is not a totalized junk value).

Proof (source skeleton).  Real change of variables `r = -2 t` through `Measure.integral_comp_mul_left` (absolute Jacobian
`|(-2)^(-1)| = 1/2`, orientation reversal immaterial), the algebra `(zeta - (-2t))^(-1) = (1/2) (t - (-zeta/2))^(-1)`,
and F0-011 (`rescaledPeriodQuasimomentum_upper_cauchy` / `_lower_cauchy`, the reflection step).

Contract usage.  F0-011 holds on the explicit domain `S_L u in H^1`.  For the torus field `u_E` (`|Phi_L(u)_{-m}|^2 = E_m`,
`E` admissible) that domain is DERIVED in `Q1023Domain` from the Sobolev field `sobolev` (BK5) of `LLFPExtBirkhoffContract`.
`LLFPQ1023_of_H1` is the contract-free form (explicit F0-011 domain as hypothesis).
-/
import LiebLiniger.FixedPeriod.Conditional.Q1023Domain
import LiebLiniger.FixedPeriod.Spectral.PeriodQuasimomentumCauchyAndLabelsWhole

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open NlsGge NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ComplexConjugate ENNReal

section Defs

variable (L : ℝ) [Fact (0 < L)]

/-- The period-`L` quasimomentum `k_u` on `C \ R`: the F0-005 branch on the upper half-plane and its Schwarz reflection
on the lower half-plane (source l.252 "the corresponding lower half-plane representation is obtained by reflection"). -/
def periodQuasimomentumFull (u : LLFPPeriodPhysicalL2 L) (lam : ℂ) : ℂ :=
  if 0 < lam.im then rescaledPeriodQuasimomentum L u lam
  else conj (rescaledPeriodQuasimomentum L u (conj lam))

end Defs

/-- The Cauchy transform `C(zeta) = int (zeta - r)^(-1) sigma(dr)` of a measure on `R`. -/
def cauchyTransform (σ : Measure ℝ) (ζ : ℂ) : ℂ :=
  ∫ r : ℝ, ((ζ - (r : ℂ))⁻¹) ∂σ

section Main

variable (L : ℝ) [Fact (0 < L)] (u : LLFPPeriodPhysicalL2 L)

/-- The F0-011 Cauchy representation of the full-plane quasimomentum at any nonreal point (upper branch directly, lower
branch by the reflection clause of F0-011). -/
theorem LLFPCond_aux_Q1023_full_cauchy
    (hu : SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)))
    (z : ℂ) (hz : z.im ≠ 0) :
    Integrable (fun t : ℝ => (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z)) ∧
    periodQuasimomentumFull L u z = z +
      (1 / Real.pi : ℂ) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - z) := by
  rcases lt_or_gt_of_ne hz with h | h
  · have hn : ¬ (0 < z.im) := not_lt.2 h.le
    unfold periodQuasimomentumFull
    rw [if_neg hn]
    exact rescaledPeriodQuasimomentum_lower_cauchy L u hu z h
  · unfold periodQuasimomentumFull
    rw [if_pos h]
    exact rescaledPeriodQuasimomentum_upper_cauchy L u hu z h

/-- The density of `sigma_u` is a continuous nonnegative function: `ofReal` is the identity on it. -/
theorem LLFPCond_aux_Q1023_density_measurable :
    Measurable (fun r : ℝ => ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2))) := by
  have hc : Continuous (fun r : ℝ => (L / Real.pi) * rescaledPeriodHeight L u (-r / 2)) :=
    continuous_const.mul ((LLFPCond_aux_F12_height_continuous L u).comp (continuous_neg.div_const 2))
  exact hc.measurable.ennreal_ofReal

theorem LLFPCond_aux_Q1023_density_nonneg (r : ℝ) :
    0 ≤ (L / Real.pi) * rescaledPeriodHeight L u (-r / 2) := by
  have hL : 0 < L := Fact.out
  exact mul_nonneg (div_nonneg hL.le Real.pi_pos.le) (LLFPCond_aux_F12_height_nonneg L u _)

/-- Pointwise algebra of the change of variables: `(L/pi) v(t) (zeta + 2t)^(-1) * 2 = (L/pi) v(t)/(t - (-zeta/2))`. -/
theorem LLFPCond_aux_Q1023_pointwise (ζ : ℂ) (t : ℝ) :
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
theorem LLFPCond_aux_Q1023_cauchy_eq (ζ : ℂ) :
    cauchyTransform (reflectedGapMeasure L u) ζ =
      ((L : ℂ) / Real.pi) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - (-ζ / 2)) := by
  unfold cauchyTransform reflectedGapMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (LLFPCond_aux_Q1023_density_measurable L u)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hG : (fun r : ℝ => (ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2))).toReal •
        (ζ - (r : ℂ))⁻¹) =
      fun r : ℝ => ((((L / Real.pi) * rescaledPeriodHeight L u (-r / 2) : ℝ) : ℂ) * (ζ - (r : ℂ))⁻¹) := by
    funext r
    rw [ENNReal.toReal_ofReal (LLFPCond_aux_Q1023_density_nonneg L u r), Complex.real_smul]
  rw [hG]
  set G : ℝ → ℂ := fun r : ℝ => ((((L / Real.pi) * rescaledPeriodHeight L u (-r / 2) : ℝ) : ℂ) *
    (ζ - (r : ℂ))⁻¹) with hGdef
  have hscale : ∫ x : ℝ, G (-2 * x) = |(-2 : ℝ)⁻¹| • ∫ y : ℝ, G y := Measure.integral_comp_mul_left G (-2)
  have hint : ∫ x : ℝ, G (-2 * x) =
      (1 / 2 : ℂ) * (((L : ℂ) / Real.pi) * ∫ t : ℝ, (rescaledPeriodHeight L u t : ℂ) / ((t : ℂ) - (-ζ / 2))) := by
    have : (fun x : ℝ => G (-2 * x)) = fun x : ℝ =>
        (1 / 2 : ℂ) * (((L : ℂ) / Real.pi) * ((rescaledPeriodHeight L u x : ℂ) / ((x : ℂ) - (-ζ / 2)))) := by
      funext x
      exact LLFPCond_aux_Q1023_pointwise L u ζ x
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
theorem LLFPQ1023_of_H1
    (hu : SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)))
    (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    (L : ℂ) * periodQuasimomentumFull L u (-ζ / 2) =
      -(L : ℂ) * ζ / 2 + cauchyTransform (reflectedGapMeasure L u) ζ := by
  have hz : (-ζ / 2).im ≠ 0 := by
    simpa only [Complex.div_ofNat_im, Complex.neg_im, neg_div, neg_ne_zero] using
      (div_ne_zero hζ two_ne_zero : ζ.im / 2 ≠ 0)
  rw [(LLFPCond_aux_Q1023_full_cauchy L u hu _ hz).2, LLFPCond_aux_Q1023_cauchy_eq]
  ring

/-- The Cauchy integrand is `sigma_u`-integrable at every nonreal point (so `C_E(zeta)` is a genuine Lebesgue integral). -/
theorem LLFPQ1023_integrable_of_H1
    (hu : SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)))
    (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    Integrable (fun r : ℝ => (ζ - (r : ℂ))⁻¹) (reflectedGapMeasure L u) := by
  have hz : (-ζ / 2).im ≠ 0 := by
    simpa only [Complex.div_ofNat_im, Complex.neg_im, neg_div, neg_ne_zero] using
      (div_ne_zero hζ two_ne_zero : ζ.im / 2 ≠ 0)
  have hI := (LLFPCond_aux_Q1023_full_cauchy L u hu _ hz).1
  unfold reflectedGapMeasure
  rw [integrable_withDensity_iff_integrable_smul' (LLFPCond_aux_Q1023_density_measurable L u)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  set G : ℝ → ℂ := fun r : ℝ => (ENNReal.ofReal ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2))).toReal •
        (ζ - (r : ℂ))⁻¹ with hGdef
  rw [← integrable_comp_mul_left_iff G (by norm_num : (-2 : ℝ) ≠ 0)]
  have hfun : (fun x : ℝ => G (-2 * x)) = fun x : ℝ =>
      (1 / 2 : ℂ) * (((L : ℂ) / Real.pi) * ((rescaledPeriodHeight L u x : ℂ) / ((x : ℂ) - (-ζ / 2)))) := by
    funext x
    simp only [hGdef]
    rw [ENNReal.toReal_ofReal (LLFPCond_aux_Q1023_density_nonneg L u _), Complex.real_smul]
    exact LLFPCond_aux_Q1023_pointwise L u ζ x
  rw [hfun]
  exact (hI.const_mul ((L : ℂ) / Real.pi)).const_mul (1 / 2 : ℂ)

end Main

section Conditional

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **LLFP-Q1-023, finer form** (only the Sobolev part BK5 of the contract is used, for the `H^1` domain of F0-011
of the torus field `u_E`). -/
theorem LLFPQ1023_of_sobolev (hS : LLFPBirkhoffSobolev Φ) {c : ℕ → ℝ} (b : CoefficientBounds c)
    (u : LLFPPeriodPhysicalL2 L) (E : ℤ → ℝ)
    (hEadm : E ∈ LiebLiniger.FixedPeriod.Spectral.admissibleActionSet c L)
    (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    (L : ℂ) * periodQuasimomentumFull L u (-ζ / 2) =
      -(L : ℂ) * ζ / 2 + cauchyTransform (reflectedGapMeasure L u) ζ :=
  LLFPQ1023_of_H1 L u (LLFPQ1023_domain_H1 L Φ hS b u E hEadm hE) ζ hζ

/-- **LLFP-Q1-023, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (graph parents F0-011 exact, F0-012 conditional; contract
field used: `sobolev` (BK5) only).  For `L > 0`, a unit-period map `Phi` satisfying the shared contract, admissible
`E` (`E in admissibleActionSet c L`, the source's `sum_m W(2 pi m/L) E_m/<m>^(3/2) < oo` with `0 < c_- <= c_j <= c_+`),
`u in L^2(T_L)` with `|Phi_L(u)_{-m}|^2 = E_m` (i.e. `u = u_E in K_E`, as in F0-012), `sigma_E(dr) = (L/pi) v_E(-r/2) dr`
(`reflectedGapMeasure`) and every nonreal `zeta`:
`L k_E(-zeta/2) = -L zeta/2 + C_E(zeta)`, `C_E(zeta) = int (zeta - r)^(-1) sigma_E(dr)`. -/
theorem LLFPQ1023_conditional (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : CoefficientBounds c)
    (u : LLFPPeriodPhysicalL2 L) (E : ℤ → ℝ)
    (hEadm : E ∈ LiebLiniger.FixedPeriod.Spectral.admissibleActionSet c L)
    (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    (L : ℂ) * periodQuasimomentumFull L u (-ζ / 2) =
      -(L : ℂ) * ζ / 2 + cauchyTransform (reflectedGapMeasure L u) ζ :=
  LLFPQ1023_of_sobolev L Φ hB.sobolev b u E hEadm hE ζ hζ

/-- The Cauchy integrand of `LLFPQ1023_conditional` is `sigma_E`-integrable (so `C_E(zeta)` is a genuine integral). -/
theorem LLFPQ1023_integrable (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : CoefficientBounds c)
    (u : LLFPPeriodPhysicalL2 L) (E : ℤ → ℝ)
    (hEadm : E ∈ LiebLiniger.FixedPeriod.Spectral.admissibleActionSet c L)
    (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m)
    (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    Integrable (fun r : ℝ => (ζ - (r : ℂ))⁻¹) (reflectedGapMeasure L u) :=
  LLFPQ1023_integrable_of_H1 L u (LLFPQ1023_domain_H1 L Φ hB.sobolev b u E hEadm hE) ζ hζ

end Conditional

end LiebLiniger.FixedPeriod.Conditional
