/-
LLFP-S2-006, provider-free core (CONDITIONAL node, support-only, no ledger credit): "Justify principal values on the
interiors of classical gaps".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.402-431 (`sp:eq:classicalinput`, `sp:eq:Hilbertclassical`), atomic record `LLFP-S2-006`.  SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.

For a period-`L` field `u in L^2(T_L)` whose rescaled unit-period field lies in `H^1` (the Fourier moment
`sum (1+n^2) |u^_n|^2 < infty`) and any `M > 0`, the density `rho(r) = (L/(pi M)) v_u(-r/2)` of S2-003 has, at EVERY real
`r`, a symmetric principal value; it is the real boundary value of the reflected Cauchy integral (from both half-planes)
and equals `(L/M) (Re k_L(-r/2) + r/2)`, `k_L` the period-`L` quasimomentum branch (F0-005).  The proof transports the
existing compiled unit-period theorem `Spectral.reflectedHeight_principal_value` / `LLFPUnitHeightPVCandidate`
(actual `H^1` unit field; compact Plemelj + distant band cut) through the F0-005 height scaling `v_L(x) = v_1(Lx)/L`.
This module mentions no Birkhoff map and no contract.  Aux names `LLFPCond_aux_S2006_*`, headlines `LLFPS2006_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2003Density
import LiebLiniger.FixedPeriod.Conditional.F0012Reflected
import LiebLiniger.FixedPeriod.Spectral.ReflectedUnitHeightPV
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling

/-- The truncated Hilbert integral `H_delta rho (r) = int_{|r-s| > delta} rho(s)/(r-s) ds` (source local context). -/
def LLFPS2006Truncated (ρ : ℝ → ℝ) (δ r : ℝ) : ℝ :=
  ∫ s in {s : ℝ | δ < |r - s|}, ρ s / (r - s)

/-- The Cauchy integral `int rho(s)/(zeta - s) ds` of a real density at a complex point. -/
def LLFPS2006Cauchy (ρ : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  ∫ s : ℝ, (ρ s : ℂ) / (ζ - (s : ℂ))

/-- The open reflected gap `{-2 lambda : lambda in the interior of g_{-m}}` (source `r = -2 lambda`, `lambda` in an open
gap; `g_n = rescaledPeriodGap`, the closed labelled gap). -/
def openReflectedGap (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (m : ℤ) : Set ℝ :=
  (fun x : ℝ => -2 * x) '' interior (rescaledPeriodGap L u (-m))

theorem LLFPCond_aux_S2006_truncated_set (δ r : ℝ) :
    {s : ℝ | δ < |r - s|} = {s : ℝ | δ < |s - r|} := by
  ext s
  simp only [mem_setOf_eq, abs_sub_comm r s]

/-! ### `H^1` of the rescaled unit field -/

theorem LLFPCond_aux_S2006_h1 (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (hm : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2) * ‖periodFourierCoefficient L u n‖ ^ 2)) :
    SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)) := by
  have hL : 0 < L := Fact.out
  unfold SobolevSquareSummable
  refine (hm.mul_left L).congr (fun n => ?_)
  have hc : physicalFourier (periodRescaledPhysicalPotential L u) n =
      (Real.sqrt L : ℂ) * periodFourierCoefficient L u n := by
    have hrootne : (Real.sqrt L : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hL)
    have := period_fourier_coefficient_scale L u n
    rw [div_eq_iff hrootne] at this
    rw [this]; ring
  have hb : Real.rpow (japaneseBracket n) (2 * 1) = 1 + (n : ℝ) ^ 2 := by
    have h2 : (2 * 1 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2]
    show japaneseBracket n ^ ((2 : ℕ) : ℝ) = _
    rw [Real.rpow_natCast, japaneseBracket, Real.sq_sqrt (by positivity)]
  rw [hb, hc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hL.le]
  ring

/-! ### The density as the reflected unit height -/

theorem LLFPCond_aux_S2006_density_eq (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (M : ℝ) :
    LLFPS2003Density L u M =
      fun s : ℝ => actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) (-L * s / 2) / (Real.pi * M) := by
  have hL : 0 < L := Fact.out
  funext s
  unfold LLFPS2003Density
  rw [rescaledPeriodHeight_eq_unit, show L * (-s / 2) = -L * s / 2 by ring]
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  by_cases hM : M = 0
  · simp [hM]
  · field_simp

/-! ### Transport of the Cauchy integral through the reflection `t = -L s / 2` -/

theorem LLFPCond_aux_S2006_cauchy_transport (v : ℝ → ℝ) (L M : ℝ) (hL : 0 < L) (hM : 0 < M) (r η : ℝ)
    (hη : 0 < η) :
    LLFPS2006Cauchy (fun s => v (-L * s / 2) / (Real.pi * M)) ((r : ℂ) - Complex.I * (η : ℂ)) =
      (1 / ((Real.pi : ℂ) * (M : ℂ))) * ∫ t : ℝ, (v t : ℂ) /
        ((t : ℂ) - (((-L * r / 2 : ℝ) : ℂ) + Complex.I * ((L * η / 2 : ℝ) : ℂ))) := by
  set a : ℝ := -L / 2 with ha_def
  have ha : a < 0 := by rw [ha_def]; linarith
  have hane : a ≠ 0 := ne_of_lt ha
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hM
  have hac' : (a : ℂ) ≠ 0 := by exact_mod_cast hane
  have hpoint : ∀ s : ℝ,
      ((v (-L * s / 2) / (Real.pi * M) : ℝ) : ℂ) / (((r : ℂ) - Complex.I * (η : ℂ)) - (s : ℂ)) =
        (((-a : ℝ) : ℂ) / ((Real.pi : ℂ) * (M : ℂ))) *
          ((v (a * s) : ℂ) / (((a * s : ℝ) : ℂ) - (((-L * r / 2 : ℝ) : ℂ) + Complex.I * ((L * η / 2 : ℝ) : ℂ)))) := by
    intro s
    have hden : ((a * s : ℝ) : ℂ) - (((-L * r / 2 : ℝ) : ℂ) + Complex.I * ((L * η / 2 : ℝ) : ℂ)) =
        ((-a : ℝ) : ℂ) * (((r : ℂ) - Complex.I * (η : ℂ)) - (s : ℂ)) := by
      rw [ha_def]; push_cast; ring
    have hne : ((r : ℂ) - Complex.I * (η : ℂ)) - (s : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    have hac : ((-a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_ne_zero.mpr hane)
    have has : -L * s / 2 = a * s := by rw [ha_def]; ring
    rw [hden, has]
    push_cast at hac ⊢
    field_simp
  have hcancel : (((-a : ℝ) : ℂ) / ((Real.pi : ℂ) * (M : ℂ))) * ((|a⁻¹| : ℝ) : ℂ) =
      1 / ((Real.pi : ℂ) * (M : ℂ)) := by
    rw [abs_of_neg (inv_neg''.mpr ha)]
    have hac : ((-a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (neg_ne_zero.mpr hane)
    push_cast at hac ⊢
    field_simp
  unfold LLFPS2006Cauchy
  simp_rw [hpoint]
  rw [integral_const_mul]
  set F : ℝ → ℂ := fun t => (v t : ℂ) /
    ((t : ℂ) - (((-L * r / 2 : ℝ) : ℂ) + Complex.I * ((L * η / 2 : ℝ) : ℂ))) with hF
  have hint : (∫ s : ℝ, (v (a * s) : ℂ) /
      (((a * s : ℝ) : ℂ) - (((-L * r / 2 : ℝ) : ℂ) + Complex.I * ((L * η / 2 : ℝ) : ℂ)))) =
      ∫ s : ℝ, F (a * s) := rfl
  have hsm : (|a⁻¹| • ∫ t : ℝ, F t) = ((|a⁻¹| : ℝ) : ℂ) * ∫ t : ℝ, F t := by
    rw [Complex.real_smul]
  rw [hint, Measure.integral_comp_mul_left F a, hsm, ← mul_assoc, hcancel]

end LiebLiniger.FixedPeriod.Conditional
