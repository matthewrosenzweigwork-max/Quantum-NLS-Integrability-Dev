import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_TRACE_IDENTITIES
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_CONTOUR
import LiebLiniger.FixedPeriod.Quantum.PeriodMonodromyRescalingWhole
import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingCLM
import LiebLiniger.FixedPeriod.Quantum.PeriodFourierConvention
import NlsGge.GK38.ActionGradient
import NlsGge.GK38.ActionGradientFixedCircle
import NlsGge.GK38.ActionGradientCircleIBP
import NlsGge.GK38.ActionGradientEvaluation
import NlsGge.GK38.ActionGradientIntegrandVariation
import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalDiscriminantAnalytic

/-!
# LLFP-F0-007: Birkhoff-free period-scaling of the gap-action and fixed-charge trace identities

SUPPORT-ONLY, CONDITIONAL-CLOSED CANDIDATE. This module does NOT change any coverage count by itself.

## LLFP-F0-007: original statement

Under `q(y) = L u(L y)`, prove `I_n(q) = L I_n(u)` and `Q_(2j)(q) = L^(2j+1) Q_(2j)(u)`; convert the unit-period gap
formulas into `I_n(u) = (2L/pi) int_(g_n) v_u` and `Q_(2j)(u) = (2L/pi) int (2 lambda)^(2j) v_u`, with no change to `W`.

## Which clauses are Birkhoff-free (all of them) and which graph parents are open

* Reading (DD1 of the Birkhoff-contract review; source l.409 `sp:eq:classicaltrace`): the period-`L` action `I_n(u)` IS the
  height formula `(2L/pi) int_(g_n) v_u` (`periodGapAction` below, the same body as `LLFPPeriodGapAction` of
  `BirkhoffContractConsumers`), and the period-`L` charge `Q_(2j)(u)` IS the physical local Riccati charge
  `(-1)^(j+1) int_0^L u p_(2j+1)(u)` (`periodLocalCharge`), never a renamed spectral moment.
  With this reading NO clause of the node statement mentions a Birkhoff map, and nothing here takes a Birkhoff
  hypothesis: the only Birkhoff step is the skeleton's first line ("`Phi_L(u) = L^(-1/2) Phi_1(q)` from F0-006"),
  which is not needed for the statement. The Birkhoff action link `|Phi_L(u)_n|^2 = I_n^(L)(u)` (field BK6,
  gap G1) is NOT part of this module; it is in `F0007ChainBirkhoffTie.lean`, conditional on the contract.
* Clause 1 (`I_n(q) = L I_n(u)`): `LLFPF0007_action_scaling`, all `u in L^2(T_L)`, all `n in Z`, closed gaps included.
* Clause 2 (`Q_(2j)(q) = L^(2j+1) Q_(2j)(u)`): `LLFPF0007_charge_scaling`, all smooth `U` (period is not needed
  for the identity of integrals), all `j`. Needs the Riccati homogeneity `p_k(q)(y) = L^k p_k(u)(L y)`
  (`LLFPCond_aux_F7_riccati_scaling`), proved by strong induction from the repo's recurrence.
* Clause 3 (conversion): the action formula is the definition `periodGapAction` plus the change of variables of
  clause 1 (`LLFPF0007_periodGapAction_eq_unit`); the charge formula `Q_(2j)(u) = (2L/pi) int (2 lambda)^(2j) v_u`
  is `LLFPF0007_trace_charge_formula` (smooth `L`-periodic `U` represented by `u`), from the exact unit-period
  `smooth_local_charge_trace` and clause 2.
* Open graph parents: F0-006 (CONDITIONAL-CLOSED on EXT-BIRKHOFF once reviewed) is the only open graph parent of
  F0-007; it is not used. Exact parents used: EXT-TRACE-IDENTITIES, F0-005 (period monodromy rescaling),
  F0-021 (`periodPhysicalRescalingCLM`; used only to identify `S_L u` with `q`).
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.F0007Chain

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.SpectralFoundations NlsGge.HierarchyRiccati.Core
open LiebLiniger.FixedPeriod.TraceIdentities
open scoped ContDiff
open Metric Set Filter Topology
open NlsGge.Schur NlsGge.Analysis NlsGge.GK38 NlsGge.GK38.ActionGradient

/-- The period-`L` physical carrier `L^2(T_L; C)` (physical volume). -/
abbrev PeriodL2 (L : ℝ) [Fact (0 < L)] : Type :=
  Lp ℂ 2 (volume : Measure (AddCircle L))

/-- The period-`L` gap action by the source's height formula (source l.409, `sp:eq:classicaltrace`):
`I_n^{(L)}(u) = (2L/pi) int_{g_n} v_u`, with the F0-005 objects `rescaledPeriodGap` and `rescaledPeriodHeight`. -/
def periodGapAction (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (n : ℤ) : ℝ :=
  (2 * L / Real.pi) * ∫ x in rescaledPeriodGap L u n, rescaledPeriodHeight L u x

/-- The period-`L` physical local charge `Q_(2j)(U) = Re int_0^L (-1)^(j+1) U p_(2j+1)(U) dx`, defined from the Riccati
jets exactly like the repo's unit-period `localCharge` (same integrand `formalChargeIntegrand j`), with the
interval `[0, L]` in place of `[0, 1]`. -/
def periodLocalCharge (L : ℝ) (U : ℝ → ℂ) (j : ℕ) : ℝ :=
  (∫ x in (0 : ℝ)..L, riccatiJetEvaluation U x (formalChargeIntegrand j)).re

/-- At period one the period-`L` charge is the repo's unit-period `localCharge`. -/
theorem LLFPF0007_periodLocalCharge_one (U : ℝ → ℂ) (j : ℕ) :
    periodLocalCharge 1 U j = localCharge U j := rfl

theorem LLFPCond_aux_F7_periodLocalCharge_signed (L : ℝ) (U : ℝ → ℂ) (j : ℕ) :
    periodLocalCharge L U j =
      (∫ x in (0 : ℝ)..L,
        (-1 : ℂ) ^ (j + 1) * U x * riccatiCoefficient U (2 * j + 1) x).re := by
  unfold periodLocalCharge
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp [formalChargeIntegrand, riccatiCoefficient, riccatiJetEvaluation,
    riccatiJetFunction, polynomialEvaluation, mul_assoc]

/-! ### Clause 1: the action scaling -/

/-- **LLFP-F0-007, clause 1** (Birkhoff-free): for `q = S_L u = L u(L .)`, `I_n(q) = L I_n(u)`, every `n in Z`.
`I_n(q)` is the repo's unit-period action `actualGapActionAllE02_38`, `I_n(u)` is `periodGapAction`. -/
theorem LLFPF0007_action_scaling (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (n : ℤ) :
    actualGapActionAllE02_38 (periodRescaledPhysicalPotential L u) n =
      L * periodGapAction L u n := by
  have hL : 0 < L := Fact.out
  set q : PhysicalL2 := periodRescaledPhysicalPotential L u with hq
  obtain ⟨hne, heq⟩ := actualGapLevelSet_eq_Icc_E02_38 q n
  have hab : actualGapLowerAllE02_38 q n ≤ actualGapUpperAllE02_38 q n := by
    rw [heq] at hne
    exact Set.nonempty_Icc.mp hne
  have hab' : actualGapLowerAllE02_38 q n / L ≤ actualGapUpperAllE02_38 q n / L :=
    div_le_div_of_nonneg_right hab hL.le
  have hset : ∫ x in rescaledPeriodGap L u n, rescaledPeriodHeight L u x =
      ∫ x in (actualGapLowerAllE02_38 q n / L)..(actualGapUpperAllE02_38 q n / L),
        rescaledPeriodHeight L u x := by
    unfold rescaledPeriodGap
    rw [intervalIntegral.integral_of_le hab', MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hcomp : ∫ x in (actualGapLowerAllE02_38 q n / L)..(actualGapUpperAllE02_38 q n / L),
        rescaledPeriodHeight L u x =
      L⁻¹ * ((L⁻¹) * ∫ t in (actualGapLowerAllE02_38 q n)..(actualGapUpperAllE02_38 q n),
        actualGapHeightE02_38 q t) := by
    have h1 : ∀ x, rescaledPeriodHeight L u x = L⁻¹ * actualGapHeightE02_38 q (L * x) := by
      intro x
      rw [rescaledPeriodHeight_eq_unit]
      ring
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => actualGapHeightE02_38 q t) hL.ne']
    simp only [smul_eq_mul]
    rw [mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hL.ne']
  unfold periodGapAction
  rw [hset, hcomp]
  unfold actualGapActionAllE02_38
  field_simp

/-- Clause 3 for the action: the period-`L` height formula is the unit-period action divided by `L`, i.e.
`I_n(u) = (2L/pi) int_{g_n} v_u` is the unit-period gap formula after the substitution `t = L lambda`. -/
theorem LLFPF0007_periodGapAction_eq_unit (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (n : ℤ) :
    periodGapAction L u n =
      L⁻¹ * actualGapActionAllE02_38 (periodRescaledPhysicalPotential L u) n := by
  have hL : 0 < L := Fact.out
  rw [LLFPF0007_action_scaling]
  field_simp

/-! ### Clause 2: Riccati homogeneity and the charge scaling -/

theorem LLFPCond_aux_F7_scaled_contDiff (L : ℝ) (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun y : ℝ => (L : ℂ) * U (L * y)) :=
  contDiff_const.mul (hU.comp (contDiff_const.mul contDiff_id))

theorem LLFPCond_aux_F7_scaled_periodic (L : ℝ) (U : ℝ → ℂ)
    (hper : Function.Periodic U L) :
    Function.Periodic (fun y : ℝ => (L : ℂ) * U (L * y)) 1 := by
  intro y
  have h := hper (L * y)
  have : L * (y + 1) = L * y + L := by ring
  simp only [this, h]

/-- Riccati homogeneity: `p_k(q)(y) = L^k p_k(u)(L y)` for `q(y) = L u(L y)`, `k >= 1`. -/
theorem LLFPCond_aux_F7_riccati_scaling (L : ℝ) (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) :
    ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ,
      riccatiCoefficient (fun y : ℝ => (L : ℂ) * U (L * y)) k y =
        (L : ℂ) ^ k * riccatiCoefficient U k (L * y) := by
  have hq := LLFPCond_aux_F7_scaled_contDiff L U hU
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk y
    match k, hk with
    | 1, _ =>
      simp only [riccatiCoefficient_one, pow_one]
      have hst : star (L : ℂ) = (L : ℂ) := Complex.conj_ofReal L
      rw [star_mul', hst]
      ring
    | m + 2, _ =>
      rw [riccatiCoefficient_recurrence _ hq m y, riccatiCoefficient_recurrence U hU m (L * y)]
      have hfun : riccatiCoefficient (fun y : ℝ => (L : ℂ) * U (L * y)) (m + 1) =
          fun y => (L : ℂ) ^ (m + 1) * riccatiCoefficient U (m + 1) (L * y) :=
        funext (ih (m + 1) (by omega) (by omega))
      have hder : deriv (riccatiCoefficient (fun y : ℝ => (L : ℂ) * U (L * y)) (m + 1)) y =
          (L : ℂ) ^ (m + 1) * ((L : ℂ) * deriv (riccatiCoefficient U (m + 1)) (L * y)) := by
        have h1 := deriv_comp_mul_left L (riccatiCoefficient U (m + 1)) y
        rw [hfun, deriv_const_mul_field ((L : ℂ) ^ (m + 1)), h1, Complex.real_smul]
      have hsum : ∑ l ∈ Finset.Icc 1 m,
            riccatiCoefficient (fun y : ℝ => (L : ℂ) * U (L * y)) (m + 1 - l) y *
              riccatiCoefficient (fun y : ℝ => (L : ℂ) * U (L * y)) l y =
          (L : ℂ) ^ (m + 1) * ∑ l ∈ Finset.Icc 1 m,
            riccatiCoefficient U (m + 1 - l) (L * y) * riccatiCoefficient U l (L * y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hl2 : l ≤ m := (Finset.mem_Icc.mp hl).2
        rw [ih (m + 1 - l) (by omega) (by omega) y, ih l (by omega) hl1 y]
        have hpow : (L : ℂ) ^ (m + 1) = (L : ℂ) ^ (m + 1 - l) * (L : ℂ) ^ l := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        ring
      rw [hder, hsum]
      ring

/-- **LLFP-F0-007, clause 2** (Birkhoff-free): `Q_(2j)(q) = L^(2j+1) Q_(2j)(u)` for the physical local Riccati charges,
`q(y) = L u(L y)`. The charge of `q` is the repo's unit-period `localCharge`; that of `u` is `periodLocalCharge`.
Valid for every smooth `U` and every `j` (including `j = 0`, the mass). -/
theorem LLFPF0007_charge_scaling (L : ℝ) (hL : 0 < L) (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (j : ℕ) :
    localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j = L ^ (2 * j + 1) * periodLocalCharge L U j := by
  rw [localCharge_signed_integral, LLFPCond_aux_F7_periodLocalCharge_signed]
  set g : ℝ → ℂ := fun x => (-1 : ℂ) ^ (j + 1) * U x * riccatiCoefficient U (2 * j + 1) x with hg
  have hpt : ∀ y : ℝ, (-1 : ℂ) ^ (j + 1) * (fun y : ℝ => (L : ℂ) * U (L * y)) y *
        riccatiCoefficient (fun y : ℝ => (L : ℂ) * U (L * y)) (2 * j + 1) y =
      (L : ℂ) ^ (2 * j + 2) * g (L * y) := by
    intro y
    rw [LLFPCond_aux_F7_riccati_scaling L U hU (2 * j + 1) (by omega) y]
    simp only [hg]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g hL.ne']
  simp only [mul_zero, mul_one, Complex.real_smul]
  have h2 : ((L : ℂ) ^ (2 * j + 2) * (((L⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, g x)) =
      ((L ^ (2 * j + 1) : ℝ) : ℂ) * ∫ x in (0 : ℝ)..L, g x := by
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
    ring
  rw [h2, Complex.re_ofReal_mul]

/-! ### Clause 3: the trace formulas at period `L` -/

local instance LLFPCond_aux_F7_factOne : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local instance LLFPCond_aux_F7_probSpatial : IsProbabilityMeasure spatialMeasure := by
  unfold spatialMeasure
  infer_instance

theorem LLFPCond_aux_F7_exists_Ioc_rep (y : AddCircle (1 : ℝ)) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = y := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨toIocMod one_pos 0 x, by simpa using toIocMod_mem_Ioc one_pos 0 x, ?_⟩
  rw [← self_sub_toIocDiv_zsmul one_pos 0 x]
  simp

/-- `liftIoc p 0 V` is the circle function induced by a `p`-periodic `V`. -/
theorem LLFPCond_aux_F7_liftIoc_coe (p : ℝ) [hp : Fact (0 < p)] (V : ℝ → ℂ)
    (hper : Function.Periodic V p) (t : ℝ) :
    AddCircle.liftIoc p 0 V (t : AddCircle p) = V t := by
  have hmem := toIocMod_mem_Ioc hp.out 0 t
  have hcoe : ((toIocMod hp.out 0 t : ℝ) : AddCircle p) = (t : AddCircle p) := by
    rw [← self_sub_toIocDiv_zsmul hp.out 0 t]
    simp only [AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
  rw [← hcoe, AddCircle.liftIoc_coe_apply hmem, ← self_sub_toIocDiv_zsmul hp.out 0 t]
  exact hper.sub_zsmul_eq _

/-- The `L^2(T_L)` class of a smooth `L`-periodic `U` (non-vacuity of the representation hypothesis below). -/
def smoothPeriodL2 (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L) : PeriodL2 L :=
  ContinuousMap.toLp 2 (volume : Measure (AddCircle L)) ℂ
    ⟨AddCircle.liftIoc L 0 U,
      AddCircle.liftIoc_continuous (by simpa using (hper 0).symm) hU.continuous.continuousOn⟩

theorem smoothPeriodL2_coeFn (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L) :
    (smoothPeriodL2 L U hU hper : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))]
      AddCircle.liftIoc L 0 U :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (AddCircle L)) _

/-- `S_L u` is the unit smooth field `q(y) = L U(L y)` when `u` is the class of `U`. -/
theorem LLFPCond_aux_F7_rescaled_eq_smoothL2 (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ)
    (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L) (u : PeriodL2 L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U) :
    periodRescaledPhysicalPotential L u =
      smoothL2_38 (fun y : ℝ => (L : ℂ) * U (L * y)) (LLFPCond_aux_F7_scaled_contDiff L U hU)
        (LLFPCond_aux_F7_scaled_periodic L U hper) := by
  have hL : 0 < L := Fact.out
  have hu' : (u : AddCircle L → ℂ) =ᵐ[(AddCircle.haarAddCircle : Measure (AddCircle L))]
      AddCircle.liftIoc L 0 U := by
    have hae : MeasureTheory.ae (volume : Measure (AddCircle L)) =
        MeasureTheory.ae (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hL).ne' _
    unfold Filter.EventuallyEq
    rw [← hae]
    exact hu
  apply Lp.ext
  have h1 := periodRescaledPhysicalPotential_coeFn L u
  have h2 : ((smoothL2_38 (fun y : ℝ => (L : ℂ) * U (L * y)) (LLFPCond_aux_F7_scaled_contDiff L U hU)
        (LLFPCond_aux_F7_scaled_periodic L U hper) : PhysicalL2) : PhysicalCircle → ℂ) =ᵐ[spatialMeasure]
      ⇑(riccatiSmoothPeriodicLiftContinuousMapRecovery30First (fun y : ℝ => (L : ℂ) * U (L * y))
        (LLFPCond_aux_F7_scaled_contDiff L U hU).continuous
        (LLFPCond_aux_F7_scaled_periodic L U hper)) :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) spatialMeasure _
  have h3 := (periodDilationEquiv_measurePreserving_haar L).quasiMeasurePreserving.ae_eq_comp hu'
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  obtain ⟨t, -, rfl⟩ := LLFPCond_aux_F7_exists_Ioc_rep y
  refine hy1.trans (Eq.trans ?_ hy2.symm)
  simp only [Function.comp_apply, periodDilationEquiv_apply_coe] at hy3
  rw [periodDilationEquiv_apply_coe, hy3, LLFPCond_aux_F7_liftIoc_coe L U hper (L * t)]
  exact (LLFPCond_aux_F7_liftIoc_coe 1 (fun y : ℝ => (L : ℂ) * U (L * y))
    (LLFPCond_aux_F7_scaled_periodic L U hper) t).symm

/-- **LLFP-F0-007, clause 3 (charges)** (Birkhoff-free): for `L`-periodic smooth `U` represented by `u in L^2(T_L)`,
`Q_(2j)(u) = (2L/pi) int (2 lambda)^(2j) v_u(lambda) d lambda`, with an integrable integrand. Proof: the exact
unit-period `smooth_local_charge_trace` for `q = S_L u` (EXT-TRACE-IDENTITIES), the substitution `t = L lambda`,
`v_q(L lambda) = L v_u(lambda)` (F0-005) and clause 2. -/
theorem LLFPF0007_trace_charge_formula (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L) (u : PeriodL2 L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U)
    (j : ℕ) :
    Integrable (fun x : ℝ => (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x) ∧
      periodLocalCharge L U j =
        (2 * L / Real.pi) * ∫ x : ℝ, (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x := by
  have hL : 0 < L := Fact.out
  have hS := LLFPCond_aux_F7_rescaled_eq_smoothL2 L U hU hper u hu
  obtain ⟨hint, hQ⟩ := smooth_local_charge_trace (fun y : ℝ => (L : ℂ) * U (L * y))
    (LLFPCond_aux_F7_scaled_contDiff L U hU) (LLFPCond_aux_F7_scaled_periodic L U hper) j
  have hsc := LLFPF0007_charge_scaling L hL U hU j
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => (2 * t) ^ (2 * j) *
      actualGapHeightE02_38 (periodRescaledPhysicalPotential L u) t := ⟨_, rfl⟩
  have hint' : Integrable g := by rw [hg, hS]; exact hint
  have hQ' : localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j = (2 / Real.pi) * ∫ t, g t := by
    rw [hg, hS]; exact hQ
  have key : ∀ x : ℝ, (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x =
      ((L ^ (2 * j + 1) : ℝ))⁻¹ * g (L * x) := by
    intro x
    rw [hg]
    simp only
    rw [rescaledPeriodHeight_eq_unit]
    have hLne : L ≠ 0 := hL.ne'
    have hxe : 2 * (L * x) = L * (2 * x) := by ring
    rw [hxe, mul_pow, pow_succ]
    field_simp
    try ring
  have hfun : (fun x : ℝ => (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x) =
      fun x => ((L ^ (2 * j + 1) : ℝ))⁻¹ * g (L * x) := funext key
  rw [hfun]
  refine ⟨(hint'.comp_mul_left' hL.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left g L]
  have hLne : L ≠ 0 := hL.ne'
  have hpow : (L ^ (2 * j + 1) : ℝ) ≠ 0 := pow_ne_zero _ hLne
  rw [hQ'] at hsc
  rw [abs_of_pos (inv_pos.mpr hL), smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  field_simp at hsc
  linarith

/-- **LLFP-F0-007 as a whole** (Birkhoff-free; no contract hypothesis; no open parent used). For smooth `L`-periodic `U`
represented by `u in L^2(T_L)`, `q(y) = L U(L y)`: the three clauses of the original statement.
(1) `I_n(q) = L I_n(u)`; (2) `Q_(2j)(q) = L^(2j+1) Q_(2j)(u)`; (3) `I_n(u) = (2L/pi) int_(g_n) v_u` (the definition
`periodGapAction`) and `Q_(2j)(u) = (2L/pi) int (2 lambda)^(2j) v_u` with integrable integrand. -/
theorem LLFPF0007_statement (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L) (u : PeriodL2 L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U) :
    (∀ n : ℤ, actualGapActionAllE02_38 (periodRescaledPhysicalPotential L u) n =
      L * periodGapAction L u n) ∧
    (∀ j : ℕ, localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j =
      L ^ (2 * j + 1) * periodLocalCharge L U j) ∧
    (∀ n : ℤ, periodGapAction L u n =
      (2 * L / Real.pi) * ∫ x in rescaledPeriodGap L u n, rescaledPeriodHeight L u x) ∧
    (∀ j : ℕ, Integrable (fun x : ℝ => (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x) ∧
      periodLocalCharge L U j =
        (2 * L / Real.pi) * ∫ x : ℝ, (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x) :=
  ⟨LLFPF0007_action_scaling L u, LLFPF0007_charge_scaling L Fact.out U hU,
    fun _ => rfl, LLFPF0007_trace_charge_formula L U hU hper u hu⟩

/-- Non-vacuity of the representation hypothesis: `LLFPF0007_statement` for the canonical `L^2(T_L)` class of `U`. -/
theorem LLFPF0007_statement_smooth (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L) :
    (∀ n : ℤ, actualGapActionAllE02_38 (periodRescaledPhysicalPotential L (smoothPeriodL2 L U hU hper)) n =
      L * periodGapAction L (smoothPeriodL2 L U hU hper) n) ∧
    (∀ j : ℕ, localCharge (fun y : ℝ => (L : ℂ) * U (L * y)) j =
      L ^ (2 * j + 1) * periodLocalCharge L U j) ∧
    (∀ j : ℕ, Integrable (fun x : ℝ => (2 * x) ^ (2 * j) *
        rescaledPeriodHeight L (smoothPeriodL2 L U hU hper) x) ∧
      periodLocalCharge L U j =
        (2 * L / Real.pi) * ∫ x : ℝ, (2 * x) ^ (2 * j) *
          rescaledPeriodHeight L (smoothPeriodL2 L U hU hper) x) := by
  have h := LLFPF0007_statement L U hU hper (smoothPeriodL2 L U hU hper)
    (smoothPeriodL2_coeFn L U hU hper)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-! ### LLFP-F0-008: the contour action formula keeps the prefactor `1/pi` at period `L`

Original statement: *Using a locally fixed period-`L` gap contour `C` and its dilation `L C`, prove that the unit-period
formula and `I_n(q) = L I_n(u)` imply the retained `1/pi` prefactor for `I_n(u)`. The canonical square-root branch is
transported by the same dilation.* (Source l.229-240, `fld:eq:actioncontour`.)

Birkhoff-free: the period-`L` action is `periodGapAction` (height formula, l.409); the unit-period contour formula is the exact
parent EXT-CONTOUR (`unitPeriod_action_contour`), `q = S_L u` and the discriminant scaling are F0-005, and the factor-`L`
cancellation uses clause 1 of F0-007. Open graph parent: F0-007 (itself conditional-closed on F0-006 only through a
non-mathematical edge); no Birkhoff map occurs. -/

/-- The full period-`L` Floquet discriminant is the unit discriminant of `q = S_L u` at `L z`
(F0-005), in the `discrim` form used by EXT-CONTOUR. -/
theorem LLFPCond_aux_F7_discrim_eq (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) :
    periodRawDiscriminant L u =
      fun z : ℂ => discrim (realSlice (periodRescaledPhysicalPotential L u)) ((L : ℂ) * z) := by
  funext z
  rw [periodRawDiscriminant_eq_unit]
  exact (LiebLiniger.FixedPeriod.ContourActions.actual_discriminant_binding
    (periodRescaledPhysicalPotential L u) _).symm

/-- The period-`L` canonical square root of `Delta_u(lambda)^2 - 4`: the unit canonical root of
`q = S_L u` (EXT-CONTOUR's `canonRoot38`, normalized by `canonical_free_root_sign`) transported by the
dilation `lambda |-> L lambda`. This is exactly the node statement's "the canonical square-root branch is
transported by the same dilation". -/
def periodCanonicalRoot (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (z : ℂ) : ℂ :=
  canonRoot38 (realSlice (periodRescaledPhysicalPotential L u)) ((L : ℂ) * z)

theorem LLFPCond_aux_F7_circleMap_dilate (L : ℝ) (c : ℂ) (R : ℝ) (θ : ℝ) :
    circleMap ((L : ℂ) * c) (L * R) θ = (L : ℂ) * circleMap c R θ := by
  simp only [circleMap, Complex.ofReal_mul]
  ring

theorem LLFPCond_aux_F7_circleIntegral_dilate (f : ℂ → ℂ) (L : ℝ) (c : ℂ) (R : ℝ) :
    circleIntegral f ((L : ℂ) * c) (L * R) =
      (L : ℂ) * circleIntegral (fun w => f ((L : ℂ) * w)) c R := by
  unfold circleIntegral
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  have h0 := LLFPCond_aux_F7_circleMap_dilate L 0 R θ
  rw [mul_zero] at h0
  rw [deriv_circleMap, deriv_circleMap, LLFPCond_aux_F7_circleMap_dilate, h0]
  simp only [smul_eq_mul]
  ring

theorem LLFPCond_aux_F7_dilate_mem_sphere (L : ℝ) (hL : 0 < L) (c z : ℂ) (R : ℝ)
    (hz : z ∈ Metric.sphere c R) : (L : ℂ) * z ∈ Metric.sphere ((L : ℂ) * c) (L * R) := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz ⊢
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL.le, hz]

/-- The period-`L` contour integrand is the unit contour integrand of `q = S_L u` evaluated at `L lambda`
(`Delta_u(lambda) = Delta_q(L lambda)`, `Delta_u'(lambda) = L Delta_q'(L lambda)`, transported root). -/
theorem LLFPCond_aux_F7_integrand_dilate (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) :
    (fun z : ℂ => z * deriv (periodRawDiscriminant L u) z / periodCanonicalRoot L u z) =
      fun z => (fun w : ℂ => w * deriv (discrim (realSlice (periodRescaledPhysicalPotential L u))) w /
        canonRoot38 (realSlice (periodRescaledPhysicalPotential L u)) w) ((L : ℂ) * z) := by
  funext z
  have hdisc := LLFPCond_aux_F7_discrim_eq L u
  have hder : deriv (periodRawDiscriminant L u) z =
      (L : ℂ) * deriv (discrim (realSlice (periodRescaledPhysicalPotential L u))) ((L : ℂ) * z) := by
    rw [hdisc]
    have h1 := deriv_comp_mul_left (L : ℂ)
      (discrim (realSlice (periodRescaledPhysicalPotential L u))) z
    rw [h1, smul_eq_mul]
  rw [hder]
  simp only [periodCanonicalRoot]
  ring

/-- **LLFP-F0-008, the implication of the node** (Birkhoff-free): if the unit-period contour formula holds for
`q = S_L u` on the dilated circle `C(L c, L r)`, then the period-`L` formula holds on `C(c, r)` with the SAME prefactor
`1/pi` (the contour factor `L` cancels the action factor `L` of `I_n(q) = L I_n(u)`). -/
theorem LLFPF0008_dilation_implies (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (n : ℤ) (c : ℂ) (r : ℝ)
    (hunit : (actualGapActionAllE02_38 (periodRescaledPhysicalPotential L u) n : ℂ) =
      (1 / (Real.pi : ℂ)) * circleIntegral
        (fun w : ℂ => w * deriv (discrim (realSlice (periodRescaledPhysicalPotential L u))) w /
          canonRoot38 (realSlice (periodRescaledPhysicalPotential L u)) w) ((L : ℂ) * c) (L * r)) :
    (periodGapAction L u n : ℂ) = (1 / (Real.pi : ℂ)) * circleIntegral
      (fun z : ℂ => z * deriv (periodRawDiscriminant L u) z / periodCanonicalRoot L u z) c r := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hI := LLFPF0007_action_scaling L u n
  have hI' : (actualGapActionAllE02_38 (periodRescaledPhysicalPotential L u) n : ℂ) =
      (L : ℂ) * (periodGapAction L u n : ℂ) := by
    rw [hI]; push_cast; ring
  rw [hunit, LLFPCond_aux_F7_circleIntegral_dilate, ← LLFPCond_aux_F7_integrand_dilate] at hI'
  apply mul_left_cancel₀ hLc
  rw [← hI']
  ring

/-- **LLFP-F0-008** (Birkhoff-free; spectral/contour calculus). Locally around any `u0 in L^2(T_L)` there are
fixed circles `C(c n, r n)` (independent of `u` in the neighbourhood `W`) such that: the unit-period circles
`C(L c n, L r n)` are the dilations by `L` of them and are isolating for `q = S_L u` (EXT-CONTOUR); the
transported canonical root is nonzero on them and squares to `Delta_u^2 - 4`; and the retained prefactor
`1/pi` holds at period `L` with NO extra factor `L`:
`I_n^{(L)}(u) = (1/pi) oint_{C(c n, r n)} lambda Delta_u'(lambda) / sqrt^c(Delta_u(lambda)^2 - 4) d lambda`.
The proof is the unit-period EXT-CONTOUR formula, the dilation `z = L lambda`, and `I_n(q) = L I_n(u)`
(`LLFPF0007_action_scaling`); the factor `L` of the contour substitution cancels the factor `L` of the action. -/
theorem LLFPF0008_period_action_contour (L : ℝ) [Fact (0 < L)] (u₀ : PeriodL2 L) :
    ∃ W : Set (PeriodL2 L), W ∈ nhds u₀ ∧ ∃ (c : ℤ → ℂ) (r : ℤ → ℝ), ∀ n : ℤ, 0 < r n ∧
      ∀ u ∈ W,
        IsolatingFamily38 (realSlice (periodRescaledPhysicalPotential L u))
          (fun m => (L : ℂ) * c m) (fun m => L * r m) ∧
        CircleIntegrable (fun z : ℂ => z * deriv (periodRawDiscriminant L u) z /
          periodCanonicalRoot L u z) (c n) (r n) ∧
        (∀ z ∈ Metric.sphere (c n) (r n), periodCanonicalRoot L u z ≠ 0 ∧
          periodCanonicalRoot L u z ^ 2 = periodRawDiscriminant L u z ^ 2 - 4) ∧
        (periodGapAction L u n : ℂ) = (1 / (Real.pi : ℂ)) * circleIntegral
          (fun z : ℂ => z * deriv (periodRawDiscriminant L u) z / periodCanonicalRoot L u z)
          (c n) (r n) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  obtain ⟨V, hV, -, -, C, R, hiso, hn⟩ :=
    LiebLiniger.FixedPeriod.ContourActions.unitPeriod_action_contour
      (periodRescaledPhysicalPotential L u₀)
  have hcont : Continuous (fun u : PeriodL2 L =>
      realSlice (periodRescaledPhysicalPotential L u)) := by
    have : (fun u : PeriodL2 L => realSlice (periodRescaledPhysicalPotential L u)) =
        fun u => realSlice (periodPhysicalRescalingCLM L u) := by
      funext u
      rw [periodPhysicalRescalingCLM_apply]
    rw [this]
    exact realSlice.continuous.comp (periodPhysicalRescalingCLM L).continuous
  refine ⟨(fun u : PeriodL2 L => realSlice (periodRescaledPhysicalPotential L u)) ⁻¹' V,
    hcont.continuousAt.preimage_mem_nhds hV, fun n => C n / (L : ℂ), fun n => R n / L, ?_⟩
  intro n
  obtain ⟨hRn, -, -, -, hfix, hact, -⟩ := hn n
  have hC : (fun m : ℤ => (L : ℂ) * (C m / (L : ℂ))) = C := by
    funext m; field_simp
  have hR : (fun m : ℤ => L * (R m / L)) = R := by
    funext m; field_simp
  have hLC : (L : ℂ) * (C n / (L : ℂ)) = C n := by field_simp
  have hLR : L * (R n / L) = R n := by field_simp
  refine ⟨div_pos hRn hL, fun u hu => ?_⟩
  have hdisc := LLFPCond_aux_F7_discrim_eq L u
  have hg := LLFPCond_aux_F7_integrand_dilate L u
  obtain ⟨hint, -, hroot⟩ := hfix (realSlice (periodRescaledPhysicalPotential L u)) hu
  have hact' := hact (periodRescaledPhysicalPotential L u) hu
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hC, hR]; exact hiso _ hu
  · rw [hg]
    have h2 : CircleIntegrable (fun w : ℂ => w *
        deriv (discrim (realSlice (periodRescaledPhysicalPotential L u))) w /
        canonRoot38 (realSlice (periodRescaledPhysicalPotential L u)) w)
        ((L : ℂ) * (C n / (L : ℂ))) (L * (R n / L)) := by
      rw [hLC, hLR]; exact hint
    unfold CircleIntegrable at h2 ⊢
    simpa only [LLFPCond_aux_F7_circleMap_dilate] using h2
  · intro z hz
    have hz' := LLFPCond_aux_F7_dilate_mem_sphere L hL _ z _ hz
    rw [hLC, hLR] at hz'
    obtain ⟨h1, h2⟩ := hroot _ hz'
    refine ⟨h1, ?_⟩
    rw [hdisc]
    exact h2
  · apply LLFPF0008_dilation_implies
    rw [hLC, hLR]
    exact hact'

/-! ### LLFP-F0-009: differentiating the locally fixed contour integrand under the contour integral

Original statement: *For a `C^1` path `u(s)` through `u` and a gap contour fixed in a neighborhood, differentiate
`Delta'/sqrt(Delta^2-4)` under the finite contour integral. The derivative is the `lambda` derivative of
`DDelta[u']/sqrt(Delta^2-4)`. Prove uniform domination on the compact contour from the nonzero analytic denominator.*
(Source l.235-241.)

Birkhoff-free: pure spectral/contour calculus. Exact parents used: EXT-CONTOUR (isolating families, canonical root
analytic and nonzero on the circles), EXT-DISCRIMINANT (joint analyticity of `Delta`), the unit-period parameter-circle
differentiation `NlsGge.GK38.Lib.paramCircle_integral_hasFDerivAt38` (this is where the uniform domination on the compact
contour from the nonzero analytic denominator is proved: `paramCircle_common_bound38`), `actionIntegrand_parameter_derivative`
(the scalar identity), and F0-008 (dilation, `LLFPCond_aux_F7_circleIntegral_dilate`). Open graph parent: F0-008
(conditional-closed on F0-007/F0-006 through non-mathematical edges only; zero provider fields).

The statement is at period `L`, in REAL Frechet derivatives of the physical field `u in L^2(T_L)` (the hazard of F0-010:
equality is real Frechet differentiation in the physical potential; the spectral `lambda` differentiation is complex).
The contour is a circle family that is isolating for `S_L u` after dilation by `L`; "fixed in a neighbourhood" is
obtained from the persistence theorem of EXT-CONTOUR (`fixed_family_persistence38`), no global contour is assumed. -/

/-- The real-linear map `u |-> realSlice (S_L u)` from the period-`L` physical field to the unit potential pair. -/
def periodToPotPair (L : ℝ) [Fact (0 < L)] : PeriodL2 L →L[ℝ] PotPair :=
  realSlice.comp ((periodPhysicalRescalingCLM L).restrictScalars ℝ)

theorem periodToPotPair_apply (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) :
    periodToPotPair L u = realSlice (periodRescaledPhysicalPotential L u) := by
  simp only [periodToPotPair, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    periodPhysicalRescalingCLM_apply]

/-- `D Delta_u(w)[h]`: the real Frechet derivative in the physical period-`L` field of the period-`L` discriminant. -/
def periodDiscrimDeriv (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (w : ℂ) (h : PeriodL2 L) : ℂ :=
  fderiv ℝ (fun v : PeriodL2 L => periodRawDiscriminant L v w) u h

theorem LLFPCond_aux_F7_discrimDeriv (L : ℝ) [Fact (0 < L)] (u h : PeriodL2 L) (w : ℂ) :
    periodDiscrimDeriv L u w h =
      gradDiscrimCLM (periodToPotPair L u) ((L : ℂ) * w) (periodToPotPair L h) := by
  have hfun : (fun v : PeriodL2 L => periodRawDiscriminant L v w) =
      (fun ψ : PotPair => discrim ψ ((L : ℂ) * w)) ∘ (periodToPotPair L) := by
    funext v
    have := congrFun (LLFPCond_aux_F7_discrim_eq L v) w
    simp only [Function.comp_apply, periodToPotPair_apply]
    exact this
  have hd := ((hasFDerivAt_gradDiscrimCLM (periodToPotPair L u) ((L : ℂ) * w)).restrictScalars ℝ).comp u
    (periodToPotPair L).hasFDerivAt
  unfold periodDiscrimDeriv
  rw [hfun, hd.fderiv]
  rfl

/-- Unit-period parameter derivative of the fixed-circle integral of `actionIntegrand38` (uniform domination from the
nonzero analytic canonical root, `paramCircle_integral_hasFDerivAt38`), for a family isolating at `phi`. -/
theorem LLFPCond_aux_F7_unit_contour_hasFDerivAt (φ : PotPair) (hφ : φ ∈ gkW) (C : ℤ → ℂ) (R : ℤ → ℝ)
    (hf : IsolatingFamily38 φ C R) (n : ℤ) :
    HasFDerivAt (fun ψ : PotPair => circleIntegral (actionIntegrand38 ψ) (C n) (R n))
      (circleIntegral (actionPartial φ) (C n) (R n)) φ := by
  obtain ⟨ρ, hρ, κ, N, hg, hs⟩ := fixed_family_persistence38 φ C R hf
  have hVo : IsOpen (ball φ ρ ∩ gkW) := isOpen_ball.inter isOpen_gkW
  have hφV : φ ∈ ball φ ρ ∩ gkW := ⟨mem_ball_self hρ, hφ⟩
  have hfV : ∀ ψ ∈ ball φ ρ ∩ gkW, IsolatingFamily38 ψ C R :=
    fun ψ hψ => ⟨κ, N, hg, hs ψ hψ.1⟩
  have hF := fixed_boundary_joint_analytic (ball φ ρ ∩ gkW) C R inter_subset_right hfV n
  have hd := NlsGge.GK38.Lib.paramCircle_integral_hasFDerivAt38 hVo (isolating_radius_pos38 hf n) hF hφV
  change HasFDerivAt (fun ψ : PotPair => circleIntegral (actionIntegrand38 ψ) (C n) (R n))
    (∫ t in Icc 0 (2 * Real.pi), deriv (circleMap (C n) (R n)) t •
      actionPartial φ (circleMap (C n) (R n) t)) φ at hd
  rw [← circleIntegral_def_Icc (actionPartial φ) (C n) (R n)] at hd
  exact hd

/-- Unit-period evaluation of the derivative: `(oint actionPartial)(h) = oint z * d/dz (DDelta[h]/sqrt(Delta^2-4))`. -/
theorem LLFPCond_aux_F7_unit_partial_apply (φ : PotPair) (hφ : φ ∈ gkW) (C : ℤ → ℂ) (R : ℤ → ℝ)
    (hf : IsolatingFamily38 φ C R) (n : ℤ) (h : PotPair) :
    (circleIntegral (actionPartial φ) (C n) (R n)) h =
      circleIntegral (fun z => z * deriv (directionQuotient φ h) z) (C n) (R n) := by
  have hi := actionPartial_circle_integrable φ hφ C R hf n
  unfold circleIntegral
  rw [ContinuousLinearMap.intervalIntegral_apply hi.out h]
  apply intervalIntegral.integral_congr
  intro θ _
  change deriv (circleMap (C n) (R n)) θ * actionPartial φ (circleMap (C n) (R n) θ) h =
    deriv (circleMap (C n) (R n)) θ *
      (circleMap (C n) (R n) θ * deriv (directionQuotient φ h) (circleMap (C n) (R n) θ))
  exact congrArg (fun a : ℂ => deriv (circleMap (C n) (R n)) θ * a)
    (actionIntegrand_parameter_derivative φ (circleMap (C n) (R n) θ)
      ⟨hφ, fixed_sphere_subset φ C R hf n
        (circleMap_mem_sphere _ (isolating_radius_pos38 hf n).le θ)⟩ h)

/-- The period-`L` quotient `DDelta_u(w)[h] / sqrt^c(Delta_u(w)^2-4)` is the unit quotient at `L w`. -/
theorem LLFPCond_aux_F7_quotient_dilate (L : ℝ) [Fact (0 < L)] (u h : PeriodL2 L) :
    (fun w : ℂ => periodDiscrimDeriv L u w h / periodCanonicalRoot L u w) =
      fun w => directionQuotient (periodToPotPair L u) (periodToPotPair L h) ((L : ℂ) * w) := by
  funext w
  rw [LLFPCond_aux_F7_discrimDeriv]
  simp only [periodCanonicalRoot, directionQuotient, periodToPotPair_apply]

/-- **LLFP-F0-009** (Birkhoff-free; spectral/contour calculus). Let `(c, r)` be a circle family whose `L`-dilation is
isolating for `q = S_L u`. Then the period-`L` contour integral `v |-> oint_{C(c n, r n)} lambda Delta_v'(lambda) /
sqrt^c(Delta_v(lambda)^2-4) d lambda` is REAL Frechet differentiable at `u` (in the physical `L^2(T_L)` field), and its
derivative in the direction `h` is `oint lambda * d/dlambda ( DDelta_u[h](lambda) / sqrt^c(Delta_u(lambda)^2-4) ) d lambda`:
the derivative of `Delta'/sqrt(Delta^2-4)` is the `lambda`-derivative of `DDelta[h]/sqrt(Delta^2-4)`. The uniform
domination on the compact contour comes from the nonzero analytic denominator (`paramCircle_common_bound38`). -/
theorem LLFPF0009_contour_integrand_hasFDerivAt (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L)
    (c : ℤ → ℂ) (r : ℤ → ℝ)
    (hiso : IsolatingFamily38 (realSlice (periodRescaledPhysicalPotential L u))
      (fun m => (L : ℂ) * c m) (fun m => L * r m)) (n : ℤ) :
    ∃ D : PeriodL2 L →L[ℝ] ℂ,
      HasFDerivAt (fun v : PeriodL2 L => circleIntegral (fun z : ℂ => z * deriv (periodRawDiscriminant L v) z /
        periodCanonicalRoot L v z) (c n) (r n)) D u ∧
      ∀ h : PeriodL2 L, D h = circleIntegral (fun z : ℂ => z * deriv
        (fun w : ℂ => periodDiscrimDeriv L u w h / periodCanonicalRoot L u w) z) (c n) (r n) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hφ : periodToPotPair L u ∈ gkW := by
    rw [periodToPotPair_apply]; exact realSlice_mem_gkW _
  have hiso' : IsolatingFamily38 (periodToPotPair L u) (fun m => (L : ℂ) * c m) (fun m => L * r m) := by
    rw [periodToPotPair_apply]; exact hiso
  have hd := LLFPCond_aux_F7_unit_contour_hasFDerivAt (periodToPotPair L u) hφ
    (fun m => (L : ℂ) * c m) (fun m => L * r m) hiso' n
  have hcomp := (hd.restrictScalars ℝ).comp u (periodToPotPair L).hasFDerivAt
  have hfun : (fun v : PeriodL2 L => circleIntegral (fun z : ℂ => z * deriv (periodRawDiscriminant L v) z /
        periodCanonicalRoot L v z) (c n) (r n)) =
      fun v => (L⁻¹ : ℂ) • ((fun ψ : PotPair => circleIntegral (actionIntegrand38 ψ)
        ((L : ℂ) * c n) (L * r n)) ∘ (periodToPotPair L)) v := by
    funext v
    have hdil := LLFPCond_aux_F7_circleIntegral_dilate (actionIntegrand38 (periodToPotPair L v))
      L (c n) (r n)
    have hint : (fun z : ℂ => z * deriv (periodRawDiscriminant L v) z / periodCanonicalRoot L v z) =
        fun w => actionIntegrand38 (periodToPotPair L v) ((L : ℂ) * w) := by
      rw [LLFPCond_aux_F7_integrand_dilate L v, periodToPotPair_apply]
      rfl
    show circleIntegral _ (c n) (r n) = (L⁻¹ : ℂ) * circleIntegral (actionIntegrand38 (periodToPotPair L v))
      ((L : ℂ) * c n) (L * r n)
    rw [hint, hdil]
    field_simp
  refine ⟨(L⁻¹ : ℂ) • ((circleIntegral (actionPartial (periodToPotPair L u))
    ((fun m => (L : ℂ) * c m) n) ((fun m => L * r m) n)).restrictScalars ℝ |>.comp (periodToPotPair L)), ?_, ?_⟩
  · rw [hfun]
    exact hcomp.const_smul (L⁻¹ : ℂ)
  · intro h
    have key : (circleIntegral (actionPartial (periodToPotPair L u)) ((fun m => (L : ℂ) * c m) n) ((fun m => L * r m) n)) (periodToPotPair L h) =
        circleIntegral (fun z => z * deriv (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) z) ((L : ℂ) * c n) (L * r n) :=
      LLFPCond_aux_F7_unit_partial_apply (periodToPotPair L u) hφ _ _ hiso' n (periodToPotPair L h)
    show (L⁻¹ : ℂ) * (circleIntegral (actionPartial (periodToPotPair L u)) ((fun m => (L : ℂ) * c m) n)
      ((fun m => L * r m) n)) (periodToPotPair L h) = _
    rw [key, LLFPCond_aux_F7_quotient_dilate]
    have hder : ∀ z : ℂ, deriv (fun w : ℂ => directionQuotient (periodToPotPair L u) (periodToPotPair L h) ((L : ℂ) * w)) z =
        (L : ℂ) * deriv (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) ((L : ℂ) * z) := by
      intro z
      have := deriv_comp_mul_left (L : ℂ) (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) z
      rw [this, smul_eq_mul]
    simp_rw [hder]
    have hdil := LLFPCond_aux_F7_circleIntegral_dilate
      (fun w : ℂ => w * deriv (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) w) L (c n) (r n)
    have hfn : (fun w : ℂ => (fun w : ℂ => w * deriv (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) w) ((L : ℂ) * w)) =
        fun z : ℂ => z * ((L : ℂ) * deriv (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) ((L : ℂ) * z)) := by
      funext z; beta_reduce; ring
    rw [hfn] at hdil
    rw [hdil]
    field_simp

/-- **LLFP-F0-009, the `C^1` path form of the node**: along a path `gamma` differentiable at `s0` with
`gamma s0 = u` and velocity `gamma'`, the contour integral is differentiable in `s` with derivative
`oint lambda * d/dlambda ( DDelta_u[gamma'](lambda) / sqrt^c(Delta_u(lambda)^2-4) ) d lambda`. -/
theorem LLFPF0009_path_hasDerivAt (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L)
    (c : ℤ → ℂ) (r : ℤ → ℝ)
    (hiso : IsolatingFamily38 (realSlice (periodRescaledPhysicalPotential L u))
      (fun m => (L : ℂ) * c m) (fun m => L * r m)) (n : ℤ)
    (γ : ℝ → PeriodL2 L) (γ' : PeriodL2 L) (s₀ : ℝ) (hγ : HasDerivAt γ γ' s₀) (hγu : γ s₀ = u) :
    HasDerivAt (fun s : ℝ => circleIntegral (fun z : ℂ => z * deriv (periodRawDiscriminant L (γ s)) z /
        periodCanonicalRoot L (γ s) z) (c n) (r n))
      (circleIntegral (fun z : ℂ => z * deriv
        (fun w : ℂ => periodDiscrimDeriv L u w γ' / periodCanonicalRoot L u w) z) (c n) (r n)) s₀ := by
  obtain ⟨D, hD, hDh⟩ := LLFPF0009_contour_integrand_hasFDerivAt L u c r hiso n
  rw [← hDh γ']
  subst hγu
  exact hD.comp_hasDerivAt s₀ hγ

/-- Non-vacuity of the isolating hypothesis of F0-009: around every `u0 in L^2(T_L)` the circle family of F0-008 is
isolating and the F0-009 differentiation conclusion holds there. -/
theorem LLFPF0009_local (L : ℝ) [Fact (0 < L)] (u₀ : PeriodL2 L) :
    ∃ (c : ℤ → ℂ) (r : ℤ → ℝ), ∀ n : ℤ, 0 < r n ∧
      IsolatingFamily38 (realSlice (periodRescaledPhysicalPotential L u₀))
        (fun m => (L : ℂ) * c m) (fun m => L * r m) ∧
      ∃ D : PeriodL2 L →L[ℝ] ℂ,
        HasFDerivAt (fun v : PeriodL2 L => circleIntegral (fun z : ℂ => z * deriv (periodRawDiscriminant L v) z /
          periodCanonicalRoot L v z) (c n) (r n)) D u₀ ∧
        ∀ h : PeriodL2 L, D h = circleIntegral (fun z : ℂ => z * deriv
          (fun w : ℂ => periodDiscrimDeriv L u₀ w h / periodCanonicalRoot L u₀ w) z) (c n) (r n) := by
  obtain ⟨W, hW, c, r, hn⟩ := LLFPF0008_period_action_contour L u₀
  refine ⟨c, r, fun n => ?_⟩
  obtain ⟨hr, hu⟩ := hn n
  have h1 := (hu u₀ (mem_of_mem_nhds hW)).1
  exact ⟨hr, h1, LLFPF0009_contour_integrand_hasFDerivAt L u₀ c r h1 n⟩

/-! ### LLFP-F0-010: integrating the contour derivative by parts

Original statement: *For a closed counterclockwise `C^1` gap contour, the derivative identity in F0-009 gives
`D I_n(u)[h] = -(1/pi) oint_C DDelta_u(lambda)[h] / sqrt(Delta_u(lambda)^2-4) d lambda`. The boundary contribution of
`lambda` times the periodic contour integrand vanishes.* (Source l.235-241, `fld:eq:actionderivative`.)

Birkhoff-free: spectral/contour calculus. The "boundary term vanishes" step is the exact unit-period circle integration by
parts `NlsGge.GK38.ActionGradient.gradient_circle_integration_by_parts` (for the analytic direction quotient on the isolating
circle), transported to period `L` by the dilation. Open graph parents: F0-008 and F0-009 (conditional-closed through
non-mathematical edges only; zero provider fields). The contour is a circle (the contours of EXT-CONTOUR and of the source's
"locally fixed counterclockwise contour" are isolating circles); a general closed `C^1` contour is not claimed. -/

/-- Integration by parts on the period-`L` circle: `oint z * d/dz (DDelta[h]/R) = - oint DDelta[h]/R`
(`lambda` times the periodic integrand has equal endpoint values). -/
theorem LLFPCond_aux_F7_ibp_period (L : ℝ) [Fact (0 < L)] (u h : PeriodL2 L) (c : ℤ → ℂ) (r : ℤ → ℝ)
    (hiso : IsolatingFamily38 (realSlice (periodRescaledPhysicalPotential L u))
      (fun m => (L : ℂ) * c m) (fun m => L * r m)) (n : ℤ) :
    circleIntegral (fun z : ℂ => z * deriv
        (fun w : ℂ => periodDiscrimDeriv L u w h / periodCanonicalRoot L u w) z) (c n) (r n) =
      -circleIntegral (fun z : ℂ => periodDiscrimDeriv L u z h / periodCanonicalRoot L u z) (c n) (r n) := by
  have hL : 0 < L := Fact.out
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hφ : periodToPotPair L u ∈ gkW := by
    rw [periodToPotPair_apply]; exact realSlice_mem_gkW _
  have hiso' : IsolatingFamily38 (periodToPotPair L u) (fun m => (L : ℂ) * c m) (fun m => L * r m) := by
    rw [periodToPotPair_apply]; exact hiso
  have hibp := (gradient_circle_integration_by_parts (periodToPotPair L u) hφ
    (fun m => (L : ℂ) * c m) (fun m => L * r m) hiso' n (periodToPotPair L h)).2.2
  have hder : ∀ z : ℂ, deriv (fun w : ℂ => directionQuotient (periodToPotPair L u) (periodToPotPair L h)
      ((L : ℂ) * w)) z = (L : ℂ) * deriv (directionQuotient (periodToPotPair L u) (periodToPotPair L h))
        ((L : ℂ) * z) := by
    intro z
    have := deriv_comp_mul_left (L : ℂ) (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) z
    rw [this, smul_eq_mul]
  have hd1 := LLFPCond_aux_F7_circleIntegral_dilate
    (fun w : ℂ => w * deriv (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) w)
    L (c n) (r n)
  have hd2 := LLFPCond_aux_F7_circleIntegral_dilate
    (directionQuotient (periodToPotPair L u) (periodToPotPair L h)) L (c n) (r n)
  have hfn : (fun w : ℂ => (fun w : ℂ => w * deriv (directionQuotient (periodToPotPair L u)
      (periodToPotPair L h)) w) ((L : ℂ) * w)) =
      fun z : ℂ => z * ((L : ℂ) * deriv (directionQuotient (periodToPotPair L u) (periodToPotPair L h))
        ((L : ℂ) * z)) := by
    funext z; beta_reduce; ring
  rw [hfn] at hd1
  rw [LLFPCond_aux_F7_quotient_dilate]
  simp_rw [hder]
  have hibp' : (L : ℂ) * circleIntegral (fun z : ℂ => z * ((L : ℂ) * deriv (directionQuotient
      (periodToPotPair L u) (periodToPotPair L h)) ((L : ℂ) * z))) (c n) (r n) =
      -((L : ℂ) * circleIntegral (fun w : ℂ => directionQuotient (periodToPotPair L u)
        (periodToPotPair L h) ((L : ℂ) * w)) (c n) (r n)) := by
    rw [← hd1, ← hd2]
    exact hibp
  have := mul_left_cancel₀ hLc (hibp'.trans (mul_neg _ _).symm)
  exact this

/-- **LLFP-F0-010** (Birkhoff-free; spectral/contour calculus). If the period-`L` contour formula
`I_n(v) = (1/pi) oint_{C(c n, r n)} lambda Delta_v'(lambda)/sqrt^c(Delta_v(lambda)^2-4) d lambda` holds for `v` in a
neighbourhood `W` of `u` (this is `LLFPF0008_period_action_contour`) and the dilated circle is isolating for `S_L u`,
then the action `v |-> I_n(v)` is Frechet differentiable at `u` and, for every direction `h` in the physical field,
`D I_n(u)[h] = -(1/pi) oint_{C(c n, r n)} DDelta_u(lambda)[h] / sqrt^c(Delta_u(lambda)^2-4) d lambda`
(real derivative on the left, cast to `C`; complex `lambda`-integral on the right). -/
theorem LLFPF0010_action_directional_contour (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L)
    (c : ℤ → ℂ) (r : ℤ → ℝ) (n : ℤ) (W : Set (PeriodL2 L)) (hW : W ∈ nhds u)
    (hiso : IsolatingFamily38 (realSlice (periodRescaledPhysicalPotential L u))
      (fun m => (L : ℂ) * c m) (fun m => L * r m))
    (hform : ∀ v ∈ W, (periodGapAction L v n : ℂ) = (1 / (Real.pi : ℂ)) * circleIntegral
      (fun z : ℂ => z * deriv (periodRawDiscriminant L v) z / periodCanonicalRoot L v z) (c n) (r n)) :
    DifferentiableAt ℝ (fun v : PeriodL2 L => periodGapAction L v n) u ∧
    ∀ h : PeriodL2 L,
      ((fderiv ℝ (fun v : PeriodL2 L => periodGapAction L v n) u h : ℝ) : ℂ) =
        -(1 / (Real.pi : ℂ)) * circleIntegral
          (fun z : ℂ => periodDiscrimDeriv L u z h / periodCanonicalRoot L u z) (c n) (r n) := by
  have hL : 0 < L := Fact.out
  -- real differentiability of the action (real-analytic: EXT-CONTOUR + F0-021)
  have hfeq : (fun v : PeriodL2 L => periodGapAction L v n) = fun v =>
      L⁻¹ * (fun w : PhysicalL2 => actualGapActionAllE02_38 w n)
        (((periodPhysicalRescalingCLM L).restrictScalars ℝ) v) := by
    funext v
    rw [LLFPF0007_periodGapAction_eq_unit]
    simp only [ContinuousLinearMap.coe_restrictScalars', periodPhysicalRescalingCLM_apply]
  have hana : AnalyticAt ℝ (fun v : PeriodL2 L => periodGapAction L v n) u := by
    rw [hfeq]
    exact analyticAt_const.mul
      ((LiebLiniger.FixedPeriod.ContourActions.actual_gap_action_analytic n _ (Set.mem_univ _)).comp
        (((periodPhysicalRescalingCLM L).restrictScalars ℝ).analyticAt u))
  have hdiff : DifferentiableAt ℝ (fun v : PeriodL2 L => periodGapAction L v n) u :=
    hana.differentiableAt
  refine ⟨hdiff, fun h => ?_⟩
  obtain ⟨D, hD, hDh⟩ := LLFPF0009_contour_integrand_hasFDerivAt L u c r hiso n
  have hA := hdiff.hasFDerivAt
  have hC : HasFDerivAt (fun v : PeriodL2 L => (periodGapAction L v n : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun v : PeriodL2 L => periodGapAction L v n) u)) u :=
    Complex.ofRealCLM.hasFDerivAt.comp u hA
  have hD' : HasFDerivAt (fun v : PeriodL2 L => (periodGapAction L v n : ℂ))
      ((1 / (Real.pi : ℂ)) • D) u := by
    have h1 := hD.const_smul (1 / (Real.pi : ℂ))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hW] with v hv
    simpa only [Pi.smul_apply, smul_eq_mul] using hform v hv
  have hu := hC.unique hD'
  have := congrArg (fun T : PeriodL2 L →L[ℝ] ℂ => T h) hu
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply,
    smul_eq_mul] at this
  rw [this, hDh h, LLFPCond_aux_F7_ibp_period L u h c r hiso n]
  ring

/-- **LLFP-F0-008 + F0-009 + F0-010, local form around any `u0`**: there is a circle family, locally fixed, on which the
contour formula holds near `u0` with prefactor `1/pi`, the action is Frechet differentiable at `u0`, and
`D I_n(u0)[h] = -(1/pi) oint DDelta_{u0}[h]/sqrt^c(Delta_{u0}^2-4)`. -/
theorem LLFPF0010_local (L : ℝ) [Fact (0 < L)] (u₀ : PeriodL2 L) :
    ∃ (c : ℤ → ℂ) (r : ℤ → ℝ), ∀ n : ℤ, 0 < r n ∧
      IsolatingFamily38 (realSlice (periodRescaledPhysicalPotential L u₀))
        (fun m => (L : ℂ) * c m) (fun m => L * r m) ∧
      DifferentiableAt ℝ (fun v : PeriodL2 L => periodGapAction L v n) u₀ ∧
      ∀ h : PeriodL2 L,
        ((fderiv ℝ (fun v : PeriodL2 L => periodGapAction L v n) u₀ h : ℝ) : ℂ) =
          -(1 / (Real.pi : ℂ)) * circleIntegral
            (fun z : ℂ => periodDiscrimDeriv L u₀ z h / periodCanonicalRoot L u₀ z) (c n) (r n) := by
  obtain ⟨W, hW, c, r, hn⟩ := LLFPF0008_period_action_contour L u₀
  refine ⟨c, r, fun n => ?_⟩
  obtain ⟨hr, hu⟩ := hn n
  have h1 := (hu u₀ (mem_of_mem_nhds hW)).1
  exact ⟨hr, h1, LLFPF0010_action_directional_contour L u₀ c r n W hW h1
    (fun v hv => (hu v hv).2.2.2)⟩

end LiebLiniger.FixedPeriod.Conditional.F0007Chain
