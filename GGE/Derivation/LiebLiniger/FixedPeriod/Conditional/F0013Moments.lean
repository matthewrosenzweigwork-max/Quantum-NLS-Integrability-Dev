/-
LLFP-F0-013 (CONDITIONAL node, support-only, no ledger credit): every even moment of the reflected gap measure,
`int r^(2j) sigma_u(dr) = Q_(2j)(u)` (source l.110 `sp:eq:sigma`, via the trace identity l.402-408
`sp:eq:classicaltrace`), for smooth `L`-periodic `u`.

NO provider field is used: the proof is the change of variables `r = -2 lambda` (absolute Jacobian `2`, evenness of
`r^(2j)`) applied to the F0-007 charge trace formula `LLFPF0007_trace_charge_formula` and the F0-012 measure
`reflectedGapMeasure`; no Birkhoff map or contract occurs.  The open graph parents F0-007 / F0-012 are used only as
Birkhoff-free theorems (their conditional status comes through F0-006 / the label link `|Phi_L(u)_{-m}|^2 = E_m` of F0-012,
neither of which is used here).
Frozen source SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
-/
import LiebLiniger.FixedPeriod.Conditional.F0007Chain
import LiebLiniger.FixedPeriod.Conditional.F0012Reflected

set_option autoImplicit false

namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open scoped ContDiff NNReal ENNReal
open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

/-- **LLFP-F0-013, spectral form** (no contract).  Given the F0-007 trace integral for the index `2j`
(an integrable `(2 lambda)^(2j) v_u` with value `(2L/pi) int (2 lambda)^(2j) v_u`), the `2j`-th moment of the reflected gap
measure is integrable and equals that value. -/
theorem LLFPF0013_moment_of_trace (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (j : ℕ)
    (hint : Integrable (fun x : ℝ => (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x)) :
    Integrable (fun r : ℝ => r ^ (2 * j)) (reflectedGapMeasure L u) ∧
      ∫ r : ℝ, r ^ (2 * j) ∂(reflectedGapMeasure L u) =
        (2 * L / Real.pi) * ∫ x : ℝ, (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x := by
  have hL : 0 < L := Fact.out
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun x => (2 * x) ^ (2 * j) * rescaledPeriodHeight L u x with hg
  -- density as an `ℝ≥0`-valued function
  set ρ : ℝ → ℝ := fun r => (L / Real.pi) * rescaledPeriodHeight L u (-r / 2) with hρ
  have hρnn : ∀ r, 0 ≤ ρ r := fun r => by
    have := LLFPCond_aux_F12_height_nonneg L u (-r / 2)
    simp only [hρ]; positivity
  have hρcont : Continuous ρ := by
    simp only [hρ]
    exact continuous_const.mul ((LLFPCond_aux_F12_height_continuous L u).comp
      ((continuous_neg).div_const 2))
  have hfm : Measurable (fun r => (ρ r).toNNReal) := (hρcont.measurable).real_toNNReal
  have hmeas : reflectedGapMeasure L u =
      volume.withDensity (fun r => ((ρ r).toNNReal : ℝ≥0∞)) := rfl
  -- evenness + change of variables: `r^(2j) * v(-r/2) = g (-r/2)`
  have hkey : ∀ r : ℝ, ρ r * r ^ (2 * j) = (L / Real.pi) * g ((-1 / 2 : ℝ) * r) := by
    intro r
    simp only [hρ, hg]
    have h1 : (2 * ((-1 / 2 : ℝ) * r)) = -r := by ring
    have h2 : (-r / 2) = ((-1 / 2 : ℝ) * r) := by ring
    rw [h1, h2, Even.neg_pow ⟨j, by ring⟩]
    ring
  have hgc : Integrable (fun r : ℝ => g ((-1 / 2 : ℝ) * r)) :=
    hint.comp_mul_left' (by norm_num)
  have hsmul : ∀ r : ℝ, (ρ r).toNNReal • r ^ (2 * j) = ρ r * r ^ (2 * j) := fun r => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hρnn r), smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hmeas, integrable_withDensity_iff_integrable_smul hfm]
    have : (fun r : ℝ => (ρ r).toNNReal • r ^ (2 * j)) =
        fun r => (L / Real.pi) * g ((-1 / 2 : ℝ) * r) := by
      funext r; rw [hsmul, hkey]
    rw [this]
    exact hgc.const_mul _
  · rw [hmeas, integral_withDensity_eq_integral_smul hfm]
    have : (fun r : ℝ => (ρ r).toNNReal • r ^ (2 * j)) =
        fun r => (L / Real.pi) * g ((-1 / 2 : ℝ) * r) := by
      funext r; rw [hsmul, hkey]
    rw [this, integral_const_mul, Measure.integral_comp_mul_left g (-1 / 2 : ℝ)]
    have habs : |(-1 / 2 : ℝ)⁻¹| = 2 := by norm_num
    rw [habs, smul_eq_mul]
    field_simp

/-- **LLFP-F0-013** (headline; Birkhoff-free, no contract hypothesis).  For smooth `L`-periodic `U` represented by
`u in L^2(T_L)` (exactly the hypotheses of `LLFPF0007_trace_charge_formula`) and every `j >= 0`, the even power `r^(2j)` is
`sigma_u`-integrable (finiteness) and
`int r^(2j) sigma_u(dr) = Q_(2j)(u)`,
where `sigma_u = reflectedGapMeasure L u` is `(L/pi) v_u(-r/2) dr` and `Q_(2j)(u) = periodLocalCharge L U j` is the physical
local charge. -/
theorem LLFPF0013_even_moment (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L) (u : PeriodL2 L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U)
    (j : ℕ) :
    Integrable (fun r : ℝ => r ^ (2 * j)) (reflectedGapMeasure L u) ∧
      ∫ r : ℝ, r ^ (2 * j) ∂(reflectedGapMeasure L u) = periodLocalCharge L U j := by
  obtain ⟨hint, hQ⟩ := LLFPF0007_trace_charge_formula L U hU hper u hu j
  obtain ⟨h1, h2⟩ := LLFPF0013_moment_of_trace L u j hint
  exact ⟨h1, h2.trans hQ.symm⟩

/-- The same statement as an identity in `[0, oo]` (the lintegral of the nonnegative even power). -/
theorem LLFPF0013_even_moment_lintegral (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L) (u : PeriodL2 L)
    (hu : (u : AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L))] AddCircle.liftIoc L 0 U)
    (j : ℕ) :
    ∫⁻ r : ℝ, ENNReal.ofReal (r ^ (2 * j)) ∂(reflectedGapMeasure L u) =
      ENNReal.ofReal (periodLocalCharge L U j) := by
  obtain ⟨h1, h2⟩ := LLFPF0013_even_moment L U hU hper u hu j
  rw [← h2]
  exact (ofReal_integral_eq_lintegral_ofReal h1
    (Filter.Eventually.of_forall fun r => by
      simp only [Pi.zero_apply]; exact Even.pow_nonneg ⟨j, by ring⟩ r)).symm

/-- Non-vacuity of the representation hypothesis: the headline for the canonical `L^2(T_L)` class of a smooth periodic
`U` (`smoothPeriodL2`). -/
theorem LLFPF0013_even_moment_smooth (L : ℝ) [Fact (0 < L)] (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U L) (j : ℕ) :
    Integrable (fun r : ℝ => r ^ (2 * j)) (reflectedGapMeasure L (smoothPeriodL2 L U hU hper)) ∧
      ∫ r : ℝ, r ^ (2 * j) ∂(reflectedGapMeasure L (smoothPeriodL2 L U hU hper)) =
        periodLocalCharge L U j :=
  LLFPF0013_even_moment L U hU hper _ (smoothPeriodL2_coeFn L U hU hper) j

end LiebLiniger.FixedPeriod.Conditional
