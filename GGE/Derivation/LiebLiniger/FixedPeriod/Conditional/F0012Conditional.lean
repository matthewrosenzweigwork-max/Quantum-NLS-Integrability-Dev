/-
LLFP-F0-012, CONDITIONAL on `LLFPExtBirkhoffContract` through F0-006 / F0-007 (support-only, no ledger credit).

Source l.99-111 (`sp:eq:reflection`, `sp:eq:sigma`): with `|Phi_L(u)_{-m}|^2 = E_m`, `G_m = -2 g_{-m}` and
`sigma_E(dr) = (L/pi) v_u(-r/2) dr`, prove `sigma_E(G_m) = E_m` and `sigma_E(R) = sum_m E_m = M`.

The only Birkhoff input is the label identity `|Phi_L(u)_n|^2 = I_n^{(L)}(u)` (action link `K_L`, gap G1 of
`BirkhoffContract.NOTES.md`), obtained from the contract field `action` (BK6) and F0-007 (`I_n(S_L u) = L I_n(u)`);
the total mass uses the F0-006 mass identity `‖Phi_L u‖ = ‖u‖` (BK2 through `LLFPF0006Conditional_normalization`).
Fields BK1/BK3/BK4/BK5 are not used.  The spectral content (change of variables with Jacobian 2, disjoint gaps,
`v_u = 0` off the gaps) is the Birkhoff-free module `F0012Reflected`.
-/
import LiebLiniger.FixedPeriod.Conditional.F0012Reflected
import LiebLiniger.FixedPeriod.Conditional.F0006Conditional
import LiebLiniger.FixedPeriod.Conditional.F0007Chain

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped ENNReal

section Link

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **The action link `K_L`** (gap G1): the period-`L` Birkhoff coordinates square to the period-`L` actions,
`|Phi_L(u)_n|^2 = I_n^{(L)}(u) = (2L/pi) int_{g_n} v_u`.  Uses exactly the contract field `action` (BK6) at
`S_L u` and `LLFPF0007_action_scaling`. -/
theorem LLFPF0012_actionLink_of_field
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (u : LLFPPeriodPhysicalL2 L) (n : ℤ) :
    ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2 = periodGapAction L u n := by
  have hL : 0 < L := Fact.out
  have hS : LLFPCond_aux_F6_S L u = periodRescaledPhysicalPotential L u :=
    periodPhysicalRescalingCLM_apply L u
  rw [LLFPCond_aux_F6_map_apply]
  have h1 : (((LLFPCond_aux_F6_c L : ℝ) : ℂ) • Φ (LLFPCond_aux_F6_S L u) : LLFPBirkhoffCoordinates) n
      = ((LLFPCond_aux_F6_c L : ℝ) : ℂ) * (Φ (LLFPCond_aux_F6_S L u) : ℤ → ℂ) n := rfl
  rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hact, hS,
    LLFPF0007_action_scaling]
  have := LLFPCond_aux_F6_c_sq_mul L
  calc LLFPCond_aux_F6_c L ^ 2 * (L * periodGapAction L u n)
      = (L * LLFPCond_aux_F6_c L ^ 2) * periodGapAction L u n := by ring
    _ = periodGapAction L u n := by rw [this, one_mul]

/-- The plan statement `LLFPPeriodActionLinkStatement` of `BirkhoffContractConsumers`, proved (needs only the
field `action`; F0-007 is a theorem here, so its statement hypothesis is discharged). -/
theorem LLFPF0012_periodActionLinkStatement : LLFPPeriodActionLinkStatement L := by
  intro Φ hB _ u n
  exact LLFPF0012_actionLink_of_field L Φ hB.action u n

end Link

section Main

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Core of the node: given the action field BK6 and the period-`L` mass identity for this `u`
(`‖Phi_L u‖ = ‖u‖`, the F0-006 output), the four assertions of the node. -/
theorem LLFPF0012_core
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (u : LLFPPeriodPhysicalL2 L) (hmass : ‖LLFPBirkhoffPeriodMap L Φ u‖ = ‖u‖)
    (E : ℤ → ℝ) (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m) :
    (∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m)) ∧
    HasSum E (‖u‖ ^ 2) ∧
    reflectedGapMeasure L u univ = ENNReal.ofReal (∑' m : ℤ, E m) ∧
    reflectedGapMeasure L u univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hgap : ∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m) := by
    intro m
    rw [LLFPF0012_gap_measure, ← hE m, LLFPF0012_actionLink_of_field L Φ hact u (-m)]
    rfl
  have hsq : HasSum (fun n : ℤ => ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2) (‖u‖ ^ 2) := by
    have h2 := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (LLFPBirkhoffPeriodMap L Φ u)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    rwa [hmass] at h2
  have hE_sum : HasSum E (‖u‖ ^ 2) := by
    have h3 := ((Equiv.neg ℤ).hasSum_iff (f := fun n : ℤ =>
      ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2)).mpr hsq
    have h4 : (fun n : ℤ => ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2) ∘ (Equiv.neg ℤ) = E := by
      funext m
      exact hE m
    rwa [h4] at h3
  have hE0 : ∀ m, 0 ≤ E m := fun m => by rw [← hE m]; positivity
  have htot : reflectedGapMeasure L u univ = ENNReal.ofReal (∑' m : ℤ, E m) := by
    rw [LLFPF0012_total_mass, ENNReal.ofReal_tsum_of_nonneg hE0 hE_sum.summable]
    exact tsum_congr hgap
  exact ⟨hgap, hE_sum, htot, by rw [htot, hE_sum.tsum_eq]⟩

/-- **LLFP-F0-012, finer form**: the same conclusion from the canonical-map part (BK1-BK4, used only through the
F0-006 mass identity BK2) and the action field (BK6) as two separate hypotheses. -/
theorem LLFPF0012_of_fields (hC : LLFPBirkhoffCanonicalMap Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ) (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m) :
    (∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m)) ∧
    HasSum E (‖u‖ ^ 2) ∧
    reflectedGapMeasure L u univ = ENNReal.ofReal (∑' m : ℤ, E m) ∧
    reflectedGapMeasure L u univ = ENNReal.ofReal (‖u‖ ^ 2) :=
  LLFPF0012_core L Φ hact u (LLFPCond_aux_F6_mass L Φ hC u) E hE

/-- **LLFP-F0-012, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (graph parents F0-006, F0-007).  For every `L > 0`, every
unit-period map `Phi` satisfying the shared contract, every `u in L^2(T_L)` and every `E : Z -> R` with
`|Phi_L(u)_{-m}|^2 = E_m` (source `sp:eq:reflection`; `u = u_E = Phi_L^{-1}(z)` for any `z` with
`|z_{-m}|^2 = E_m`), with `sigma_E(dr) = (L/pi) v_u(-r/2) dr` (`reflectedGapMeasure`) and `G_m = -2 g_{-m}`
(`reflectedGap`):
1. `sigma_E(G_m) = E_m`;
2. `sum_m E_m = ‖u‖^2` (Parseval; so `M = ‖u‖^2`);
3. `sigma_E(R) = sum_m E_m` and `sigma_E(R) = ‖u‖^2 = M` (in `[0, oo]`, `ofReal`).
Fields used: `action` (label identity) and, through `LLFPF0006Conditional_normalization`, `mass`; not
`sobolev`. -/
theorem LLFPF0012_conditional (hB : LLFPExtBirkhoffContract Φ)
    (u : LLFPPeriodPhysicalL2 L)
    (E : ℤ → ℝ) (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m) :
    (∀ m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (E m)) ∧
    HasSum E (‖u‖ ^ 2) ∧
    reflectedGapMeasure L u univ = ENNReal.ofReal (∑' m : ℤ, E m) ∧
    reflectedGapMeasure L u univ = ENNReal.ofReal (‖u‖ ^ 2) :=
  LLFPF0012_core L Φ hB.action u ((LLFPF0006Conditional_normalization L Φ hB).mass u) E hE

/-- The Birkhoff-free reading of the node: the same assertions with the label `E_m` defined by the height formula
`E_m = I_{-m}^{(L)}(u) = (2L/pi) int_{g_{-m}} v_u` (no contract).  The Parseval total `sum_m E_m = ‖u‖^2` is
then exactly the sum rule `sum_n I_n = ‖u‖^2`, which needs the Birkhoff map (BK2 + BK6) and is not part of
this form. -/
theorem LLFPF0012_spectral (u : LLFPPeriodPhysicalL2 L) (m : ℤ) :
    reflectedGapMeasure L u (reflectedGap L u m) = ENNReal.ofReal (periodGapAction L u (-m)) ∧
    reflectedGapMeasure L u univ = ∑' m : ℤ, reflectedGapMeasure L u (reflectedGap L u m) :=
  ⟨LLFPF0012_gap_measure L u m, LLFPF0012_total_mass L u⟩

end Main

end LiebLiniger.FixedPeriod.Conditional
