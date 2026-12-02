import LiebLiniger.FixedPeriod.Conditional.F0017Contour
import LiebLiniger.FixedPeriod.Conditional.F0017Rotation

/-!
# LLFP-F0-017 (CONDITIONAL on `LLFP-EXT-BIRKHOFF`): discriminant level sets are the fixed action tori

SUPPORT-ONLY, no ledger credit.  Providers EXT-BIRKHOFF / NLS-UNIT stay OPEN.

Original statement (atomic record, source l.243-244; proposed head
`(forall zeta, delta L u zeta = delta L v zeta) <-> (forall n, action L n u = action L n v)`):
"For summable actions, Delta is constant on each corresponding Birkhoff torus by finite-rotation invariance, density, and continuity.
Conversely equal entire discriminants imply equal actions by the same contour formula and canonical branch.  Thus equality of
discriminants identifies the action fiber; no extra inverse-spectral assumption is inserted."

Carriers: `delta L u zeta = periodRawDiscriminant L u zeta` (F0-005, the entire Floquet discriminant of `u in L^2(T_L; C)`),
`action L n u = periodGapAction L u n` (`I_n^{(L)}(u) = (2L/pi) int_{g_n} v_u`, F0-007), the same Birkhoff map `Phi` throughout.

* `LLFPF0017_conditional` takes the whole shared contract `LLFPExtBirkhoffContract Phi`; the converse implication does not use it
  (`LLFPF0017_actions_eq_of_discriminant_eq`, Birkhoff-free, F0-008 + contour deformation), the forward one reads BK1 (`analytic`,
  `analytic_symm`), BK3 (`bracket_conj`, `bracket_zz`) through F0-015 and BK6 (`action`).
* `LLFPF0017_levelSet_eq_actionTorus`: the level set of `Delta` through `u` is exactly the fixed action torus
  `{v | forall n, |Phi_L(v)_n|^2 = |Phi_L(u)_n|^2}`.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.F0017

open MeasureTheory NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open LiebLiniger.FixedPeriod.Conditional.F0015

/-- **LLFP-F0-017, CONDITIONAL on `LLFP-EXT-BIRKHOFF`.**  For `L > 0`, every unit-period map `Phi` satisfying the shared contract and
all `u, v in L^2(T_L; C)`: the entire discriminants of `u` and `v` coincide iff all gap actions coincide. -/
theorem LLFPF0017_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (u v : LLFPPeriodPhysicalL2 L) :
    (∀ ζ : ℂ, periodRawDiscriminant L u ζ = periodRawDiscriminant L v ζ) ↔
      (∀ n : ℤ, periodGapAction L u n = periodGapAction L v n) :=
  ⟨fun h n => LLFPF0017_actions_eq_of_discriminant_eq L u v h n,
    fun h ζ => LLFPF0017_discriminant_eq_of_actions_eq L hB u v h ζ⟩

/-- The same statement in Birkhoff coordinates: `Delta_u = Delta_v` iff `|Phi_L(u)_n|^2 = |Phi_L(v)_n|^2` for all `n`. -/
theorem LLFPF0017_conditional_birkhoff (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (u v : LLFPPeriodPhysicalL2 L) :
    (∀ ζ : ℂ, periodRawDiscriminant L u ζ = periodRawDiscriminant L v ζ) ↔
      (∀ n : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2 = ‖(LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n‖ ^ 2) := by
  rw [LLFPF0017_conditional L Φ hB u v]
  simp only [gapAction_eq_normSq L hB]

/-- Discriminant level sets are the fixed action tori. -/
theorem LLFPF0017_levelSet_eq_actionTorus (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (u : LLFPPeriodPhysicalL2 L) :
    {v : LLFPPeriodPhysicalL2 L | ∀ ζ : ℂ, periodRawDiscriminant L v ζ = periodRawDiscriminant L u ζ} =
      {v | ∀ n : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ v : ℤ → ℂ) n‖ ^ 2 =
        ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h n
    exact ((LLFPF0017_conditional_birkhoff L Φ hB v u).mp h) n
  · intro h
    exact (LLFPF0017_conditional_birkhoff L Φ hB v u).mpr h

end LiebLiniger.FixedPeriod.Conditional.F0017
