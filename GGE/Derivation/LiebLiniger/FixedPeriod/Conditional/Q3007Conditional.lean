/-
CONDITIONAL `LLFP-Q3-007` (support-only, not rooted, no ledger credit): "Apply the shared compact-torus and
active-phase homeomorphism interface".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
l.119-128 (`fld:eq:anglelaw`, `fld:eq:torus`).

Statement (node record): if `I_n >= 0` and `sum I_n < infty`, the map from the product of circles over `{n : I_n > 0}` to
`l^2`, `theta -> (sqrt(I_n) theta_n)_n` (zero inactive coordinates), is a homeomorphism onto `{|z_n|^2 = I_n}`, which is
compact; composing with the continuous inverse Birkhoff map gives the compact `K_E` and its phase homeomorphism.
Instantiated with `I_n = E_{-n}` (`LLFPF19_action`; `sum I_n < infty` by reindexing `sum E_m < infty`).

Parents: `LLFP-F0-018` (exact, `Spectral/ActionTorus`: `actionPhaseHomeomorph`, `actionFiber_compact`) and the conditional
`LLFP-F0-019` (`F0019Conditional`: `K_E = LLFPActionTorus`, the closed embedding `LLFPAngleMap`), through the conditional
`LLFP-F0-006`.  The only added hypothesis is the shared provider contract `hB : LLFPExtBirkhoffContract Phi`
(EXT-BIRKHOFF stays OPEN); it is used (via `hB.toCanonicalMap`, BK1 continuity of `Phi_L^{-1}`) only for the `K_E`
conjuncts.  The `l^2` homeomorphism/compactness conjunct is exact and contract-free.

Aux names `LLFPCond_aux_Q3007_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.F0019Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot Set
open LiebLiniger.FixedPeriod.FiniteRotations

/-! ### The phase homeomorphism onto `K_E` -/

section Core

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)

/-- **The Q3 phase homeomorphism**: the compact product of circles over the active indices `{n : E_{-n} > 0}`
is homeomorphic (as a subspace of `H = L^2(T_L; C)`) to `K_E`, via `theta ↦ Phi_L^{-1}((sqrt(E_{-n}) theta_n)_n)`. -/
def LLFPQ3007PhaseHomeomorph (h : LLFPBirkhoffCanonicalMap Φ) :
    ActionPhases (LLFPF19_action E) ≃ₜ ↥(LLFPActionTorus L Φ E) :=
  ((LLFPF19_angleMap_isClosedEmbedding L Φ E hE0 hE h).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (LLFPActionTorus_eq_range L Φ E hE0 hE).symm)

theorem LLFPQ3007PhaseHomeomorph_apply (h : LLFPBirkhoffCanonicalMap Φ)
    (θ : ActionPhases (LLFPF19_action E)) :
    ((LLFPQ3007PhaseHomeomorph L Φ E hE0 hE h θ : ↥(LLFPActionTorus L Φ E)) : LLFPPeriodPhysicalL2 L) =
      LLFPAngleMap L Φ E hE0 hE θ := rfl

end Core

/-! ### Conditional headline -/

section Headline

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
  (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE0 : ∀ m, 0 ≤ E m) (hE : Summable E)

include hB hE0 hE

/-- **`LLFP-Q3-007`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (through the conditional `LLFP-F0-019`/`LLFP-F0-006`; exact
parent `LLFP-F0-018`).  For a nonnegative summable action sequence `E` (so `I_n = E_{-n}` is nonnegative and summable):
(i) the phase product over the active indices `{n : E_{-n} > 0}` is homeomorphic to the fiber
`{z : l^2 | |z_n|^2 = E_{-n}}` (the exact F0-018 map `theta ↦ (sqrt(E_{-n}) theta_n)_n`) and the fiber is compact;
(ii) the phase product is homeomorphic to `K_E = {Phi_L^{-1}(z) : |z_{-m}|^2 = E_m}`, the homeomorphism being the angle
map `theta ↦ Phi_L^{-1}((sqrt(E_{-n}) theta_n)_n)`, and `K_E` is compact in `H`. -/
theorem LLFPQ3007Conditional_actionTorus_phase_homeomorphism :
    (Nonempty (ActionPhases (LLFPF19_action E) ≃ₜ {z : RotationL2 // actionFiber (LLFPF19_action E) z}) ∧
      IsCompact {z : RotationL2 | actionFiber (LLFPF19_action E) z}) ∧
    (∃ e : ActionPhases (LLFPF19_action E) ≃ₜ ↥(LLFPActionTorus L Φ E),
        ∀ θ, ((e θ : ↥(LLFPActionTorus L Φ E)) : LLFPPeriodPhysicalL2 L) = LLFPAngleMap L Φ E hE0 hE θ) ∧
      IsCompact (LLFPActionTorus L Φ E) :=
  ⟨⟨⟨actionPhaseHomeomorph (LLFPF19_action E) (LLFPCond_aux_F19_action_nonneg hE0)
        (LLFPCond_aux_F19_action_summable hE)⟩,
      actionFiber_compact (LLFPF19_action E) (LLFPCond_aux_F19_action_summable hE)⟩,
    ⟨LLFPQ3007PhaseHomeomorph L Φ E hE0 hE hB.toCanonicalMap, fun θ => rfl⟩,
    LLFPF19_torus_isCompact L Φ E hE0 hE hB.toCanonicalMap⟩

/-- The packet's proposed shape `Nonempty (Homeomorph (ActivePhaseProduct I) (actionTorus L I)) ∧ IsCompact (actionTorus L I)`
with `I = fun n => E (-n)`. -/
theorem LLFPQ3007Conditional_proposedShape :
    Nonempty (ActionPhases (LLFPF19_action E) ≃ₜ ↥(LLFPActionTorus L Φ E)) ∧
      IsCompact (LLFPActionTorus L Φ E) :=
  ⟨⟨LLFPQ3007PhaseHomeomorph L Φ E hE0 hE hB.toCanonicalMap⟩,
    LLFPF19_torus_isCompact L Φ E hE0 hE hB.toCanonicalMap⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
