import LiebLiniger.FixedPeriod.Conditional.Nls004Contract
import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.Nls004Defs

/-! Strengthened G30 wrapper, copied from the frozen batch-007 specification.
Support only; no four-clause provider is constructed in this module. -/

set_option autoImplicit false

namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Conditional
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal

-- NEW: the extended nonnegative physical spectral charge.
noncomputable def LLFPB4_physicalChargeENN
    (L : ℝ) [Fact (0 < L)] (j : ℕ)
    (u : LLFPPeriodPhysicalL2 L) : ℝ≥0∞ :=
  ∫⁻ lam : ℝ, ENNReal.ofReal
    ((2 * L / Real.pi) * (2 * lam) ^ (2 * j) *
      rescaledPeriodHeight L u lam) ∂volume

-- NEW: real extension. At an infinite charge it is conventionally zero;
-- only finite charges may be used as the physical local hierarchy.
noncomputable def LLFPB4_physicalCharge
    (L : ℝ) [Fact (0 < L)] (j : ℕ)
    (u : LLFPPeriodPhysicalL2 L) : ℝ :=
  (LLFPB4_physicalChargeENN L j u).toReal

-- NEW: positive extended full energy, including every hierarchy order.
-- Its behavior for a negative coefficient is only an off-class convention.
noncomputable def LLFPB4_fourierEnergyENN
    (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ)
    (N : ℕ) (z : FourierPlane N) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (NlsGge.coefficient c j) *
    LLFPB4_physicalChargeENN L j (nls004FourierField L N z)

-- NEW: only after finiteness is earned does this mean a real physical energy.
noncomputable def LLFPB4_fourierEnergy
    (L : ℝ) [Fact (0 < L)] (c : ℕ → ℝ)
    (N : ℕ) (z : FourierPlane N) : ℝ :=
  (LLFPB4_fourierEnergyENN L c N z).toReal

-- NEW: definition bindings, not assumptions of a Gibbs conclusion.
def LLFPB4_Nls004SourceBindings
    (L : ℝ) [Fact (0 < L)]
    (Phi : NlsGge.Pilot.PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : LLFPNls004UnrealizedObjects L Phi) : Prop :=
  (∀ j u, D.charge j u = LLFPB4_physicalCharge L j u) ∧
  (∀ c N z, D.fourierEnergy c N z = LLFPB4_fourierEnergy L c N z)

-- NEW: the repaired final contract. The old contract is retained by name
-- so that its four full clause definitions are neither paraphrased nor dropped.
def LLFPB4_RepairedExtNls004Contract
    (L : ℝ) [Fact (0 < L)]
    (Phi : NlsGge.Pilot.PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : LLFPNls004UnrealizedObjects L Phi)
    (c : ℕ → ℝ) (hc : NlsGge.CoefficientBounds c) : Prop :=
  LLFPB4_Nls004SourceBindings L Phi D ∧
  (∀ N z, LLFPB4_fourierEnergyENN L c N z ≠ ⊤) ∧
  (∀ J h t, |t| < nls004PerturbationRadius hc J h →
    ∀ N z, LLFPB4_fourierEnergyENN L
      (LiebLiniger.FixedPeriod.Spectral.chemicalPerturbedCoefficients c J h t)
      N z ≠ ⊤) ∧
  LLFPExtNls004Contract L Phi D c hc

abbrev RepairedExtNls004Contract := LLFPB4_RepairedExtNls004Contract

namespace Nls004

noncomputable def actualPhiEquiv : NlsGge.Pilot.PhysicalL2 ≃ LLFPBirkhoffCoordinates :=
  Phi_actual

theorem actualPhiEquiv_eq : actualPhiEquiv = Phi_actual := rfl

end Nls004
end LiebLiniger.FixedPeriod.Conditional
