import LiebLiniger.FixedPeriod.Conditional.Nls004G30Energy
import LiebLiniger.FixedPeriod.Conditional.Nls004G30Gap
import LiebLiniger.FixedPeriod.Conditional.Nls004G30Target
import LiebLiniger.FixedPeriod.Conditional.Nls004G30Sobolev

/-! Fixed source-bound data for G30. The family is selected before coefficients,
bounds witnesses and finite perturbations. Support only, pending independent review. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open MeasureTheory NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Spectral

local instance (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _
local instance (s : ℝ) : MeasurableSpace (NlsGge.Sobolev38.SobolevCarrier38 s) := borel _

/-- The frozen physical objects, independent of all bounds witnesses. -/
def actualData (L : ℝ) [Fact (0 < L)] :
    LLFPNls004UnrealizedObjects L actualPhiEquiv where
  charge := LLFPB4_physicalCharge L
  fourierEnergy := LLFPB4_fourierEnergy L
  targetLaw := g30TargetLaw L
  targetNormalizer := g30TargetNormalizer L
  remainder := g30Remainder L
  inverseActionAngle := g30InverseActionAngle L
  inverse_measurable := g30_inverse_measurable L
  same_inverse := g30_same_inverse L
  sobolevEmbedding := g30SobolevEmbedding L
  sobolevFourierField := g30SobolevFourierField L
  sobolevTargetLaw := g30SobolevTargetLaw L

theorem actualData_sourceBindings (L : ℝ) [Fact (0 < L)] :
    LLFPB4_Nls004SourceBindings L actualPhiEquiv (actualData L) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem actualData_inverseBindings (L : ℝ) [Fact (0 < L)] :
    (actualData L).inverseActionAngle = g30InverseActionAngle L ∧
      ∀ c, (actualData L).remainder c = g30Remainder L c :=
  ⟨rfl, fun _ => rfl⟩

theorem actualData_energy_finite (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    ∀ N z, LLFPB4_fourierEnergyENN L c N z ≠ ⊤ :=
  g30_energy_finite L hc

theorem actualData_perturbed_energy_finite (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    ∀ J h t, |t| < nls004PerturbationRadius hc J h →
      ∀ N z, LLFPB4_fourierEnergyENN L
        (chemicalPerturbedCoefficients c J h t) N z ≠ ⊤ :=
  g30_perturbed_energy_finite L hc

end LiebLiniger.FixedPeriod.Conditional.Nls004
