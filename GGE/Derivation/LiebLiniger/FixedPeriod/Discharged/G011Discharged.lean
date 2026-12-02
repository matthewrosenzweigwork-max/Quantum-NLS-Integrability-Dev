import LiebLiniger.FixedPeriod.Atomic.G.LLFP_G_011

 

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Discharged
open Quantum Spectral Conditional Conditional.Nls004 S5003 G010 G011

/-- Concrete factorial quantum and physical classical GGE mixture identities,
with all source binders and all finiteness obligations discharged. -/
theorem LLFPG011_discharged (L : ℝ) [Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) (hk : 1 ≤ k) :
    Integrable (LLFPB6_physicalTC (volume : Measure (AddCircle L)) k) (g30TargetLaw L c) ∧
    classicalEnsembleRDM L c k =
      (∫ E, weightedClassicalRDM L hc k E ∂fullWeightActionLaw hc L) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) ε₀),
      Integrable (weightedQuantumRDM L hc k ε) (fullWeightActionLaw hc L) ∧
      Integrable (weightedClassicalRDM L hc k) (fullWeightActionLaw hc L) ∧
      Summable (fun n : ℤ →₀ ℕ =>
        ‖ggeSymbol L ε hε.1 c (configLabel n) • configurationRDM L ε hε.1 k n‖) ∧
      (ε ^ k) • quantumEnsembleRDM L hc k ε hε.1 =
        ∫ E, weightedQuantumRDM L hc k ε E ∂fullWeightActionLaw hc L :=
  ensemble_rdm_bocher_representation L hc k hk

end LiebLiniger.FixedPeriod.Discharged
