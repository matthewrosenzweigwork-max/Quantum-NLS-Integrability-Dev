import LiebLiniger.FixedPeriod.Atomic.G.G011Quantum
import LiebLiniger.FixedPeriod.Atomic.G.G011Classical

/-! LLFP-G-011, author candidate. Frozen manuscript SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561,
lines 1232-1238. Both equalities are in the existing trace-class Banach space.
No Birkhoff, Wigner, integrability or spectral realization hypothesis remains
in this export. This file asserts no independent review or node acceptance. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.G011
open Quantum Spectral Conditional Conditional.Nls004 S5003 G010

private theorem quantum_eventual (L : ℝ) [hL : Fact (0 < L)]
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (k : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) ε₀),
      Integrable (weightedQuantumRDM L hc k ε) (fullWeightActionLaw hc L) ∧
      Integrable (weightedClassicalRDM L hc k) (fullWeightActionLaw hc L) ∧
      Summable (fun n : ℤ →₀ ℕ =>
        ‖ggeSymbol L ε hε.1 c (configLabel n) • configurationRDM L ε hε.1 k n‖) ∧
      (ε ^ k) • quantumEnsembleRDM L hc k ε hε.1 =
        ∫ E, weightedQuantumRDM L hc k ε E ∂fullWeightActionLaw hc L := by
  obtain ⟨ε₀, hε₀, hd⟩ := @S5Density.quantumDensity_eventual_bound L hL c hc
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε
  have hqi : Integrable (weightedQuantumRDM L hc k ε) (fullWeightActionLaw hc L) :=
    @weighted_quantum_integrable_of_bound L hL c hc k ε hε.1 (hd ε hε)
  exact ⟨hqi, @weighted_classical_integrable L hL c hc k,
    @quantumEnsembleRDM_summable L hL c hc k ε hε.1 hqi,
    @quantumEnsembleRDM_eq_integral L hL c hc k ε hε.1 hqi⟩

/-- The classical ensemble is the Bochner mixture of the angle RDMs. For
every fixed `k ≥ 1` and sufficiently small positive epsilon, the factorial
RDM of the actual quantum GGE is the Bochner mixture of the Bethe RDMs.
Integrability and absolute trace-norm summability are retained explicitly. -/
theorem ensemble_rdm_bocher_representation (L : ℝ) [hL : Fact (0 < L)]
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
        ∫ E, weightedQuantumRDM L hc k ε E ∂fullWeightActionLaw hc L := by
  exact ⟨(@classicalEnsembleRDM_eq_integral L hL c hc k hk).1,
    (@classicalEnsembleRDM_eq_integral L hL c hc k hk).2,
    @quantum_eventual L hL c hc k⟩

end LiebLiniger.FixedPeriod.G011
