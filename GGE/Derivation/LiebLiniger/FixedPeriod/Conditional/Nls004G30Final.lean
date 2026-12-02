import LiebLiniger.FixedPeriod.Conditional.Nls004G30FClause
import LiebLiniger.FixedPeriod.Conditional.Nls004G30Perturb

 


set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Spectral

theorem actualData_perturbedFourier (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    LLFPNls004PerturbedFourierClause (actualData L) c hc where
  fourier := by
    intro J h t ht
    obtain ⟨bt, _⟩ := actualData_perturbation_bounds c hc J h t ht
    exact actualData_fourier L (chemicalPerturbedCoefficients c J h t) bt

theorem actualData_finitePerturbation (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    LLFPNls004FinitePerturbationClause (actualData L) c hc where
  coefficient_bounds := actualData_perturbation_bounds c hc
  normalizer := actualData_perturbedNormalizer L c hc
  physicalLaw := actualData_perturbedPhysicalLaw L c hc
  fourier := actualData_perturbedFourier L c hc

/-- The four original clauses, all for the same fixed data. -/
theorem actualData_extContract (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    LLFPExtNls004Contract L actualPhiEquiv (actualData L) c hc where
  fourier := actualData_fourier L c hc
  normalizer := actualData_normalizer L c hc
  physicalLaw := actualData_physicalLaw L c hc
  finitePerturbation := actualData_finitePerturbation L c hc

/-- The exact frozen G30 target, including source bindings and both ENN-finiteness
conjuncts before the original four clauses. -/
theorem G30_final (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    RepairedExtNls004Contract L actualPhiEquiv (actualData L) c hc :=
  ⟨actualData_sourceBindings L, actualData_energy_finite L c hc,
    actualData_perturbed_energy_finite L c hc, actualData_extContract L c hc⟩

end LiebLiniger.FixedPeriod.Conditional.Nls004
