import LiebLiniger.FixedPeriod.Conditional.Nls004G30ZClause

/-! Full physical perturbation radius with unchanged G30 data.
G29 supplies margins; the providers work for every supplied bounds witness. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge NlsGge.Pilot
open LiebLiniger.FixedPeriod.Spectral

theorem actualData_perturbation_bounds (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    ∀ J h t, |t| < nls004PerturbationRadius hc J h →
      ∃ bt : CoefficientBounds (chemicalPerturbedCoefficients c J h t),
        bt.lower = hc.lower / 2 ∧ bt.upper = hc.upper + hc.lower / 2 :=
  fun J h t ht => finite_chemical_perturbation_radius c hc J h t ht

theorem actualData_perturbedNormalizer (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    LLFPNls004PerturbedNormalizerClause (actualData L) c hc where
  normalizer := fun J h t _ bt =>
    actualData_normalizer L (chemicalPerturbedCoefficients c J h t) bt

theorem actualData_perturbedPhysicalLaw (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (hc : CoefficientBounds c) :
    LLFPNls004PerturbedPhysicalLawClause (actualData L) c hc where
  physicalLaw := fun J h t _ bt =>
    actualData_physicalLaw L (chemicalPerturbedCoefficients c J h t) bt

end LiebLiniger.FixedPeriod.Conditional.Nls004
