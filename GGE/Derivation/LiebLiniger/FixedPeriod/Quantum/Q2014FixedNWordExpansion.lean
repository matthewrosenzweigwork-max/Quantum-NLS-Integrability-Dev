import LiebLiniger.FixedPeriod.Quantum.Q2014PhysicalCoreExpectation
import LiebLiniger.FixedPeriod.Quantum.Q2014PhysicalWordNormalOrder

/-! The fixed-sector expectation of the actual word normal-order formula,
retaining its original normalized kernels and original physical state. -/
noncomputable section
open MeasureTheory
open scoped DirectSum InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- ACTUAL fixed-N anti-normal expectation, all independent p/q words, equals
the normal Wick expectation plus finite positive-epsilon actual corrections. -/
theorem sourceFixedN_words_normalOrder_expansion (ε : ℝ) (hε : 0 < ε)
    (p q : ℕ) (gs : Fin p → Lp ℂ 2 μ) (hs : Fin q → Lp ℂ 2 μ)
    (N : ℕ) (ψ : SymmetricSector μ N) :
    sourceFixedNFiniteParticleExpectation μ N ψ
      (sourceFiniteParticleAnnihilationWord μ ε p gs *
        sourceFiniteParticleCreationWord μ ε q hs) =
      fixedNSectorWickExpectation μ ε
        (InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ q hs)
          (symmetricTensorContinuousMultilinear μ p gs)) N ψ +
      ∑ k ∈ Finset.range (min p q), (ε : ℂ) ^ (k + 1) *
        fixedNSectorWickExpectation μ ε (husimiNormalOrderKernel μ p q (k + 1) gs hs) N ψ := by
  let F : ℕ → ℂ := fun j => (ε : ℂ) ^ j *
    fixedNSectorWickExpectation μ ε (husimiNormalOrderKernel μ p q j gs hs) N ψ
  have hp : sourceFixedNFiniteParticleExpectation μ N ψ
      (sourceFiniteParticleAnnihilationWord μ ε p gs *
        sourceFiniteParticleCreationWord μ ε q hs) =
      ∑ j ∈ Finset.range (min p q + 1), F j := by
    have h := congrArg (sourceFixedNFiniteParticleExpectation μ N ψ)
      (sourceFiniteParticle_words_husimiNormalOrder μ ε hε p q gs hs)
    simpa only [map_sum, map_smul, smul_eq_mul,
      sourceFixedNFiniteParticleExpectation_wick, F] using h
  have hsplit : (∑ j ∈ Finset.range (min p q + 1), F j) =
      F 0 + ∑ k ∈ Finset.range (min p q), F (k + 1) := by
    simpa only [add_comm] using (Finset.sum_range_succ' F (min p q))
  have hzero : F 0 = fixedNSectorWickExpectation μ ε
      (InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ q hs)
        (symmetricTensorContinuousMultilinear μ p gs)) N ψ := by
    simp only [F, pow_zero, one_mul, husimiNormalOrderKernel_zero]
  calc
    _ = ∑ j ∈ Finset.range (min p q + 1), F j := hp
    _ = F 0 + ∑ k ∈ Finset.range (min p q), F (k + 1) := hsplit
    _ = _ := by rw [hzero]

end LiebLiniger.FixedPeriod.Quantum
