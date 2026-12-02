import LiebLiniger.FixedPeriod.Quantum.Q2014NormalOrderKernel
import LiebLiniger.FixedPeriod.Quantum.FiniteModeWickProduct

/-! Physical finite-particle anti-normal words normal ordered with the exact
fixed source kernel and scalar factorial. -/
noncomputable section
open MeasureTheory
open scoped DirectSum InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Generic scaling and equality-only degree transport, proved before any
physical word or contraction kernel is specialized. -/
private theorem finiteParticleWick_scaledIndexCast (ε : ℝ) {a b c d : ℕ}
    (hin : a = b) (hout : c = d)
    (T : SymmetricSector μ b →L[ℂ] SymmetricSector μ c) (z : ℂ) :
    sourceFiniteParticleWick μ ε
      (z • ((symmetricSectorCast μ hout).toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        (symmetricSectorCast μ hin).toContinuousLinearEquiv.toContinuousLinearMap)) =
      z • sourceFiniteParticleWick μ ε T := by
  exact (sourceFiniteParticleWick_smul_kernel μ ε _ z).trans
    (congrArg (fun V : Module.End ℂ (SourceFiniteParticleSpace μ) => z • V)
      (sourceFiniteParticleWick_indexCast μ ε hin hout T))

/-- Isolated literal kernel scaling and equality-only degree transport. -/
private theorem finiteParticleWick_husimiKernel (ε : ℝ) (p q j : ℕ)
    (gs : Fin p → Lp ℂ 2 μ) (hs : Fin q → Lp ℂ 2 μ) :
    sourceFiniteParticleWick μ ε (husimiNormalOrderKernel μ p q j gs hs) =
      (j.factorial : ℂ)⁻¹ • sourceFiniteParticleWick μ ε
        (sourceDerivativeContractionKernel μ
          (InnerProductSpace.rankOne ℂ (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))
            (symmetricTensorContinuousMultilinear μ p gs))
          (InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ q hs)
            (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))) j) := by
  exact finiteParticleWick_scaledIndexCast μ ε
    (show p - j = p + 0 - j by omega)
    (show 0 + q - j = q - j by omega) _ _

/-- Genuine source word product, retaining the original ε powers and the
actual bounded contraction kernels with their explicit factorial. -/
theorem sourceFiniteParticle_words_husimiNormalOrder (ε : ℝ) (hε : 0 < ε)
    (p q : ℕ) (gs : Fin p → Lp ℂ 2 μ) (hs : Fin q → Lp ℂ 2 μ) :
    sourceFiniteParticleAnnihilationWord μ ε p gs *
        sourceFiniteParticleCreationWord μ ε q hs =
      ∑ j ∈ Finset.range (min p q + 1), (ε : ℂ) ^ j •
        sourceFiniteParticleWick μ ε (husimiNormalOrderKernel μ p q j gs hs) := by
  calc
    _ = ∑ j ∈ Finset.range (min p q + 1),
        ((ε : ℂ) ^ j / (j.factorial : ℂ)) •
          sourceFiniteParticleWick μ ε (sourceDerivativeContractionKernel μ
            (InnerProductSpace.rankOne ℂ (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))
              (symmetricTensorContinuousMultilinear μ p gs))
            (InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ q hs)
              (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))) j) :=
      sourceFiniteParticle_mixedWord_sourceDerivative_product μ ε hε p q gs hs
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      let T := sourceFiniteParticleWick μ ε (sourceDerivativeContractionKernel μ
        (InnerProductSpace.rankOne ℂ (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))
          (symmetricTensorContinuousMultilinear μ p gs))
        (InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ q hs)
          (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))) j)
      have hscaled := congrArg
        (fun V : Module.End ℂ (SourceFiniteParticleSpace μ) => (ε : ℂ) ^ j • V)
        (finiteParticleWick_husimiKernel μ ε p q j gs hs)
      calc
        _ = ((ε : ℂ) ^ j * (j.factorial : ℂ)⁻¹) • T :=
          congrArg (fun c : ℂ => c • T) (div_eq_mul_inv ((ε : ℂ) ^ j) (j.factorial : ℂ))
        _ = (ε : ℂ) ^ j • ((j.factorial : ℂ)⁻¹ • T) := (smul_smul _ _ _).symm
        _ = _ := hscaled.symm

end LiebLiniger.FixedPeriod.Quantum
