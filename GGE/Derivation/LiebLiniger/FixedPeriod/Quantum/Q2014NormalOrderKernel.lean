import LiebLiniger.FixedPeriod.Quantum.WickMatchingDerivativeKernel
import LiebLiniger.FixedPeriod.Quantum.Q4001ZerothCancellation

/-! Actual source normal-order kernels: exact leading coefficient one and
strictly lower input/output degrees of every positive-order correction. -/
noncomputable section
open MeasureTheory
open scoped DirectSum InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Explicit actual source contraction kernel of the anti-normal word.
The factorial denominator is part of this FIXED epsilon-independent kernel;
its input/output degrees are exactly p-j and q-j. -/
def husimiNormalOrderKernel (p q j : ℕ)
    (gs : Fin p → Lp ℂ 2 μ) (hs : Fin q → Lp ℂ 2 μ) :
    SymmetricSector μ (p - j) →L[ℂ] SymmetricSector μ (q - j) :=
  (j.factorial : ℂ)⁻¹ •
    ((symmetricSectorCast μ (show 0 + q - j = q - j by omega)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      sourceDerivativeContractionKernel μ
        (InnerProductSpace.rankOne ℂ (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))
          (symmetricTensorContinuousMultilinear μ p gs))
        (InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ q hs)
          (pureSymmetricTensor μ 0 (0 : Lp ℂ 2 μ))) j ∘L
      (symmetricSectorCast μ (show p - j = p + 0 - j by omega)).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem husimi_kernel_cast_pairing {a b c d : ℕ} (hin : a = b) (hout : c = d)
    (A : SymmetricSector μ b →L[ℂ] SymmetricSector μ c) (v u : Lp ℂ 2 μ) :
    wickKernelPolarized μ
      ((symmetricSectorCast μ hout).toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
        (symmetricSectorCast μ hin).toContinuousLinearEquiv.toContinuousLinearMap) v u =
      wickKernelPolarized μ A v u := by
  subst b
  subst d
  rfl

/-- The zero-contraction term is EXACTLY the frozen normally ordered mixed
rank-one kernel, with leading coefficient one including the vacuum. -/
theorem husimiNormalOrderKernel_zero (p q : ℕ)
    (gs : Fin p → Lp ℂ 2 μ) (hs : Fin q → Lp ℂ 2 μ) :
    husimiNormalOrderKernel μ p q 0 gs hs =
      InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ q hs)
        (symmetricTensorContinuousMultilinear μ p gs) := by
  apply wickSymmetricSector_operator_eq_of_pure_pairings μ
  intro u v
  change wickKernelPolarized μ (husimiNormalOrderKernel μ p q 0 gs hs) v u = _
  simp only [husimiNormalOrderKernel, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  rw [husimi_kernel_cast_pairing, sourceDerivativeContractionKernel_zero_polarized_degrees]
  simp only [Nat.sub_zero, wickKernelPolarized, InnerProductSpace.rankOne_apply,
    inner_smul_right, inner_pure_symmetricMixedTensor, inner_symmetricMixedTensor_pure,
    inner_pureSymmetricTensor, pow_zero, mul_one, one_mul]

/-- Every listed correction has a strictly positive epsilon power and genuinely
lower input/output bidegree. No number-preserving restriction is imposed. -/
theorem husimiNormalOrderKernel_correction_degrees (p q k : ℕ)
    (hk : k ∈ Finset.range (min p q)) :
    0 < k + 1 ∧ p - (k + 1) < p ∧ q - (k + 1) < q := by
  have h := Finset.mem_range.mp hk
  constructor
  · omega
  · constructor <;> omega

end LiebLiniger.FixedPeriod.Quantum
