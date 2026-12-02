import LiebLiniger.FixedPeriod.Quantum.Q4001ZerothCancellation
import LiebLiniger.FixedPeriod.Quantum.FiniteModeWickProduct
import Mathlib.Tactic

/-! Q4-001 literal first contraction kernel and actual Wick scalar identity.
SOURCE ONLY, no compiler or characterization as the real bracket is claimed.
The reverse kernel is transported solely across exact degree equalities. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

local instance q4001FirstFiniteParticleAddCommGroup : AddCommGroup (SourceFiniteParticleSpace μ) := by
  unfold SourceFiniteParticleSpace DirectSum
  infer_instance

/-- Literal first-order source bracket kernel: the reverse contraction is
reindexed by the equality of total input and output grades, with the exact 1/i. -/
def q4001FirstPoissonKernel {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
    SymmetricSector μ (p + r - 1) →L[ℂ] SymmetricSector μ (q + s - 1) :=
  (1 / Complex.I) •
    (sourceDerivativeContractionKernel μ A B 1 -
      ((symmetricSectorCast μ (show s + q - 1 = q + s - 1 by omega)).toLinearIsometry.toContinuousLinearMap ∘L
        sourceDerivativeContractionKernel μ B A 1 ∘L
        (symmetricSectorCast μ (show p + r - 1 = r + p - 1 by omega)).toLinearIsometry.toContinuousLinearMap))

/-- Actual first terms divided by i epsilon are the SAME Wick quantization of
the literal first-order kernel. No Poisson identification is assumed here. -/
theorem q4001_first_contraction_wick_identity (epsilon : ℝ) (hepsilon : 0 < epsilon)
    {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
    ((Complex.I * (epsilon : ℂ))⁻¹) •
      ((epsilon : ℂ) • sourceFiniteParticleWick μ epsilon
          (sourceDerivativeContractionKernel μ A B 1) -
        (epsilon : ℂ) • sourceFiniteParticleWick μ epsilon
          (sourceDerivativeContractionKernel μ B A 1)) =
      sourceFiniteParticleWick μ epsilon (q4001FirstPoissonKernel μ A B) := by
  have he : (epsilon : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hepsilon)
  have hc : (Complex.I * (epsilon : ℂ))⁻¹ * (epsilon : ℂ) = 1 / Complex.I := by
    field_simp [he, Complex.I_ne_zero]
  let K := sourceDerivativeContractionKernel μ A B 1
  let K' := (symmetricSectorCast μ (show s + q - 1 = q + s - 1 by omega)).toLinearIsometry.toContinuousLinearMap ∘L
    sourceDerivativeContractionKernel μ B A 1 ∘L
    (symmetricSectorCast μ (show p + r - 1 = r + p - 1 by omega)).toLinearIsometry.toContinuousLinearMap
  have hsub : sourceFiniteParticleWick μ epsilon (K - K') =
      sourceFiniteParticleWick μ epsilon K - sourceFiniteParticleWick μ epsilon K' := by
    exact map_sub (sourceFiniteParticleWickKernelLinearMap μ epsilon (p + r - 1) (q + s - 1)) K K'
  have hcast : sourceFiniteParticleWick μ epsilon K' =
      sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ B A 1) := by
    exact sourceFiniteParticleWick_indexCast μ epsilon _ _ _
  change ((Complex.I * (epsilon : ℂ))⁻¹) •
      ((epsilon : ℂ) • sourceFiniteParticleWick μ epsilon K -
        (epsilon : ℂ) • sourceFiniteParticleWick μ epsilon
          (sourceDerivativeContractionKernel μ B A 1)) =
    sourceFiniteParticleWick μ epsilon ((1 / Complex.I) • (K - K'))
  rw [sourceFiniteParticleWick_smul_kernel, hsub, hcast]
  simp only [smul_sub, smul_smul, hc]

/-- Both zeroth cancellation and first-order Wick identity on the genuine full
finite-particle domain. Real-bracket identification is a separate obligation. -/
theorem q4001_zeroth_and_first_contraction_wick (epsilon : ℝ) (hepsilon : 0 < epsilon)
    {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
    (sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ A B 0) -
      sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ B A 0) = 0) ∧
    (((Complex.I * (epsilon : ℂ))⁻¹) •
      ((epsilon : ℂ) • sourceFiniteParticleWick μ epsilon
          (sourceDerivativeContractionKernel μ A B 1) -
        (epsilon : ℂ) • sourceFiniteParticleWick μ epsilon
          (sourceDerivativeContractionKernel μ B A 1)) =
      sourceFiniteParticleWick μ epsilon (q4001FirstPoissonKernel μ A B)) :=
  ⟨sourceFiniteParticleWick_zeroth_commutator_zero μ epsilon A B,
    q4001_first_contraction_wick_identity μ epsilon hepsilon A B⟩

end LiebLiniger.FixedPeriod.Quantum
end
