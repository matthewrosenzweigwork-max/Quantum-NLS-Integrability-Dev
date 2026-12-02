import LiebLiniger.FixedPeriod.Quantum.Q4001ZerothContraction
import LiebLiniger.FixedPeriod.Quantum.FiniteModeWickProduct
import LiebLiniger.FixedPeriod.Quantum.WickGuardedOuterNaturality
import LiebLiniger.FixedPeriod.Quantum.OneModeWickNormalOrder

/-! Q4-001 zero-order polarized scalar prerequisite, from actual derivative
extensions on the literal zero sector. This is a prerequisite, not a whole
commutator closure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

local instance q4001FiniteParticleAddCommGroup : AddCommGroup (SourceFiniteParticleSpace μ) := by
  unfold SourceFiniteParticleSpace DirectSum
  infer_instance

private theorem q4001_polarized_emptyTensor (u : Lp ℂ 2 μ) :
    mixedTensorL2 μ (fun i : Fin 0 => Fin.elim0 i) = zeroSectorConst μ 1 := by
  have h : (fun i : Fin 0 => (Fin.elim0 i : Lp ℂ 2 μ)) = (fun _ : Fin 0 => u) := by
    funext i
    exact Fin.elim0 i
  rw [h, mixedTensorL2_diagonal, pureTensorL2_zero_eq_one]

/-- Genuine polarized zero-order derivative pairing is scalar multiplication. -/
theorem wickDerivativeDot_zero_mul {r s qb pc : ℕ}
    (A : SymmetricSector μ (r + 0) →L[ℂ] SymmetricSector μ qb)
    (B : SymmetricSector μ pc →L[ℂ] SymmetricSector μ (0 + s))
    (v u : Lp ℂ 2 μ) :
    wickDerivativeDot (j := 0) μ A B v u =
      wickKernelPolarized μ A v u * wickKernelPolarized μ B v u := by
  have hA := wickInputDerivativeFunctional_mixed μ A v u
    (fun i : Fin 0 => Fin.elim0 i)
  have hB := wickOutputDerivativeVector_inner_mixed μ B v u
    (fun i : Fin 0 => Fin.elim0 i)
  rw [q4001_polarized_emptyTensor μ u] at hA hB
  simp only [iteratedFDeriv_zero_apply] at hA hB
  obtain ⟨c, hc⟩ := zeroSectorConst_surjective μ (wickOutputDerivativeVector (j := 0) μ B v u)
  have hone : inner ℂ (zeroSectorConst μ 1) (zeroSectorConst μ 1) = (1 : ℂ) := by
    simpa using (zeroSectorConst μ).inner_map_map (1 : ℂ) (1 : ℂ)
  have hscale : zeroSectorConst μ c = c • zeroSectorConst μ 1 := by
    rw [← map_smul]
    simp only [smul_eq_mul, mul_one]
  have hcB : c = wickKernelPolarized μ B v u := by
    rw [← hc, hscale, inner_smul_left, hone, mul_one] at hB
    have hh := congrArg (starRingEnd ℂ) hB
    simpa only [starRingEnd_apply, star_star] using hh
  change wickInputDerivativeFunctional (j := 0) μ A v u
    (wickOutputDerivativeVector (j := 0) μ B v u) = _
  rw [← hc, hscale, map_smul, hA, smul_eq_mul, hcB, mul_comm]

/-- The actual guarded source zero contraction has the product polarized
symbol, retaining all degrees including the vacuum and the same kernels. -/
theorem sourceDerivativeContractionKernel_zero_polarized {r s qb pc : ℕ}
    (A : SymmetricSector μ (r + 0) →L[ℂ] SymmetricSector μ qb)
    (B : SymmetricSector μ pc →L[ℂ] SymmetricSector μ (0 + s))
    (v u : Lp ℂ 2 μ) :
    wickKernelPolarized μ (sourceDerivativeContractionKernel μ A B 0) v u =
      wickKernelPolarized μ A v u * wickKernelPolarized μ B v u := by
  rw [sourceDerivativeContractionKernel_available_outer_naturality μ r 0 s qb pc A B v u,
    ← wickDerivativeDot_eq_tensorKernel]
  exact wickDerivativeDot_zero_mul μ A B v u


/-- Original-degree zero contraction, without any nonvacuum restriction. -/
theorem sourceDerivativeContractionKernel_zero_polarized_degrees {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) (v u : Lp ℂ 2 μ) :
    wickKernelPolarized μ (sourceDerivativeContractionKernel μ A B 0) v u =
      wickKernelPolarized μ A v u * wickKernelPolarized μ B v u := by
  have hgen (t : ℕ) (ht : 0 + t = s)
      (B' : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
      wickKernelPolarized μ (sourceDerivativeContractionKernel μ A B' 0) v u =
        wickKernelPolarized μ A v u * wickKernelPolarized μ B' v u := by
    subst s
    exact sourceDerivativeContractionKernel_zero_polarized μ
      (r := p) (s := t) (qb := q) (pc := r) A B' v u
  exact hgen s (Nat.zero_add s) B

private theorem q4001_zero_cast_polarized {a b c d : ℕ}
    (hin : a = b) (hout : c = d)
    (T : SymmetricSector μ b →L[ℂ] SymmetricSector μ c) (v u : Lp ℂ 2 μ) :
    wickKernelPolarized μ
      ((symmetricSectorCast μ hout).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        (symmetricSectorCast μ hin).toLinearIsometry.toContinuousLinearMap) v u =
      wickKernelPolarized μ T v u := by
  subst b
  subst d
  rfl

/-- The two genuine zeroth contractions coincide after equality-only sector
reindexing. This is earned from polarized pairings, not an assumed kernel
identity or classical-symbol injectivity premise. -/
theorem sourceDerivativeContractionKernel_zero_swap {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
    sourceDerivativeContractionKernel μ A B 0 =
      (symmetricSectorCast μ (Nat.add_comm s q)).toLinearIsometry.toContinuousLinearMap ∘L
        sourceDerivativeContractionKernel μ B A 0 ∘L
        (symmetricSectorCast μ (Nat.add_comm p r)).toLinearIsometry.toContinuousLinearMap := by
  apply wickSymmetricSector_operator_eq_of_pure_pairings μ
  intro u v
  change wickKernelPolarized μ (sourceDerivativeContractionKernel μ A B 0) v u =
    wickKernelPolarized μ
      ((symmetricSectorCast μ (Nat.add_comm s q)).toLinearIsometry.toContinuousLinearMap ∘L
        sourceDerivativeContractionKernel μ B A 0 ∘L
        (symmetricSectorCast μ (Nat.add_comm p r)).toLinearIsometry.toContinuousLinearMap) v u
  rw [q4001_zero_cast_polarized,
    sourceDerivativeContractionKernel_zero_polarized_degrees,
    sourceDerivativeContractionKernel_zero_polarized_degrees]
  exact mul_comm _ _

private theorem q4001_zero_cast_wick (epsilon : ℝ) {a b c d : ℕ}
    (hin : a = b) (hout : c = d)
    (T : SymmetricSector μ b →L[ℂ] SymmetricSector μ c) :
    sourceFiniteParticleWick μ epsilon
      ((symmetricSectorCast μ hout).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        (symmetricSectorCast μ hin).toLinearIsometry.toContinuousLinearMap) =
      sourceFiniteParticleWick μ epsilon T := by
  subst b
  subst d
  rfl

/-- The actual j=0 terms cancel as operators on the full algebraic
finite-particle core, for all degrees and all epsilon. No Poisson or
commutator estimate is asserted by this zeroth-order prerequisite. -/
theorem sourceFiniteParticleWick_zeroth_commutator_zero (epsilon : ℝ) {p q r s : ℕ}
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
    sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ A B 0) -
      sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ B A 0) = 0 := by
  rw [sourceDerivativeContractionKernel_zero_swap μ A B, q4001_zero_cast_wick, sub_self]

end LiebLiniger.FixedPeriod.Quantum
end
