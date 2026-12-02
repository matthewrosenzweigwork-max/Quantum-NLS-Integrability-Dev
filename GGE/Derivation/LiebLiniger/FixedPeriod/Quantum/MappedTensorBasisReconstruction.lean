import LiebLiniger.FixedPeriod.Quantum.FiniteTensorContraction

/-! Clean-context finite reconstruction after actual bounded linear maps.
These identities consume the existing completed tensor basis theorem. No
physical count, dependent-lp family, state decomposition or target equality is
an input premise. SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

section OneMap
variable {ι E F G : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Finite occupation reconstruction transported through any genuine CLM.
The actual coefficient unitary and actual inclusions are independently fixed. -/
theorem finiteTensorBasis_mapped_reconstruction
    (b : OrthonormalBasis ι ℂ E) (χ : UniformSpace.Completion (E ⊗[ℂ] F))
    (J : UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ] G) :
    (∑ i, (J.comp (finiteTensorBasisInclusion b i).toContinuousLinearMap)
      (finiteTensorBasisEquiv b χ i)) = J χ := by
  calc
    _ = J (∑ i, finiteTensorBasisInclusion b i (finiteTensorBasisEquiv b χ i)) :=
      (map_sum J (fun i => finiteTensorBasisInclusion b i (finiteTensorBasisEquiv b χ i))
        Finset.univ).symm
    _ = J χ := congrArg
      (fun x : UniformSpace.Completion (E ⊗[ℂ] F) => J x)
      (finiteTensorBasis_reconstruction b χ).symm
end OneMap

section ThreeMaps
variable {ι E F G H Z : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- The exact composition grouping used by physical synthesis, proved before
any physical carriers are substituted. This avoids association/instance
reduction under the physical finite sum. -/
theorem finiteTensorBasis_mappedTriple_reconstruction
    (b : OrthonormalBasis ι ℂ E) (χ : UniformSpace.Completion (E ⊗[ℂ] F))
    (T : UniformSpace.Completion (E ⊗[ℂ] F) →L[ℂ] G)
    (S : G →L[ℂ] H) (U : H →L[ℂ] Z) :
    (∑ i, (U.comp (S.comp (T.comp (finiteTensorBasisInclusion b i).toContinuousLinearMap)))
      (finiteTensorBasisEquiv b χ i)) = U (S (T χ)) := by
  exact finiteTensorBasis_mapped_reconstruction b χ (U.comp (S.comp T))
end ThreeMaps

end LiebLiniger.FixedPeriod.Quantum
