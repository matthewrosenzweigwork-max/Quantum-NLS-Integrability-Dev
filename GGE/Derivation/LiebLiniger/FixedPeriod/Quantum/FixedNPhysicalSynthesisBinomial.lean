import LiebLiniger.FixedPeriod.Quantum.FixedNPhysicalOccupationSynthesis
import LiebLiniger.FixedPeriod.Quantum.CreationModeComplement

/-! Exact spatial meaning of the minimal SAME-psi finite occupation synthesis.
All count-unitary transports are reduced to the original source binomial join;
no synthetic factorization or expectation identity is a premise. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private theorem husimi_count_inverse_single {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (N : ℕ) (m : Fin (N + 1))
    (z : modeCountSector μ (oneParticleModeSpace μ e) N m.val) :
    (fixedNModeCountEquiv μ e N).symm (lp.single 2 m z) = (z : SymmetricSector μ N) := by
  classical
  letI := oneParticleModeSpace_hasOrthogonalProjection μ e
  exact (modeCountSector_isHilbertSum μ (oneParticleModeSpace μ e) N).linearIsometryEquiv_symm_apply_single z

private theorem husimi_tensor_count_transport (K : Submodule ℂ (Lp ℂ 2 μ))
    (m k N : ℕ) (hdeg : m + k = N) (t : ModeComplementTensorSpace μ K m k) :
    ((Eq.mp
      (congrArg (fun n : ℕ => ModeComplementTensorSpace μ K m k ≃ₗᵢ[ℂ]
        modeCountSector μ K n m) hdeg)
      (modeComplementTensorEquivCount μ K m k)) t : SymmetricSector μ N) =
      symmetricSectorCast μ hdeg (modeComplementMultiplication μ K m k t) := by
  subst N
  rfl

/-- SAME physical synthesis is literally the source binomial-normalized joined
occupation tensor and its original complete complement vector, with only the
proved natural-degree transport. -/
theorem fixedNPhysicalOccupationSynthesis_binomial {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (a : FixedNModeOccupationIndex N d)
    (y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val)) :
    fixedNPhysicalOccupationSynthesis μ e he N a y =
      symmetricSectorCast μ (Nat.add_sub_of_le (Nat.le_of_lt_succ a.1.isLt))
        (binomialSymmetricSectorMultiplication μ a.1.val (N - a.1.val)
          (((occupationBasisVector μ e a.2) ⊗ₜ[ℂ] (y : SymmetricSector μ (N - a.1.val)) :
            SymmetricSector μ a.1.val ⊗[ℂ] SymmetricSector μ (N - a.1.val)) :
              UniformSpace.Completion
                (SymmetricSector μ a.1.val ⊗[ℂ] SymmetricSector μ (N - a.1.val)))) := by
  let t : ModeComplementTensorSpace μ (oneParticleModeSpace μ e) a.1.val (N - a.1.val) :=
    (((modeFactorOccupationBasis (n := a.1.val) μ e he a.2) ⊗ₜ[ℂ] y :
      symmetricSubspace μ (oneParticleModeSpace μ e) a.1.val ⊗[ℂ]
        symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val)) :
          ModeComplementTensorSpace μ (oneParticleModeSpace μ e) a.1.val (N - a.1.val))
  have ht := husimi_tensor_count_transport μ (oneParticleModeSpace μ e)
    a.1.val (N - a.1.val) N
    (Nat.add_sub_of_le (Nat.le_of_lt_succ a.1.isLt)) t
  calc
    _ = (fixedNModeCountEquiv μ e N).symm
        (lp.single 2 a.1 (fixedNModeTensorEquiv μ e N a.1 t)) :=
      fixedNPhysicalOccupationSynthesis_apply μ e he N a y
    _ = (fixedNModeTensorEquiv μ e N a.1 t : SymmetricSector μ N) :=
      husimi_count_inverse_single μ e N a.1 _
    _ = symmetricSectorCast μ (Nat.add_sub_of_le (Nat.le_of_lt_succ a.1.isLt))
        (modeComplementMultiplication μ (oneParticleModeSpace μ e) a.1.val (N - a.1.val)
          (((modeFactorOccupationBasis (n := a.1.val) μ e he a.2) ⊗ₜ[ℂ] y :
            symmetricSubspace μ (oneParticleModeSpace μ e) a.1.val ⊗[ℂ]
              symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val)) :
                ModeComplementTensorSpace μ (oneParticleModeSpace μ e) a.1.val (N - a.1.val))) := ht
    _ = _ := by
      have hjoin := modeComplementMultiplication_tmul μ (oneParticleModeSpace μ e)
        a.1.val (N - a.1.val) (modeFactorOccupationBasis (n := a.1.val) μ e he a.2) y
      have hbasis := wickModeFactorOccupationBasis_coe μ e he a.2
      have htensor := congrArg
        (fun x : SymmetricSector μ a.1.val =>
          binomialSymmetricSectorMultiplication μ a.1.val (N - a.1.val)
            ((x ⊗ₜ[ℂ] (y : SymmetricSector μ (N - a.1.val)) :
              SymmetricSector μ a.1.val ⊗[ℂ] SymmetricSector μ (N - a.1.val)) :
                UniformSpace.Completion
                  (SymmetricSector μ a.1.val ⊗[ℂ] SymmetricSector μ (N - a.1.val)))) hbasis
      exact congrArg
        (fun z : SymmetricSector μ (a.1.val + (N - a.1.val)) =>
          symmetricSectorCast μ (Nat.add_sub_of_le (Nat.le_of_lt_succ a.1.isLt)) z)
        (hjoin.trans htensor)

/-- Direct reconstruction in literal source binomial tensors of the SAME ψ.
The finite sum is over actual kept occupations and original complete complement
coefficients; no replacement state or assumed reconstruction is introduced. -/
theorem fixedNState_eq_sum_binomial_occupations {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (N : ℕ)
    (ψ : SymmetricSector μ N) :
    ψ = ∑ a : FixedNModeOccupationIndex N d,
      symmetricSectorCast μ (Nat.add_sub_of_le (Nat.le_of_lt_succ a.1.isLt))
        (binomialSymmetricSectorMultiplication μ a.1.val (N - a.1.val)
          (((occupationBasisVector μ e a.2) ⊗ₜ[ℂ]
            (fixedNModeCoefficients μ e he N ψ a.1 a.2 : SymmetricSector μ (N - a.1.val)) :
              SymmetricSector μ a.1.val ⊗[ℂ] SymmetricSector μ (N - a.1.val)) :
                UniformSpace.Completion
                  (SymmetricSector μ a.1.val ⊗[ℂ] SymmetricSector μ (N - a.1.val)))) := by
  calc
    ψ = ∑ a : FixedNModeOccupationIndex N d,
        fixedNPhysicalOccupationSynthesis μ e he N a
          (fixedNModeCoefficients μ e he N ψ a.1 a.2) :=
      (fixedNPhysicalOccupationSynthesis_reconstruct μ e he N ψ).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      exact fixedNPhysicalOccupationSynthesis_binomial μ e he N a _

end LiebLiniger.FixedPeriod.Quantum
