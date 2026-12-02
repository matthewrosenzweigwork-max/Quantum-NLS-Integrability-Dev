import LiebLiniger.FixedPeriod.Quantum.WickAntiNormalWordOccupationMatrix
import LiebLiniger.FixedPeriod.Quantum.CreationModeComplement

/-! Actual balanced anti-normal words retain the complete physical environment
Gram factor and EXACT Husimi occupation coefficient. No complement basis or
operator intertwining premise is used. SOURCE ONLY / UNCOMPILED. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private theorem normalizedOccupation_mem_mode {m d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (f : Fin m → Fin d) :
    normalizedOccupationWordVector μ e f ∈
      symmetricSubspace μ (oneParticleModeSpace μ e) m := by
  rw [symmetricSubspace_oneParticleModeSpace, finiteModeSymmetricSpace_eq_wordSpace μ e he]
  unfold normalizedOccupationWordVector
  exact (finiteModeWordSpace μ e m).smul_mem _ (Submodule.subset_span ⟨f, rfl⟩)

private theorem actualCreationWord_mem_mode {m r d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (f : Fin m → Fin d) (g : Fin r → Fin d) :
    sourceWickCreationWord μ ε m r (fun i => e (g i))
      (normalizedOccupationWordVector μ e f) ∈
        symmetricSubspace μ (oneParticleModeSpace μ e) (m + r) := by
  rw [sourceWickCreationWord_normalizedOccupationWord_closed μ ε hε]
  exact (symmetricSubspace μ (oneParticleModeSpace μ e) (m + r)).smul_mem _
    (normalizedOccupation_mem_mode μ e he (Fin.append f g))

private theorem binomial_join_mode_gram (K : Submodule ℂ (Lp ℂ 2 μ)) (a k : ℕ)
    (x x' : SymmetricSector μ a) (hx : x ∈ symmetricSubspace μ K a)
    (hx' : x' ∈ symmetricSubspace μ K a)
    (y y' : symmetricSubspace μ Kᗮ k) :
    inner ℂ (binomialSymmetricSectorMultiplication μ a k
      ((x ⊗ₜ[ℂ] (y : SymmetricSector μ k) :
        SymmetricSector μ a ⊗[ℂ] SymmetricSector μ k) :
          UniformSpace.Completion (SymmetricSector μ a ⊗[ℂ] SymmetricSector μ k)))
      (binomialSymmetricSectorMultiplication μ a k
        ((x' ⊗ₜ[ℂ] (y' : SymmetricSector μ k) :
          SymmetricSector μ a ⊗[ℂ] SymmetricSector μ k) :
            UniformSpace.Completion (SymmetricSector μ a ⊗[ℂ] SymmetricSector μ k))) =
      inner ℂ x x' * inner ℂ y y' := by
  have h := modeComplementMultiplication_inner μ K a k
    (((⟨x, hx⟩ : symmetricSubspace μ K a) ⊗ₜ[ℂ] y :
      symmetricSubspace μ K a ⊗[ℂ] symmetricSubspace μ Kᗮ k) :
        ModeComplementTensorSpace μ K a k)
    (((⟨x', hx'⟩ : symmetricSubspace μ K a) ⊗ₜ[ℂ] y' :
      symmetricSubspace μ K a ⊗[ℂ] symmetricSubspace μ Kᗮ k) :
        ModeComplementTensorSpace μ K a k)
  rw [modeComplementMultiplication_tmul, modeComplementMultiplication_tmul,
    UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul] at h
  exact h

/-- Actual balanced physical anti-normal word matrix element on arbitrary
COMPLETE environments. This is the same coefficient as the actual Husimi
integral, multiplied by the actual environment correlation of original psi. -/
theorem sourceWickAntiNormalWord_environment_matrix_eq_husimi {m r d k : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (f f' : Fin m → Fin d) (g h : Fin r → Fin d)
    (x y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ k) :
    inner ℂ
      (binomialSymmetricSectorMultiplication μ m k
        (((normalizedOccupationWordVector μ e f) ⊗ₜ[ℂ] (x : SymmetricSector μ k) :
          SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
            UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k)))
      (sourceWickAnnihilationWord μ ε (m + k) r (fun i => e (g i))
        (sourceWickCreationWord μ ε (m + k) r (fun i => e (h i))
          (binomialSymmetricSectorMultiplication μ m k
            (((normalizedOccupationWordVector μ e f') ⊗ₜ[ℂ] (y : SymmetricSector μ k) :
              SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
                UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k))))) =
      (∏ j : Fin d, coherentAntiNormalMatrixCoefficient ε
        (occupationWordCount f j) (occupationWordCount f' j)
        (occupationWordCount g j) (occupationWordCount h j)) * inner ℂ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ
    (sourceWickCreationWord μ ε (m + k) r (fun i => e (g i)) _)
    (sourceWickCreationWord μ ε (m + k) r (fun i => e (h i)) _) = _
  rw [← (symmetricSectorCast μ
    (show m + k + r = (m + r) + k by omega)).inner_map_map]
  rw [sourceWickCreationWord_binomial_tmul μ ε hε,
    sourceWickCreationWord_binomial_tmul μ ε hε,
    binomial_join_mode_gram μ (oneParticleModeSpace μ e) (m + r) k _ _
      (actualCreationWord_mem_mode μ ε hε e he f g)
      (actualCreationWord_mem_mode μ ε hε e he f' h)]
  have hp := sourceWickAntiNormalWord_occupation_matrix_eq_husimi μ ε hε e he f f' g h
  rw [← ContinuousLinearMap.adjoint_inner_left] at hp
  change inner ℂ
    (sourceWickCreationWord μ ε m r (fun i => e (g i))
      (normalizedOccupationWordVector μ e f))
    (sourceWickCreationWord μ ε m r (fun i => e (h i))
      (normalizedOccupationWordVector μ e f')) = _ at hp
  rw [hp]

end LiebLiniger.FixedPeriod.Quantum
