import LiebLiniger.FixedPeriod.Quantum.SymmetricMultiplicationBlocks
import LiebLiniger.FixedPeriod.Quantum.Polarization
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-! Block permutation and polarization on the actual spatial symmetric tensor carrier. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Simultaneous actual relabeling inside the two particle blocks. -/
def tensorBlockPermutation (p k : ℕ) (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (p + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

/-- Particle-block relabeling agrees with the actual concatenated elementary factors. -/
theorem tensorFamilyAppend_blockPermutation (p k : ℕ)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin k))
    (u : Fin p → Lp ℂ 2 μ) (v : Fin k → Lp ℂ 2 μ) :
    tensorFamilyAppend μ (fun i => u (σ i)) (fun i => v (τ i)) =
      fun i => tensorFamilyAppend μ u v (tensorBlockPermutation p k σ τ i) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j <;> simp [tensorFamilyAppend, tensorBlockPermutation, Equiv.trans_apply]

/-- The genuine global symmetrizer absorbs permutations inside either block. -/
theorem symmetricTensor_append_permutation (p k : ℕ)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin k))
    (u : Fin p → Lp ℂ 2 μ) (v : Fin k → Lp ℂ 2 μ) :
    symmetricTensorContinuousMultilinear μ (p + k)
      (tensorFamilyAppend μ (fun i => u (σ i)) (fun i => v (τ i))) =
    symmetricTensorContinuousMultilinear μ (p + k) (tensorFamilyAppend μ u v) := by
  rw [tensorFamilyAppend_blockPermutation]
  exact symmetricTensorContinuousMultilinear_permutation μ (p + k)
    (tensorBlockPermutation p k σ τ) (tensorFamilyAppend μ u v)

/-- Orthogonality to pure mode/complement blocks forces orthogonality to every mixed block, by two genuine polarization steps. -/
theorem symmetricTensor_append_pairing_eq_zero_of_pure
    (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) (ψ : SymmetricSector μ (p + k))
    (hpure : ∀ (x : K) (y : Kᗮ),
      inner ℂ ψ (symmetricTensorContinuousMultilinear μ (p + k)
        (tensorFamilyAppend μ (fun _ : Fin p => (x : Lp ℂ 2 μ))
          (fun _ : Fin k => (y : Lp ℂ 2 μ)))) = 0)
    (u : Fin p → K) (v : Fin k → Kᗮ) :
    inner ℂ ψ (symmetricTensorContinuousMultilinear μ (p + k)
      (tensorFamilyAppend μ (fun i => (u i : Lp ℂ 2 μ)) (fun i => (v i : Lp ℂ 2 μ)))) = 0 := by
  let F : ContinuousMultilinearMap ℂ (fun _ : Fin (p + k) => Lp ℂ 2 μ) ℂ :=
    (innerSL ℂ ψ).compContinuousMultilinearMap (symmetricTensorContinuousMultilinear μ (p + k))
  let B := (F.domDomCongr finSumFinEquiv.symm).currySum
  have hfirst (x : K) (w : Fin k → Kᗮ) :
      inner ℂ ψ (symmetricTensorContinuousMultilinear μ (p + k)
        (tensorFamilyAppend μ (fun _ : Fin p => (x : Lp ℂ 2 μ))
          (fun i => (w i : Lp ℂ 2 μ)))) = 0 := by
    let G : ContinuousMultilinearMap ℂ (fun _ : Fin k => Kᗮ) ℂ :=
      (B (fun _ : Fin p => (x : Lp ℂ 2 μ))).compContinuousLinearMap
        (fun _ => (Kᗮ).subtypeL)
    have hsym (τ : Equiv.Perm (Fin k)) (z : Fin k → Kᗮ) : G (fun i => z (τ i)) = G z := by
      change inner ℂ ψ (symmetricTensorContinuousMultilinear μ (p + k)
        (tensorFamilyAppend μ (fun _ : Fin p => (x : Lp ℂ 2 μ))
          (fun i => (z (τ i) : Lp ℂ 2 μ)))) =
        inner ℂ ψ (symmetricTensorContinuousMultilinear μ (p + k)
          (tensorFamilyAppend μ (fun _ : Fin p => (x : Lp ℂ 2 μ))
            (fun i => (z i : Lp ℂ 2 μ))))
      exact congrArg (fun a : SymmetricSector μ (p + k) => inner ℂ ψ a)
        (symmetricTensor_append_permutation μ p k (Equiv.refl _) τ
          (fun _ => (x : Lp ℂ 2 μ)) (fun i => (z i : Lp ℂ 2 μ)))
    have hdiag (y : Kᗮ) : G (fun _ => y) = 0 := hpure x y
    have hG := continuousMultilinearMap_eq_zero_of_diagonal G hsym hdiag
    exact congrArg (fun H => H w) hG
  let ev : (ContinuousMultilinearMap ℂ (fun _ : Fin k => Lp ℂ 2 μ) ℂ) →L[ℂ] ℂ :=
    ({ toFun := fun H => H (fun i => (v i : Lp ℂ 2 μ))
       map_add' := by intros; rfl
       map_smul' := by intros; rfl } :
      (ContinuousMultilinearMap ℂ (fun _ : Fin k => Lp ℂ 2 μ) ℂ) →ₗ[ℂ] ℂ).mkContinuous
      (∏ i, ‖(v i : Lp ℂ 2 μ)‖)
      (fun H => (H.le_opNorm (fun i => (v i : Lp ℂ 2 μ))).trans_eq (mul_comm _ _))
  let G : ContinuousMultilinearMap ℂ (fun _ : Fin p => K) ℂ :=
    ev.compContinuousMultilinearMap (B.compContinuousLinearMap (fun _ => K.subtypeL))
  have hsym (σ : Equiv.Perm (Fin p)) (z : Fin p → K) : G (fun i => z (σ i)) = G z := by
    change inner ℂ ψ (symmetricTensorContinuousMultilinear μ (p + k)
      (tensorFamilyAppend μ (fun i => (z (σ i) : Lp ℂ 2 μ)) (fun i => (v i : Lp ℂ 2 μ)))) =
      inner ℂ ψ (symmetricTensorContinuousMultilinear μ (p + k)
        (tensorFamilyAppend μ (fun i => (z i : Lp ℂ 2 μ)) (fun i => (v i : Lp ℂ 2 μ))))
    exact congrArg (fun a : SymmetricSector μ (p + k) => inner ℂ ψ a)
      (symmetricTensor_append_permutation μ p k σ (Equiv.refl _)
        (fun i => (z i : Lp ℂ 2 μ)) (fun i => (v i : Lp ℂ 2 μ)))
  have hdiag (x : K) : G (fun _ => x) = 0 := hfirst x v
  have hG := continuousMultilinearMap_eq_zero_of_diagonal G hsym hdiag
  exact congrArg (fun H => H u) hG

end LiebLiniger.FixedPeriod.Quantum
