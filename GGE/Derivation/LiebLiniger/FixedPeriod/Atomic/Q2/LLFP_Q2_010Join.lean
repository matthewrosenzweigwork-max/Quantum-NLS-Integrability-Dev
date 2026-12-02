import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Assoc

/-! LLFP-Q2-010 support: the joins `K ⊔ A → E` and `A ⊔ E^⊥ → K^⊥` of symmetric tensors, their
isometry and their orthogonality across different added-mode particle counts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

theorem symCast_mem {a b : ℕ} (h : a = b) (M : Submodule ℂ (Lp ℂ 2 μ)) (x : SymmetricSector μ a)
    (hx : x ∈ symmetricSubspace μ M a) : symCast μ h x ∈ symmetricSubspace μ M b := by
  subst h
  exact hx

theorem symCast_mem_count {a b : ℕ} (h : a = b) (M : Submodule ℂ (Lp ℂ 2 μ)) (j : ℕ)
    (x : SymmetricSector μ a) (hx : x ∈ modeCountSector μ M a j) :
    symCast μ h x ∈ modeCountSector μ M b j := by
  subst h
  exact hx

theorem binMul_symCast_right (p : ℕ) {a b : ℕ} (e : a = b) (f : SymmetricSector μ p)
    (x : SymmetricSector μ a) :
    binMul μ p b f (symCast μ e x) = symCast μ (congrArg (p + ·) e) (binMul μ p a f x) := by
  subst e
  rfl

theorem binMul_inner_modeComplement (M : Submodule ℂ (Lp ℂ 2 μ)) (q r : ℕ)
    (g g' : symmetricSubspace μ M q) (h h' : symmetricSubspace μ Mᗮ r) :
    inner ℂ (binMul μ q r (g : SymmetricSector μ q) (h : SymmetricSector μ r))
        (binMul μ q r (g' : SymmetricSector μ q) (h' : SymmetricSector μ r)) =
      inner ℂ g g' * inner ℂ h h' := by
  have h1 := modeComplementMultiplication_inner μ M q r
    (((g ⊗ₜ[ℂ] h : symmetricSubspace μ M q ⊗[ℂ] symmetricSubspace μ Mᗮ r) :
      ModeComplementTensorSpace μ M q r))
    (((g' ⊗ₜ[ℂ] h' : symmetricSubspace μ M q ⊗[ℂ] symmetricSubspace μ Mᗮ r) :
      ModeComplementTensorSpace μ M q r))
  rw [modeComplementMultiplication_tmul, modeComplementMultiplication_tmul] at h1
  have h2 : inner ℂ
      (((g ⊗ₜ[ℂ] h : symmetricSubspace μ M q ⊗[ℂ] symmetricSubspace μ Mᗮ r) :
        ModeComplementTensorSpace μ M q r))
      (((g' ⊗ₜ[ℂ] h' : symmetricSubspace μ M q ⊗[ℂ] symmetricSubspace μ Mᗮ r) :
        ModeComplementTensorSpace μ M q r)) = inner ℂ g g' * inner ℂ h h' :=
    (UniformSpace.Completion.inner_coe _ _).trans (TensorProduct.inner_tmul _ _ _ _ _)
  exact h1.trans h2

theorem binMul_mem_count (M : Submodule ℂ (Lp ℂ 2 μ)) (q r : ℕ)
    (g : symmetricSubspace μ M q) (h : symmetricSubspace μ Mᗮ r) :
    binMul μ q r (g : SymmetricSector μ q) (h : SymmetricSector μ r) ∈
      modeCountSector μ M (q + r) q := by
  have := modeComplementMultiplication_mem_count μ M q r
    (((g ⊗ₜ[ℂ] h : symmetricSubspace μ M q ⊗[ℂ] symmetricSubspace μ Mᗮ r) :
      ModeComplementTensorSpace μ M q r))
  rwa [modeComplementMultiplication_tmul] at this

end LiebLiniger.FixedPeriod.Quantum
end
