import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Kappa

/-! LLFP-Q2-010 support: the binomial multiplication of symmetric tensors over a one-particle
subspace `M` stays in the symmetric tensors over `M`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

theorem binomialMult_pure_mem (M : Submodule ℂ (Lp ℂ 2 μ)) (q r : ℕ) (u v : M) :
    binomialSymmetricSectorMultiplication μ q r
      (((pureSymmetricTensor μ q (u : Lp ℂ 2 μ)) ⊗ₜ[ℂ] (pureSymmetricTensor μ r (v : Lp ℂ 2 μ)) :
        SymmetricSector μ q ⊗[ℂ] SymmetricSector μ r) :
        UniformSpace.Completion (SymmetricSector μ q ⊗[ℂ] SymmetricSector μ r)) ∈
      symmetricSubspace μ M (q + r) := by
  change (Real.sqrt (((q + r).choose q : ℕ) : ℝ) : ℂ) •
      symmetricSectorMultiplication μ q r
        (pureSymmetricBlockTensor μ q r (u : Lp ℂ 2 μ) (v : Lp ℂ 2 μ)) ∈ _
  unfold pureSymmetricBlockTensor
  rw [symmetricSectorMultiplication_pure_blocks]
  apply Submodule.smul_mem
  apply Submodule.le_topologicalClosure
  refine Submodule.subset_span ⟨fun i => ⟨![(u : Lp ℂ 2 μ), (v : Lp ℂ 2 μ)] (twoBlockWord q r i), ?_⟩, rfl⟩
  by_cases hi : twoBlockWord q r i = 0
  · simp only [hi, Matrix.cons_val_zero]
    exact u.property
  · have hi' : twoBlockWord q r i = 1 := by
      apply Fin.ext
      have hn : (twoBlockWord q r i).val ≠ 0 := fun h => hi (Fin.ext h)
      have hl := (twoBlockWord q r i).isLt
      omega
    simp only [hi', Matrix.cons_val_one, Matrix.cons_val_zero]
    exact v.property

section Generic
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `x ↦ x ⊗ w` into the completed tensor product, as a continuous linear map. -/
def completedTmulLeft (w : F) : E →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) :=
  (UniformSpace.Completion.toComplL : (E ⊗[ℂ] F) →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F)).comp
    ((TensorProduct.mkL ℂ E F).flip w)

/-- `w ↦ x ⊗ w` into the completed tensor product, as a continuous linear map. -/
def completedTmulRight (x : E) : F →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F) :=
  (UniformSpace.Completion.toComplL : (E ⊗[ℂ] F) →L[ℂ] UniformSpace.Completion (E ⊗[ℂ] F)).comp
    (TensorProduct.mkL ℂ E F x)

theorem completedTmulLeft_apply (w : F) (x : E) :
    completedTmulLeft w x = ((x ⊗ₜ[ℂ] w : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) := rfl

theorem completedTmulRight_apply (x : E) (w : F) :
    completedTmulRight x w = ((x ⊗ₜ[ℂ] w : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) := rfl

end Generic

/-- Continuous linear map `g ↦ B(g ⊗ w)`. -/
def binomialMultLeft (q r : ℕ) (w : SymmetricSector μ r) :
    SymmetricSector μ q →L[ℂ] SymmetricSector μ (q + r) :=
  (binomialSymmetricSectorMultiplication μ q r).comp
    (completedTmulLeft (E := SymmetricSector μ q) w)

/-- Continuous linear map `w ↦ B(g ⊗ w)`. -/
def binomialMultRight (q r : ℕ) (g : SymmetricSector μ q) :
    SymmetricSector μ r →L[ℂ] SymmetricSector μ (q + r) :=
  (binomialSymmetricSectorMultiplication μ q r).comp
    (completedTmulRight (F := SymmetricSector μ r) g)

theorem binomialMultLeft_apply (q r : ℕ) (w : SymmetricSector μ r) (g : SymmetricSector μ q) :
    binomialMultLeft μ q r w g = binomialSymmetricSectorMultiplication μ q r
      (((g ⊗ₜ[ℂ] w : SymmetricSector μ q ⊗[ℂ] SymmetricSector μ r) :
        UniformSpace.Completion (SymmetricSector μ q ⊗[ℂ] SymmetricSector μ r))) := rfl

theorem binomialMultRight_apply (q r : ℕ) (g : SymmetricSector μ q) (w : SymmetricSector μ r) :
    binomialMultRight μ q r g w = binomialSymmetricSectorMultiplication μ q r
      (((g ⊗ₜ[ℂ] w : SymmetricSector μ q ⊗[ℂ] SymmetricSector μ r) :
        UniformSpace.Completion (SymmetricSector μ q ⊗[ℂ] SymmetricSector μ r))) := rfl

theorem binomialMult_mem_symmetricSubspace (M : Submodule ℂ (Lp ℂ 2 μ)) (q r : ℕ)
    (g : SymmetricSector μ q) (h : SymmetricSector μ r)
    (hg : g ∈ symmetricSubspace μ M q) (hh : h ∈ symmetricSubspace μ M r) :
    binomialSymmetricSectorMultiplication μ q r
      (((g ⊗ₜ[ℂ] h : SymmetricSector μ q ⊗[ℂ] SymmetricSector μ r) :
        UniformSpace.Completion (SymmetricSector μ q ⊗[ℂ] SymmetricSector μ r))) ∈
      symmetricSubspace μ M (q + r) := by
  have hclosed : IsClosed ((symmetricSubspace μ M (q + r) : Submodule ℂ _) :
      Set (SymmetricSector μ (q + r))) := Submodule.isClosed_topologicalClosure _
  -- step 1: arbitrary first factor, pure second factor
  have step1 : ∀ v : M, ∀ g' ∈ symmetricSubspace μ M q,
      binomialMultLeft μ q r (pureSymmetricTensor μ r (v : Lp ℂ 2 μ)) g' ∈
        symmetricSubspace μ M (q + r) := by
    intro v g' hg'
    rw [symmetricSubspace_eq_purePowerSpan] at hg'
    let P : Submodule ℂ (SymmetricSector μ q) :=
      (symmetricSubspace μ M (q + r)).comap
        (binomialMultLeft μ q r (pureSymmetricTensor μ r (v : Lp ℂ 2 μ))).toLinearMap
    have hP : IsClosed (P : Set (SymmetricSector μ q)) :=
      hclosed.preimage (binomialMultLeft μ q r (pureSymmetricTensor μ r (v : Lp ℂ 2 μ))).continuous
    have hle : Submodule.span ℂ (Set.range (fun u : M => pureSymmetricTensor μ q (u : Lp ℂ 2 μ))) ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, rfl⟩
      exact binomialMult_pure_mem μ M q r u v
    exact (Submodule.topologicalClosure_minimal _ hle hP) hg'
  -- step 2: arbitrary second factor
  have hh' := hh
  rw [symmetricSubspace_eq_purePowerSpan] at hh'
  let Q : Submodule ℂ (SymmetricSector μ r) :=
    (symmetricSubspace μ M (q + r)).comap (binomialMultRight μ q r g).toLinearMap
  have hQ : IsClosed (Q : Set (SymmetricSector μ r)) :=
    hclosed.preimage (binomialMultRight μ q r g).continuous
  have hle : Submodule.span ℂ (Set.range (fun v : M => pureSymmetricTensor μ r (v : Lp ℂ 2 μ))) ≤ Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact step1 v g hg
  exact (Submodule.topologicalClosure_minimal _ hle hQ) hh'

end LiebLiniger.FixedPeriod.Quantum
end
