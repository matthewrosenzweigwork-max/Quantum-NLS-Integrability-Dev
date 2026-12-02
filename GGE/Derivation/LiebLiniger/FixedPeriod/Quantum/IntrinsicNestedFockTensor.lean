import LiebLiniger.FixedPeriod.Quantum.AllSectorOccupationSplit
import LiebLiniger.FixedPeriod.Quantum.CompletedTensorDensity
import LiebLiniger.FixedPeriod.Quantum.NestedFixedNOneParticle

/-! Actual all-sector spatial Fock tensor decomposition from complete physical
occupation bases. No finite N or supplied unitary/factorization hypothesis.
SOURCE ONLY / UNCOMPILED. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- Completed elementary products of genuine Hilbert bases are a genuine
Hilbert basis. Completeness uses the established completed-tensor density. -/
def completedOccupationTensorBasis {ι κ E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) :
    HilbertBasis (ι × κ) ℂ (UniformSpace.Completion (E ⊗[ℂ] F)) := by
  classical
  let v : ι × κ → UniformSpace.Completion (E ⊗[ℂ] F) := fun a =>
    ((b a.1 ⊗ₜ[ℂ] c a.2 : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F))
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨i,j⟩ ⟨l,m⟩
    change inner ℂ
      (((b i ⊗ₜ[ℂ] c j : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F))
      (((b l ⊗ₜ[ℂ] c m : E ⊗[ℂ] F)) : UniformSpace.Completion (E ⊗[ℂ] F)) = _
    rw [UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp c.orthonormal]
    by_cases hil : i = l <;> by_cases hjm : j = m <;> simp [hil,hjm]
  have hset : {z : UniformSpace.Completion (E ⊗[ℂ] F) |
      ∃ x ∈ Set.range b, ∃ y ∈ Set.range c,
        ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) = z} = Set.range v := by
    ext z
    constructor
    · rintro ⟨x, ⟨i,rfl⟩, y, ⟨j,rfl⟩, rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨b i, ⟨i,rfl⟩, c j, ⟨j,rfl⟩, rfl⟩
  have hd : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
    rw [← hset]
    exact completedTensor_dense_span (Set.range b) (Set.range c) b.dense_span c.dense_span
  exact HilbertBasis.mk hv hd.ge

@[simp] theorem completedOccupationTensorBasis_apply {ι κ E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ F) (a : ι × κ) :
    completedOccupationTensorBasis b c a =
      ((b a.1 ⊗ₜ[ℂ] c a.2 : E ⊗[ℂ] F) : UniformSpace.Completion (E ⊗[ℂ] F)) := by
  simp only [completedOccupationTensorBasis, HilbertBasis.coe_mk]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The full actual spatial Fock basis reindexed by the EARNED literal
kept/added occupation bijection, with no abstraction of the spatial carrier. -/
def intrinsicNestedFullOccupationBasis {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E) :
    HilbertBasis (AllModeOccupation d × AllModeOccupation k) ℂ (IntrinsicFiniteModeFock μ E) := by
  classical
  let B := intrinsicAllOccupationBasis μ E hE
  let v : AllModeOccupation d × AllModeOccupation k → IntrinsicFiniteModeFock μ E :=
    fun a => B ((allModeOccupationSplitEquiv d k).symm a)
  have hv : Orthonormal ℂ v := B.orthonormal.comp (allModeOccupationSplitEquiv d k).symm
    (allModeOccupationSplitEquiv d k).symm.injective
  have hr : Set.range v = Set.range B := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨(allModeOccupationSplitEquiv d k).symm a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨allModeOccupationSplitEquiv d k a,
        congrArg B ((allModeOccupationSplitEquiv d k).symm_apply_apply a)⟩
  have hd : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
    rw [hr]
    exact B.dense_span
  exact HilbertBasis.mk hv hd.ge

@[simp] theorem intrinsicNestedFullOccupationBasis_apply {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (a : AllModeOccupation d × AllModeOccupation k) :
    intrinsicNestedFullOccupationBasis μ E hE a = intrinsicAllOccupationBasis μ E hE
      ((allModeOccupationSplitEquiv d k).symm a) := by
  simp only [intrinsicNestedFullOccupationBasis, HilbertBasis.coe_mk]

abbrev IntrinsicNestedFockTensorSpace {d k : ℕ} (E : Fin (d+k) → Lp ℂ 2 μ) :=
  UniformSpace.Completion (IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
    IntrinsicFiniteModeFock μ (nestedAddedFrame μ E))

def intrinsicNestedTensorOccupationBasis {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E) :
    HilbertBasis (AllModeOccupation d × AllModeOccupation k) ℂ (IntrinsicNestedFockTensorSpace μ E) :=
  completedOccupationTensorBasis
    (intrinsicAllOccupationBasis μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE))
    (intrinsicAllOccupationBasis μ (nestedAddedFrame μ E) (nestedAddedFrame_orthonormal μ E hE))

/-- The ACTUAL all-sector spatial Fock unitary, earned from two complete
physical occupation bases. It carries the original full Fock space itself. -/
def intrinsicNestedFockTensorEquiv {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E) :
    IntrinsicFiniteModeFock μ E ≃ₗᵢ[ℂ] IntrinsicNestedFockTensorSpace μ E :=
  (intrinsicNestedFullOccupationBasis μ E hE).repr.trans
    (intrinsicNestedTensorOccupationBasis μ E hE).repr.symm

/-- The transfer between two complete Hilbert bases maps each basis vector
and each coefficient exactly; proof occurs in the generic Hilbert carrier. -/
private theorem q2003_basis_transfer_apply {ι H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis ι ℂ K) (i : ι) :
    (b.repr.trans c.repr.symm) (b i) = c i := by
  classical
  simp only [LinearIsometryEquiv.trans_apply, HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single]

private theorem q2003_basis_transfer_coefficient {ι H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis ι ℂ H) (c : HilbertBasis ι ℂ K) (x : H) (i : ι) :
    inner ℂ (c i) ((b.repr.trans c.repr.symm) x) = inner ℂ (b i) x := by
  rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply]
  change (c.repr (c.repr.symm (b.repr x))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- Literal action on every actual source occupation, independent counts,
including all vacuum/empty-mode cases; no tensor-basis action is a premise. -/
theorem intrinsicNestedFockTensorEquiv_occupation {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (a : AllModeOccupation d) (b : AllModeOccupation k) :
    intrinsicNestedFockTensorEquiv μ E hE
      (intrinsicAllOccupationBasis μ E hE ((allModeOccupationSplitEquiv d k).symm (a,b))) =
      (((intrinsicAllOccupationBasis μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) a) ⊗ₜ[ℂ]
          (intrinsicAllOccupationBasis μ (nestedAddedFrame μ E) (nestedAddedFrame_orthonormal μ E hE) b) :
        IntrinsicFiniteModeFock μ (nestedKeptFrame μ E) ⊗[ℂ]
          IntrinsicFiniteModeFock μ (nestedAddedFrame μ E)) : IntrinsicNestedFockTensorSpace μ E) := by
  classical
  calc
    intrinsicNestedFockTensorEquiv μ E hE
        (intrinsicAllOccupationBasis μ E hE ((allModeOccupationSplitEquiv d k).symm (a,b))) =
      intrinsicNestedFockTensorEquiv μ E hE
        (intrinsicNestedFullOccupationBasis μ E hE (a,b)) :=
      congrArg (intrinsicNestedFockTensorEquiv μ E hE)
        (intrinsicNestedFullOccupationBasis_apply μ E hE (a,b)).symm
    _ = intrinsicNestedTensorOccupationBasis μ E hE (a,b) :=
      q2003_basis_transfer_apply (intrinsicNestedFullOccupationBasis μ E hE)
        (intrinsicNestedTensorOccupationBasis μ E hE) (a,b)
    _ = _ := by
      simp only [intrinsicNestedTensorOccupationBasis, completedOccupationTensorBasis_apply]

/-- Exact all-sector coefficient transport, earned from the genuine unitary
and basis definitions rather than supplied coefficient correlations. -/
theorem intrinsicNestedFockTensorEquiv_coefficient {d k : ℕ}
    (E : Fin (d+k) → Lp ℂ 2 μ) (hE : Orthonormal ℂ E)
    (ψ : IntrinsicFiniteModeFock μ E) (a : AllModeOccupation d × AllModeOccupation k) :
    inner ℂ (intrinsicNestedTensorOccupationBasis μ E hE a)
      (intrinsicNestedFockTensorEquiv μ E hE ψ) =
      inner ℂ (intrinsicAllOccupationBasis μ E hE ((allModeOccupationSplitEquiv d k).symm a)) ψ := by
  calc
    inner ℂ (intrinsicNestedTensorOccupationBasis μ E hE a)
        (intrinsicNestedFockTensorEquiv μ E hE ψ) =
      inner ℂ (intrinsicNestedFullOccupationBasis μ E hE a) ψ :=
      q2003_basis_transfer_coefficient (intrinsicNestedFullOccupationBasis μ E hE)
        (intrinsicNestedTensorOccupationBasis μ E hE) ψ a
    _ = inner ℂ (intrinsicAllOccupationBasis μ E hE
        ((allModeOccupationSplitEquiv d k).symm a)) ψ :=
      congrArg (fun v : IntrinsicFiniteModeFock μ E => inner ℂ v ψ)
        (intrinsicNestedFullOccupationBasis_apply μ E hE a)

end LiebLiniger.FixedPeriod.Quantum
end
