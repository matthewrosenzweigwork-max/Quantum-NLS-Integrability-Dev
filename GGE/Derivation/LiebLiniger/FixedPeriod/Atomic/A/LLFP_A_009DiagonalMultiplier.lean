import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009FourierBasis
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Standard maximal real diagonal multiplier in a complete Hilbert basis.
Its domain is an actual representability condition, not an assumed operator.
It will be instantiated with the proved physical Fourier basis. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.A009
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (w : ι → ℝ)

omit [CompleteSpace H] in
theorem basis_ext {u v : H} (h : ∀ i, ⟪b i, u⟫_ℂ = ⟪b i, v⟫_ℂ) : u = v := by
  apply b.repr.injective
  apply lp.ext
  funext i
  simpa only [b.repr_apply_apply] using h i

/-- Domain of the maximal diagonal multiplier: the multiplied Fourier
coefficients must be represented by a genuine Hilbert vector. -/
def diagonalDomain : Submodule ℂ H where
  carrier := {u | ∃ v : H, ∀ i, ⟪b i, v⟫_ℂ = (w i : ℂ) * ⟪b i, u⟫_ℂ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨u', hu⟩ ⟨v', hv⟩
    exact ⟨u' + v', fun i => by simp only [inner_add_right, hu, hv]; ring⟩
  smul_mem' := by
    rintro c u ⟨v, hv⟩
    exact ⟨c • v, fun i => by simp only [inner_smul_right, hv]; ring⟩

/-- The representing vector, uniquely determined by completeness. -/
def diagonalValue (u : diagonalDomain b w) : H := u.property.choose

omit [CompleteSpace H] in
theorem diagonalValue_coeff (u : diagonalDomain b w) (i : ι) :
    ⟪b i, diagonalValue b w u⟫_ℂ = (w i : ℂ) * ⟪b i, (u : H)⟫_ℂ :=
  u.property.choose_spec i

/-- Maximal (potentially unbounded) diagonal operator. -/
def diagonalOperator : H →ₗ.[ℂ] H where
  domain := diagonalDomain b w
  toFun :=
    { toFun := diagonalValue b w
      map_add' := by
        intro u v
        apply basis_ext b
        intro i
        simp only [diagonalValue_coeff, Submodule.coe_add, inner_add_right]
        ring
      map_smul' := by
        intro c u
        apply basis_ext b
        intro i
        simp only [diagonalValue_coeff, Submodule.coe_smul, inner_smul_right,
          RingHom.id_apply]
        ring }

omit [CompleteSpace H] in
theorem diagonalOperator_coeff (u : (diagonalOperator b w).domain) (i : ι) :
    ⟪b i, diagonalOperator b w u⟫_ℂ = (w i : ℂ) * ⟪b i, (u : H)⟫_ℂ :=
  diagonalValue_coeff b w u i

omit [CompleteSpace H] in
theorem basis_mem_diagonalDomain (i : ι) : b i ∈ (diagonalOperator b w).domain := by
  classical
  refine ⟨(w i : ℂ) • b i, ?_⟩
  intro j
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  split_ifs with h
  · subst j; rfl
  · simp

omit [CompleteSpace H] in
theorem diagonalOperator_basis (i : ι) :
    diagonalOperator b w ⟨b i, basis_mem_diagonalDomain b w i⟩ = (w i : ℂ) • b i := by
  classical
  apply basis_ext b
  intro j
  rw [diagonalOperator_coeff]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  split_ifs with h
  · subst j; rfl
  · simp

theorem diagonalOperator_dense_domain : Dense ((diagonalOperator b w).domain : Set H) := by
  apply (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).mono
  exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact basis_mem_diagonalDomain b w i)

/-- Real diagonal multipliers are symmetric on their maximal domain. -/
theorem diagonalOperator_formalAdjoint :
    (diagonalOperator b w).IsFormalAdjoint (diagonalOperator b w) := by
  intro u v
  have hu := b.hasSum_inner_mul_inner (diagonalOperator b w u) (v : H)
  have hv := b.hasSum_inner_mul_inner (u : H) (diagonalOperator b w v)
  apply HasSum.unique hu
  convert hv using 1
  funext i
  rw [← inner_conj_symm (diagonalOperator b w u) (b i), diagonalOperator_coeff,
    diagonalOperator_coeff]
  simp only [map_mul, Complex.conj_ofReal]
  rw [inner_conj_symm]
  ring

/-- The maximal real diagonal multiplier is self-adjoint. -/
theorem diagonalOperator_isSelfAdjoint : IsSelfAdjoint (diagonalOperator b w) := by
  let A := diagonalOperator b w
  have hd : Dense (A.domain : Set H) := diagonalOperator_dense_domain b w
  have hs : A.IsFormalAdjoint A := diagonalOperator_formalAdjoint b w
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro y hy
      refine ⟨A.adjoint ⟨y, hy⟩, ?_⟩
      intro i
      have hf := LinearPMap.adjoint_isFormalAdjoint hd
        ⟨y, hy⟩ ⟨b i, basis_mem_diagonalDomain b w i⟩
      have he : A ⟨b i, basis_mem_diagonalDomain b w i⟩ = (w i : ℂ) • b i :=
        diagonalOperator_basis b w i
      rw [he, inner_smul_right] at hf
      have hc := congrArg (starRingEnd ℂ) hf
      simpa only [map_mul, Complex.conj_ofReal, inner_conj_symm] using hc
    · intro y z hyz
      apply basis_ext b
      intro i
      rw [diagonalOperator_coeff]
      have hf := LinearPMap.adjoint_isFormalAdjoint hd
        y ⟨b i, basis_mem_diagonalDomain b w i⟩
      rw [show A ⟨b i, basis_mem_diagonalDomain b w i⟩ = (w i : ℂ) • b i from
        diagonalOperator_basis b w i, inner_smul_right] at hf
      have hc := congrArg (starRingEnd ℂ) hf
      simpa only [map_mul, Complex.conj_ofReal, inner_conj_symm, hyz] using hc
  · exact hs.le_adjoint hd

end LiebLiniger.FixedPeriod.A009
