import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_CHARGES
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Maximal complex diagonal multiplier in a complete Hilbert basis.
Its domain is exactly representability of the multiplied coefficients in the Hilbert space.
This extends the accepted real construction literally to complex symbols. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod.Conditional
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (w : ι → ℂ)

omit [CompleteSpace H] in
theorem G014b_basis_ext {u v : H} (h : ∀ i, ⟪b i, u⟫_ℂ = ⟪b i, v⟫_ℂ) : u = v := by
  apply b.repr.injective
  apply lp.ext
  funext i
  simpa only [b.repr_apply_apply] using h i

/-- Domain of the maximal diagonal multiplier: the multiplied Fourier
coefficients must be represented by a genuine Hilbert vector. -/
def G014bDomain : Submodule ℂ H where
  carrier := {u | ∃ v : H, ∀ i, ⟪b i, v⟫_ℂ = w i * ⟪b i, u⟫_ℂ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨u', hu⟩ ⟨v', hv⟩
    exact ⟨u' + v', fun i => by simp only [inner_add_right, hu, hv]; ring⟩
  smul_mem' := by
    rintro c u ⟨v, hv⟩
    exact ⟨c • v, fun i => by simp only [inner_smul_right, hv]; ring⟩

/-- The representing vector, uniquely determined by completeness. -/
def G014bValue (u : G014bDomain b w) : H := u.property.choose

omit [CompleteSpace H] in
theorem G014bValue_coeff (u : G014bDomain b w) (i : ι) :
    ⟪b i, G014bValue b w u⟫_ℂ = w i * ⟪b i, (u : H)⟫_ℂ :=
  u.property.choose_spec i

/-- Maximal (potentially unbounded) diagonal operator. -/
def G014bDiag : H →ₗ.[ℂ] H where
  domain := G014bDomain b w
  toFun :=
    { toFun := G014bValue b w
      map_add' := by
        intro u v
        apply G014b_basis_ext b
        intro i
        simp only [G014bValue_coeff, Submodule.coe_add, inner_add_right]
        ring
      map_smul' := by
        intro c u
        apply G014b_basis_ext b
        intro i
        simp only [G014bValue_coeff, Submodule.coe_smul, inner_smul_right,
          RingHom.id_apply]
        ring }

omit [CompleteSpace H] in
theorem G014bDiag_coeff (u : (G014bDiag b w).domain) (i : ι) :
    ⟪b i, G014bDiag b w u⟫_ℂ = w i * ⟪b i, (u : H)⟫_ℂ :=
  G014bValue_coeff b w u i

omit [CompleteSpace H] in
theorem basis_mem_G014bDomain (i : ι) : b i ∈ (G014bDiag b w).domain := by
  classical
  refine ⟨w i • b i, ?_⟩
  intro j
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  split_ifs with h
  · subst j; rfl
  · simp

omit [CompleteSpace H] in
theorem G014bDiag_basis (i : ι) :
    G014bDiag b w ⟨b i, basis_mem_G014bDomain b w i⟩ = w i • b i := by
  classical
  apply G014b_basis_ext b
  intro j
  rw [G014bDiag_coeff]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  split_ifs with h
  · subst j; rfl
  · simp

theorem G014bDiag_dense_domain : Dense ((G014bDiag b w).domain : Set H) := by
  apply (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).mono
  exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact basis_mem_G014bDomain b w i)

/-- Exact square-summability characterization of the maximal complex domain. -/
theorem G014bDiag_mem_iff (u : H) :
    u ∈ (G014bDiag b w).domain ↔
      Summable (fun i => ‖w i * ⟪b i, u⟫_ℂ‖ ^ 2) := by
  constructor
  · rintro ⟨v, hv⟩
    have hs := (lp.memℓp (b.repr v)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply, hv] using hs
  · intro hs
    have hm : Memℓp (fun i => w i * ⟪b i, u⟫_ℂ) 2 := by
      apply memℓp_gen
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
    refine ⟨b.repr.symm ⟨_, hm⟩, ?_⟩
    intro i
    rw [← b.repr_apply_apply, b.repr.apply_symm_apply]

end LiebLiniger.FixedPeriod.Conditional
