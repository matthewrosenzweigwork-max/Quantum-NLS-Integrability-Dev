import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_014RelEntropyOperators
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009DiagonalMultiplier
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNEll2

/-!
LLFP-S5-003, layer 1: the bounded diagonal operator `exp(-K)` of a complete orthonormal basis and its
positivity, trace and density properties (generic in the basis `b` and a symbol `g` with `0 ≤ g ≤ 1`).

For a Hilbert basis `b` and a real symbol `g` with `|g i| ≤ 1`, `boundedDiag b g` is the bounded operator
`u ↦ ∑ᵢ g i ⟨bᵢ,u⟩ bᵢ`. It is the unique bounded operator with `bᵢ ↦ g i bᵢ`; for `g = exp(-λ)` it is the
spectral-calculus value `exp(-K)` of the diagonal self-adjoint `K` with eigenvalues `λ`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal BigOperators
namespace LiebLiniger.FixedPeriod.S5003
open LiebLiniger.FixedPeriod.EXT.HamN

section Generic
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H)

/-- The bounded diagonal operator of the basis `b` with real symbol `g`, `|g| ≤ 1`:
`u ↦ b.repr⁻¹ (g · b.repr u)`. -/
def boundedDiag (g : ι → ℝ) (hg : ∀ i, |g i| ≤ 1) : H →L[ℂ] H :=
  (b.repr.symm.toContinuousLinearEquiv : lp (fun _ : ι => ℂ) 2 →L[ℂ] H) ∘L
    (mulCLM g 1 zero_le_one hg) ∘L
    (b.repr.toContinuousLinearEquiv : H →L[ℂ] lp (fun _ : ι => ℂ) 2)

variable (g : ι → ℝ) (hg : ∀ i, |g i| ≤ 1)

theorem repr_boundedDiag (u : H) (i : ι) :
    b.repr (boundedDiag b g hg u) i = (g i : ℂ) * b.repr u i := by
  simp [boundedDiag]

theorem coeff_boundedDiag (u : H) (i : ι) :
    ⟪b i, boundedDiag b g hg u⟫_ℂ = (g i : ℂ) * ⟪b i, u⟫_ℂ := by
  rw [← b.repr_apply_apply, ← b.repr_apply_apply, repr_boundedDiag]

omit [CompleteSpace H] in
theorem basis_ext' {u v : H} (h : ∀ i, ⟪b i, u⟫_ℂ = ⟪b i, v⟫_ℂ) : u = v :=
  LiebLiniger.FixedPeriod.A009.basis_ext b h

theorem boundedDiag_basis (i : ι) : boundedDiag b g hg (b i) = (g i : ℂ) • b i := by
  classical
  apply basis_ext' b
  intro j
  rw [coeff_boundedDiag, inner_smul_right]
  by_cases h : j = i
  · subst h; rfl
  · simp [orthonormal_iff_ite.mp b.orthonormal, h]

/-- Uniqueness: a bounded operator with `bᵢ ↦ g i bᵢ` is `boundedDiag b g`. -/
theorem boundedDiag_unique (T : H →L[ℂ] H) (hT : ∀ i, T (b i) = (g i : ℂ) • b i) :
    T = boundedDiag b g hg := by
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span) ?_
  rintro _ ⟨i, rfl⟩
  rw [hT, boundedDiag_basis]

theorem inner_boundedDiag (u v : H) :
    ⟪u, boundedDiag b g hg v⟫_ℂ = ∑' i, conj (b.repr u i) * ((g i : ℂ) * b.repr v i) := by
  rw [← b.repr.inner_map_map, inner_Ell2]
  refine tsum_congr fun i => ?_
  rw [repr_boundedDiag]

theorem hasSum_inner_boundedDiag (u v : H) :
    HasSum (fun i => conj (b.repr u i) * ((g i : ℂ) * b.repr v i)) ⟪u, boundedDiag b g hg v⟫_ℂ := by
  rw [← b.repr.inner_map_map]
  have := hasSum_inner_Ell2 (b.repr u) (b.repr (boundedDiag b g hg v))
  simpa only [repr_boundedDiag] using this

theorem hasSum_inner_boundedDiag_left (x y : H) :
    HasSum (fun i => (g i : ℂ) * (conj (b.repr x i) * b.repr y i)) ⟪boundedDiag b g hg x, y⟫_ℂ := by
  rw [← b.repr.inner_map_map]
  have := hasSum_inner_Ell2 (b.repr (boundedDiag b g hg x)) (b.repr y)
  convert this using 1
  funext i
  rw [repr_boundedDiag, map_mul, Complex.conj_ofReal]
  ring

theorem boundedDiag_isSymmetric : (boundedDiag b g hg : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  have h1 := hasSum_inner_boundedDiag_left b g hg x y
  have h2 := hasSum_inner_boundedDiag b g hg x y
  refine h1.unique ?_
  convert h2 using 1
  funext i
  ring

theorem re_inner_boundedDiag_nonneg (hg0 : ∀ i, 0 ≤ g i) (x : H) :
    0 ≤ (⟪boundedDiag b g hg x, x⟫_ℂ).re := by
  have h := Complex.reCLM.hasSum (hasSum_inner_boundedDiag_left b g hg x x)
  refine h.nonneg fun i => ?_
  simp only [Complex.reCLM_apply]
  have : (g i : ℂ) * (conj (b.repr x i) * b.repr x i) = ((g i * ‖b.repr x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    push_cast
    ring
  rw [this, Complex.ofReal_re]
  exact mul_nonneg (hg0 i) (sq_nonneg _)

theorem boundedDiag_isPositive (hg0 : ∀ i, 0 ≤ g i) : (boundedDiag b g hg).IsPositive :=
  ⟨boundedDiag_isSymmetric b g hg, re_inner_boundedDiag_nonneg b g hg hg0⟩

theorem boundedDiag_injective (hg0 : ∀ i, g i ≠ 0) : Function.Injective (boundedDiag b g hg) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply basis_ext' b
  intro i
  have h := coeff_boundedDiag b g hg u i
  rw [hu, inner_zero_right] at h
  have := (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hg0 i)
  rw [this, inner_zero_right]

theorem inner_basis_boundedDiag (i : ι) : ⟪b i, boundedDiag b g hg (b i)⟫_ℂ = (g i : ℂ) := by
  classical
  have h1 : ⟪b i, b i⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp b.orthonormal i i
  rw [coeff_boundedDiag, h1, mul_one]

/-- The extended trace norm of the positive diagonal operator is the nonnegative sum of its symbol. -/
theorem traceNormENN_boundedDiag (hg0 : ∀ i, 0 ≤ g i) :
    TraceCompression.traceNormENN b (boundedDiag b g hg) = ∑' i, ENNReal.ofReal (g i) := by
  have hpos : 0 ≤ boundedDiag b g hg :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (boundedDiag_isPositive b g hg hg0)
  unfold TraceCompression.traceNormENN
  rw [CFC.abs_of_nonneg _ hpos]
  refine tsum_congr fun i => ?_
  rw [inner_basis_boundedDiag, Complex.ofReal_re]

theorem diagonalTrace_boundedDiag :
    TraceCompression.diagonalTrace b (boundedDiag b g hg) = ∑' i, (g i : ℂ) := by
  unfold TraceCompression.diagonalTrace
  exact tsum_congr fun i => inner_basis_boundedDiag b g hg i

/-- A positive diagonal operator whose symbol has nonnegative-extended sum `1` is a density operator. -/
theorem isDensity_boundedDiag (hg0 : ∀ i, 0 ≤ g i) (h1 : ∑' i, ENNReal.ofReal (g i) = 1) :
    LLFP_A_014RelEntropy.IsDensity (boundedDiag b g hg) := by
  refine ⟨boundedDiag_isPositive b g hg hg0, ?_⟩
  rw [← LiebLiniger.FixedPeriod.Quantum.positiveOperator_diagonal_eq_HS_sqrt b _
    (boundedDiag_isPositive b g hg hg0), ← h1]
  refine tsum_congr fun i => ?_
  rw [inner_basis_boundedDiag, Complex.ofReal_re]

end Generic
end LiebLiniger.FixedPeriod.S5003
