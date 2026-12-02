import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009DiagonalMultiplier

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace lp ENNReal
namespace LiebLiniger.FixedPeriod.A009
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (b : HilbertBasis ι ℂ H) (w : ι → ℝ)

/-- A maximal multiplier is defined precisely when the multiplied coefficients
are square summable; completeness supplies the required Hilbert vector. -/
theorem mem_diagonalDomain_iff_summable (u : H) :
    u ∈ (diagonalOperator b w).domain ↔
      Summable (fun i => ‖(w i : ℂ) * ⟪b i, u⟫_ℂ‖ ^ 2) := by
  constructor
  · rintro ⟨v, hv⟩
    have hs := (lp.memℓp (b.repr v)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b.repr_apply_apply, hv] using hs
  · intro hs
    have hm : Memℓp (fun i => (w i : ℂ) * ⟪b i, u⟫_ℂ) 2 := by
      apply memℓp_gen
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs
    let f : ℓ²(ι, ℂ) := ⟨_, hm⟩
    refine ⟨b.repr.symm f, ?_⟩
    intro i
    rw [← b.repr_apply_apply, b.repr.apply_symm_apply]

/-- Nonnegative diagonal coefficients imply a nonnegative operator quadratic
expectation on its actual domain. -/
theorem diagonalOperator_nonneg (hw : ∀ i, 0 ≤ w i)
    (u : (diagonalOperator b w).domain) :
    0 ≤ (⟪(u : H), diagonalOperator b w u⟫_ℂ).re := by
  have hs := b.hasSum_inner_mul_inner (u : H) (diagonalOperator b w u)
  have ht (i : ι) :
      (⟪(u : H), b i⟫_ℂ * ⟪b i, diagonalOperator b w u⟫_ℂ).re =
        w i * ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2 := by
    rw [diagonalOperator_coeff, ← inner_conj_symm (u : H) (b i)]
    rw [show starRingEnd ℂ ⟪b i, (u : H)⟫_ℂ *
        ((w i : ℂ) * ⟪b i, (u : H)⟫_ℂ) =
        (w i : ℂ) * (starRingEnd ℂ ⟪b i, (u : H)⟫_ℂ * ⟪b i, (u : H)⟫_ℂ) by ring]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  have hr := Complex.hasSum_re hs
  simp_rw [ht] at hr
  rw [← hr.tsum_eq]
  exact tsum_nonneg (fun i => mul_nonneg (hw i) (sq_nonneg _))

end LiebLiniger.FixedPeriod.A009
