import LiebLiniger.FixedPeriod.Quantum.HusimiFockBridge

/-! Orthogonality of different actual mode particle counts in spatial symmetric sectors. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- The genuine finite permutation Gram formula, allowing arbitrary one-particle factors. -/
theorem symmetricTensor_inner (n : ℕ) (u v : Fin n → Lp ℂ 2 μ) :
    inner ℂ (symmetricTensorContinuousMultilinear μ n u)
      (symmetricTensorContinuousMultilinear μ n v) =
      (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        ∏ i, inner ℂ (u i) (v (σ.symm i)) := by
  change inner ℂ (symmetrizeL2 μ (mixedTensorL2 μ u))
    (symmetrizeL2 μ (mixedTensorL2 μ v)) = _
  have hs := (symmetrizeL2_isSymmetric μ) (mixedTensorL2 μ u)
    (symmetrizeL2 μ (mixedTensorL2 μ v))
  change inner ℂ (symmetrizeL2 μ (mixedTensorL2 μ u))
    (symmetrizeL2 μ (mixedTensorL2 μ v)) =
    inner ℂ (mixedTensorL2 μ u)
      (symmetrizeL2 μ (symmetrizeL2 μ (mixedTensorL2 μ v))) at hs
  rw [hs, symmetrizeL2_idempotent, symmetrizeL2_apply_fin, inner_smul_right, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [permutationL2_mixedTensorL2, inner_mixedTensorL2]

/-- Number of slots assigned to the chosen one-particle mode subspace. -/
def modeSlotCount {n : ℕ} (b : Fin n → Bool) : ℕ :=
  Fintype.card {i : Fin n // b i = true}

/-- Particle relabeling preserves the actual number of mode slots. -/
theorem modeSlotCount_permutation {n : ℕ} (b : Fin n → Bool)
    (σ : Equiv.Perm (Fin n)) : modeSlotCount (b ∘ σ) = modeSlotCount b := by
  unfold modeSlotCount
  apply Fintype.card_congr
  exact
    { toFun := fun i => ⟨σ i.1, i.2⟩
      invFun := fun i => ⟨σ.symm i.1, by simpa only [Function.comp_apply,
        Equiv.apply_symm_apply] using i.2⟩
      left_inv := fun i => by
        apply Subtype.ext
        exact σ.symm_apply_apply i.val
      right_inv := fun i => by
        apply Subtype.ext
        exact σ.apply_symm_apply i.val }

/-- Distinct mode particle counts are orthogonal without choosing any complement basis. -/
theorem symmetricTensor_inner_eq_zero_of_modeSlotCount_ne
    (K : Submodule ℂ (Lp ℂ 2 μ)) {n : ℕ} (b c : Fin n → Bool)
    (u v : Fin n → Lp ℂ 2 μ)
    (hu : ∀ i, if b i then u i ∈ K else u i ∈ Kᗮ)
    (hv : ∀ i, if c i then v i ∈ K else v i ∈ Kᗮ)
    (hbc : modeSlotCount b ≠ modeSlotCount c) :
    inner ℂ (symmetricTensorContinuousMultilinear μ n u)
      (symmetricTensorContinuousMultilinear μ n v) = 0 := by
  classical
  rw [symmetricTensor_inner]
  suffices (∑ σ : Equiv.Perm (Fin n), ∏ i, inner ℂ (u i) (v (σ.symm i))) = 0 by
    rw [this, mul_zero]
  apply Finset.sum_eq_zero
  intro σ hσ
  have hne : ∃ i, b i ≠ c (σ.symm i) := by
    by_contra hn
    push Not at hn
    apply hbc
    have hmask : b = c ∘ σ.symm := funext hn
    rw [hmask, modeSlotCount_permutation]
  obtain ⟨i, hi⟩ := hne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hui := hu i
  have hvi := hv (σ.symm i)
  cases hb : b i <;> cases hc : c (σ.symm i)
  · exact (hi (hb.trans hc.symm)).elim
  · simp only [hb, hc, ↓reduceIte] at hui hvi
    exact K.inner_left_of_mem_orthogonal hvi hui
  · simp only [hb, hc, ↓reduceIte] at hui hvi
    exact K.inner_right_of_mem_orthogonal hui hvi
  · exact (hi (hb.trans hc.symm)).elim

end LiebLiniger.FixedPeriod.Quantum
