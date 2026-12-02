import LiebLiniger.FixedPeriod.Quantum.HusimiFockBridge

/-! Exact factorial Gram normalization for cross-orthogonal one-particle blocks. -/
noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Two actual mode words have the exact factorial Gram factor when distinct one-particle blocks are cross-orthogonal. -/
theorem occupationWordVector_inner_of_cross_orthogonal {n d : ℕ}
    (e e' : Fin d → Lp ℂ 2 μ) (f : Fin n → Fin d)
    (hee' : ∀ j k, j ≠ k → inner ℂ (e j) (e' k) = 0) :
    inner ℂ (occupationWordVector μ e f) (occupationWordVector μ e' f) =
      (n.factorial : ℂ)⁻¹ *
        ((∏ j, (occupationWordCount f j).factorial : ℕ) : ℂ) *
        ∏ j, (inner ℂ (e j) (e' j)) ^ occupationWordCount f j := by
  classical
  have hgram : inner ℂ (occupationWordVector μ e f) (occupationWordVector μ e' f) =
      (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        ∏ i, inner ℂ (e (f i)) (e' (f (σ.symm i))) := by
    change inner ℂ (symmetrizeL2 μ (mixedTensorL2 μ (fun i => e (f i))))
      (symmetrizeL2 μ (mixedTensorL2 μ (fun i => e' (f i)))) = _
    have hs := (symmetrizeL2_isSymmetric μ) (mixedTensorL2 μ (fun i => e (f i)))
      (symmetrizeL2 μ (mixedTensorL2 μ (fun i => e' (f i))))
    change inner ℂ (symmetrizeL2 μ (mixedTensorL2 μ (fun i => e (f i))))
      (symmetrizeL2 μ (mixedTensorL2 μ (fun i => e' (f i)))) =
      inner ℂ (mixedTensorL2 μ (fun i => e (f i)))
        (symmetrizeL2 μ (symmetrizeL2 μ (mixedTensorL2 μ (fun i => e' (f i))))) at hs
    rw [hs, symmetrizeL2_idempotent, symmetrizeL2_apply_fin, inner_smul_right, inner_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [permutationL2_mixedTensorL2, inner_mixedTensorL2]
  let R : ℂ := ∏ j, (inner ℂ (e j) (e' j)) ^ occupationWordCount f j
  have hprod (σ : Equiv.Perm (Fin n)) :
      (∏ i, inner ℂ (e (f i)) (e' (f (σ.symm i)))) =
        if f ∘ σ = f then R else 0 := by
    by_cases hfix : f ∘ σ = f
    · rw [if_pos hfix]
      have hlabels (i : Fin n) : f (σ.symm i) = f i := by
        have h := congrFun hfix (σ.symm i)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.symm
      simp_rw [hlabels]
      have h := Fintype.prod_fiberwise' f (fun j => inner ℂ (e j) (e' j))
      simp only [Finset.prod_const, Finset.card_univ] at h
      exact h.symm
    · rw [if_neg hfix]
      have hne : ∃ i, f i ≠ f (σ.symm i) := by
        by_contra hn
        push Not at hn
        apply hfix
        funext i
        have h := hn (σ i)
        simpa only [Equiv.symm_apply_apply, Function.comp_apply] using h
      obtain ⟨i, hi⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hee' _ _ hi)
  have hsum : (∑ σ : Equiv.Perm (Fin n), if f ∘ σ = f then R else 0) =
      (Fintype.card {σ : Equiv.Perm (Fin n) // f ∘ σ = f} : ℂ) * R := by
    have hc : (∑ σ : Equiv.Perm (Fin n), if f ∘ σ = f then (1 : ℂ) else 0) =
        (Fintype.card {σ : Equiv.Perm (Fin n) // f ∘ σ = f} : ℂ) := by
      simp only [Finset.sum_boole, Fintype.card_subtype]
    rw [← hc, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ hσ
    split_ifs <;> simp only [one_mul, zero_mul]
  rw [hgram, Finset.sum_congr rfl (fun σ _ => hprod σ), hsum,
    DomMulAct.stabilizer_card f]
  simp only [R, occupationWordCount, mul_assoc]

end LiebLiniger.FixedPeriod.Quantum
