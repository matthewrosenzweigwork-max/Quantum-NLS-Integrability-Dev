import LiebLiniger.FixedPeriod.Quantum.SymmetricMultiplicationBlocks

/-! The source square-root binomial factor gives the exact pure-block isometry Gram identity. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- Exact cancellation of the source binomial factor against the actual factorial Gram coefficient. -/
theorem binomial_factorial_normalization (p k : ℕ) :
    (Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) ^ 2 *
      ((p + k).factorial : ℂ)⁻¹ * ((p.factorial * k.factorial : ℕ) : ℂ) = 1 := by
  have hs : (Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) ^ 2 =
      ((p + k).choose p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  have hnat := Nat.add_choose_mul_factorial_mul_factorial k p
  rw [Nat.add_comm k p, Nat.mul_right_comm] at hnat
  have hf : ((p + k).choose p : ℂ) * (p.factorial : ℂ) * (k.factorial : ℂ) =
      ((p + k).factorial : ℂ) := by exact_mod_cast hnat
  have hn : ((p + k).factorial : ℂ) ≠ 0 := by exact_mod_cast (p + k).factorial_ne_zero
  rw [hs, Nat.cast_mul]
  calc
    _ = (((p + k).choose p : ℂ) * (p.factorial : ℂ) * (k.factorial : ℂ)) *
        ((p + k).factorial : ℂ)⁻¹ := by ring
    _ = 1 := by rw [hf, mul_inv_cancel₀ hn]

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The literal completed tensor of two pure spatial blocks. -/
def pureSymmetricBlockTensor (p k : ℕ) (u v : Lp ℂ 2 μ) :
    UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) :=
  ((pureSymmetricTensor μ p u) ⊗ₜ[ℂ] (pureSymmetricTensor μ k v) :
    SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k)

/-- Canonical symmetrized multiplication with exactly the source square-root binomial coefficient. -/
def binomialSymmetricSectorMultiplication (p k : ℕ) :
    UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) →L[ℂ]
      SymmetricSector μ (p + k) :=
  (Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) • symmetricSectorMultiplication μ p k

/-- The binomial-rescaled actual multiplication preserves the pure-block Gram form under cross orthogonality. -/
theorem binomialSymmetricSectorMultiplication_pure_inner (p k : ℕ)
    (u v u' v' : Lp ℂ 2 μ) (huv' : inner ℂ u v' = 0) (hvu' : inner ℂ v u' = 0) :
    inner ℂ (binomialSymmetricSectorMultiplication μ p k (pureSymmetricBlockTensor μ p k u v))
      (binomialSymmetricSectorMultiplication μ p k (pureSymmetricBlockTensor μ p k u' v')) =
      inner ℂ (pureSymmetricTensor μ p u) (pureSymmetricTensor μ p u') *
        inner ℂ (pureSymmetricTensor μ k v) (pureSymmetricTensor μ k v') := by
  change inner ℂ
    ((Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) •
      symmetricSectorMultiplication μ p k (pureSymmetricBlockTensor μ p k u v))
    ((Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) •
      symmetricSectorMultiplication μ p k (pureSymmetricBlockTensor μ p k u' v')) = _
  unfold pureSymmetricBlockTensor
  rw [symmetricSectorMultiplication_pure_blocks, symmetricSectorMultiplication_pure_blocks]
  change inner ℂ
    ((Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) •
      (occupationWordVector μ ![u, v] (twoBlockWord p k) : ProductL2 μ (Fin (p + k))))
    ((Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) •
      (occupationWordVector μ ![u', v'] (twoBlockWord p k) : ProductL2 μ (Fin (p + k)))) = _
  rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ), Complex.conj_ofReal]
  have hg : inner ℂ
      (occupationWordVector μ ![u, v] (twoBlockWord p k) : ProductL2 μ (Fin (p + k)))
      (occupationWordVector μ ![u', v'] (twoBlockWord p k) : ProductL2 μ (Fin (p + k))) =
      ((p + k).factorial : ℂ)⁻¹ * ((p.factorial * k.factorial : ℕ) : ℂ) *
        (inner ℂ u u') ^ p * (inner ℂ v v') ^ k :=
    twoBlockWord_inner μ p k u v u' v' huv' hvu'
  rw [hg, inner_pureSymmetricTensor, inner_pureSymmetricTensor]
  calc
    _ = ((Real.sqrt (((p + k).choose p : ℕ) : ℝ) : ℂ) ^ 2 *
        ((p + k).factorial : ℂ)⁻¹ * ((p.factorial * k.factorial : ℕ) : ℂ)) *
        ((inner ℂ u u') ^ p * (inner ℂ v v') ^ k) := by ring
    _ = _ := by rw [binomial_factorial_normalization, one_mul]

/-- The normalization applies to actual mode/complement vectors, without an assumed factorization or complement basis. -/
theorem binomialSymmetricSectorMultiplication_mode_complement_inner
    (K : Submodule ℂ (Lp ℂ 2 μ)) (p k : ℕ) (u u' : K) (v v' : Kᗮ) :
    inner ℂ (binomialSymmetricSectorMultiplication μ p k
      (pureSymmetricBlockTensor μ p k (u : Lp ℂ 2 μ) (v : Lp ℂ 2 μ)))
      (binomialSymmetricSectorMultiplication μ p k
        (pureSymmetricBlockTensor μ p k (u' : Lp ℂ 2 μ) (v' : Lp ℂ 2 μ))) =
      inner ℂ (pureSymmetricTensor μ p (u : Lp ℂ 2 μ))
        (pureSymmetricTensor μ p (u' : Lp ℂ 2 μ)) *
      inner ℂ (pureSymmetricTensor μ k (v : Lp ℂ 2 μ))
        (pureSymmetricTensor μ k (v' : Lp ℂ 2 μ)) :=
  binomialSymmetricSectorMultiplication_pure_inner μ p k _ _ _ _
    (K.inner_right_of_mem_orthogonal u.property v'.property)
    (K.inner_left_of_mem_orthogonal u'.property v.property)

end LiebLiniger.FixedPeriod.Quantum
