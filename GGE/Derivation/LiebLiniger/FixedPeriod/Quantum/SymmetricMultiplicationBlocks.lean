import LiebLiniger.FixedPeriod.Quantum.SymmetricMultiplication
import LiebLiniger.FixedPeriod.Quantum.OccupationCrossGram
import LiebLiniger.FixedPeriod.Quantum.CanonicalTensorAction
import Mathlib.Data.Nat.Choose.Basic

/-! Exact binomial normalization on genuine pure mode/complement tensor blocks. -/
noncomputable section
open MeasureTheory Finset
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- Literal first-p and last-k particle block labels. -/
def twoBlockWord (p k : ℕ) : Fin (p + k) → Fin 2 :=
  fun i => Sum.elim (fun _ : Fin p => 0) (fun _ : Fin k => 1) (finSumFinEquiv.symm i)

/-- The actual concatenated word has exactly p first-block and k second-block slots. -/
theorem twoBlockWord_count (p k : ℕ) : occupationWordCount (twoBlockWord p k) = ![p, k] := by
  classical
  funext j
  have hc : (∑ i : Fin (p + k), if twoBlockWord p k i = j then (1 : ℕ) else 0) =
      occupationWordCount (twoBlockWord p k) j := by
    simp only [occupationWordCount, Finset.sum_boole, Fintype.card_subtype, Nat.cast_id]
  rw [← hc]
  calc
    _ = ∑ i : Fin p ⊕ Fin k, if twoBlockWord p k (finSumFinEquiv i) = j then 1 else 0 :=
      (finSumFinEquiv.sum_comp (fun i => if twoBlockWord p k i = j then (1 : ℕ) else 0)).symm
    _ = ![p, k] j := by
      rw [Fintype.sum_sum_type]
      fin_cases j <;> simp [twoBlockWord]

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Actual completed multiplication of two pure spatial blocks is their symmetrized concatenation. -/
theorem symmetricSectorMultiplication_pure_blocks (p k : ℕ) (u v : Lp ℂ 2 μ) :
    symmetricSectorMultiplication μ p k
      (((pureSymmetricTensor μ p u) ⊗ₜ[ℂ] (pureSymmetricTensor μ k v) :
          SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k) :
        UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ k)) =
      occupationWordVector μ ![u, v] (twoBlockWord p k) := by
  apply Subtype.ext
  change symmetrizeL2 μ (completedProductTensorEquiv μ p k
    ((TensorProduct.mapIsometry (symmetricSectorInclusion μ p)
      (symmetricSectorInclusion μ k)).completion _)) = _
  rw [LinearIsometry.completion_apply_coe, TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]
  change symmetrizeL2 μ (completedProductTensorEquiv μ p k
    (((pureTensorL2 μ u) ⊗ₜ[ℂ] (pureTensorL2 μ v) :
        ProductL2 μ (Fin p) ⊗[ℂ] ProductL2 μ (Fin k)) :
      UniformSpace.Completion (ProductL2 μ (Fin p) ⊗[ℂ] ProductL2 μ (Fin k)))) = _
  rw [← mixedTensorL2_diagonal μ u, ← mixedTensorL2_diagonal μ v,
    completedProductTensorEquiv_mixedTensorL2]
  have hf : tensorFamilyAppend μ (fun _ : Fin p => u) (fun _ : Fin k => v) =
      fun i => ![u, v] (twoBlockWord p k i) := by
    funext i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j <;> simp [tensorFamilyAppend, twoBlockWord]
  rw [hf]
  rfl

/-- Exact factorial Gram coefficient on arbitrary cross-orthogonal pure blocks. -/
theorem twoBlockWord_inner (p k : ℕ) (u v u' v' : Lp ℂ 2 μ)
    (huv' : inner ℂ u v' = 0) (hvu' : inner ℂ v u' = 0) :
    inner ℂ (occupationWordVector μ ![u, v] (twoBlockWord p k))
      (occupationWordVector μ ![u', v'] (twoBlockWord p k)) =
      ((p + k).factorial : ℂ)⁻¹ * ((p.factorial * k.factorial : ℕ) : ℂ) *
        (inner ℂ u u') ^ p * (inner ℂ v v') ^ k := by
  have h := occupationWordVector_inner_of_cross_orthogonal μ ![u, v] ![u', v']
    (twoBlockWord p k) (by
      intro j l hjl
      fin_cases j <;> fin_cases l
      · exact (hjl rfl).elim
      · exact huv'
      · exact hvu'
      · exact (hjl rfl).elim)
  rw [twoBlockWord_count] at h
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_mul, mul_assoc] using h

end LiebLiniger.FixedPeriod.Quantum
