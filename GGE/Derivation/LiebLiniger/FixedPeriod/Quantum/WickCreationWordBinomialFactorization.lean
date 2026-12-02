import LiebLiniger.FixedPeriod.Quantum.WickCreationBinomialFactorization
import LiebLiniger.FixedPeriod.Quantum.FiniteModeWickProduct

/-! Complete physical creation WORDS factor through the SAME normalized
mode/complement multiplication. Direct actual adjoint/annihilation pure-pairing
formulas retain every independent field and the full spectator block. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

private theorem creationWord_binomial_nat (m k r : ℕ) :
    (m + k + r).descFactorial r * (m + k).choose m =
      (m + r + k).choose (m + r) * (m + r).descFactorial r := by
  have hc0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
  rw [show m + k - m = k by omega] at hc0
  have hc1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (m + r) k)
  rw [show m + r + k - (m + r) = k by omega] at hc1
  have hd0 := Nat.factorial_mul_descFactorial (show r ≤ m + k + r by omega)
  rw [Nat.add_sub_cancel] at hd0
  have hd1 := Nat.factorial_mul_descFactorial (show r ≤ m + r by omega)
  rw [Nat.add_sub_cancel] at hd1
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos k))
  calc
    _ = (m + k + r).descFactorial r *
        ((m + k).choose m * m.factorial * k.factorial) := by ring
    _ = (m + k + r).factorial := by rw [hc0, mul_comm, hd0]
    _ = (m + r + k).factorial := by congr 1; omega
    _ = (m + r + k).choose (m + r) * (m + r).factorial * k.factorial := hc1.symm
    _ = _ := by rw [← hd1]; ring

/-- Exact source factorial/binomial coefficient for arbitrary word length. -/
theorem sourceCreationWord_binomial_coefficient (ε : ℝ) (m k r : ℕ) :
    sourceWickPowerCoefficient ε (m + k) r *
        Real.sqrt (((m + k).choose m : ℕ) : ℝ) =
      Real.sqrt (((m + r + k).choose (m + r) : ℕ) : ℝ) *
        sourceWickPowerCoefficient ε m r := by
  have hnat := creationWord_binomial_nat m k r
  have hr : ((m + k + r).descFactorial r : ℝ) * ((m + k).choose m : ℝ) =
      ((m + r + k).choose (m + r) : ℝ) * ((m + r).descFactorial r : ℝ) := by
    exact_mod_cast hnat
  unfold sourceWickPowerCoefficient
  calc
    _ = ε ^ ((r : ℝ) / 2) *
        Real.sqrt (((m + k + r).descFactorial r : ℝ) * ((m + k).choose m : ℝ)) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      ring
    _ = ε ^ ((r : ℝ) / 2) *
        Real.sqrt (((m + r + k).choose (m + r) : ℝ) * ((m + r).descFactorial r : ℝ)) := by
      rw [hr]
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private theorem creationWord_cast_pairing {a b : ℕ} (hab : a = b)
    (v : Lp ℂ 2 μ) (x : SymmetricSector μ a) :
    inner ℂ (pureSymmetricTensor μ b v) (symmetricSectorCast μ hab x) =
      inner ℂ (pureSymmetricTensor μ a v) x := by
  subst b
  rfl

/-- Actual independent-field creation word on an arbitrary COMPLETE input.
This is earned from the actual annihilation adjoint word and its pure action. -/
theorem sourceWickCreationWord_pure_left (ε : ℝ) (hε : 0 < ε)
    (n r : ℕ) (hs : Fin r → Lp ℂ 2 μ) (v : Lp ℂ 2 μ)
    (x : SymmetricSector μ n) :
    inner ℂ (pureSymmetricTensor μ (n + r) v)
      (sourceWickCreationWord μ ε n r hs x) =
      (sourceWickPowerCoefficient ε n r : ℂ) *
        ((∏ i, inner ℂ v (hs i)) * inner ℂ (pureSymmetricTensor μ n v) x) := by
  rw [sourceWickCreationWord, ContinuousLinearMap.adjoint_inner_right,
    sourceWickAnnihilationWord_pure μ ε hε]
  change inner ℂ
      (((sourceWickPowerCoefficient ε n r : ℂ) * ∏ i, inner ℂ (hs i) v) •
        (pureSymmetricTensor μ n v : ProductL2 μ (Fin n)))
      (x : ProductL2 μ (Fin n)) =
    (sourceWickPowerCoefficient ε n r : ℂ) *
      ((∏ i, inner ℂ v (hs i)) *
        inner ℂ (pureSymmetricTensor μ n v : ProductL2 μ (Fin n))
          (x : ProductL2 μ (Fin n)))
  rw [inner_smul_left (𝕜 := ℂ)]
  simp only [map_mul, map_prod, Complex.conj_ofReal, inner_conj_symm]
  ring

/-- Actual full source creation word acts solely on the first physical block,
with every independent word slot retained and no polynomial-model transport.
The actual complete spectator y is preserved; no environment basis is required. -/
theorem sourceWickCreationWord_binomial_tmul (ε : ℝ) (hε : 0 < ε)
    (m k r : ℕ) (hs : Fin r → Lp ℂ 2 μ)
    (x : SymmetricSector μ m) (y : SymmetricSector μ k) :
    symmetricSectorCast μ (show m + k + r = (m + r) + k by omega)
      (sourceWickCreationWord μ ε (m + k) r hs
        (binomialSymmetricSectorMultiplication μ m k
          ((x ⊗ₜ[ℂ] y : SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
            UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k)))) =
      binomialSymmetricSectorMultiplication μ (m + r) k
        (((sourceWickCreationWord μ ε m r hs x) ⊗ₜ[ℂ] y :
          SymmetricSector μ (m + r) ⊗[ℂ] SymmetricSector μ k) :
            UniformSpace.Completion (SymmetricSector μ (m + r) ⊗[ℂ] SymmetricSector μ k)) := by
  apply sub_eq_zero.mp
  apply wickSymmetricSector_eq_zero_of_inner_pure μ ((m + r) + k)
  intro v
  rw [inner_sub_left]
  apply sub_eq_zero.mpr
  have hc : (sourceWickPowerCoefficient ε (m + k) r : ℂ) *
      (Real.sqrt (((m + k).choose m : ℕ) : ℝ) : ℂ) =
      (Real.sqrt (((m + r + k).choose (m + r) : ℕ) : ℝ) : ℂ) *
        (sourceWickPowerCoefficient ε m r : ℂ) := by
    exact_mod_cast sourceCreationWord_binomial_coefficient ε m k r
  have hp := congrArg conj (show
    inner ℂ (pureSymmetricTensor μ ((m + r) + k) v)
      (symmetricSectorCast μ (show m + k + r = (m + r) + k by omega)
        (sourceWickCreationWord μ ε (m + k) r hs
          (binomialSymmetricSectorMultiplication μ m k
            ((x ⊗ₜ[ℂ] y : SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
              UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k))))) =
      inner ℂ (pureSymmetricTensor μ ((m + r) + k) v)
        (binomialSymmetricSectorMultiplication μ (m + r) k
          (((sourceWickCreationWord μ ε m r hs x) ⊗ₜ[ℂ] y :
            SymmetricSector μ (m + r) ⊗[ℂ] SymmetricSector μ k) :
              UniformSpace.Completion (SymmetricSector μ (m + r) ⊗[ℂ] SymmetricSector μ k))) from by
    rw [creationWord_cast_pairing, sourceWickCreationWord_pure_left μ ε hε,
      binomialSymmetricSectorMultiplication_pure_left,
      binomialSymmetricSectorMultiplication_pure_left,
      sourceWickCreationWord_pure_left μ ε hε]
    calc
      _ = ((sourceWickPowerCoefficient ε (m + k) r : ℂ) *
          (Real.sqrt (((m + k).choose m : ℕ) : ℝ) : ℂ)) *
        ((∏ i, inner ℂ v (hs i)) * inner ℂ (pureSymmetricTensor μ m v) x *
          inner ℂ (pureSymmetricTensor μ k v) y) := by ring
      _ = _ := by rw [hc]; ring)
  simpa only [inner_conj_symm] using hp

end LiebLiniger.FixedPeriod.Quantum
