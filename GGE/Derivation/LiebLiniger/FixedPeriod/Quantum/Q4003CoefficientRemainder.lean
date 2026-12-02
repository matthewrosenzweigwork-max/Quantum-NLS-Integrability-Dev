import LiebLiniger.FixedPeriod.Quantum.Q2027CompactProduct
import LiebLiniger.FixedPeriod.Quantum.Q4001PoissonCharacterization
import Mathlib.Order.Interval.Finset.Nat

/-! The ACTUAL one-coefficient divided commutator remainder. Its finite higher
contraction sum is EARNED from actual compact Wick products, zeroth operator
cancellation and actual first Poisson quantization. The algebraic direct sum is
used only as an operator domain; the normed remainder below is the literal
bounded fixed-particle-sector component. No remainder identity/bound premise.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

local instance q4003FiniteParticleAddCommGroup : AddCommGroup (SourceFiniteParticleSpace μ) := by
  unfold SourceFiniteParticleSpace DirectSum
  infer_instance

/-- The padded common finite order set with zero and one removed. Its possible
extra top order d+1 is proved identically zero below; no source contraction is
added, and both actual product orders use the same finite index set. -/
def sourceHigherContractionOrders (p q : ℕ) : Finset ℕ :=
  ((Finset.range (max p q + 2)).erase 0).erase 1

theorem mem_sourceHigherContractionOrders (p q j : ℕ) :
    j ∈ sourceHigherContractionOrders p q ↔ 2 ≤ j ∧ j ≤ max p q + 1 := by
  simp only [sourceHigherContractionOrders, Finset.mem_erase, Finset.mem_range]
  omega

/-- Difference of the SAME actual source Wick contractions in the two physical
operator orders. All original-degree guards and absent sectors are retained. -/
def sourceCoefficientContractionDifference (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (j : ℕ) :
    Module.End ℂ (SourceFiniteParticleSpace μ) :=
  sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ A B j) -
    sourceFiniteParticleWick μ epsilon (sourceDerivativeContractionKernel μ B A j)

/-- Actual divided commutator minus actual quantization of the independently
identified canonical Poisson kernel. This is an operator expression, not a
record carrying a commutator theorem or a supplied remainder estimate. -/
def sourceCoefficientDividedCommutatorError (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) :
    Module.End ℂ (SourceFiniteParticleSpace μ) :=
  (Complex.I * (epsilon : ℂ))⁻¹ •
    (sourceFiniteParticleWick μ epsilon A * sourceFiniteParticleWick μ epsilon B -
      sourceFiniteParticleWick μ epsilon B * sourceFiniteParticleWick μ epsilon A) -
    sourceFiniteParticleWick μ epsilon (q4001FirstPoissonKernel μ A B)

/-- Explicit higher-contraction operator sum, with the exact scalar factor
-i epsilon^(j-1)/j!, retaining every actual kernel from both source orders. -/
def sourceCoefficientHigherRemainder (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) :
    Module.End ℂ (SourceFiniteParticleSpace μ) :=
  ∑ j ∈ sourceHigherContractionOrders p q,
    ((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) •
      sourceCoefficientContractionDifference μ epsilon A B j

/-- Source orders above d=max(p,q) are genuinely zero in BOTH product orders. -/
theorem sourceCoefficientContractionDifference_of_degree_lt (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (j : ℕ) (hj : max p q < j) :
    sourceCoefficientContractionDifference μ epsilon A B j = 0 := by
  have hp := Nat.le_max_left p q
  have hq := Nat.le_max_right p q
  simp only [sourceCoefficientContractionDifference,
    sourceDerivativeContractionKernel_unavailable μ A B j (by omega),
    sourceDerivativeContractionKernel_unavailable μ B A j (by omega),
    sourceFiniteParticleWick_zero_kernel, sub_self]

/-- The padded higher sum is EXACTLY the source order range 2<=j<=d, because
its only extra possible order is actual zero; no cutoff was changed. -/
theorem sourceCoefficientHigherRemainder_eq_source_range (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) :
    sourceCoefficientHigherRemainder μ epsilon A B =
      ∑ j ∈ Finset.Icc 2 (max p q),
        ((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) •
          sourceCoefficientContractionDifference μ epsilon A B j := by
  unfold sourceCoefficientHigherRemainder
  symm
  apply Finset.sum_subset
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    exact (mem_sourceHigherContractionOrders p q j).mpr ⟨hj'.1, by omega⟩
  · intro j hj hnot
    have hj' := (mem_sourceHigherContractionOrders p q j).mp hj
    have hgt : max p q < j := by
      by_contra h
      exact hnot (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
    rw [sourceCoefficientContractionDifference_of_degree_lt μ epsilon A B j hgt, smul_zero]

private theorem inverse_iepsilon_mul_epsilon (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    (Complex.I * (epsilon : ℂ))⁻¹ * (epsilon : ℂ) = -Complex.I := by
  have he : (epsilon : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hepsilon
  have hden : Complex.I * (epsilon : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero he
  apply mul_left_cancel₀ hden
  calc
    _ = (epsilon : ℂ) := by rw [← mul_assoc, mul_inv_cancel₀ hden, one_mul]
    _ = -(Complex.I * Complex.I) * (epsilon : ℂ) := by rw [Complex.I_mul_I]; ring
    _ = (Complex.I * (epsilon : ℂ)) * (-Complex.I) := by ring

private theorem finite_sum_subtract_low {M : Type*} [AddCommGroup M] [Module ℂ M]
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (p q : ℕ) (F : ℕ → M) (hzero : F 0 = 0) :
    (Complex.I * (epsilon : ℂ))⁻¹ •
        (∑ j ∈ Finset.range (max p q + 2), ((epsilon : ℂ) ^ j / (j.factorial : ℂ)) • F j) -
      (-Complex.I) • F 1 =
    ∑ j ∈ sourceHigherContractionOrders p q,
      ((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) • F j := by
  let S := Finset.range (max p q + 2)
  let c : ℕ → ℂ := fun j => (epsilon : ℂ) ^ j / (j.factorial : ℂ)
  have h0 : 0 ∈ S := by simp only [S, Finset.mem_range]; omega
  have h1 : 1 ∈ S.erase 0 := by simp only [S, Finset.mem_erase, Finset.mem_range]; omega
  have hsplit : (∑ j ∈ S, c j • F j) =
      (epsilon : ℂ) • F 1 + ∑ j ∈ (S.erase 0).erase 1, c j • F j := by
    rw [← Finset.add_sum_erase S (fun j => c j • F j) h0,
      ← Finset.add_sum_erase (S.erase 0) (fun j => c j • F j) h1]
    simp only [hzero, smul_zero, zero_add, c, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  change (Complex.I * (epsilon : ℂ))⁻¹ • (∑ j ∈ S, c j • F j) - (-Complex.I) • F 1 = _
  rw [hsplit, smul_add, smul_smul, inverse_iepsilon_mul_epsilon epsilon hepsilon]
  calc
    _ = (Complex.I * (epsilon : ℂ))⁻¹ •
        (∑ j ∈ (S.erase 0).erase 1, c j • F j) := by abel
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj2 : 2 ≤ j := ((mem_sourceHigherContractionOrders p q j).mp hj).1
      have hpow : (epsilon : ℂ) ^ j = (epsilon : ℂ) * (epsilon : ℂ) ^ (j - 1) := by
        have heq : j - 1 + 1 = j := by omega
        calc
          _ = (epsilon : ℂ) ^ (j - 1 + 1) := by rw [heq]
          _ = _ := by rw [pow_succ]; ring
      rw [smul_smul]
      apply congrArg (fun z : ℂ => z • F j)
      change (Complex.I * (epsilon : ℂ))⁻¹ * ((epsilon : ℂ) ^ j / (j.factorial : ℂ)) = _
      calc
        _ = ((Complex.I * (epsilon : ℂ))⁻¹ * (epsilon : ℂ)) *
            ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ)) := by rw [hpow]; ring
        _ = _ := by rw [inverse_iepsilon_mul_epsilon epsilon hepsilon]

/-- Actual bounded source sector expression of the one-coefficient error. -/
def sourceCoefficientDividedCommutatorSector (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n ell : ℕ) :
    SymmetricSector μ n →L[ℂ] SymmetricSector μ ell :=
  (Complex.I * (epsilon : ℂ))⁻¹ •
    (sourceWickProductSectorBlock μ epsilon A B n ell -
      sourceWickProductSectorBlock μ epsilon B A n ell) -
    sourceWickSectorBlock μ epsilon (q4001FirstPoissonKernel μ A B) n ell

/-- Actual finite higher-contraction sum as bounded n-to-ell physical maps. -/
def sourceCoefficientHigherSectorRemainder (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n ell : ℕ) :
    SymmetricSector μ n →L[ℂ] SymmetricSector μ ell :=
  ∑ j ∈ sourceHigherContractionOrders p q,
    ((-Complex.I) * ((epsilon : ℂ) ^ (j - 1) / (j.factorial : ℂ))) •
      (sourceWickSectorBlock μ epsilon (sourceDerivativeContractionKernel μ A B j) n ell -
        sourceWickSectorBlock μ epsilon (sourceDerivativeContractionKernel μ B A j) n ell)

private theorem dividedSector_apply_component (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n ell : ℕ) (v : SymmetricSector μ n) :
    sourceCoefficientDividedCommutatorSector μ epsilon A B n ell v =
      DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) ell
        (sourceCoefficientDividedCommutatorError μ epsilon A B
          (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) n v)) := by
  simp only [sourceCoefficientDividedCommutatorSector, sourceCoefficientDividedCommutatorError,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, map_smul, map_sub,
    sourceWickProductSectorBlock_apply_component, sourceWickSectorBlock_apply_component]

private theorem higherSector_apply_component (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n ell : ℕ) (v : SymmetricSector μ n) :
    sourceCoefficientHigherSectorRemainder μ epsilon A B n ell v =
      DirectSum.component ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) ell
        (sourceCoefficientHigherRemainder μ epsilon A B
          (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) n v)) := by
  simp only [sourceCoefficientHigherSectorRemainder, sourceCoefficientHigherRemainder,
    sourceCoefficientContractionDifference, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    map_sum, map_smul, map_sub, sourceWickSectorBlock_apply_component]

variable (L : ℝ) [Fact (0 < L)]

private theorem compact_product_pad (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (p q r s M : ℕ) (hM : min p s ≤ M)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon A *
        sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon B =
      ∑ j ∈ Finset.range (M + 2), ((epsilon : ℂ) ^ j / (j.factorial : ℂ)) •
        sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j) := by
  rw [physicalCompactKernel_wick_product L epsilon hepsilon p q r s A B hA hB]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hnot
  have hunavailable : ¬ j ≤ min p s := by
    intro h
    exact hnot (Finset.mem_range.mpr (by omega))
  rw [sourceDerivativeContractionKernel_unavailable _ A B j hunavailable,
    sourceFiniteParticleWick_zero_kernel, smul_zero]

/-- ACTUAL divided coefficient commutator error equals the finite higher-source-
contraction sum. Zeroth actual operators cancel and first actual operators are
the canonical Poisson quantization. No remainder identity is a premise. -/
theorem compactCoefficient_dividedCommutator_eq_higher (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (p q r : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    sourceCoefficientDividedCommutatorError (volume : Measure (AddCircle L)) epsilon A B =
      sourceCoefficientHigherRemainder (volume : Measure (AddCircle L)) epsilon A B := by
  have hab := compact_product_pad L epsilon hepsilon r r p q (max p q)
    ((Nat.min_le_right r q).trans (Nat.le_max_right p q)) A B hA hB
  have hba := compact_product_pad L epsilon hepsilon p q r r (max p q)
    ((Nat.min_le_left p r).trans (Nat.le_max_left p q)) B A hB hA
  have hzero : sourceCoefficientContractionDifference (volume : Measure (AddCircle L)) epsilon A B 0 = 0 :=
    sourceFiniteParticleWick_zeroth_commutator_zero _ epsilon A B
  have hfirst : sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L)) A B) =
    (-Complex.I) • sourceCoefficientContractionDifference
      (volume : Measure (AddCircle L)) epsilon A B 1 := by
    have h := q4001_first_contraction_wick_identity (volume : Measure (AddCircle L))
      epsilon hepsilon A B
    rw [smul_sub, smul_smul, smul_smul, inverse_iepsilon_mul_epsilon epsilon hepsilon] at h
    simpa only [sourceCoefficientContractionDifference, smul_sub] using h.symm
  have hcomm :
      sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon A *
          sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon B -
        sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon B *
          sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon A =
        ∑ j ∈ Finset.range (max p q + 2), ((epsilon : ℂ) ^ j / (j.factorial : ℂ)) •
          sourceCoefficientContractionDifference (volume : Measure (AddCircle L)) epsilon A B j := by
    rw [hab, hba, ← Finset.sum_sub_distrib]
    simp only [sourceCoefficientContractionDifference, smul_sub]
  unfold sourceCoefficientDividedCommutatorError sourceCoefficientHigherRemainder
  rw [hcomm, hfirst]
  exact finite_sum_subtract_low epsilon hepsilon p q
    (sourceCoefficientContractionDifference (volume : Measure (AddCircle L)) epsilon A B) hzero

/-- SAME actual identity as an equality of bounded maps on any fixed complete
input/output sector. The source shift n+q-p is obtained by taking ell=n+q-p;
no r-dependent output shift or direct-sum topology is introduced. -/
theorem compactCoefficient_dividedCommutatorSector_eq_higher (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (p q r n ell : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon A B n ell =
      sourceCoefficientHigherSectorRemainder (volume : Measure (AddCircle L)) epsilon A B n ell := by
  apply ContinuousLinearMap.ext
  intro v
  rw [dividedSector_apply_component, higherSector_apply_component,
    compactCoefficient_dividedCommutator_eq_higher L epsilon hepsilon p q r A B hA hB]
end LiebLiniger.FixedPeriod.Quantum

end
