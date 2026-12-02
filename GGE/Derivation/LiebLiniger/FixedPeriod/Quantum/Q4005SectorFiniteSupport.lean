import LiebLiniger.FixedPeriod.Quantum.Q4004ArbitraryMassSummability
import LiebLiniger.FixedPeriod.Quantum.TransferSectorSeries

/-! Actual finite-sector transfer binding for Q4-005. Number-preserving
coefficient maps are tied to the literal finite-particle source maps. Every
source contraction in either order is zero above the corresponding physical
particle count; no artificial truncation or operator-tail/epsilon bound.
SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private theorem transfer_lof_cast {a b : ℕ} (h : a = b) (v : SymmetricSector μ a) :
    DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) b (symmetricSectorCast μ h v) =
      DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) a v := by
  subst b
  rfl

/-- The source number-preserving endomorphism is the literal actual Wick map
on an included complete particle sector, with only the equality grade cast. -/
theorem sourceFiniteParticleWick_number_lof (epsilon : ℝ) {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (n : ℕ) (v : SymmetricSector μ n) :
    sourceFiniteParticleWick μ epsilon A (DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) n v) =
      DirectSum.lof ℂ ℕ (fun n : ℕ => ↥(SymmetricSector μ n)) n (wickNumberMap μ epsilon A n v) := by
  rw [sourceFiniteParticleWick_lof]
  exact (transfer_lof_cast μ (Nat.add_sub_cancel n r) (wickSectorMap μ epsilon A n v)).symm

/-- Fixed complete-sector block of the actual number-preserving Wick map. -/
theorem sourceWickSectorBlock_number (epsilon : ℝ) {r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) (n : ℕ) :
    sourceWickSectorBlock μ epsilon A n n = wickNumberMap μ epsilon A n := by
  simp only [sourceWickSectorBlock, dif_pos (Nat.add_sub_cancel n r), wickNumberMap]

/-- Actual source product with a number-preserving left factor, on the exact
output sector n+q-p. The general polynomial B keeps its unavailable branch. -/
theorem sourceWickProductSectorBlock_number_left (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n : ℕ) :
    sourceWickProductSectorBlock μ epsilon A B n (n + q - p) =
      (wickNumberMap μ epsilon A (n + q - p)).comp
        (sourceWickSectorBlock μ epsilon B n (n + q - p)) := by
  simp only [sourceWickProductSectorBlock, sourceWickSectorBlock_number]
  simp only [sourceWickSectorBlock, dif_pos rfl]
  rfl

/-- Same fixed-sector binding for the number-preserving right factor. The
actual DirectSum equality avoids changing the physical particle index. -/
theorem sourceWickProductSectorBlock_number_right (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n ell : ℕ) :
    sourceWickProductSectorBlock μ epsilon B A n ell =
      (sourceWickSectorBlock μ epsilon B n ell).comp (wickNumberMap μ epsilon A n) := by
  ext v
  rw [sourceWickProductSectorBlock_apply_component, sourceFiniteParticleWick_number_lof,
    ← sourceWickSectorBlock_apply_component]
  rfl

/-- Source blocks with unavailable annihilation count are actual zero. -/
theorem sourceWickSectorBlock_of_lt (epsilon : ℝ) {a b : ℕ}
    (K : SymmetricSector μ a →L[ℂ] SymmetricSector μ b) (n ell : ℕ) (hn : n < a) :
    sourceWickSectorBlock μ epsilon K n ell = 0 := by
  unfold sourceWickSectorBlock
  split_ifs with h
  · rw [wickSectorMap_of_lt μ epsilon K hn, ContinuousLinearMap.comp_zero]
  · rfl

/-- Source order A_r then B is zero once r exceeds the TRUE physical output
count. All j are retained: absent derivative slots are handled first. -/
theorem sourceTransferBefore_sectorBlock_of_gt_output (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (j n ell : ℕ)
    (hr : n + q - p < r) :
    sourceWickSectorBlock μ epsilon (sourceDerivativeContractionKernel μ A B j) n ell = 0 := by
  by_cases hj : j ≤ min r q
  · exact sourceWickSectorBlock_of_lt μ epsilon _ n ell (by omega)
  · rw [sourceDerivativeContractionKernel_unavailable μ A B j hj, sourceWickSectorBlock_zero]

/-- Reverse source order B then A_r is zero once r exceeds the actual input
count, with no r-dependent output shift or imposed cutoff. -/
theorem sourceTransferAfter_sectorBlock_of_gt_input (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (j n ell : ℕ) (hr : n < r) :
    sourceWickSectorBlock μ epsilon (sourceDerivativeContractionKernel μ B A j) n ell = 0 := by
  by_cases hj : j ≤ min p r
  · exact sourceWickSectorBlock_of_lt μ epsilon _ n ell (by omega)
  · rw [sourceDerivativeContractionKernel_unavailable μ B A j hj, sourceWickSectorBlock_zero]

/-- The ACTUAL canonical Poisson block has finite support in transfer degree
at every fixed input/output particle pair. -/
theorem sourceTransferPoissonSector_of_gt_counts (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n : ℕ)
    (hr : max n (n + q - p) < r) :
    sourceWickSectorBlock μ epsilon (q4001FirstPoissonKernel μ A B) n (n + q - p) = 0 := by
  rw [q4001FirstPoissonKernel_sectorBlock,
    sourceTransferBefore_sectorBlock_of_gt_output μ epsilon A B 1 n (n + q - p) (by omega),
    sourceTransferAfter_sectorBlock_of_gt_input μ epsilon A B 1 n (n + q - p) (by omega)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, sub_self, smul_zero]

/-- Both actual number-preserving source products, hence their true divided
error, vanish above the fixed physical particle counts. -/
theorem sourceCoefficientDividedCommutatorSector_of_gt_counts (epsilon : ℝ) {p q r : ℕ}
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r)
    (B : SymmetricSector μ p →L[ℂ] SymmetricSector μ q) (n : ℕ)
    (hr : max n (n + q - p) < r) :
    sourceCoefficientDividedCommutatorSector μ epsilon A B n (n + q - p) = 0 := by
  unfold sourceCoefficientDividedCommutatorSector
  rw [sourceWickProductSectorBlock_number_left, sourceWickProductSectorBlock_number_right,
    wickNumberMap_of_lt μ epsilon A (by omega), wickNumberMap_of_lt μ epsilon A (by omega),
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    sourceTransferPoissonSector_of_gt_counts μ epsilon A B n hr]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, sub_self, smul_zero, sub_zero]

variable (L : ℝ) [Fact (0 < L)]

/-- The genuine separately defined vacuum scalar contributes zero to the
sector commutator, without identifying it with the literal A_(zeta,0). -/
theorem transferVacuum_sector_commutator (epsilon : ℝ) (zeta : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (n : ℕ) :
    (transferSectorCoefficient L epsilon zeta (n + q - p) 0).comp
        (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon B n (n + q - p)) -
      (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon B n (n + q - p)).comp
        (transferSectorCoefficient L epsilon zeta n 0) = 0 := by
  ext v
  simp only [transferSectorCoefficient_zero, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul, sub_self, ContinuousLinearMap.zero_apply]
  exact Filter.Eventually.of_forall (fun _ => rfl)

/-- Literal finite transfer sum padded only by ACTUAL zero sectors. -/
theorem quantumTransferSector_eq_sum_to_bound (epsilon : ℝ) (zeta : ℂ) (n R : ℕ)
    (hR : n + 1 ≤ R) :
    quantumTransferSector L epsilon zeta n =
      ∑ r ∈ Finset.range R, transferSectorCoefficient L epsilon zeta n r := by
  unfold quantumTransferSector
  apply Finset.sum_subset (Finset.range_mono hR)
  intro r hr hnot
  apply transferSectorCoefficient_of_lt L epsilon zeta
  simp only [Finset.mem_range, not_lt] at hnot
  omega
end LiebLiniger.FixedPeriod.Quantum
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The literal degree-zero transfer kernel also has zero commutator. This
is earned from the actual compact product formula and absent contraction
slots; no identification with the separate vacuum coefficient is supplied. -/
theorem transferCoefficientZero_sector_commutator (zeta : ℂ) (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (p q n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B) :
    sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L zeta 0) B n (n + q - p) -
      sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon
        B (transferCoefficientOperator L zeta 0) n (n + q - p) = 0 := by
  have hp : sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta 0) B) n (n + q - p) = 0 := by
    rw [q4001FirstPoissonKernel_sectorBlock,
      sourceDerivativeContractionKernel_unavailable _ (transferCoefficientOperator L zeta 0) B 1 (by omega),
      sourceDerivativeContractionKernel_unavailable _ B (transferCoefficientOperator L zeta 0) 1 (by omega),
      sourceWickSectorBlock_zero, sourceWickSectorBlock_zero]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.zero_apply, sub_self, smul_zero]
  have hh : sourceCoefficientHigherSectorRemainder (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta 0) B n (n + q - p) = 0 := by
    unfold sourceCoefficientHigherSectorRemainder
    apply Finset.sum_eq_zero
    intro j hj
    have hj2 := ((mem_sourceHigherContractionOrders p q j).mp hj).1
    rw [sourceDerivativeContractionKernel_unavailable _ (transferCoefficientOperator L zeta 0) B j (by omega),
      sourceDerivativeContractionKernel_unavailable _ B (transferCoefficientOperator L zeta 0) j (by omega),
      sourceWickSectorBlock_zero, sourceWickSectorBlock_zero]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.zero_apply, sub_self, smul_zero]
  have h := compactCoefficient_dividedCommutatorSector_eq_higher L epsilon hepsilon p q 0 n
    (n + q - p) (transferCoefficientOperator L zeta 0) B
    (transferCoefficientOperator_isCompact L zeta 0) hB
  apply ContinuousLinearMap.ext
  intro v
  have hhpoint : sourceCoefficientHigherSectorRemainder (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta 0) B n (n + q - p) v = 0 := by
    rw [hh]
    rfl
  have hppoint : sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L zeta 0) B) n (n + q - p) v = 0 := by
    rw [hp]
    rfl
  have hpoint := (congrArg (fun T : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (n + q - p) => T v) h).trans hhpoint
  change ((Complex.I * (epsilon : ℂ))⁻¹) •
      (sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon
          (transferCoefficientOperator L zeta 0) B n (n + q - p) v -
        sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon
          B (transferCoefficientOperator L zeta 0) n (n + q - p) v) -
      sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L zeta 0) B) n (n + q - p) v = 0 at hpoint
  rw [hppoint, sub_zero] at hpoint
  have he : (epsilon : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hepsilon
  have hzero := (smul_eq_zero.mp hpoint).resolve_left (inv_ne_zero (mul_ne_zero Complex.I_ne_zero he))
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply] using hzero
end LiebLiniger.FixedPeriod.Quantum

end
