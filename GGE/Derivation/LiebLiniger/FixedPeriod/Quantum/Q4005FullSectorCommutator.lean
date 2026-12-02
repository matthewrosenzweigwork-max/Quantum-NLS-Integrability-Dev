import LiebLiniger.FixedPeriod.Quantum.Q4005SectorFiniteSupport

/-! Direct Q4-005 quantum assembly. The operator on each side is the SAME
actual finite quantumTransferSector, including its separate vacuum scalar.
The Poisson Wick series is the absolutely summable sequence of actual
canonical bracket kernels. No Ward/stationarity or tail-divided-by-epsilon
hypothesis is supplied. SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- Actual divided commutator between the specified complete particle sectors. -/
def quantumTransferDividedCommutatorSector (epsilon : ℝ) (zeta : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (n : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (n + q - p) :=
  (Complex.I * (epsilon : ℂ))⁻¹ •
    ((quantumTransferSector L epsilon zeta (n + q - p)).comp
        (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon B n (n + q - p)) -
      (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon B n (n + q - p)).comp
        (quantumTransferSector L epsilon zeta n))

/-- Genuine canonical Poisson bracket Wick series; absolute summability is
proved upstream from the actual original factorial majorant. -/
def transferPoissonWickSectorSeries (epsilon : ℝ) (zeta : ℂ) {p q : ℕ}
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (n : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (n + q - p) :=
  ∑' r : ℕ, sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
    (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
      (transferCoefficientOperator L zeta r) B) n (n + q - p)

/-- Fixed source constant; the actual summable factorial series is taken only
after its summability theorem, and no epsilon/particle parameter occurs. -/
def transferCommutatorSectorConstant (zeta : ℂ) (M0 : ℝ) (p q : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) : ℝ :=
  if 0 ≤ M0 then ∑' r : ℕ, transferCommutatorMajorant L zeta M0 p q B r else 0

private theorem full_sector_commutator_eq_sum (zeta : ℂ) (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (p q n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B) :
    (quantumTransferSector L epsilon zeta (n + q - p)).comp
        (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon B n (n + q - p)) -
      (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon B n (n + q - p)).comp
        (quantumTransferSector L epsilon zeta n) =
    ∑ r ∈ Finset.range (max n (n + q - p) + 1),
      (sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon
          (transferCoefficientOperator L zeta r) B n (n + q - p) -
        sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon
          B (transferCoefficientOperator L zeta r) n (n + q - p)) := by
  have hterm (r : ℕ) :
      (transferSectorCoefficient L epsilon zeta (n + q - p) r).comp
          (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon B n (n + q - p)) -
        (sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon B n (n + q - p)).comp
          (transferSectorCoefficient L epsilon zeta n r) =
      (sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon
          (transferCoefficientOperator L zeta r) B n (n + q - p) -
        sourceWickProductSectorBlock (volume : Measure (AddCircle L)) epsilon
          B (transferCoefficientOperator L zeta r) n (n + q - p)) := by
    by_cases hr : r = 0
    · subst r
      rw [transferVacuum_sector_commutator,
        transferCoefficientZero_sector_commutator L zeta epsilon hepsilon p q n B hB]
    · rw [transferSectorCoefficient_pos L epsilon zeta (n + q - p) hr,
        transferSectorCoefficient_pos L epsilon zeta n hr,
        sourceWickProductSectorBlock_number_left, sourceWickProductSectorBlock_number_right]
  rw [quantumTransferSector_eq_sum_to_bound L epsilon zeta (n + q - p)
      (max n (n + q - p) + 1) (by omega),
    quantumTransferSector_eq_sum_to_bound L epsilon zeta n
      (max n (n + q - p) + 1) (by omega)]
  have hsum := Finset.sum_congr (s₁ := Finset.range (max n (n + q - p) + 1)) rfl
    (fun r hr => hterm r)
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun T : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (n + q - p) => T v) hsum
  simpa only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, map_sum, Finset.sum_sub_distrib] using hv

/-- Actual first-contraction operator series is finite at every fixed sector,
with only source-unavailable terms omitted. Absolute summability was proved
independently, uniformly as those sectors vary. -/
theorem transferPoissonWickSectorSeries_eq_finite (epsilon : ℝ) (zeta : ℂ)
    (p q n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    transferPoissonWickSectorSeries L epsilon zeta B n =
      ∑ r ∈ Finset.range (max n (n + q - p) + 1),
        sourceWickSectorBlock (volume : Measure (AddCircle L)) epsilon
          (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L zeta r) B) n (n + q - p) := by
  unfold transferPoissonWickSectorSeries
  apply tsum_eq_sum
  intro r hr
  apply sourceTransferPoissonSector_of_gt_counts
  simp only [Finset.mem_range, not_lt] at hr
  omega

/-- The actual full finite transfer commutator error equals the sum of the
ACTUAL coefficient errors. Separate scalar vacuum and literal A0 have EACH
been proved to commute; they are never silently identified. -/
theorem quantumTransferDividedCommutator_sub_poisson_eq_tsum (zeta : ℂ) (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (p q n : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B) :
    quantumTransferDividedCommutatorSector L epsilon zeta B n -
        transferPoissonWickSectorSeries L epsilon zeta B n =
      ∑' r : ℕ, sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
        (transferCoefficientOperator L zeta r) B n (n + q - p) := by
  have ht : (∑' r : ℕ, sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta r) B n (n + q - p)) =
      ∑ r ∈ Finset.range (max n (n + q - p) + 1),
        sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
          (transferCoefficientOperator L zeta r) B n (n + q - p) := by
    apply tsum_eq_sum
    intro r hr
    apply sourceCoefficientDividedCommutatorSector_of_gt_counts
    simp only [Finset.mem_range, not_lt] at hr
    omega
  rw [ht, quantumTransferDividedCommutatorSector,
    full_sector_commutator_eq_sum L zeta epsilon hepsilon p q n B hB,
    transferPoissonWickSectorSeries_eq_finite]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, sourceCoefficientDividedCommutatorSector,
    Finset.smul_sum, Finset.sum_sub_distrib]

/-- Norm of an absolutely summable series in a fixed complete carrier.
Isolating this generic step avoids elaborating dependent sector operators
inside the infinite-sum norm inequality. -/
private theorem q4005_norm_tsum_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → E) (hf : Summable (fun r => ‖f r‖)) :
    ‖∑' r, f r‖ ≤ ∑' r, ‖f r‖ := norm_tsum_le_tsum_norm hf

/-- WHOLE homogeneous Q4-005 for an actual compact kernel. Its source finite
coordinate realization is the following endpoint. Uniformity is in epsilon,n;
no error bound for the transfer tail is divided by epsilon. -/
theorem quantumTransfer_commutator_norm_le (zeta : ℂ) (M0 : ℝ)
    (p q : ℕ)
    (B : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hB : IsCompactOperator B)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (hepsilon_one : epsilon ≤ 1)
    (n : ℕ) (hmass : epsilon * (n : ℝ) ≤ M0) :
    ‖quantumTransferDividedCommutatorSector L epsilon zeta B n -
        transferPoissonWickSectorSeries L epsilon zeta B n‖ ≤
      transferCommutatorSectorConstant L zeta M0 p q B * epsilon := by
  have hM0 : 0 ≤ M0 := (mul_nonneg hepsilon.le (Nat.cast_nonneg n)).trans hmass
  have hm := summable_transferCommutatorMajorant L zeta M0 hM0 p q B
  let F : ℕ → (SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (n + q - p)) := fun r =>
    sourceCoefficientDividedCommutatorSector (volume : Measure (AddCircle L)) epsilon
      (transferCoefficientOperator L zeta r) B n (n + q - p)
  have herr : Summable (fun r : ℕ => ‖F r‖) :=
    Summable.of_nonneg_of_le (fun r => ContinuousLinearMap.opNorm_nonneg (F r))
      (fun r => transferDividedCommutatorSector_norm_le_epsilon_majorant L zeta epsilon M0
        hepsilon hepsilon_one p q r n B hB hmass) (hm.mul_left epsilon)
  have hnorm : ‖∑' r, F r‖ ≤ ∑' r, ‖F r‖ := q4005_norm_tsum_le F herr
  have htotal : (∑' r, ‖F r‖) ≤ epsilon *
      (∑' r : ℕ, transferCommutatorMajorant L zeta M0 p q B r) :=
    (transferPoisson_remainder_absolutely_summable L zeta epsilon M0 hepsilon hepsilon_one
      p q n B hB hmass).2.2
  have heq : quantumTransferDividedCommutatorSector L epsilon zeta B n -
      transferPoissonWickSectorSeries L epsilon zeta B n = ∑' r, F r :=
    quantumTransferDividedCommutator_sub_poisson_eq_tsum L zeta epsilon hepsilon p q n B hB
  calc
    _ = ‖∑' r, F r‖ := congrArg (fun T : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (n + q - p) => ‖T‖) heq
    _ ≤ epsilon * (∑' r : ℕ, transferCommutatorMajorant L zeta M0 p q B r) := hnorm.trans htotal
    _ = _ := by simp only [transferCommutatorSectorConstant, if_pos hM0]; ring

/-- Source finite-mode homogeneous polynomial endpoint with internally earned
compactness. The constant is fixed before epsilon,n, including vacuum/zero
modes/degrees and the genuine output sector n+q-p. -/
theorem finiteModeQuantumTransfer_commutator_bound (zeta : ℂ) (M0 : ℝ)
    {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (he : Orthonormal ℂ e)
    (p q : ℕ)
    (B0 : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    let B := ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e q).starProjection.comp B0).comp
      (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e p).starProjection
    ∃ C : ℝ, 0 ≤ C ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 → ∀ n : ℕ,
      epsilon * (n : ℝ) ≤ M0 →
      ‖quantumTransferDividedCommutatorSector L epsilon zeta B n -
        transferPoissonWickSectorSeries L epsilon zeta B n‖ ≤ C * epsilon := by
  dsimp only
  let B := ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e q).starProjection.comp B0).comp
    (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e p).starProjection
  refine ⟨transferCommutatorSectorConstant L zeta M0 p q B, ?_, ?_⟩
  · by_cases hM0 : 0 ≤ M0
    · simpa only [transferCommutatorSectorConstant, if_pos hM0] using
        tsum_nonneg (transferCommutatorMajorant_nonneg L zeta M0 hM0 p q B)
    · simp only [transferCommutatorSectorConstant, if_neg hM0, le_refl]
  · intro epsilon hepsilon hepsilon_one n hmass
    exact quantumTransfer_commutator_norm_le L zeta M0 p q B
      (finiteModeKernelCompression_isCompact _ e he p q B0) epsilon hepsilon hepsilon_one n hmass

/-- Finite source polynomial: its specified shift norm is the SUM of the
individual homogeneous sector norms, exactly as stipulated by the manuscript.
Each B_i is the genuine finite-mode compression of an arbitrary kernel. -/
theorem finitePolynomialQuantumTransfer_commutator_bound (zeta : ℂ)
    (M0 : ℝ) {d k : ℕ}
    (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L))) (he : Orthonormal ℂ e)
    (p q : Fin k → ℕ)
    (B0 : ∀ i : Fin k, SymmetricSector (volume : Measure (AddCircle L)) (p i) →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) (q i)) :
    let B := fun i => ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e (q i)).starProjection.comp
      (B0 i)).comp (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e (p i)).starProjection
    ∃ C : ℝ, 0 ≤ C ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 → ∀ n : ℕ,
      epsilon * (n : ℝ) ≤ M0 →
      (∑ i : Fin k, ‖quantumTransferDividedCommutatorSector L epsilon zeta (B i) n -
        transferPoissonWickSectorSeries L epsilon zeta (B i) n‖) ≤ C * epsilon := by
  dsimp only
  let B := fun i => ((finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e (q i)).starProjection.comp
    (B0 i)).comp (finiteModeSymmetricSpace (volume : Measure (AddCircle L)) e (p i)).starProjection
  refine ⟨∑ i : Fin k, transferCommutatorSectorConstant L zeta M0 (p i) (q i) (B i), ?_, ?_⟩
  · by_cases hM0 : 0 ≤ M0
    · apply Finset.sum_nonneg
      intro i hi
      simpa only [transferCommutatorSectorConstant, if_pos hM0] using
        tsum_nonneg (transferCommutatorMajorant_nonneg L zeta M0 hM0 (p i) (q i) (B i))
    · simp only [transferCommutatorSectorConstant, if_neg hM0, Finset.sum_const_zero, le_refl]
  · intro epsilon hepsilon hepsilon_one n hmass
    calc
      _ ≤ ∑ i : Fin k, transferCommutatorSectorConstant L zeta M0 (p i) (q i) (B i) * epsilon :=
        Finset.sum_le_sum (fun i hi => quantumTransfer_commutator_norm_le L zeta M0
          (p i) (q i) (B i) (finiteModeKernelCompression_isCompact _ e he (p i) (q i) (B0 i))
          epsilon hepsilon hepsilon_one n hmass)
      _ = _ := (Finset.sum_mul ..).symm
end LiebLiniger.FixedPeriod.Quantum

end
