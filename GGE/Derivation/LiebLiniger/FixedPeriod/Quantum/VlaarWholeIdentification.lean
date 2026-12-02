import LiebLiniger.FixedPeriod.Quantum.VlaarWickOrderIdentification
import LiebLiniger.FixedPeriod.Quantum.VlaarFreeTerm
import LiebLiniger.FixedPeriod.Quantum.TransferADSplit

/-! Q1-016: actual external finite-interval operator versus SAME Wick transfer.
The external operator was constructed from Vlaar's full tuple replacement
operators and restricted to symmetric wavefunctions before this comparison.
The proof consumes earned elementary-order identities, including free r=0,
and the actual unnormalized circle/centered-interval isometry. No occupation,
eigenvector, transfer comparison, or abstract operator realization premise.

UNCOMPILED SOURCE CANDIDATE. Neither this nor its uncompiled provider cone is
a kernel-checked Q1-016 completion; all distinct source and runtime gates remain.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

private theorem wickNumberMap_sectorCast {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
    (γ : ℝ) {m n r : ℕ} (h : m = n)
    (A : SymmetricSector μ r →L[ℂ] SymmetricSector μ r) :
    isometricConjugateOperator (symmetricSectorCast μ h) (wickNumberMap μ γ A n) =
      wickNumberMap μ γ A m := by
  subst n
  apply ContinuousLinearMap.ext
  intro u
  rfl

private theorem vlaarPlusSymmetricOrder_zero {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    vlaarPlusSymmetricOrder hL γ ζ 0 n =
      Complex.exp (Complex.I * ζ * ((-L / 2 : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change ((γ : ℂ) ^ 0) •
    (vlaarSymmetricTupleOperator (transferIntervalMeasure L) 0 n
      (vlaarPlusKernel L ζ 0) (memLp_vlaarPlusKernel hL ζ 0) u :
        ProductL2 (transferIntervalMeasure L) (Fin (0 + n))) = _
  rw [pow_zero, one_smul, vlaarSymmetricTupleOperator_coe]
  have he (e : Fin 0 ↪ Fin (0 + n)) := vlaarPlusSelectedOperator_zero hL ζ n e
    (u : ProductL2 (transferIntervalMeasure L) (Fin (0 + n)))
  change (∑ e : Fin 0 ↪ Fin (0 + n), vlaarPlusSelectedOperator hL ζ 0 n e u) = _
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  rfl

private theorem vlaarMinusSymmetricOrder_zero {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    vlaarMinusSymmetricOrder hL γ ζ 0 n =
      Complex.exp (Complex.I * ζ * ((L / 2 : ℝ) : ℂ)) • ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change ((γ : ℂ) ^ 0) •
    (vlaarSymmetricTupleOperator (transferIntervalMeasure L) 0 n
      (vlaarMinusKernel L ζ 0) (memLp_vlaarMinusKernel hL ζ 0) u :
        ProductL2 (transferIntervalMeasure L) (Fin (0 + n))) = _
  rw [pow_zero, one_smul, vlaarSymmetricTupleOperator_coe]
  have he (e : Fin 0 ↪ Fin (0 + n)) := vlaarMinusSelectedOperator_zero hL ζ n e
    (u : ProductL2 (transferIntervalMeasure L) (Fin (0 + n)))
  change (∑ e : Fin 0 ↪ Fin (0 + n), vlaarMinusSelectedOperator hL ζ 0 n e u) = _
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  rfl

private theorem intervalWickA_zero {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    wickNumberMap (transferIntervalMeasure L) γ
      (transferCoefficientIntervalAOperator hL ζ 0) n =
      transferPhaseA L ζ 0 • ContinuousLinearMap.id ℂ _ := by
  have h := (vlaarPlusSymmetricOrder_eq_wick hL γ ζ 0 n).symm
  rw [vlaarPlusSymmetricOrder_zero] at h
  have hc : Complex.exp (Complex.I * ζ * ((-L / 2 : ℝ) : ℂ)) = transferPhaseA L ζ 0 := by
    simp only [transferPhaseA, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    congr 1
    push_cast
    ring
  rw [Nat.zero_add] at h
  simpa only [hc] using h

private theorem intervalWickD_zero {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    wickNumberMap (transferIntervalMeasure L) γ
      (transferCoefficientIntervalDOperator hL ζ 0) n =
      transferPhaseD L ζ 0 • ContinuousLinearMap.id ℂ _ := by
  have h := (vlaarMinusSymmetricOrder_eq_wick hL γ ζ 0 n).symm
  rw [vlaarMinusSymmetricOrder_zero] at h
  have hc : Complex.exp (Complex.I * ζ * ((L / 2 : ℝ) : ℂ)) = transferPhaseD L ζ 0 := by
    simp only [transferPhaseD, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    congr 1
    push_cast
    ring
  rw [Nat.zero_add] at h
  simpa only [hc] using h

/-- The actual interval transfer, before circle conjugation, equals the
finite sum of its actual A/D Wick coefficients. The r=0 terms remain literal. -/
theorem vlaarFiniteIntervalTransfer_eq_wick_sum {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (n : ℕ) :
    vlaarFiniteIntervalTransfer hL γ ζ n =
      ∑ j : Fin (n + 1),
        (wickNumberMap (transferIntervalMeasure L) γ
          (transferCoefficientIntervalAOperator hL ζ j.val) n +
        wickNumberMap (transferIntervalMeasure L) γ
          (transferCoefficientIntervalDOperator hL ζ j.val) n) := by
  rw [vlaarFiniteIntervalTransfer, vlaarFiniteIntervalA, vlaarFiniteIntervalD,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [vlaarPlusSymmetricOrder_eq_wick, vlaarMinusSymmetricOrder_eq_wick,
    wickNumberMap_sectorCast, wickNumberMap_sectorCast]

section PhysicalTransfer
variable (L : ℝ) [Fact (0 < L)]

/-- Genuine Q1-016 source endpoint: the SAME Wick transfer is the actual
external transfer from Vlaar Definition 5.2/(57), with coupling gamma=epsilon,
centered endpoints, and selected-index chamber reversal already earned.
No occupation cutoff or Bethe/eigenvalue premise. Includes the vacuum. -/
theorem quantumTransferSector_eq_vlaarPhysicalTransfer
    (ε : ℝ) (ζ : ℂ) (n : ℕ) :
    quantumTransferSector L ε ζ n = vlaarPhysicalTransfer L ε ζ n := by
  apply ContinuousLinearMap.ext
  intro u
  apply (circleIntervalSymmetricSectorEquiv L n).injective
  simp only [quantumTransferSector, ContinuousLinearMap.sum_apply]
  simp only [map_sum, vlaarPhysicalTransfer, isometricConjugateOperator_apply,
    LinearIsometryEquiv.apply_symm_apply, vlaarFiniteIntervalTransfer_eq_wick_sum,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hz : j.val = 0
  · rw [hz, transferSectorCoefficient_zero, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, intervalWickA_zero, intervalWickD_zero,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, transferVacuumScalar_eq_freePhases, add_smul]
  · rw [transferSectorCoefficient_pos_eq_A_add_D L ε ζ n hz,
      ContinuousLinearMap.add_apply, map_add]
    congr 1
    · exact circleInterval_wickNumberMap_isometricConjugate L ε
        (transferCoefficientIntervalAOperator (Fact.out : 0 < L).le ζ j.val) n u
    · exact circleInterval_wickNumberMap_isometricConjugate L ε
        (transferCoefficientIntervalDOperator (Fact.out : 0 < L).le ζ j.val) n u

end PhysicalTransfer
end LiebLiniger.FixedPeriod.Quantum
