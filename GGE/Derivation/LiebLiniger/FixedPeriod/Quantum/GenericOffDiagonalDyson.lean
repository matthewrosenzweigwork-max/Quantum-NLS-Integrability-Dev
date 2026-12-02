import NlsGge.Spectral.GenericRoughMatrixDysonFactorial32V1

/-! Generic off-diagonal Dyson identities reused from the same-owner NLS
source files recorded in the adjacent manifest. The proofs below are literal
copies with a new LLFP namespace. Their original physical specializations are
preserved in the NLS files; this leaf needs only the genuine generic recurrence.
No physical monodromy, spectral or high-energy theorem is imported here. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory NlsGge.SpectralFoundations
namespace LiebLiniger.FixedPeriod.Quantum

/-- Actual left-ordered iterates alternate diagonal and off-diagonal support
for EVERY off-diagonal coefficient. No field regularity or target parity is
assumed: this follows from the recurrence and the coefficient entries. -/
theorem genericOffDiagonalDyson_parity32
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ t, B t 0 0 = 0 ∧ B t 1 1 = 0) :
    ∀ k : ℕ, ∀ t : ℝ,
      genericRoughMatrixDysonTerm32 B (2*k) t 0 1 = 0 ∧
      genericRoughMatrixDysonTerm32 B (2*k) t 1 0 = 0 ∧
      genericRoughMatrixDysonTerm32 B (2*k+1) t 0 0 = 0 ∧
      genericRoughMatrixDysonTerm32 B (2*k+1) t 1 1 = 0 := by
  have h00 (s : ℝ) := (hdiag s).1
  have h11 (s : ℝ) := (hdiag s).2
  intro k
  induction k with
  | zero =>
      intro t
      simp [genericRoughMatrixDysonTerm32, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.one_apply, h00, h11]
  | succ k ih =>
      have ho00 (s : ℝ) := (ih s).2.2.1
      have ho11 (s : ℝ) := (ih s).2.2.2
      have he01 (s : ℝ) : genericRoughMatrixDysonTerm32 B (2*(k+1)) s 0 1 = 0 := by
        rw [show 2*(k+1) = (2*k+1)+1 by omega]
        change (∫ x in (0 : ℝ)..s, (B x * genericRoughMatrixDysonTerm32 B (2*k+1) x) 0 1) = 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, ho11,
          zero_mul, mul_zero, add_zero, intervalIntegral.integral_zero]
      have he10 (s : ℝ) : genericRoughMatrixDysonTerm32 B (2*(k+1)) s 1 0 = 0 := by
        rw [show 2*(k+1) = (2*k+1)+1 by omega]
        change (∫ x in (0 : ℝ)..s, (B x * genericRoughMatrixDysonTerm32 B (2*k+1) x) 1 0) = 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, ho00,
          zero_mul, mul_zero, add_zero, intervalIntegral.integral_zero]
      intro t
      refine ⟨he01 t, he10 t, ?_, ?_⟩
      · change (∫ x in (0 : ℝ)..t, (B x * genericRoughMatrixDysonTerm32 B (2*(k+1)) x) 0 0) = 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, he10,
          zero_mul, mul_zero, add_zero, intervalIntegral.integral_zero]
      · change (∫ x in (0 : ℝ)..t, (B x * genericRoughMatrixDysonTerm32 B (2*(k+1)) x) 1 1) = 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, he01,
          zero_mul, mul_zero, add_zero, intervalIntegral.integral_zero]

/-- Both even diagonal entries satisfy the actual two-step integral recurrence.
This is an identity of the defined Picard iterates, with the off-diagonal
condition explicitly realized below for the concrete source coefficient. It
does not assert a triangle bound or high-energy normalization. -/
theorem genericOffDiagonalDyson_pair_recurrence32
    (B : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ t, B t 0 0 = 0 ∧ B t 1 1 = 0)
    (k : ℕ) (t : ℝ) :
    genericRoughMatrixDysonTerm32 B (2*k+2) t 0 0 =
      (∫ s in (0 : ℝ)..t, B s 0 1 *
        (∫ r in (0 : ℝ)..s, B r 1 0 *
          genericRoughMatrixDysonTerm32 B (2*k) r 0 0)) ∧
    genericRoughMatrixDysonTerm32 B (2*k+2) t 1 1 =
      (∫ s in (0 : ℝ)..t, B s 1 0 *
        (∫ r in (0 : ℝ)..s, B r 0 1 *
          genericRoughMatrixDysonTerm32 B (2*k) r 1 1)) := by
  have h00 (s : ℝ) := (hdiag s).1
  have h11 (s : ℝ) := (hdiag s).2
  have h10 (s : ℝ) : genericRoughMatrixDysonTerm32 B (2*k+1) s 1 0 =
      (∫ r in (0 : ℝ)..s, B r 1 0 * genericRoughMatrixDysonTerm32 B (2*k) r 0 0) := by
    change (∫ r in (0 : ℝ)..s, (B r * genericRoughMatrixDysonTerm32 B (2*k) r) 1 0) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, zero_mul, add_zero]
  have h01 (s : ℝ) : genericRoughMatrixDysonTerm32 B (2*k+1) s 0 1 =
      (∫ r in (0 : ℝ)..s, B r 0 1 * genericRoughMatrixDysonTerm32 B (2*k) r 1 1) := by
    change (∫ r in (0 : ℝ)..s, (B r * genericRoughMatrixDysonTerm32 B (2*k) r) 0 1) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, zero_mul, zero_add]
  constructor
  · change (∫ s in (0 : ℝ)..t, (B s * genericRoughMatrixDysonTerm32 B (2*k+1) s) 0 0) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, zero_mul, zero_add, h10]
  · change (∫ s in (0 : ℝ)..t, (B s * genericRoughMatrixDysonTerm32 B (2*k+1) s) 1 1) = _
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h11, zero_mul, add_zero, h01]

end LiebLiniger.FixedPeriod.Quantum
