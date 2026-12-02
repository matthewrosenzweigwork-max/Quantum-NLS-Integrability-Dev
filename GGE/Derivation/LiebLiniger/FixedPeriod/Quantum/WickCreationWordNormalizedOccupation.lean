import LiebLiniger.FixedPeriod.Quantum.WickCreationWordBinomialFactorization
import LiebLiniger.FixedPeriod.Quantum.WickSourceOccupationCreation

/-! Actual complete-sector independent-mode creation words on normalized
occupation tensors. The normalization comes from the SAME spatial symmetric
tensor, with actual factorials retained. No weighted shift premise. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Exact particle-word pairing, before occupation counts are grouped. -/
theorem inner_pure_normalizedOccupationWord {n d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (f : Fin n → Fin d) (v : Lp ℂ 2 μ) :
    inner ℂ (pureSymmetricTensor μ n v) (normalizedOccupationWordVector μ e f) =
      (Real.sqrt ((n.factorial : ℝ) / ∏ j, (occupationWordCount f j).factorial) : ℂ) *
        ∏ i, inner ℂ v (e (f i)) := by
  change inner ℂ (pureSymmetricTensor μ n v)
    ((Real.sqrt ((n.factorial : ℝ) / ∏ j, (occupationWordCount f j).factorial) : ℂ) •
      symmetricTensorContinuousMultilinear μ n (fun i => e (f i))) = _
  rw [inner_smul_right (𝕜 := ℂ) (E := ↥(SymmetricSector μ n)),
    inner_pure_symmetricMixedTensor]

/-- Actual independent source creations append all the physical modes to the
actual normalized input occupation tensor. The exact scalar is displayed as
source word coefficient times input/output normalization; all vacuum cases
are retained and the output normalizer is proved nonzero before division. -/
theorem sourceWickCreationWord_normalizedOccupationWord {m r d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ)
    (f : Fin m → Fin d) (g : Fin r → Fin d) :
    sourceWickCreationWord μ ε m r (fun i => e (g i))
      (normalizedOccupationWordVector μ e f) =
      ((sourceWickPowerCoefficient ε m r *
        Real.sqrt ((m.factorial : ℝ) / ∏ j, (occupationWordCount f j).factorial) /
        Real.sqrt (((m + r).factorial : ℝ) /
          ∏ j, (occupationWordCount (Fin.append f g) j).factorial) : ℝ) : ℂ) •
        normalizedOccupationWordVector μ e (Fin.append f g) := by
  have hout : Real.sqrt (((m + r).factorial : ℝ) /
      ∏ j, (occupationWordCount (Fin.append f g) j).factorial) ≠ 0 := by
    apply (Real.sqrt_pos.mpr _).ne'
    apply div_pos
    · exact_mod_cast Nat.factorial_pos (m + r)
    · have hp : 0 < ∏ j : Fin d, (occupationWordCount (Fin.append f g) j).factorial :=
        Finset.prod_pos (fun j _ => Nat.factorial_pos (occupationWordCount (Fin.append f g) j))
      exact_mod_cast hp
  have houtC : (Real.sqrt (((m + r).factorial : ℝ) /
      ∏ j, (occupationWordCount (Fin.append f g) j).factorial) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hout
  have hprod (v : Lp ℂ 2 μ) :
      (∏ i : Fin (m + r), inner ℂ v (e (Fin.append f g i))) =
        (∏ i : Fin m, inner ℂ v (e (f i))) *
          ∏ i : Fin r, inner ℂ v (e (g i)) := by
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  apply sub_eq_zero.mp
  apply wickSymmetricSector_eq_zero_of_inner_pure μ (m + r)
  intro v
  rw [inner_sub_left]
  apply sub_eq_zero.mpr
  have hp := congrArg conj (show
    inner ℂ (pureSymmetricTensor μ (m + r) v)
      (sourceWickCreationWord μ ε m r (fun i => e (g i))
        (normalizedOccupationWordVector μ e f)) =
      inner ℂ (pureSymmetricTensor μ (m + r) v)
        (((sourceWickPowerCoefficient ε m r *
          Real.sqrt ((m.factorial : ℝ) / ∏ j, (occupationWordCount f j).factorial) /
          Real.sqrt (((m + r).factorial : ℝ) /
            ∏ j, (occupationWordCount (Fin.append f g) j).factorial) : ℝ) : ℂ) •
          normalizedOccupationWordVector μ e (Fin.append f g)) from by
    rw [sourceWickCreationWord_pure_left μ ε hε, inner_pure_normalizedOccupationWord,
      inner_smul_right (𝕜 := ℂ) (E := ↥(SymmetricSector μ (m + r))),
      inner_pure_normalizedOccupationWord, hprod]
    simp only [Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [houtC]
    <;> ring)
  simpa only [inner_conj_symm] using hp

end LiebLiniger.FixedPeriod.Quantum
