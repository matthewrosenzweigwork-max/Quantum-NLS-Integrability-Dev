import LiebLiniger.FixedPeriod.Quantum.WickCreationWordClosedCoefficient
import LiebLiniger.FixedPeriod.Quantum.HusimiAntiNormalCoefficient

/-! Actual balanced anti-normal source words have EXACTLY the matrix
coefficients computed by the actual Husimi monomial integral. The word
composition is earned on complete physical sectors, not supplied as a premise.
The original-state environment contraction is a separate final consumer. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

/-- Closed physical creation coefficient for an actual appended mode word. -/
def occupationWordCreationCoefficient {m r d : ℕ} (ε : ℝ)
    (f : Fin m → Fin d) (g : Fin r → Fin d) : ℝ :=
  (Real.sqrt ε) ^ r * ∏ j : Fin d,
    Real.sqrt (((occupationWordCount (Fin.append f g) j).factorial : ℝ) /
      ((occupationWordCount f j).factorial : ℝ))

lemma occupationWordCount_append {m r d : ℕ}
    (f : Fin m → Fin d) (g : Fin r → Fin d) (j : Fin d) :
    occupationWordCount (Fin.append f g) j =
      occupationWordCount f j + occupationWordCount g j := by
  rw [occupationWordCount_eq_sum, Fin.sum_univ_add,
    occupationWordCount_eq_sum, occupationWordCount_eq_sum]
  simp only [Fin.append_left, Fin.append_right]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Complete normalized spatial occupation tensors have the exact count delta. -/
theorem normalizedOccupationWordVector_inner_count {n d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (f g : Fin n → Fin d) :
    inner ℂ (normalizedOccupationWordVector μ e f) (normalizedOccupationWordVector μ e g) =
      if occupationWordCount f = occupationWordCount g then (1 : ℂ) else 0 := by
  by_cases hfg : occupationWordCount f = occupationWordCount g
  · rw [if_pos hfg, normalizedOccupationWordVector_eq_of_count_eq μ e f g hfg,
      inner_self_eq_norm_sq_to_K, normalizedOccupationWordVector_norm μ e he]
    norm_num
  · rw [if_neg hfg]
    unfold normalizedOccupationWordVector
    rw [inner_smul_left (𝕜 := ℂ) (E := ↥(SymmetricSector μ n)),
      inner_smul_right (𝕜 := ℂ) (E := ↥(SymmetricSector μ n)),
      occupationWordVector_inner_eq_zero μ e he f g hfg, mul_zero, mul_zero]

/-- Actual A_g^r C_h^r on the complete physical m-particle sector, with every
slot/mode independent and the occupation transition earned by tensor Gram. -/
theorem sourceWickAntiNormalWord_occupation_matrix {m r d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (f f' : Fin m → Fin d) (g h : Fin r → Fin d) :
    inner ℂ (normalizedOccupationWordVector μ e f)
      (sourceWickAnnihilationWord μ ε m r (fun i => e (g i))
        (sourceWickCreationWord μ ε m r (fun i => e (h i))
          (normalizedOccupationWordVector μ e f'))) =
      (occupationWordCreationCoefficient ε f g : ℂ) *
        (occupationWordCreationCoefficient ε f' h : ℂ) *
          (if occupationWordCount (Fin.append f g) = occupationWordCount (Fin.append f' h)
            then (1 : ℂ) else 0) := by
  rw [← ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ
    (sourceWickCreationWord μ ε m r (fun i => e (g i))
      (normalizedOccupationWordVector μ e f))
    (sourceWickCreationWord μ ε m r (fun i => e (h i))
      (normalizedOccupationWordVector μ e f')) = _
  rw [sourceWickCreationWord_normalizedOccupationWord_closed μ ε hε,
    sourceWickCreationWord_normalizedOccupationWord_closed μ ε hε,
    inner_smul_left (𝕜 := ℂ) (E := ↥(SymmetricSector μ (m + r))),
    inner_smul_right (𝕜 := ℂ) (E := ↥(SymmetricSector μ (m + r))),
    normalizedOccupationWordVector_inner_count μ e he]
  simp only [occupationWordCreationCoefficient, Complex.conj_ofReal]
  ring

/-- The actual word coefficient agrees with the analytic Husimi coefficient,
retaining all modewise occupation transitions and both factorial ratios. -/
theorem occupationWordCreationCoefficient_product_eq_husimi {m r d : ℕ}
    (ε : ℝ) (f f' : Fin m → Fin d) (g h : Fin r → Fin d) :
    (occupationWordCreationCoefficient ε f g : ℂ) *
        (occupationWordCreationCoefficient ε f' h : ℂ) *
          (if occupationWordCount (Fin.append f g) = occupationWordCount (Fin.append f' h)
            then (1 : ℂ) else 0) =
      ∏ j : Fin d, coherentAntiNormalMatrixCoefficient ε
        (occupationWordCount f j) (occupationWordCount f' j)
        (occupationWordCount g j) (occupationWordCount h j) := by
  classical
  by_cases hcount : occupationWordCount (Fin.append f g) =
      occupationWordCount (Fin.append f' h)
  · rw [if_pos hcount, mul_one]
    have hlocal (j : Fin d) : occupationWordCount f j + occupationWordCount g j =
        occupationWordCount f' j + occupationWordCount h j := by
      have hj := congrFun hcount j
      simpa only [occupationWordCount_append] using hj
    have hvalue (j : Fin d) : coherentAntiNormalMatrixCoefficient ε
        (occupationWordCount f j) (occupationWordCount f' j)
        (occupationWordCount g j) (occupationWordCount h j) =
      (((Real.sqrt ε) ^ (occupationWordCount g j + occupationWordCount h j) *
        Real.sqrt (((occupationWordCount (Fin.append f' h) j).factorial : ℝ) /
          ((occupationWordCount f' j).factorial : ℝ)) *
        Real.sqrt (((occupationWordCount (Fin.append f g) j).factorial : ℝ) /
          ((occupationWordCount f j).factorial : ℝ)) : ℝ) : ℂ) := by
      simp only [coherentAntiNormalMatrixCoefficient, hlocal j, ite_true,
        occupationWordCount_append]
    rw [Finset.prod_congr rfl (fun j _ => hvalue j), ← Complex.ofReal_prod,
      ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have hpow : (∏ j : Fin d,
        (Real.sqrt ε) ^ (occupationWordCount g j + occupationWordCount h j)) =
        (Real.sqrt ε) ^ r * (Real.sqrt ε) ^ r := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
        occupationWordCount_sum g, occupationWordCount_sum h, pow_add]
    unfold occupationWordCreationCoefficient
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpow]
    ring
  · rw [if_neg hcount, mul_zero]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hcount
    have hlocal : occupationWordCount f j + occupationWordCount g j ≠
        occupationWordCount f' j + occupationWordCount h j := by
      simpa only [occupationWordCount_append] using hj
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp only [coherentAntiNormalMatrixCoefficient, hlocal, ite_false]

/-- Direct physical-analytic matrix identification for all balanced finite-mode
monomials. The operator is the literal complete-sector anti-normal source word. -/
theorem sourceWickAntiNormalWord_occupation_matrix_eq_husimi {m r d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (f f' : Fin m → Fin d) (g h : Fin r → Fin d) :
    inner ℂ (normalizedOccupationWordVector μ e f)
      (sourceWickAnnihilationWord μ ε m r (fun i => e (g i))
        (sourceWickCreationWord μ ε m r (fun i => e (h i))
          (normalizedOccupationWordVector μ e f'))) =
      ∏ j : Fin d, coherentAntiNormalMatrixCoefficient ε
        (occupationWordCount f j) (occupationWordCount f' j)
        (occupationWordCount g j) (occupationWordCount h j) := by
  rw [sourceWickAntiNormalWord_occupation_matrix μ ε hε e he,
    occupationWordCreationCoefficient_product_eq_husimi]

end LiebLiniger.FixedPeriod.Quantum
