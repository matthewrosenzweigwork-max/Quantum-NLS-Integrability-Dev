import LiebLiniger.FixedPeriod.Quantum.WickCreationWordNormalizedOccupation

/-! Actual normalized occupation creation words with the CLOSED source
coefficient, per-mode factorial ratios and the exact epsilon half power. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

private theorem occupation_sqrt_ratio_cancel (D a b P Q : ℝ)
    (hD : 0 ≤ D) (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (hQ : 0 < Q)
    (hDa : D * a = b) :
    Real.sqrt D * Real.sqrt (a / P) / Real.sqrt (b / Q) = Real.sqrt (Q / P) := by
  calc
    _ = Real.sqrt (D * (a / P)) / Real.sqrt (b / Q) := by
      rw [Real.sqrt_mul hD]
    _ = Real.sqrt (b / P) / Real.sqrt (b / Q) := by
      congr 2
      rw [← hDa]
      ring
    _ = Real.sqrt ((b / P) / (b / Q)) :=
      (Real.sqrt_div (div_nonneg hb.le hP.le) (b / Q)).symm
    _ = _ := by
      congr 1
      field_simp [hb.ne', hP.ne', hQ.ne']
      <;> ring

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Exact scalar cancellation of sector factorials against the SAME normalized
input/output occupation tensors; only the per-mode rising factors remain. -/
theorem sourceCreationWord_occupation_coefficient (ε : ℝ) (hε : 0 < ε)
    {m r d : ℕ} (f : Fin m → Fin d) (g : Fin r → Fin d) :
    sourceWickPowerCoefficient ε m r *
      Real.sqrt ((m.factorial : ℝ) / ∏ j, (occupationWordCount f j).factorial) /
      Real.sqrt (((m + r).factorial : ℝ) /
        ∏ j, (occupationWordCount (Fin.append f g) j).factorial) =
      (Real.sqrt ε) ^ r * ∏ j : Fin d,
        Real.sqrt (((occupationWordCount (Fin.append f g) j).factorial : ℝ) /
          ((occupationWordCount f j).factorial : ℝ)) := by
  have hfac : ((m + r).descFactorial r : ℝ) * (m.factorial : ℝ) =
      ((m + r).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (show r ≤ m + r by omega)
    rw [Nat.add_sub_cancel, mul_comm] at h
    exact_mod_cast h
  have hP : (0 : ℝ) < ∏ j : Fin d, ((occupationWordCount f j).factorial : ℝ) :=
    Finset.prod_pos (fun j _ => by exact_mod_cast Nat.factorial_pos _)
  have hQ : (0 : ℝ) < ∏ j : Fin d,
      ((occupationWordCount (Fin.append f g) j).factorial : ℝ) :=
    Finset.prod_pos (fun j _ => by exact_mod_cast Nat.factorial_pos _)
  have hratio := occupation_sqrt_ratio_cancel
    ((m + r).descFactorial r : ℝ) (m.factorial : ℝ) ((m + r).factorial : ℝ)
    (∏ j : Fin d, ((occupationWordCount f j).factorial : ℝ))
    (∏ j : Fin d, ((occupationWordCount (Fin.append f g) j).factorial : ℝ))
    (Nat.cast_nonneg _) (by positivity) (by positivity) hP hQ hfac
  have heps : ε ^ ((r : ℝ) / 2) = (Real.sqrt ε) ^ r := by
    calc
      _ = ε ^ ((1 / 2 : ℝ) * (r : ℝ)) := by congr 1; ring
      _ = (ε ^ (1 / 2 : ℝ)) ^ (r : ℝ) := Real.rpow_mul hε.le _ _
      _ = _ := by rw [← Real.sqrt_eq_rpow, Real.rpow_natCast]
  unfold sourceWickPowerCoefficient
  rw [heps]
  calc
    _ = (Real.sqrt ε) ^ r *
      (Real.sqrt ((m + r).descFactorial r : ℝ) *
        Real.sqrt ((m.factorial : ℝ) / ∏ j, (occupationWordCount f j).factorial) /
        Real.sqrt (((m + r).factorial : ℝ) /
          ∏ j, (occupationWordCount (Fin.append f g) j).factorial)) := by ring
    _ = (Real.sqrt ε) ^ r * Real.sqrt
        ((∏ j : Fin d, ((occupationWordCount (Fin.append f g) j).factorial : ℝ)) /
          ∏ j : Fin d, ((occupationWordCount f j).factorial : ℝ)) := by
      simp only [Nat.cast_prod]
      rw [hratio]
    _ = _ := by
      rw [← Finset.prod_div_distrib, Real.sqrt_prod Finset.univ
        (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]

/-- Actual complete-sector creation word with the exact per-mode physical
occupation coefficient, including all zero dimensions/counts/vacuum branches. -/
theorem sourceWickCreationWord_normalizedOccupationWord_closed {m r d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ)
    (f : Fin m → Fin d) (g : Fin r → Fin d) :
    sourceWickCreationWord μ ε m r (fun i => e (g i))
      (normalizedOccupationWordVector μ e f) =
      (((Real.sqrt ε) ^ r * ∏ j : Fin d,
        Real.sqrt (((occupationWordCount (Fin.append f g) j).factorial : ℝ) /
          ((occupationWordCount f j).factorial : ℝ)) : ℝ) : ℂ) •
        normalizedOccupationWordVector μ e (Fin.append f g) := by
  rw [sourceWickCreationWord_normalizedOccupationWord μ ε hε,
    sourceCreationWord_occupation_coefficient ε hε]

end LiebLiniger.FixedPeriod.Quantum
