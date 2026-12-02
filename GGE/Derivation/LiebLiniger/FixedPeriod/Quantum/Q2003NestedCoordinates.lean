import LiebLiniger.FixedPeriod.Quantum.HusimiMatrix
import LiebLiniger.FixedPeriod.Quantum.HusimiProbability
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-! Literal head/tail coordinates and product complex Lebesgue preservation,
used by the general full-state marginal. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The actual head/tail coordinate bijection, from standard measurable Pi
and sum equivalences, with no Jacobian chosen by an assumed marginal law. -/
def finAddCasesCoordinates (d k : ℕ) :
    ((Fin d → ℂ) × (Fin k → ℂ)) ≃ᵐ (Fin (d+k) → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin k => ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (d+k) => ℂ) finSumFinEquiv)

/-- Its full forward map is exactly the source coordinate concatenation. -/
theorem finAddCasesCoordinates_apply (d k : ℕ) (p : (Fin d → ℂ) × (Fin k → ℂ)) :
    finAddCasesCoordinates d k p = Fin.addCases p.1 p.2 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left]
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (d+k) => ℂ) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin k => ℂ)).symm p))
        (Fin.castAdd k j) = p.1 j
    rw [← finSumFinEquiv_apply_left j, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  · rw [Fin.addCases_right]
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin (d+k) => ℂ) finSumFinEquiv
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin k => ℂ)).symm p))
        (Fin.natAdd d j) = p.2 j
    rw [← finSumFinEquiv_apply_right j, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl

/-- Product COMPLEX Lebesgue volume becomes the full coordinate Lebesgue
volume. No extra epsilon/pi factor occurs in this coordinate rearrangement. -/
theorem finAddCasesCoordinates_measurePreserving (d k : ℕ) :
    MeasurePreserving (finAddCasesCoordinates d k)
      ((volume : Measure (Fin d → ℂ)).prod (volume : Measure (Fin k → ℂ)))
      (volume : Measure (Fin (d+k) → ℂ)) := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (d+k) => ℂ)
    (finSumFinEquiv : Fin d ⊕ Fin k ≃ Fin (d+k))).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin k => ℂ))

/-- Actual kept coordinates of the full complex Fourier plane. -/
def finHeadCoordinates (d k : ℕ) (u : Fin (d + k) → ℂ) : Fin d → ℂ :=
  fun i => u (Fin.castAdd k i)

theorem measurable_finHeadCoordinates (d k : ℕ) : Measurable (finHeadCoordinates d k) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_pi_apply (Fin.castAdd k i)

@[simp] theorem finHeadCoordinates_addCases (d k : ℕ)
    (z : Fin d → ℂ) (w : Fin k → ℂ) :
    finHeadCoordinates d k (Fin.addCases z w) = z := by
  funext i
  change Fin.addCases z w (Fin.castAdd k i) = z i
  exact Fin.addCases_left i

end LiebLiniger.FixedPeriod.Quantum

end
