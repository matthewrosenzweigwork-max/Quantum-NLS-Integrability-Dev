import LiebLiniger.FixedPeriod.Quantum.OneModeWickNormalOrder
import LiebLiniger.FixedPeriod.Quantum.WickNormalizedCreation

/-! The actual source Wick creation equals the independently constructed
symmetrized insertion operator on COMPLETE sectors. Consequently its normalized
occupation action is earned from physical tensor insertion, not assumed from a
polynomial model. This is a direct Q2-014 physical monomial prerequisite. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The physical insertion operator has its literal coherent-power pairing. -/
theorem geometricCreationSector_pure_pairing (ε : ℝ) (h v u : Lp ℂ 2 μ) (n : ℕ) :
    inner ℂ (pureSymmetricTensor μ (n + 1) v)
      (geometricCreationSector μ ε h n (pureSymmetricTensor μ n u)) =
      (sourceWickElementaryCoefficient ε n : ℂ) *
        (inner ℂ v h * inner ℂ v u ^ n) := by
  change inner ℂ (pureTensorL2 (ι := Fin (n + 1)) μ v)
    (((Real.sqrt ε * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) •
      symmetrizeL2 μ (unregroupL2 μ n 1
        (separatedL2 (sectorMeasure μ n) (sectorMeasure μ 1)
          (pureTensorL2 (ι := Fin n) μ u)
          (pureTensorL2 (ι := Fin 1) μ h)))) = _
  rw [inner_smul_right, wickPureTensor_inner_symmetrize,
    wickPureTensor_split μ n 1 v, (unregroupL2 μ n 1).inner_map_map,
    separatedL2_inner, inner_pureTensorL2, inner_pureTensorL2,
    Fintype.card_fin, Fintype.card_fin, pow_one]
  change (sourceWickElementaryCoefficient ε n : ℂ) *
    (inner ℂ v u ^ n * inner ℂ v h) = _
  ring

/-- Actual source Wick creation is the SAME complete-sector symmetrized insertion.
Both input and output pure families are genuinely total; no occupation or CCR
hypothesis is used to infer the bounded operator equality. -/
theorem sourceWickCreation_eq_geometricCreation (ε : ℝ) (h : Lp ℂ 2 μ) (n : ℕ) :
    sourceWickCreation μ ε h n = geometricCreationSector μ ε h n := by
  apply wickSymmetricSector_operator_eq_of_pure_pairings μ
  intro u v
  rw [sourceWickCreation_pairing, geometricCreationSector_pure_pairing]

/-- Actual source creation on EVERY normalized occupation word, vacuum included. -/
theorem sourceWickCreation_normalizedOccupationWord {n d : ℕ} (ε : ℝ)
    (e : Fin d → Lp ℂ 2 μ) (f : Fin n → Fin d) (i : Fin d) :
    sourceWickCreation μ ε (e i) n (normalizedOccupationWordVector μ e f) =
      ((Real.sqrt ε * Real.sqrt (occupationWordCount f i + 1 : ℕ) : ℝ) : ℂ) •
        normalizedOccupationWordVector μ e (Fin.snoc f i) := by
  rw [sourceWickCreation_eq_geometricCreation]
  exact geometricCreationSector_normalizedWord μ ε e f i

/-- The literal physical occupation basis inherits the true scaled source shift.
The actual finite-mode ONframe is retained for the later Fock consumer, while
this tensor identity itself holds without an orthonormality hypothesis. -/
theorem sourceWickCreation_occupationBasisVector {n d : ℕ} (ε : ℝ)
    (e : Fin d → Lp ℂ 2 μ) (i : Fin d) (α : RealizedOccupation n d) :
    sourceWickCreation μ ε (e i) n (occupationBasisVector μ e α) =
      ((Real.sqrt ε * Real.sqrt (α.val i + 1 : ℕ) : ℝ) : ℂ) •
        occupationBasisVector μ e (occupationRaise i α) := by
  rw [sourceWickCreation_eq_geometricCreation]
  exact geometricCreationSector_occupationBasisVector μ ε e i α

end LiebLiniger.FixedPeriod.Quantum
