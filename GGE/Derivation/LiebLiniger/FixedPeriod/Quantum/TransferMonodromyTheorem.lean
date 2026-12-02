import LiebLiniger.FixedPeriod.Quantum.VolterraTransferCenteredUnique
import LiebLiniger.FixedPeriod.Quantum.TransferVolterraSeries

/-! The whole source Q1-007 contract for one SAME constructed centered state.
The compared states satisfy the literal source Volterra equation. Uniqueness
is equality on J, leaving their values outside the source interval free. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The actual source monodromy exists, is entrywise AC and normalized, is
unique on its literal interval among AC Volterra states, and its full endpoint
trace equals the SAME physical transfer coefficient series. -/
theorem transferMonodromy_wellPosed_and_series (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (∀ i j, AbsolutelyContinuousOnInterval
      (fun x => transferDysonCentered L ζ u x i j) (-(L/2)) (L/2)) ∧
    transferDysonCentered L ζ u (-(L/2)) = 1 ∧
    (∀ x ∈ Icc (-(L/2)) (L/2), ∀ i j,
      transferDysonCentered L ζ u x i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ∫ y in (-(L/2))..x,
          (transferSystemCoefficient L ζ u y * transferDysonCentered L ζ u y) i j) ∧
    (∀ F : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i j, AbsolutelyContinuousOnInterval (fun x => F x i j) (-(L/2)) (L/2)) →
      (∀ x ∈ Icc (-(L/2)) (L/2), ∀ i j,
        F x i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
          ∫ y in (-(L/2))..x, (transferSystemCoefficient L ζ u y * F y) i j) →
      EqOn F (transferDysonCentered L ζ u) (Icc (-(L/2)) (L/2))) ∧
    Matrix.trace (transferDysonCentered L ζ u (L/2)) = transferSymbolSeries L ζ u := by
  refine ⟨transferDysonCentered_absolutelyContinuous L ζ u,
    transferDysonCentered_initial L ζ u,
    transferDysonCentered_integral_equation L ζ u, ?_, ?_⟩
  · intro F hF hVF
    exact transferDysonCentered_unique_of_absolutelyContinuous L ζ u F hF hVF
  · exact (transferDysonCentered_endpoint_trace L ζ u).trans
      (transferDysonTrace_eq_transferSymbolSeries L ζ u)

end LiebLiniger.FixedPeriod.Quantum
