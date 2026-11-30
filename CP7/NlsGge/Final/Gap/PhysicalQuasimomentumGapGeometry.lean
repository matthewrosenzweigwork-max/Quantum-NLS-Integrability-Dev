import NlsGge.Spectral.ActualLabelledGapActionAllNE02_38
import NlsGge.Spectral.ActualGapHeightHolderE02_38
import NlsGge.Spectral.ActualQuasimomentumDecayE02_38
import NlsGge.ThirdConsultation.PDE.BirkhoffTop
import NlsGge.Signed.Retained.SpectralSourceIdentification
import NlsGge.Signed.Retained.GapBirkhoffBridge


set_option autoImplicit false
noncomputable section
open Set
open MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Analysis
open NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation.PDE

namespace NlsGge.Signed.Periodic

/-- IN-GAP-GEOMETRY (spec 02b:179–191): exact unit-period geometry statement, using the spectral
data of the concrete `physicalBirkhoff` map. Finite-gap geometry and the all-smooth gap estimates
are separate groups; the finite-gap group explicitly identifies each labelled gap with its closed
source interval. The approved packet's four private predicates are inlined literally. -/
theorem physical_quasimomentum_gap_geometry
    (u : PhysicalL2) (huSmooth : ∀ m : ℕ, SobolevSquareSummable m (physicalFourier u)) :
    ({n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite →
      (0 ≤ actualGapHeightE02_38 u) ∧
      Continuous (actualGapHeightE02_38 u) ∧
      tsupport (actualGapHeightE02_38 u) ⊆
        {x : ℝ | ∃ n ∈ {n : ℤ |
          actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n},
          x ∈ Set.Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)} ∧
      (∀ x : ℝ, x ∉ {x : ℝ | ∃ n ∈ {n : ℤ |
        actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n},
        x ∈ Set.Ioo (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)} →
        actualGapHeightE02_38 u x = 0) ∧
      Monotone (actualQuasimomentumRealPartE02_38 u) ∧
      (∀ n : ℤ, actualGapLevelSetE02_38 u n =
        Set.Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)) ∧
      (∀ z : ℂ, 0 < z.im →
        Integrable (fun t : ℝ => (actualGapHeightE02_38 u t : ℂ) / ((t : ℂ) - z)) ∧
        actualQuasimomentumE02_38 u z = z +
          (1 / Real.pi : ℂ) * ∫ t : ℝ,
            (actualGapHeightE02_38 u t : ℂ) / ((t : ℂ) - z))) ∧
    ((∀ n : ℤ, ∀ x ∈ Set.Icc (actualGapLowerAllE02_38 u n)
        (actualGapUpperAllE02_38 u n),
      gapSemicircle (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n) x ≤
        actualGapHeightE02_38 u x) ∧
      (∀ n : ℤ,
        (actualGapUpperAllE02_38 u n - actualGapLowerAllE02_38 u n) ^ 2 / 4 ≤
          ‖physicalBirkhoff u n‖ ^ 2) ∧
      (∀ n : ℤ, actualGapLowerAllE02_38 u n = actualGapUpperAllE02_38 u n →
        ‖physicalBirkhoff u n‖ ^ 2 = 0)) := by
  exact quasimomentum_geometry_from_actual_birkhoff u huSmooth

end NlsGge.Signed.Periodic
