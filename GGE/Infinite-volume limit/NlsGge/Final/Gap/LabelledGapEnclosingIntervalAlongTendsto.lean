import NlsGge.Spectral.ActualGapActionContinuityE02_38
import NlsGge.Signed.GapContinuity


set_option autoImplicit false
noncomputable section
open Filter NlsGge.Pilot NlsGge.Schur NlsGge.SpectralFoundations

namespace NlsGge.Signed.Periodic

/-- IN-GAP-CONTINUITY companion (spec 02b:299–307, "only bounded spectral intervals occur"):
along an H¹-convergent sequence, the closed spectral intervals of one fixed label fit in a
single bounded interval. -/
theorem labelled_gap_enclosing_interval_along_tendsto
    (n : ℤ)
    (w : ℕ → WeightedHilbert (sobolevModeWeight (1 : ℝ)))
    (wLimit : WeightedHilbert (sobolevModeWeight (1 : ℝ)))
    (hlim : Tendsto w atTop (nhds wLimit)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ,
      Set.Icc
          (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 (w k)) n)
          (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 (w k)) n) ⊆
        Set.Icc (-R) R := by
  exact labelled_gap_intervals_bounded_along_tendsto n w wLimit hlim

end NlsGge.Signed.Periodic
