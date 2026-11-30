import NlsGge.Spectral.ActualGapActionContinuityE02_38
import NlsGge.Signed.GapContinuity


set_option autoImplicit false
noncomputable section
open Filter NlsGge.Pilot NlsGge.Schur NlsGge.SpectralFoundations

namespace NlsGge.Signed.Periodic

/-- IN-GAP-CONTINUITY (spec 02b:299–307): the exact unit-period labelled-gap integral, with the
source's unscaled test function H. -/
theorem labelled_gap_continuity
    (n : ℤ) (H : ℝ → ℝ) (hH : Continuous H) :
    Continuous (fun w : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
      (2 / Real.pi) * ∫ x in
        (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n)..
        (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n),
        H x * actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) x) := by
  exact labelled_gap_continuity_source n H hH

end NlsGge.Signed.Periodic
