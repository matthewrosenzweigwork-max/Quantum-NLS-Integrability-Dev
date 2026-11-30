import NlsGge.Spectral.ActualGapLocalizationFinalE02_38
import NlsGge.Schur.PhysicalH1ComplexCarrierSchurBridge

set_option autoImplicit false
noncomputable section

open Set NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Schur

namespace NlsGge.Signed.Periodic

/-- Uniform localization of every frozen labelled closed gap on each finite H¹ ball.
The positive lower bound on the radius is only used by the already checked localization
estimate; replacing an arbitrary finite radius by `max B 1` preserves the target ball. -/
theorem uniform_gap_localization :
    ∀ B : ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ w : WeightedHilbert (sobolevModeWeight (1 : ℝ)), ‖w‖ ≤ B →
        ∀ n : ℤ,
          ∀ l ∈ Set.Icc
            (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n)
            (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n),
            |l - (n : ℝ) * Real.pi| ≤ K / japaneseBracket n := by
  intro B
  let B' : ℝ := max B 1
  have hB' : 1 ≤ B' := le_max_right B 1
  obtain ⟨K, hK, hlocal⟩ := actualGapLocalization_E02_38 B' hB'
  refine ⟨K, hK, ?_⟩
  intro w hw n l hl
  apply hlocal w (le_trans hw (le_max_left B 1)) n l
  exact hl

#print axioms uniform_gap_localization

end NlsGge.Signed.Periodic

end
