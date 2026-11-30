import NlsGge.Spectral.ActualGapActionContinuityE02_38
import NlsGge.Spectral.ActualGapLocalizationAllUE02_38
import NlsGge.Schur.ActualSchurE02Identification38V1

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology
open NlsGge.Pilot NlsGge.Schur NlsGge.SpectralFoundations

namespace NlsGge.Signed.Periodic

/-- The source's labelled-gap integral continuity statement, expressed with the unscaled
test function H. This is the checked fixed-window continuity result after the exact change
of variables `W(r) = H(r/2)`. -/
theorem labelled_gap_continuity_source
    (n : ℤ) (H : ℝ → ℝ) (hH : Continuous H) :
    Continuous (fun w : WeightedHilbert (sobolevModeWeight (1 : ℝ)) =>
      (2 / Real.pi) * ∫ x in
        (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n)..
        (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n),
        H x * actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) x) := by
  let W : ℝ → ℝ := fun r => H (r / 2)
  have hW : Continuous W := hH.comp (continuous_id.div_const 2)
  have hbase := actualGapAction_continuous_E02_38 n W hW
  have hEq (w : WeightedHilbert (sobolevModeWeight (1 : ℝ))) :
      (2 / Real.pi) * ∫ x in
        (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n)..
        (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n),
        H x * actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) x =
      (2 / Real.pi) * ∫ x in
        (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n)..
        (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n),
        W (2 * x) * actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) x := by
    have hIntegral :
        ∫ x in
          (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n)..
          (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n),
          H x * actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) x =
        ∫ x in
          (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n)..
          (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 w) n),
          W (2 * x) * actualGapHeightE02_38 (physicalH1ComplexCarrierToL2Actual22 w) x := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp [W]
      congr 1
      ring_nf
    rw [hIntegral]
  exact hbase.congr (fun w => (hEq w).symm)

/-- Along a convergent H¹-carrier sequence, all closed labelled spectral intervals for a
fixed label lie in one bounded interval. The enclosure includes collapsed gaps. -/
theorem labelled_gap_intervals_bounded_along_tendsto
    (n : ℤ)
    (w : ℕ → WeightedHilbert (sobolevModeWeight (1 : ℝ)))
    (wLimit : WeightedHilbert (sobolevModeWeight (1 : ℝ)))
    (hlim : Tendsto w atTop (𝓝 wLimit)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ,
      Set.Icc
          (actualGapLowerAllE02_38 (physicalH1ComplexCarrierToL2Actual22 (w k)) n)
          (actualGapUpperAllE02_38 (physicalH1ComplexCarrierToL2Actual22 (w k)) n) ⊆
        Set.Icc (-R) R := by
  have hnormlim : Tendsto (fun k : ℕ => ‖w k‖) atTop (𝓝 ‖wLimit‖) :=
    (continuous_norm.tendsto wLimit).comp hlim
  have hnormcof : Tendsto (fun k : ℕ => ‖w k‖) cofinite (𝓝 ‖wLimit‖) := by
    rwa [Nat.cofinite_eq_atTop]
  have hbounded : Bornology.IsBounded (Set.range fun k : ℕ => ‖w k‖) :=
    Metric.isBounded_range_of_tendsto_cofinite hnormcof
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp hbounded
  have hC0 : 0 ≤ C := by simpa using hC 0 0
  let B : ℝ := ‖w 0‖ + C + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg (w 0)]
  have hwB (k : ℕ) : ‖w k‖ ≤ B := by
    have hk := hC k 0
    rw [Real.dist_eq] at hk
    have hk' : ‖w k‖ - ‖w 0‖ ≤ C := (abs_le.mp hk).2
    dsimp [B]
    linarith
  obtain ⟨K, hK, hlocal⟩ := actualGapLocalization_allU_E02_38 B hB
  let center : ℝ := (n : ℝ) * Real.pi
  let R : ℝ := |center| + K / japaneseBracket n
  have hR : 0 ≤ R := by
    dsimp [R]
    exact add_nonneg (abs_nonneg _) (div_nonneg hK.le (japaneseBracket_pos n).le)
  refine ⟨R, hR, ?_⟩
  intro k x hx
  let uk := physicalH1ComplexCarrierToL2Actual22 (w k)
  have hSob : SobolevSquareSummable 1 (physicalFourier uk) :=
    physicalH1ComplexCarrierToL2Actual22_sobolevSquareSummable (w k)
  have hnorm : ‖physicalSobolevL2 1 uk hSob‖ ≤ B := by
    rw [physicalSobolevL2_norm_h1Carrier38]
    exact hwB k
  have hnear := hlocal uk hSob hnorm n x hx
  have habs : |x| ≤ R := by
    calc
      |x| = |(x - center) + center| := by congr 1; ring
      _ ≤ |x - center| + |center| := abs_add_le _ _
      _ ≤ K / japaneseBracket n + |center| := add_le_add hnear le_rfl
      _ = R := by dsimp [R]; ring
  have h := abs_le.mp habs
  constructor
  · dsimp [R] at h ⊢
    linarith
  · dsimp [R] at h ⊢
    linarith

#print axioms labelled_gap_continuity_source
#print axioms labelled_gap_intervals_bounded_along_tendsto

end NlsGge.Signed.Periodic

end
