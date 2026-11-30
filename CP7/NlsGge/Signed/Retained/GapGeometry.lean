import NlsGge.Spectral.ActualGapHeightHolderE02_38
import NlsGge.Spectral.ActualQuasimomentumDecayE02_38
import NlsGge.Spectral.ActualGapActionAllNE02_38
import NlsGge.Signed.Retained.SpectralSourceIdentification
import NlsGge.ThirdConsultation.G6.BirkhoffBasic

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Analysis
open NlsGge.GKDefinitionDesign

namespace NlsGge.Signed.Periodic

private def smoothPhysical (u : PhysicalL2) : Prop :=
  ∀ m : ℕ, SobolevSquareSummable m (physicalFourier u)

private def openGapLabels (u : PhysicalL2) : Set ℤ :=
  {n | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}

private def closedGapUnion (u : PhysicalL2) : Set ℝ :=
  {x | ∃ n ∈ openGapLabels u,
    x ∈ Set.Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)}

private def openGapUnion (u : PhysicalL2) : Set ℝ :=
  {x | ∃ n ∈ openGapLabels u,
    x ∈ Set.Ioo (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)}

/-- Exact spectral geometry facts. The finite-gap representation/support clause and the
all-smooth semicircle/action facts are stated in the actual spectral action coordinates;
no identity with the selected Birkhoff map is used here. -/
theorem quasimomentum_geometry
    (u : PhysicalL2) (huSmooth : smoothPhysical u) :
    ((openGapLabels u).Finite →
      (0 ≤ actualGapHeightE02_38 u) ∧
      Continuous (actualGapHeightE02_38 u) ∧
      tsupport (actualGapHeightE02_38 u) ⊆ closedGapUnion u ∧
      (∀ x : ℝ, x ∉ openGapUnion u → actualGapHeightE02_38 u x = 0) ∧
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
          actualGapActionAllE02_38 u n) ∧
      (∀ n : ℤ, actualGapLowerAllE02_38 u n = actualGapUpperAllE02_38 u n →
        actualGapActionAllE02_38 u n = 0)) := by
  refine ⟨?_, ?_⟩
  · intro hfinite
    have hfinite' : {n : ℤ |
        actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite := by
      simpa [openGapLabels] using hfinite
    obtain ⟨hnonzero, _hcompact⟩ :=
      actualGapHeight_support_finiteGap_E02_38 u hfinite'
    have hclosed : IsClosed (closedGapUnion u) := by
      have hEq : closedGapUnion u =
          ⋃ n ∈ openGapLabels u,
            Set.Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n) := by
        ext x
        simp only [closedGapUnion, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Icc]
        aesop
      rw [hEq]
      exact hfinite.isClosed_biUnion (fun n _ =>
        (isClosed_Icc : IsClosed (Set.Icc
          (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n))))
    have hnonzerosub :
        {x : ℝ | actualGapHeightE02_38 u x ≠ 0} ⊆ closedGapUnion u := by
      intro x hx
      obtain ⟨n, hxgap⟩ := hnonzero x hx
      have hn : n ∈ openGapLabels u := by
        change actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n
        exact hxgap.1.trans hxgap.2
      exact ⟨n, hn, ⟨hxgap.1.le, hxgap.2.le⟩⟩
    have hsupport : tsupport (actualGapHeightE02_38 u) ⊆ closedGapUnion u := by
      rw [tsupport]
      exact closure_minimal hnonzerosub hclosed
    have hzero : ∀ x : ℝ, x ∉ openGapUnion u → actualGapHeightE02_38 u x = 0 := by
      intro x hxout
      by_contra hxzero
      obtain ⟨n, hxgap⟩ := hnonzero x hxzero
      have hn : n ∈ openGapLabels u := by
        change actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n
        exact hxgap.1.trans hxgap.2
      exact hxout ⟨n, hn, hxgap⟩
    have huH1 : SobolevSquareSummable (1 : ℝ) (physicalFourier u) := by
      simpa using huSmooth (1 : ℕ)
    have hrep := actualQuasimomentum_herglotz_E02_38 u huH1
    refine ⟨actualGapHeightE02_38_nonneg u,
      continuous_actualGapHeightE02_38 u, hsupport, hzero,
      monotone_actualQuasimomentumRealPartE02_38 u, ?_, ?_⟩
    · intro n
      exact (NlsGge.Signed.Retained.doubledPeriodGapEndpoints u n).1
    · intro z hz
      exact hrep z hz
  · refine ⟨?_, ?_, ?_⟩
    · exact fun n => actualGapHeight_ge_semicircle_all_E02_38 u n
    · exact fun n => actualGapAction_ge_sq_div_four_all_E02_38 u n
    · intro n hcollapsed
      simp [actualGapActionAllE02_38, hcollapsed]

/-- Source-facing action consequences for the exact selected `physicalBirkhoff` map.
The only additional premise is its source action identity; it remains explicit until the
independent IN-BIRKHOFF chain is certified. -/
theorem quasimomentum_geometry_of_selected_action_identity
    (hPhiAction : ∀ (u : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n)
    (u : PhysicalL2) (huSmooth : smoothPhysical u) :
    ((openGapLabels u).Finite →
      (0 ≤ actualGapHeightE02_38 u) ∧
      Continuous (actualGapHeightE02_38 u) ∧
      tsupport (actualGapHeightE02_38 u) ⊆ closedGapUnion u ∧
      (∀ x : ℝ, x ∉ openGapUnion u → actualGapHeightE02_38 u x = 0) ∧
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
  obtain ⟨hfinite, hall⟩ := quasimomentum_geometry u huSmooth
  rcases hall with ⟨hsemi, hbound, hzero⟩
  refine ⟨hfinite, ⟨hsemi, ?_, ?_⟩⟩
  · intro n
    rw [hPhiAction u n]
    exact hbound n
  · intro n hcollapsed
    rw [hPhiAction u n]
    exact hzero n hcollapsed

#print axioms quasimomentum_geometry
#print axioms quasimomentum_geometry_of_selected_action_identity

end NlsGge.Signed.Periodic

end
