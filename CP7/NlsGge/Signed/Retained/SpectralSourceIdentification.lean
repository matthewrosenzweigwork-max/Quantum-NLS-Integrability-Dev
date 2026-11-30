import NlsGge.GK38.RealTypeSpectrum
import NlsGge.Spectral.ActualGapActionAllNE02_38
import NlsGge.Spectral.ActualOppositeParityExclusionE02_38
import NlsGge.Birkhoff.BirkhoffAPI38
import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Atomic.KST.KST065
import NlsGge.ThirdConsultation.KO.Basic
import NlsGge.ThirdConsultation.G6.BirkhoffBasic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section

open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GK38 NlsGge.Birkhoff
open NlsGge.HierarchyRiccati.Core
open NlsGge.GKDefinitionDesign
open scoped ContDiff

namespace NlsGge.Signed.Retained

/-- The unit-half-trace level set is the closed interval whose lower and upper endpoints
are the even and odd roots in the ordered doubled-period characteristic sequence. The
endpoint phase is the source periodic/antiperiodic sign; equality of the two roots is
allowed, so this statement includes collapsed gaps. -/
theorem doubledPeriodGapEndpoints (u : PhysicalL2) (n : ℤ) :
    actualGapLevelSetE02_38 u n =
        Set.Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n) ∧
      (lamSeq (realSlice u) (2 * n) = (actualGapLowerAllE02_38 u n : ℂ) ∧
        lamSeq (realSlice u) (2 * n + 1) = (actualGapUpperAllE02_38 u n : ℂ)) ∧
      (perChar (realSlice u) (lamSeq (realSlice u) (2 * n)) = 0 ∧
        perChar (realSlice u) (lamSeq (realSlice u) (2 * n + 1)) = 0) ∧
      actualGapLowerAllE02_38 u n ≤ actualGapUpperAllE02_38 u n ∧
      (actualPhysicalUnitHalfTrace32 u (actualGapLowerAllE02_38 u n : ℂ) =
          (Real.cos ((n : ℝ) * Real.pi) : ℂ) ∧
        actualPhysicalUnitHalfTrace32 u (actualGapUpperAllE02_38 u n : ℂ) =
          (Real.cos ((n : ℝ) * Real.pi) : ℂ)) := by
  have hlevel := actualGapLevelSet_eq_Icc_E02_38 u n
  have horder : actualGapLowerAllE02_38 u n ≤ actualGapUpperAllE02_38 u n := by
    obtain ⟨x, hx⟩ := hlevel.1
    rw [hlevel.2] at hx
    exact hx.1.trans hx.2
  refine ⟨hlevel.2, ?_⟩
  refine ⟨?_, ?_⟩
  · constructor
    · change lamMinus (realSlice u) n = _
      exact (lamPlus_real u n).2
    · change lamPlus (realSlice u) n = _
      exact (lamPlus_real u n).1
  refine ⟨?_, ?_⟩
  · exact ⟨(lamSeq_enumeration38 (realSlice u)).1 (2 * n),
      (lamSeq_enumeration38 (realSlice u)).1 (2 * n + 1)⟩
  exact ⟨horder, actualGapEndpoint_halfTrace_all_E02_38 u n⟩

/-- The same ordered spectral identification expressed in the quasimomentum endpoint
API used by localization. This is deliberately downstream of the doubled-period
statement above, so consumers share one source identification. -/
theorem orderedQuasimomentumGapEndpoints (u : PhysicalL2) (n : ℤ) :
    lamMinus (realSlice u) n = (actualGapLowerAllE02_38 u n : ℂ) ∧
      lamPlus (realSlice u) n = (actualGapUpperAllE02_38 u n : ℂ) := by
  have hspectrum := doubledPeriodGapEndpoints u n
  constructor
  · change lamSeq (realSlice u) (2 * n) = _
    exact hspectrum.2.1.1
  · change lamSeq (realSlice u) (2 * n + 1) = _
    exact hspectrum.2.1.2

/-- Reflection to the source Dirac convention changes both ordered endpoint
eigenvalues by a minus sign. These are eigenvectors of the concrete recovered
sector operator, with the same label `n` as the half-trace gap. -/
theorem reflectedSourceGapEndpointEigenvalues (u : PhysicalL2) (n : ℤ) :
    (∃ X : NlsGge.Schur.TransportBridgeV4.recoveredActualSourceFreeWeightedDomain n,
      X.val ≠ 0 ∧
      NlsGge.Schur.actualSourcePerturbedDiracPMapAfterAE n u (star u) X =
        (-(actualGapLowerAllE02_38 u n : ℂ)) • X.val) ∧
    (∃ X : NlsGge.Schur.TransportBridgeV4.recoveredActualSourceFreeWeightedDomain n,
      X.val ≠ 0 ∧
      NlsGge.Schur.actualSourcePerturbedDiracPMapAfterAE n u (star u) X =
        (-(actualGapUpperAllE02_38 u n : ℂ)) • X.val) :=
  source_eigenvalue_neg_gapEndpoint_all_E02_38 u n

/-- Every eigenvalue of the concrete reflected sector source operator is characterized
by the corresponding unit-half-trace periodic/antiperiodic sign. This pins the ordered
endpoint eigenvectors above to the source operator's parity convention. -/
theorem reflectedSourceEigenvalue_iff_halfTrace
    (m : ℤ) (u : PhysicalL2) (z : ℂ) :
    (∃ X : NlsGge.Schur.TransportBridgeV4.recoveredActualSourceFreeWeightedDomain m,
      X.val ≠ 0 ∧
      NlsGge.Schur.actualSourcePerturbedDiracPMapAfterAE m u (star u) X = z • X.val) ↔
      actualPhysicalUnitHalfTrace32 u (-z) = NlsGge.Schur.spectralSign m :=
  actualSourceEigenvalue_iff_halfTrace_E02_38 m u z

/-- At a collapsed gap the two ordered doubled-period roots coincide, and both
reflected-source endpoint eigenvalue statements have that same eigenvalue. -/
theorem collapsedGapEndpointIdentification (u : PhysicalL2) (n : ℤ)
    (hcollapsed : actualGapLowerAllE02_38 u n = actualGapUpperAllE02_38 u n) :
    lamSeq (realSlice u) (2 * n) = lamSeq (realSlice u) (2 * n + 1) ∧
      (∃ X : NlsGge.Schur.TransportBridgeV4.recoveredActualSourceFreeWeightedDomain n,
        X.val ≠ 0 ∧
        NlsGge.Schur.actualSourcePerturbedDiracPMapAfterAE n u (star u) X =
          (-(actualGapLowerAllE02_38 u n : ℂ)) • X.val) ∧
      (∃ X : NlsGge.Schur.TransportBridgeV4.recoveredActualSourceFreeWeightedDomain n,
        X.val ≠ 0 ∧
        NlsGge.Schur.actualSourcePerturbedDiracPMapAfterAE n u (star u) X =
          (-(actualGapLowerAllE02_38 u n : ℂ)) • X.val) := by
  have hspectrum := doubledPeriodGapEndpoints u n
  have hsource := reflectedSourceGapEndpointEigenvalues u n
  refine ⟨?_, hsource.1, ?_⟩
  · exact hspectrum.2.1.1.trans (by rw [hcollapsed]; exact hspectrum.2.1.2.symm)
  rcases hsource.2 with ⟨X, hX, hXeig⟩
  refine ⟨X, hX, ?_⟩
  simpa only [hcollapsed] using hXeig

/-- The all-orders physical Fourier Sobolev condition is equivalent to existence
of a smooth period-one representative of this very same `PhysicalL2` class. -/
theorem smoothFourier_iff_smoothRepresentative (u : PhysicalL2) :
    (∀ m : ℕ, SobolevSquareSummable (m : ℝ) (physicalFourier u)) ↔
      NlsGge.ThirdConsultation.KO.SmoothPhysical u := by
  constructor
  · intro hu
    apply NlsGge.ThirdConsultation.KST.KST065S.smooth_of_mem
    intro m
    exact (fourierSeq38_mem_iff (m : ℝ) u).2 (hu m)
  · rintro ⟨U, hU, hper, hrepresentative⟩ m
    obtain ⟨x, hx⟩ :=
      riccatiSmoothPeriodic_hasSobolevCarrierWithExactFourierCoefficientsRecovery30
        m U hU hper
    let xw : WeightedHilbert (sobolevModeWeight (m : ℝ)) := x
    have hx' (n : ℤ) : xw n = physicalFourier u n := by
      rw [← hrepresentative]
      change (show WeightedHilbert (sobolevModeWeight (m : ℝ)) from x) n = _
      exact hx n
    have hs : Summable (fun n : ℤ =>
        sobolevModeWeight (m : ℝ) n * ‖xw n‖ ^ 2) :=
      (weightedHilbert_hasSum (sobolevModeWeight (m : ℝ)) xw).summable
    unfold SobolevSquareSummable
    have hfun : (fun n : ℤ =>
        Real.rpow (japaneseBracket n) (2 * (m : ℝ)) * ‖physicalFourier u n‖ ^ 2) =
      fun n : ℤ => sobolevModeWeight (m : ℝ) n * ‖xw n‖ ^ 2 := by
      funext n
      rw [← hx' n]
      rfl
    exact hfun ▸ hs

/-- The action-length consequence for the exact selected physical Birkhoff map,
conditional on its approved source action identity. The hypothesis is the same
universal action statement carried by `sourceFamily.Phi_action`; this adapter does
not silently certify the owner's independent raw-beta/source gates. -/
theorem gapLengthBound_for_physicalBirkhoff
    (hPhiAction : ∀ (u : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n)
    (u : PhysicalL2) (n : ℤ) :
    (actualGapUpperAllE02_38 u n - actualGapLowerAllE02_38 u n) ^ 2 / 4 ≤
      ‖physicalBirkhoff u n‖ ^ 2 := by
  rw [hPhiAction u n]
  exact actualGapAction_ge_sq_div_four_all_E02_38 u n

/-- The same selected-map hypothesis also transfers the collapsed-gap zero
action statement to the concrete `physicalBirkhoff` coordinate. -/
theorem collapsedGapAction_zero_for_physicalBirkhoff
    (hPhiAction : ∀ (u : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n)
    (u : PhysicalL2) (n : ℤ)
    (hcollapsed : actualGapLowerAllE02_38 u n = actualGapUpperAllE02_38 u n) :
    ‖physicalBirkhoff u n‖ ^ 2 = 0 := by
  rw [hPhiAction u n]
  simp [actualGapActionAllE02_38, hcollapsed]

#print axioms doubledPeriodGapEndpoints
#print axioms orderedQuasimomentumGapEndpoints
#print axioms reflectedSourceGapEndpointEigenvalues
#print axioms reflectedSourceEigenvalue_iff_halfTrace
#print axioms collapsedGapEndpointIdentification
#print axioms smoothFourier_iff_smoothRepresentative
#print axioms gapLengthBound_for_physicalBirkhoff
#print axioms collapsedGapAction_zero_for_physicalBirkhoff

end NlsGge.Signed.Retained

end
