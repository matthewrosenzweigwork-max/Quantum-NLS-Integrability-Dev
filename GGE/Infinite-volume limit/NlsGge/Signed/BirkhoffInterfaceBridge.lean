import NlsGge.Signed.Retained.Birkhoff
import NlsGge.GK38.ActionReal

/-!
Interface-only core: (i) the exact inverse map and (ii) finite support ⟺ finite gap, derived from the
APPROVED `NlsGge.Signed.Periodic.actual_birkhoff_interface` (e2842d2d, B0–B7).  Imports no FP-02 file.
Plumbing: level-zero equivalences `seqEmbZeroEquiv`/`physEmb`, `sequenceSobolevEmbed_coe`,
`carrierCoe38_mem`, and `NlsGge.GK38.action_zero_iff_closed38` (converse of (ii) only). -/

section
set_option autoImplicit false

open MeasureTheory
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.SpectralFoundations
open NlsGge.ThirdConsultation.G6024S NlsGge.Signed.Retained

noncomputable section
namespace NlsGge.Signed.Periodic.OpusBridge

/-- B0, left inverse (the `G6013.2.2.2.2.1` conjunct). -/
theorem inverse_left : Function.LeftInverse physicalInverseBirkhoff physicalBirkhoff :=
  actual_birkhoff_interface.1.1

/-- B0, right inverse (the `G6013.2.2.2.2.2` conjunct; FiniteGapChart.lean:259). -/
theorem inverse_right : Function.RightInverse physicalInverseBirkhoff physicalBirkhoff :=
  actual_birkhoff_interface.1.2

/-- `Φ⁻¹` on `ℓ²` through the order-zero restriction (B1 at `m = 0`, compatibility clause). -/
theorem inverse_eq_level_zero (y : lp (fun _ : ℤ => ℂ) 2) :
    physicalInverseBirkhoff y =
      physEmb 0 (inverseBirkhoffSobolev 0 (seqEmbZeroEquiv.symm y)) := by
  obtain ⟨-, -, -, -, -, hcomp⟩ := actual_birkhoff_interface.2.1 0
  rw [physEmb_apply, hcomp]
  congr 1
  rw [← seqEmbZeroEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- The `G6014.2.2.2.1` conjunct (FiniteGapChart.lean:76), from B1 at `m = 0`. -/
theorem inverse_analytic : AnalyticOnNhd ℝ physicalInverseBirkhoff Set.univ := by
  obtain ⟨-, hA, -, -, -, -⟩ := actual_birkhoff_interface.2.1 0
  have heq : physicalInverseBirkhoff =
      fun y => physEmb 0 (inverseBirkhoffSobolev 0 (seqEmbZeroEquiv.symm y)) :=
    funext inverse_eq_level_zero
  rw [heq]
  intro y _
  have h1 : AnalyticAt ℝ (fun y => seqEmbZeroEquiv.symm y) y :=
    seqEmbZeroEquiv.symm.toContinuousLinearMap.analyticAt y
  have h2 : AnalyticAt ℝ (inverseBirkhoffSobolev 0) (seqEmbZeroEquiv.symm y) :=
    hA _ (Set.mem_univ _)
  have h3 : AnalyticAt ℝ (fun w => physEmb 0 w) (inverseBirkhoffSobolev 0 (seqEmbZeroEquiv.symm y)) :=
    (physEmb 0).analyticAt _
  have h4 : AnalyticAt ℝ (fun y => inverseBirkhoffSobolev 0 (seqEmbZeroEquiv.symm y)) y :=
    AnalyticAt.comp (g := inverseBirkhoffSobolev 0) (f := fun y => seqEmbZeroEquiv.symm y) h2 h1
  exact AnalyticAt.comp (g := fun w => physEmb 0 w)
    (f := fun y => inverseBirkhoffSobolev 0 (seqEmbZeroEquiv.symm y)) h3 h4

theorem inverse_continuous : Continuous physicalInverseBirkhoff :=
  continuous_iff_continuousAt.mpr fun w => (inverse_analytic w (Set.mem_univ w)).continuousAt

/-- `Φ⁻¹` maps `h^m` into `H^m` (B1 at order `m`). -/
theorem inverse_sobolev (m : ℕ) (z : SobolevCarrier38 (m : ℝ)) :
    fourierSeq38 (physicalInverseBirkhoff (sequenceSobolevEmbed m z)) ∈ seqSobolev38 (m : ℝ) := by
  obtain ⟨-, -, -, -, -, hcomp⟩ := actual_birkhoff_interface.2.1 m
  rw [← hcomp]
  have h : fourierSeq38 (physicalSobolevEmbed m (inverseBirkhoffSobolev m z)) =
      carrierCoe38 (m : ℝ) (physicalSobolevFourierEquiv38 (m : ℝ) (inverseBirkhoffSobolev m z)) := by
    unfold fourierSeq38 physicalSobolevEmbed
    rw [LinearIsometryEquiv.apply_symm_apply, sequenceSobolevEmbed_coe]
  rw [h]
  exact carrierCoe38_mem _ _

/-- The inverse clause of `birkhoffSobolev_inverse_compatible_all m` (same type as its
`.2.2.2 z` conjunct, consumed at FiniteGapChart.lean:106), from B1 at order `m`. -/
theorem inverse_compat_inverse (m : ℕ) (z : SobolevCarrier38 (m : ℝ)) :
    fourierSeq38 (physicalInverseBirkhoff (sequenceSobolevEmbed m z)) ∈ seqSobolev38 (m : ℝ) ∧
    physicalSobolevEmbed m (inverseBirkhoffSobolev m z) =
      physicalInverseBirkhoff (sequenceSobolevEmbed m z) :=
  ⟨inverse_sobolev m z, (actual_birkhoff_interface.2.1 m).2.2.2.2.2 z⟩

/-- B7, finite-gap half. -/
theorem finiteGap_of_finite_support (z : lp (fun _ : ℤ => ℂ) 2)
    (hz : (Function.support (z : ℤ → ℂ)).Finite) : finiteGap (physicalInverseBirkhoff z) :=
  (actual_birkhoff_interface.2.2.2.2.2.2.2 z hz).2

/-- B7, smooth half. -/
theorem smooth_of_finite_support (z : lp (fun _ : ℤ => ℂ) 2)
    (hz : (Function.support (z : ℤ → ℂ)).Finite) : KO.SmoothPhysical (physicalInverseBirkhoff z) :=
  (actual_birkhoff_interface.2.2.2.2.2.2.2 z hz).1

/-- `Φ(u)_n = 0` iff the `n`-th gap is closed (B6 + GK `action_zero_iff_closed38`). -/
theorem coord_eq_zero_iff_closed (u : PhysicalL2) (n : ℤ) :
    physicalBirkhoff u n = 0 ↔ actualGapLowerAllE02_38 u n = actualGapUpperAllE02_38 u n := by
  have h := NlsGge.GK38.action_zero_iff_closed38 u n
  rw [← actual_birkhoff_interface.2.2.2.2.2.2.1 u n] at h
  rw [← h]
  simp

/-- The first conjunct of `G6029 u` (same type; EnsembleTransportSpectral.lean:362). -/
theorem support_finite_iff_finiteGap (u : PhysicalL2) :
    (Function.support (physicalBirkhoff u : ℤ → ℂ)).Finite ↔ finiteGap u := by
  have hs : Function.support (physicalBirkhoff u : ℤ → ℂ) =
      {n : ℤ | actualGapLowerAllE02_38 u n ≠ actualGapUpperAllE02_38 u n} := by
    ext n
    simp only [Function.mem_support, Set.mem_ofPred_eq, ne_eq, coord_eq_zero_iff_closed]
  unfold finiteGap
  rw [hs]

end NlsGge.Signed.Periodic.OpusBridge
end
end
