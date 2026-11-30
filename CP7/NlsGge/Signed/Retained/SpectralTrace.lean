import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Spectral.ActualTraceFormulaE02_38
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Atomic.X.X006

set_option autoImplicit false

open MeasureTheory NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign NlsGge.Pilot
open scoped ContDiff

namespace NlsGge.Signed.Periodic


open NlsGge.HierarchyRiccati.Core in
theorem charge_integrand_eq (U : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    riccatiJetEvaluation U x (formalChargeIntegrand j) =
      (-1 : ℂ) ^ (j + 1) * (U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x) := by
  simp [formalChargeIntegrand, NlsGge.Hierarchy.Positive.riccatiCoefficient, riccatiJetEvaluation,
    polynomialEvaluation, mul_assoc]
  left
  simp [riccatiJetFunction]

theorem positive_charge_spectral_trace
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1) :
    let u : PhysicalL2 := NlsGge.HierarchyRiccati.Core.smoothL2_38 U hU hper
    -- I_n = (2/π) ∫_{g_n} v = |Φ(u)_n|²   (every n ∈ ℤ)
    (∀ n : ℤ,
      NlsGge.SpectralFoundations.actualGapActionAllE02_38 u n =
          (2 / Real.pi) * ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
            actualGapHeightE02_38 u x ∧
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n) ∧
    -- every j ≥ 0: finite moment, Q_{2j} = (2/π) ∫ (2λ)^{2j} v, and = Riccati charge
    (∀ j : ℕ,
      Integrable (fun t : ℝ => (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t) ∧
      NlsGge.Hierarchy.Positive.periodCharge j 1 U =
        (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t ∧
      ((NlsGge.Hierarchy.Positive.periodCharge j 1 U : ℝ) : ℂ) =
        (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..1,
          U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x) ∧
    -- pushforward of (2/π) v dλ under λ ↦ 2λ is a finite positive measure of mass Q_0
    (IsFiniteMeasure
        (Measure.map (fun t : ℝ => 2 * t)
          (volume.withDensity fun t => ENNReal.ofReal ((2 / Real.pi) * actualGapHeightE02_38 u t))) ∧
      Measure.map (fun t : ℝ => 2 * t)
          (volume.withDensity fun t => ENNReal.ofReal ((2 / Real.pi) * actualGapHeightE02_38 u t))
          Set.univ = ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge 0 1 U)) := by
  intro u
  have hmom : ∀ j : ℕ,
      Integrable (fun t : ℝ => (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t) ∧
      NlsGge.Hierarchy.Positive.periodCharge j 1 U =
        (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) * actualGapHeightE02_38 u t ∧
      ((NlsGge.Hierarchy.Positive.periodCharge j 1 U : ℝ) : ℂ) =
        (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..1,
          U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x := by
    intro j
    obtain ⟨hint, hq⟩ := actualTraceFormula_E02_38 u
      (NlsGge.HierarchyRiccati.Core.smoothL2_38_sobolev U hU hper) U hU hper
      (NlsGge.HierarchyRiccati.Core.smoothL2_38_cover_ae U hU hper) j
    have hP := NlsGge.Hierarchy.Positive.periodCharge_eq_riccati (j := j) (L := 1) (u := U)
      one_pos hU hper
    refine ⟨hint, ?_, hP⟩
    rw [← hq]
    have : (∫ x in (0 : ℝ)..1, NlsGge.HierarchyRiccati.Core.riccatiJetEvaluation U x
        (NlsGge.HierarchyRiccati.Core.formalChargeIntegrand j)) =
        (-1 : ℂ) ^ (j + 1) * ∫ x in (0 : ℝ)..1,
          U x * NlsGge.Hierarchy.Positive.riccatiCoefficient U (2 * j + 1) x := by
      simp_rw [charge_integrand_eq]
      rw [intervalIntegral.integral_const_mul]
    rw [this, ← hP, Complex.ofReal_re]
  refine ⟨fun n => ⟨rfl, ?_⟩, hmom, ?_⟩
  · exact (NlsGge.Atomic.ExistingPhysicalFamily.actualPhysicalLocalFamily.Phi_action u n)
  · obtain ⟨h0, h1, -⟩ := hmom 0
    have hint : Integrable (fun t : ℝ => (2 / Real.pi) * actualGapHeightE02_38 u t) := by
      simpa using h0.const_mul (2 / Real.pi)
    have hnn : 0 ≤ᵐ[volume] fun t : ℝ => (2 / Real.pi) * actualGapHeightE02_38 u t :=
      Filter.Eventually.of_forall fun t =>
        mul_nonneg (by positivity) (actualGapHeightE02_38_nonneg u t)
    have hmeas : Measurable (fun t : ℝ => 2 * t) := measurable_const.mul measurable_id
    have hmass : Measure.map (fun t : ℝ => 2 * t)
          (volume.withDensity fun t => ENNReal.ofReal ((2 / Real.pi) * actualGapHeightE02_38 u t))
          Set.univ = ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge 0 1 U) := by
      rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint hnn, h1]
      simp [integral_const_mul]
    exact ⟨⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩, hmass⟩

end NlsGge.Signed.Periodic
