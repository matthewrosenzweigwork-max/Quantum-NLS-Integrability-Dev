import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Spectral.ActualTraceFormulaQ024E02_38
import NlsGge.Spectral.ActualGapActionAllNE02_38

/-! LLFP-EXT-TRACE-IDENTITIES on the actual unit-period physical carrier.
The local hierarchy is defined by the Riccati recursion, before spectral
integration. All hypotheses of the accepted trace provider are discharged
for every smooth periodic field. All integer-labelled gaps are retained.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.TraceIdentities
open MeasureTheory NlsGge.Pilot NlsGge.Analysis NlsGge.Schur
open NlsGge.SpectralFoundations NlsGge.HierarchyRiccati.Core
open scoped ContDiff

/-- The actual recursively defined local Riccati coefficient. -/
def riccatiCoefficient (U : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  riccatiJetEvaluation U x (p k)

/-- The physical local hierarchy, defined without a spectral moment. -/
def localCharge (U : ℝ → ℂ) (j : ℕ) : ℝ :=
  (∫ x in (0 : ℝ)..1, riccatiJetEvaluation U x (formalChargeIntegrand j)).re

theorem riccatiCoefficient_one (U : ℝ → ℂ) (x : ℝ) :
    riccatiCoefficient U 1 x = -star (U x) := by
  simp [riccatiCoefficient, p_one, riccatiJetEvaluation, riccatiJetFunction]

/-- Evaluation of the source recursion, with k+1 in place of k. -/
theorem riccatiCoefficient_recurrence (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (k : ℕ) (x : ℝ) :
    riccatiCoefficient U (k + 2) x =
      deriv (riccatiCoefficient U (k + 1)) x +
        U x * (∑ l ∈ Finset.Icc 1 k,
          riccatiCoefficient U (k + 1 - l) x * riccatiCoefficient U l x) := by
  have hd := (riccatiJetEvaluation_hasDerivAt U hU (p (k + 1)) x).deriv
  unfold riccatiCoefficient
  rw [hd, p_recurrence]
  simp [riccatiJetEvaluation, riccatiJetFunction, polynomialEvaluation]
  left
  exact Finset.sum_attach (Finset.Icc 1 k) (fun l : ℕ =>
    riccatiJetEvaluation U x (p (k + 1 - l)) * riccatiJetEvaluation U x (p l))

theorem localCharge_signed_integral (U : ℝ → ℂ) (j : ℕ) :
    localCharge U j =
      (∫ x in (0 : ℝ)..1,
        (-1 : ℂ) ^ (j + 1) * U x * riccatiCoefficient U (2 * j + 1) x).re := by
  unfold localCharge
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp [formalChargeIntegrand, riccatiCoefficient, riccatiJetEvaluation,
    riccatiJetFunction, polynomialEvaluation, mul_assoc]

theorem localCharge_zero (U : ℝ → ℂ) :
    localCharge U 0 = ∫ x in (0 : ℝ)..1, ‖U x‖ ^ 2 :=
  complexQ0_local_formula_Q024 U

theorem localCharge_one (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U 1) :
    localCharge U 1 = ∫ x in (0 : ℝ)..1, (‖deriv U x‖ ^ 2 + ‖U x‖ ^ 4) :=
  complexQ2_local_formula_Q024 U hU hper

/-- All labelled actions, including closed gaps, on the actual physical L2 carrier. -/
theorem actual_gap_action_formula (u : PhysicalL2) (n : ℤ) :
    actualGapActionAllE02_38 u n =
      (2 / Real.pi) * ∫ t in Set.Ioo
        (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n),
        actualGapHeightE02_38 u t := by
  obtain ⟨hne, heq⟩ := actualGapLevelSet_eq_Icc_E02_38 u n
  have hab : actualGapLowerAllE02_38 u n ≤ actualGapUpperAllE02_38 u n := by
    rw [heq] at hne
    exact Set.nonempty_Icc.mp hne
  rw [actualGapActionAllE02_38, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo]

/-- Every even moment is finite and equals the actual local hierarchy charge. -/
theorem smooth_local_charge_trace (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U 1) (j : ℕ) :
    Integrable (fun t : ℝ => (2 * t) ^ (2 * j) *
      actualGapHeightE02_38 (smoothL2_38 U hU hper) t) ∧
    localCharge U j = (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) *
      actualGapHeightE02_38 (smoothL2_38 U hU hper) t :=
  actualTraceFormula_E02_38 (smoothL2_38 U hU hper)
    (smoothL2_38_sobolev U hU hper) U hU hper
    (smoothL2_38_cover_ae U hU hper) j

/-- The complex local integral is real with exactly the same normalization. -/
theorem smooth_local_charge_trace_complex (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U 1) (j : ℕ) :
    (∫ x in (0 : ℝ)..1,
      (-1 : ℂ) ^ (j + 1) * U x * riccatiCoefficient U (2 * j + 1) x) =
      (((2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) *
        actualGapHeightE02_38 (smoothL2_38 U hU hper) t : ℝ) : ℂ) := by
  have h := (actualTraceFormula_complex_E02_38 (smoothL2_38 U hU hper)
    (smoothL2_38_sobolev U hU hper) U hU hper
    (smoothL2_38_cover_ae U hU hper) j).2
  convert h using 1
  apply intervalIntegral.integral_congr
  intro x _
  simp [formalChargeIntegrand, riccatiCoefficient, riccatiJetEvaluation,
    riccatiJetFunction, polynomialEvaluation, mul_assoc]

/-- Complete unit-period EXT-TRACE-IDENTITIES: actual actions, all local even
charges, mass and energy, with no additional spectral or finite-gap hypothesis. -/
theorem unitPeriod_trace_identities (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U)
    (hper : Function.Periodic U 1) :
    (∀ n : ℤ, actualGapActionAllE02_38 (smoothL2_38 U hU hper) n =
      (2 / Real.pi) * ∫ t in Set.Ioo
        (actualGapLowerAllE02_38 (smoothL2_38 U hU hper) n)
        (actualGapUpperAllE02_38 (smoothL2_38 U hU hper) n),
        actualGapHeightE02_38 (smoothL2_38 U hU hper) t) ∧
    (∀ j : ℕ, Integrable (fun t : ℝ => (2 * t) ^ (2 * j) *
      actualGapHeightE02_38 (smoothL2_38 U hU hper) t) ∧
      localCharge U j = (2 / Real.pi) * ∫ t : ℝ, (2 * t) ^ (2 * j) *
        actualGapHeightE02_38 (smoothL2_38 U hU hper) t) ∧
    localCharge U 0 = (∫ x in (0 : ℝ)..1, ‖U x‖ ^ 2) ∧
    localCharge U 1 = (∫ x in (0 : ℝ)..1, (‖deriv U x‖ ^ 2 + ‖U x‖ ^ 4)) := by
  exact ⟨actual_gap_action_formula (smoothL2_38 U hU hper),
    smooth_local_charge_trace U hU hper,
    localCharge_zero U, localCharge_one U hU hper⟩

end LiebLiniger.FixedPeriod.TraceIdentities
