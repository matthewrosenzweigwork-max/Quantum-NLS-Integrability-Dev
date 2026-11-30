import NlsGge.Signed.Retained.MomentumTracePeriod

set_option autoImplicit false
open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic
open NlsGge.HierarchyRiccati.Core NlsGge.Birkhoff
open scoped ContDiff
noncomputable section

namespace NlsGge.Signed.Periodic
open CP7MomentumTraceProbe

/-- Formal statement. -/
theorem odd_momentum_trace :
    -- unit period, smooth (real-type defocusing pair (u, ū) is built into `realSlice`):
    (∀ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1),
      -- finite first odd moment and (2/π)∫(2λ)v = -Im∫₀¹ ū u_x
      Integrable (fun lam : ℝ => (2 * lam) * actualGapHeightE02_38 (smoothL2_38 U hU hper) lam) ∧
      (2 / Real.pi) * ∫ lam : ℝ, (2 * lam) * actualGapHeightE02_38 (smoothL2_38 U hU hper) lam =
        -momentumE02_38 U ∧
      -- -Im∫₀¹ ū u_x = Σ 2πn |Φ(u)_n|² (absolutely convergent)
      Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff (smoothL2_38 U hU hper) n‖ ^ 2) ∧
      HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff (smoothL2_38 U hU hper) n‖ ^ 2)
        (-momentumE02_38 U)) ∧
    -- unit period, extension to H¹ (momentum -Im⟪u, u_x⟫ with the weak derivative; translation u(·+t))
    (∀ u : PhysicalL2, SobolevSquareSummable 1 (physicalFourier u) →
      Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff u n‖ ^ 2) ∧
      HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff u n‖ ^ 2)
        (-(inner ℂ u (weakDerivative u)).im) ∧
      ∀ (t : ℝ) (n : ℤ), physicalBirkhoff (translateL2_38 t u) n =
        Complex.exp (-(2 * Real.pi * (n : ℝ) * t : ℝ) * Complex.I) * physicalBirkhoff u n) ∧
    -- physical period L: factors 2L/π, 2πn/L and phase e^{-2πint/L}
    (∀ (L : ℝ), 0 < L → ∀ u : SmoothPeriodic L,
      Integrable (fun lam : ℝ => (2 * lam) * physicalHeight L u lam) ∧
      (2 * L / Real.pi) * ∫ lam : ℝ, (2 * lam) * physicalHeight L u lam = -physicalMomentum L u ∧
      Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) / L * ‖physicalPhi L u n‖ ^ 2) ∧
      HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) / L * ‖physicalPhi L u n‖ ^ 2)
        (-physicalMomentum L u) ∧
      ∀ (t : ℝ) (n : ℤ), physicalPhi L (CP7MomentumTraceProbe.periodTranslate L t u) n =
        Complex.exp (-(2 * Real.pi * (n : ℝ) * t / L : ℝ) * Complex.I) * physicalPhi L u n) := by
  refine ⟨fun U hU hper => ?_, fun u hu => ?_, fun L hL u => ?_⟩
  · obtain ⟨h1, h2⟩ := NlsGge.Signed.Retained.MomentumTraceUnit.unit_odd_trace U hU hper
    obtain ⟨h3, h4⟩ := NlsGge.Signed.Retained.MomentumTraceUnit.momentum_hasSum_smooth U hU hper
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h1, h2⟩ := NlsGge.Signed.Retained.MomentumTraceUnit.momentum_hasSum_H1 u hu
    exact ⟨h1, h2, fun t n => NlsGge.Signed.Retained.MomentumTraceUnit.physicalBirkhoff_translate u t n⟩
  · obtain ⟨h1, h2⟩ := NlsGge.Signed.Retained.MomentumTracePeriod.period_odd_trace L hL u
    obtain ⟨h3, h4⟩ := NlsGge.Signed.Retained.MomentumTracePeriod.period_action_sum L hL u
    exact ⟨h1, h2, h3, h4, fun t n =>
      NlsGge.Signed.Retained.MomentumTracePeriod.period_translate_phase L hL t u n⟩

end NlsGge.Signed.Periodic
