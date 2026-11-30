import NlsGge.Signed.Retained.GapBirkhoffBridge


set_option autoImplicit false

open Filter Set MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign

namespace NlsGge.Signed.Periodic

/-- IN-SPECTRAL-CONVEXITY public root (finite-gap, smooth, C¹ convex symbol). Alias of
`convex_symbol_spectral_inequality_from_actual_birkhoff` (GapBirkhoffBridge): the statement is the
inline, non-private form of that theorem, with identical binders. It lives in a separate module
because `GapBirkhoffBridge` imports `SpectralConvexity`, so the root cannot be placed back there. -/
theorem convex_symbol_spectral_inequality
    (u : PhysicalL2)
    (huSmooth : ∀ m : ℕ, SobolevSquareSummable m (physicalFourier u))
    (hfinite : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H) :
    Integrable (fun l : ℝ => H l * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ∧
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ, H l * actualGapHeightE02_38 u l :=
  convex_symbol_spectral_inequality_from_actual_birkhoff u huSmooth hfinite H hH hconv

/-- IN-SPECTRAL-CONVEXITY companion (infinite-gap finite-approximation passage). Alias of
`convex_symbol_spectral_inequality_limit_from_actual_birkhoff` (GapBirkhoffBridge), with identical
binders and inline, non-private statement. -/
theorem convex_symbol_spectral_inequality_of_finite_gap_limit
    (u : PhysicalL2)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H)
    (uApprox : ℕ → PhysicalL2)
    (hInfinite : ¬ {n : ℤ |
      actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite)
    (hApproxSmooth : ∀ k : ℕ, ∀ m : ℕ,
      SobolevSquareSummable m (physicalFourier (uApprox k)))
    (hApproxFinite : ∀ k, {n : ℤ |
      actualGapLowerAllE02_38 (uApprox k) n < actualGapUpperAllE02_38 (uApprox k) n}.Finite)
    (hApproxTendsto : Tendsto uApprox atTop (nhds u))
    (hIntegral : Integrable
      (fun l : ℝ => H l * actualGapHeightE02_38 u l))
    (hActionSummable : Summable
      (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2))
    (hIntegralTendsto : Tendsto
      (fun k => (2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 (uApprox k) l)
      atTop
      (nhds ((2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 u l)))
    (hActionTendsto : Tendsto
      (fun k => ∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff (uApprox k) n‖ ^ 2)
      atTop
      (nhds (∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff u n‖ ^ 2))) :
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) *
        ‖physicalBirkhoff u n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ,
        H l * actualGapHeightE02_38 u l :=
  convex_symbol_spectral_inequality_limit_from_actual_birkhoff u H hH hconv uApprox hInfinite
    hApproxSmooth hApproxFinite hApproxTendsto hIntegral hActionSummable
    hIntegralTendsto hActionTendsto


end NlsGge.Signed.Periodic
