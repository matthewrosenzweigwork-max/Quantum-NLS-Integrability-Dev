import NlsGge.Signed.Retained.Birkhoff
import NlsGge.Signed.Retained.GapGeometry
import NlsGge.Signed.SpectralConvexity

set_option autoImplicit false

open Filter Set MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign

namespace NlsGge.Signed.Periodic

/-- The B6 action clause of the production IN-BIRKHOFF interface, extracted directly from its
right-associated conjunction. -/
theorem selected_physicalBirkhoff_action_eq_actualGapAction
    (u : PhysicalL2) (n : ℤ) :
    ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n :=
  actual_birkhoff_interface.2.2.2.2.2.2.1 u n

/-- The selected-map IN-GAP-GEOMETRY conclusion, using the B6 clause of
`actual_birkhoff_interface` instead of a conditional action premise. -/
theorem quasimomentum_geometry_from_actual_birkhoff
    (u : PhysicalL2)
    (huSmooth : ∀ m : ℕ, SobolevSquareSummable m (physicalFourier u)) :
    ({n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite →
      (0 ≤ actualGapHeightE02_38 u) ∧
      Continuous (actualGapHeightE02_38 u) ∧
      tsupport (actualGapHeightE02_38 u) ⊆
        {x : ℝ | ∃ n ∈ {n : ℤ |
          actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n},
          x ∈ Set.Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)} ∧
      (∀ x : ℝ, x ∉ {x : ℝ | ∃ n ∈ {n : ℤ |
        actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n},
        x ∈ Set.Ioo (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)} →
        actualGapHeightE02_38 u x = 0) ∧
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
        ‖physicalBirkhoff u n‖ ^ 2 = 0)) :=
  quasimomentum_geometry_of_selected_action_identity
    selected_physicalBirkhoff_action_eq_actualGapAction u huSmooth

/-- Finite-gap C¹ spectral convexity for the selected physical Birkhoff map, using the B6
clause of `actual_birkhoff_interface`. -/
theorem convex_symbol_spectral_inequality_from_actual_birkhoff
    (u : PhysicalL2)
    (huSmooth : ∀ m : ℕ, SobolevSquareSummable m (physicalFourier u))
    (hfinite : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite)
    (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (hconv : ConvexOn ℝ Set.univ H) :
    Integrable (fun l : ℝ => H l * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ∧
    (∑' n : ℤ, H ((n : ℝ) * Real.pi) * ‖physicalBirkhoff u n‖ ^ 2) ≤
      (2 / Real.pi) * ∫ l : ℝ, H l * actualGapHeightE02_38 u l :=
  convex_symbol_spectral_inequality_of_selected_action_identity
    selected_physicalBirkhoff_action_eq_actualGapAction u huSmooth hfinite H hH hconv

/-- Infinite-gap finite-approximation passage for the selected physical Birkhoff map. The two
actual-side convergence premises are retained verbatim; only the action identity is obtained from
the production IN-BIRKHOFF interface. -/
theorem convex_symbol_spectral_inequality_limit_from_actual_birkhoff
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
  convex_symbol_spectral_inequality_of_finite_gap_limit_of_selected_action_identity
    selected_physicalBirkhoff_action_eq_actualGapAction u H hH hconv uApprox hInfinite
    hApproxSmooth hApproxFinite hApproxTendsto hIntegral hActionSummable
    hIntegralTendsto hActionTendsto

#print axioms selected_physicalBirkhoff_action_eq_actualGapAction
#print axioms quasimomentum_geometry_from_actual_birkhoff
#print axioms convex_symbol_spectral_inequality_from_actual_birkhoff
#print axioms convex_symbol_spectral_inequality_limit_from_actual_birkhoff

end NlsGge.Signed.Periodic
