import NlsGge.Signed.Retained.GapBirkhoffBridge
import NlsGge.Spectral.ActualFirstMomentE02_38


set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign

namespace NlsGge.Signed.Periodic

/-- Bridge 1 (IN-MOMENTUM-TRACE <- IN-SPECTRAL-CONVEXITY root B1). The conclusion is exactly the
conclusion of the legacy L0 lemma `NlsGge.SpectralFoundations.actualConvexMoment_E02_38` (spectral
action form `W (2πn) * actualGapActionAllE02_38`, `C²` convex `W`), obtained at smooth finite-gap
scope from B1 `convex_symbol_spectral_inequality_from_actual_birkhoff` (also exported under the
alias `convex_symbol_spectral_inequality`) with `H r = W (2 r)`, and from the B6 clause
`selected_physicalBirkhoff_action_eq_actualGapAction` (`‖physicalBirkhoff u n‖² = actualGapAction`).
Differs from L0 only in the hypothesis `∀ m, SobolevSquareSummable m _` (all orders) in place of
`SobolevSquareSummable 1 _`. -/
theorem legacy_convex_moment_of_actual_birkhoff (u : PhysicalL2)
    (hall : ∀ m : ℕ, SobolevSquareSummable (m : ℝ) (physicalFourier u))
    (hfin : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite)
    (W : ℝ → ℝ) (hW : ContDiff ℝ 2 W) (hconv : ConvexOn ℝ Set.univ W) :
    Integrable (fun l : ℝ => W (2*l) * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => W (2*Real.pi*n) * actualGapActionAllE02_38 u n) ∧
    ∑' n : ℤ, W (2*Real.pi*n) * actualGapActionAllE02_38 u n ≤
      (2/Real.pi) * ∫ l : ℝ, W (2*l) * actualGapHeightE02_38 u l := by
  have hH : ContDiff ℝ 1 (fun r : ℝ => W (2*r)) :=
    (hW.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)
  have hHc : ConvexOn ℝ Set.univ (fun r : ℝ => W (2*r)) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ p q hp hq hpq
    have := hconv.2 (Set.mem_univ (2*a)) (Set.mem_univ (2*b)) hp hq hpq
    simp only [smul_eq_mul] at this ⊢
    have e : 2 * (p * a + q * b) = p * (2*a) + q * (2*b) := by ring
    rw [e]; exact this
  obtain ⟨h1, h2, h3⟩ := convex_symbol_spectral_inequality_from_actual_birkhoff u hall hfin
    (fun r : ℝ => W (2*r)) hH hHc
  have e : ∀ n : ℤ, (2 * ((n:ℝ) * Real.pi)) = 2*Real.pi*n := fun n => by ring
  have hB6 := selected_physicalBirkhoff_action_eq_actualGapAction u
  simp only [e, hB6] at h2 h3
  exact ⟨h1, h2, h3⟩

/-- Bridge 2. The exact conclusion of the legacy first-moment lemma
`NlsGge.SpectralFoundations.actualFirstMoment_eq_sum_E02_38` (the only direct L0 consumption of
IN-MOMENTUM-TRACE, at `W = ±id`), for all-order-smooth finite-gap `u`, from B1 through Bridge 1. -/
theorem first_moment_sum_of_actual_birkhoff (u : PhysicalL2)
    (hall : ∀ m : ℕ, SobolevSquareSummable (m : ℝ) (physicalFourier u))
    (hfin : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite) :
    Integrable (fun l : ℝ => (2*l) * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => 2*Real.pi*n * actualGapActionAllE02_38 u n) ∧
    (2/Real.pi) * ∫ l : ℝ, (2*l) * actualGapHeightE02_38 u l =
      ∑' n : ℤ, 2*Real.pi*n * actualGapActionAllE02_38 u n := by
  have hid : ContDiff ℝ 2 (fun x : ℝ => x) := contDiff_id
  have hneg : ContDiff ℝ 2 (fun x : ℝ => -x) := contDiff_id.neg
  obtain ⟨h1, h2, h3⟩ := legacy_convex_moment_of_actual_birkhoff u hall hfin (fun x => x) hid
    (convexOn_id convex_univ)
  obtain ⟨-, h2', h3'⟩ := legacy_convex_moment_of_actual_birkhoff u hall hfin (fun x => -x) hneg
    (concaveOn_id convex_univ).neg
  refine ⟨h1, h2, ?_⟩
  have e1 : ∑' n : ℤ, -(2*Real.pi*n) * actualGapActionAllE02_38 u n =
      -∑' n : ℤ, 2*Real.pi*n * actualGapActionAllE02_38 u n := by
    rw [← tsum_neg]; congr 1; funext n; ring
  have e2 : ∫ l : ℝ, -(2*l) * actualGapHeightE02_38 u l =
      -∫ l : ℝ, (2*l) * actualGapHeightE02_38 u l := by
    rw [← integral_neg]; congr 1; funext l; ring
  rw [e1, e2] at h3'
  linarith

/-- Bridge 2 has the same type as `actualFirstMoment_eq_sum_E02_38` up to the smoothness
hypothesis: given `hall`, the legacy lemma's own conclusion is recovered verbatim. -/
theorem first_moment_sum_of_actual_birkhoff_eq_legacy_shape (u : PhysicalL2)
    (hall : ∀ m : ℕ, SobolevSquareSummable (m : ℝ) (physicalFourier u))
    (hfin : {n : ℤ | actualGapLowerAllE02_38 u n < actualGapUpperAllE02_38 u n}.Finite) :
    (Integrable (fun l : ℝ => (2*l) * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => 2*Real.pi*n * actualGapActionAllE02_38 u n) ∧
    (2/Real.pi) * ∫ l : ℝ, (2*l) * actualGapHeightE02_38 u l =
      ∑' n : ℤ, 2*Real.pi*n * actualGapActionAllE02_38 u n) ∧
    (Integrable (fun l : ℝ => (2*l) * actualGapHeightE02_38 u l) ∧
    Summable (fun n : ℤ => 2*Real.pi*n * actualGapActionAllE02_38 u n) ∧
    (2/Real.pi) * ∫ l : ℝ, (2*l) * actualGapHeightE02_38 u l =
      ∑' n : ℤ, 2*Real.pi*n * actualGapActionAllE02_38 u n) :=
  ⟨first_moment_sum_of_actual_birkhoff u hall hfin,
    actualFirstMoment_eq_sum_E02_38 u (by simpa using hall 1) hfin⟩


end NlsGge.Signed.Periodic
