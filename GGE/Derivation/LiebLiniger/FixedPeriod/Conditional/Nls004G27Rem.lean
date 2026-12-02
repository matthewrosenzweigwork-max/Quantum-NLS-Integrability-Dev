import LiebLiniger.FixedPeriod.Conditional.Nls004G27Gap
import LiebLiniger.FixedPeriod.Conditional.Nls004G27Inv
import LiebLiniger.FixedPeriod.Conditional.S5006Conditional
import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter

/-! # NLS-004 G27e0: label-by-label remainder transport

Support only. The unit-side label remainder and its `tsum` are defined here
literally as the gap integral of `V b d r - rate b d m` against the restricted
reflected gap measure; they are NOT defined through the transported physical
formula. The label equality is G27b (`gapTerm_scale`) composed with G27c
(`SL_inverse_scale`); the `tsum`, `HasSum` and `Summable` statements follow
termwise. With `E' = L * E`, the unit field is `Ψ₁(E', θ) = Ψ₁(L*E, θ)`.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Unit-side label remainder of a unit-period field `u` for the symbol
`V b d`: `∫_{G_m(u)} (V b d r - rate b d m) dσ_u(r)`. -/
def unitLabelRemainder (b : ℝ) (d : ℕ → ℝ) (u : PeriodL2 1) (m : ℤ) : ℝ :=
  ∫ r in reflectedGap 1 u m, (V b d r - rate b d m) ∂reflectedGapMeasure 1 u

/-- Unit-side remainder at fixed field: the literal label sum. -/
def unitRemainderTheta (b : ℝ) (d : ℕ → ℝ) (u : PeriodL2 1) : ℝ :=
  ∑' m : ℤ, unitLabelRemainder b d u m

/-- **G27e0, label equality, `L*E` form.** For admissible `E` and every real
phase sequence `θ`, the unit label remainder of `Ψ₁(L*E, θ)` at
`(b, d) = (1/L, c/L)` is the classical label remainder of the physical carrier
`actionsOfAdmissible hc L hL E h`. Generic in `Φ`. -/
theorem unitLabelRemainder_eq_classicalLabelRemainder
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (h : E ∈ Spectral.admissibleActionSet c L) (θ : ℤ → ℝ) (m : ℤ) :
    unitLabelRemainder (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Φ (fun n => L * E n) θ) m =
      classicalLabelRemainder Φ (actionsOfAdmissible hc L hL E h) θ m := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [← SL_inverse_scale L Φ E θ]
  unfold unitLabelRemainder
  rw [gapTerm_scale L c (LLFPS2001InverseBirkhoff L Φ E θ) m]
  rfl

/-- **G27e0, label equality, unit-side `E'` form** (`E' = L * E`, hypothesis
`E'/L ∈ admissibleActionSet c L`). -/
theorem unitLabelRemainder_eq_classicalLabelRemainder_of_unit
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E' : ℤ → ℝ)
    (h : (fun m => E' m / L) ∈ Spectral.admissibleActionSet c L)
    (θ : ℤ → ℝ) (m : ℤ) :
    unitLabelRemainder (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Φ E' θ) m =
      classicalLabelRemainder Φ
        (actionsOfAdmissible hc L hL (fun n => E' n / L) h) θ m := by
  have hfun : (fun n => L * (E' n / L)) = E' :=
    funext fun n => mul_div_cancel₀ _ hL.ne'
  have key := unitLabelRemainder_eq_classicalLabelRemainder Φ hc L hL
    (fun n => E' n / L) h θ m
  simpa only [hfun] using key

/-- `tsum` transport of the unit remainder (`L*E` form). -/
theorem unitRemainderTheta_eq_classicalRemainder
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (h : E ∈ Spectral.admissibleActionSet c L) (θ : ℤ → ℝ) :
    unitRemainderTheta (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Φ (fun n => L * E n) θ) =
      classicalRemainder Φ (actionsOfAdmissible hc L hL E h) θ :=
  tsum_congr fun m => unitLabelRemainder_eq_classicalLabelRemainder Φ hc L hL E h θ m

/-- `tsum` transport of the unit remainder (unit-side `E'` form). -/
theorem unitRemainderTheta_eq_classicalRemainder_of_unit
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E' : ℤ → ℝ)
    (h : (fun m => E' m / L) ∈ Spectral.admissibleActionSet c L)
    (θ : ℤ → ℝ) :
    unitRemainderTheta (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Φ E' θ) =
      classicalRemainder Φ (actionsOfAdmissible hc L hL (fun n => E' n / L) h) θ :=
  tsum_congr fun m =>
    unitLabelRemainder_eq_classicalLabelRemainder_of_unit Φ hc L hL E' h θ m

/-- The unit remainder equals the zero-extended classical remainder at the
admissible point `E'/L` and the same phase `θ`. -/
theorem unitRemainderTheta_eq_classicalRemainderExt
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E' : ℤ → ℝ)
    (h : (fun m => E' m / L) ∈ Spectral.admissibleActionSet c L)
    (θ : ℤ → ℝ) :
    unitRemainderTheta (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Φ E' θ) =
      classicalRemainderExt Φ hc L hL θ (fun n => E' n / L) := by
  rw [unitRemainderTheta_eq_classicalRemainder_of_unit Φ hc L hL E' h θ,
    classicalRemainderExt]
  simp only [h, ↓reduceDIte]

/-- `HasSum` transport (`L*E` form): the label families have the same sums. -/
theorem hasSum_unitLabelRemainder_iff
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (h : E ∈ Spectral.admissibleActionSet c L) (θ : ℤ → ℝ) (a : ℝ) :
    HasSum (fun m : ℤ => unitLabelRemainder (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Φ (fun n => L * E n) θ) m) a ↔
      HasSum (fun m : ℤ => classicalLabelRemainder Φ
        (actionsOfAdmissible hc L hL E h) θ m) a := by
  have hfun : (fun m : ℤ => unitLabelRemainder (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Φ (fun n => L * E n) θ) m) =
      fun m : ℤ => classicalLabelRemainder Φ (actionsOfAdmissible hc L hL E h) θ m :=
    funext fun m => unitLabelRemainder_eq_classicalLabelRemainder Φ hc L hL E h θ m
  rw [hfun]

/-- `Summable` transport (`L*E` form). -/
theorem summable_unitLabelRemainder_iff
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) {c : ℕ → ℝ}
    (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ)
    (h : E ∈ Spectral.admissibleActionSet c L) (θ : ℤ → ℝ) :
    Summable (fun m : ℤ => unitLabelRemainder (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Φ (fun n => L * E n) θ) m) ↔
      Summable (fun m : ℤ => classicalLabelRemainder Φ
        (actionsOfAdmissible hc L hL E h) θ m) :=
  ⟨fun hs => (hasSum_unitLabelRemainder_iff Φ hc L hL E h θ _).1 hs.hasSum |>.summable,
   fun hs => (hasSum_unitLabelRemainder_iff Φ hc L hL E h θ _).2 hs.hasSum |>.summable⟩

/-- Specialization of the label equality to `Phi_actual` (unit-side `E'` form). -/
theorem unitLabelRemainder_eq_classicalLabelRemainder_actual
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E' : ℤ → ℝ)
    (h : (fun m => E' m / L) ∈ Spectral.admissibleActionSet c L)
    (θ : ℤ → ℝ) (m : ℤ) :
    unitLabelRemainder (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Phi_actual E' θ) m =
      classicalLabelRemainder Phi_actual
        (actionsOfAdmissible hc L hL (fun n => E' n / L) h) θ m :=
  unitLabelRemainder_eq_classicalLabelRemainder_of_unit Phi_actual hc L hL E' h θ m

/-- Specialization of the `tsum` equality to `Phi_actual` (unit-side `E'` form). -/
theorem unitRemainderTheta_eq_classicalRemainder_actual
    {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (E' : ℤ → ℝ)
    (h : (fun m => E' m / L) ∈ Spectral.admissibleActionSet c L)
    (θ : ℤ → ℝ) :
    unitRemainderTheta (1 / L) (fun j => c j / L)
        (LLFPS2001InverseBirkhoff 1 Phi_actual E' θ) =
      classicalRemainder Phi_actual
        (actionsOfAdmissible hc L hL (fun n => E' n / L) h) θ :=
  unitRemainderTheta_eq_classicalRemainder_of_unit Phi_actual hc L hL E' h θ

end LiebLiniger.FixedPeriod.Conditional.Nls004
