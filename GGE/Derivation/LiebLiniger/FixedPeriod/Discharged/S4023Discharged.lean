import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapter
import LiebLiniger.FixedPeriod.Conditional.S4023Conditional

/-! Manual dry-run specialization for LLFP-S4-023 (generator refused the untyped `{Φ}` form; the explicit `Φ` binder of the
recorded headline is specialized here by hand). No ledger acceptance or independent review claimed. -/
set_option autoImplicit false
noncomputable section

open LiebLiniger.FixedPeriod.Conditional
open LiebLiniger.FixedPeriod.Conditional.S4023 LiebLiniger.FixedPeriod.Conditional.S4024
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.Discharged

/-- Specialization of `LiebLiniger.FixedPeriod.Conditional.S4023.LLFPS4023_conditional` at `Φ := Phi_actual`; the EXT-BIRKHOFF
hypothesis `hB` is discharged by `llfp_extBirkhoffContract_of_actual`; all other source binders are retained. -/
theorem LLFPS4023_discharged
    {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c) (L : ℝ) (hL : 0 < L) (θ : ℤ → ℝ) :
    (∀ᵐ E ∂LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw b L,
      E ∈ LiebLiniger.FixedPeriod.Spectral.admissibleActionSet c L) ∧
    (∀ E ∈ LiebLiniger.FixedPeriod.Spectral.admissibleActionSet c L,
      Filter.Tendsto (fun ε : ℝ => discFn LiebLiniger.FixedPeriod.Conditional.Phi_actual b L hL θ ε E)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun ε : ℝ => quantumRemainderFn b L hL ε E)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (classicalRemainderExt LiebLiniger.FixedPeriod.Conditional.Phi_actual b L hL θ E))) ∧
    (∀ᵐ E ∂LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw b L,
      Filter.Tendsto (fun ε : ℝ => discFn LiebLiniger.FixedPeriod.Conditional.Phi_actual b L hL θ ε E)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun ε : ℝ => quantumRemainderFn b L hL ε E)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (classicalRemainderExt LiebLiniger.FixedPeriod.Conditional.Phi_actual b L hL θ E))) ∧
    (∀ p : ℝ, 1 ≤ p →
      (∀ (ε : ℝ) (hε : 0 < ε),
        MemLp (labelDiscrepancyExt LiebLiniger.FixedPeriod.Conditional.Phi_actual b L hL θ ε hε)
          (ENNReal.ofReal p) (LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw b L)) ∧
      Filter.Tendsto
        (fun ε : ℝ => eLpNorm (discFn LiebLiniger.FixedPeriod.Conditional.Phi_actual b L hL θ ε)
          (ENNReal.ofReal p) (LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw b L))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      MemLp (classicalRemainderExt LiebLiniger.FixedPeriod.Conditional.Phi_actual b L hL θ)
        (ENNReal.ofReal p) (LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw b L) ∧
      (∀ (ε : ℝ) (hε : 0 < ε),
        MemLp (LiebLiniger.FixedPeriod.Spectral.quantumRemainderExtended b L ε hL hε)
          (ENNReal.ofReal p) (LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw b L)) ∧
      Filter.Tendsto
        (fun ε : ℝ => eLpNorm
          (fun E => quantumRemainderFn b L hL ε E -
            classicalRemainderExt LiebLiniger.FixedPeriod.Conditional.Phi_actual b L hL θ E)
          (ENNReal.ofReal p) (LiebLiniger.FixedPeriod.Spectral.fullWeightActionLaw b L))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  exact LiebLiniger.FixedPeriod.Conditional.S4023.LLFPS4023_conditional
    (Φ := LiebLiniger.FixedPeriod.Conditional.Phi_actual)
    (hB := LiebLiniger.FixedPeriod.Conditional.llfp_extBirkhoffContract_of_actual)
    (b := b)
    (L := L)
    (hL := hL)
    (θ := θ)

end LiebLiniger.FixedPeriod.Discharged
