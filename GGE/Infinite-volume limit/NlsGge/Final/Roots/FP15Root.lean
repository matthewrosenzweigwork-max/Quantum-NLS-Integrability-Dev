import NlsGge.Signed.FourierLowChargeTailsProof
import NlsGge.Signed.FourierPartitionBoundSchurFinal


/-! CP7 FP-15 exported root (p1-roots, 2026-11-23).  The theorem text below (binders and type) is copied

proof term.  The literal definitions `modeFP`/`planeFieldFP`/`planeEnergy`/`liftedLikelihood`/`sobolevTwoSq`
are the copies in `NlsGge.Signed.FourierLowChargeTailsProof` (textually identical to the approved ones).
Proof: the conditional assembly `low_charge_uniform_tails_of_fp13` applied to the unconditional FP-13 theorem
`fourier_partition_upper_bound`.  No new mathematics. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Hierarchy.Positive

theorem low_charge_uniform_tails (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    -- the full charge series converges on every Fourier plane (so `planeEnergy` is the genuine energy)
    (∀ (N : ℕ) (c : Fin (2 * N + 1) → ℂ),
      Summable fun j : ℕ => σ j * periodCharge j L (planeFieldFP L N c)) ∧
    ∃ (η₀ C : ℝ), 0 < η₀ ∧ 0 ≤ C ∧ ∀ N : ℕ,
      -- uniform exponential Sobolev moment
      (∫⁻ c, ENNReal.ofReal (liftedLikelihood σ L N c * Real.exp (η₀ * sobolevTwoSq L N c))
          ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ ENNReal.ofReal C) ∧
      -- consequently the unnormalized tail beyond `‖P_N u‖_{H²} > R`
      (∀ R : ℝ, 0 ≤ R →
        ∫⁻ c, Set.indicator {c : ℤ → ℂ | R < Real.sqrt (sobolevTwoSq L N c)}
            (fun c => ENNReal.ofReal (liftedLikelihood σ L N c)) c
          ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ ENNReal.ofReal (C * Real.exp (-(η₀ * R ^ 2)))) :=
  low_charge_uniform_tails_of_fp13 p b hp hb σ hσ L hL fourier_partition_upper_bound

end NlsGge.Signed.Periodic
