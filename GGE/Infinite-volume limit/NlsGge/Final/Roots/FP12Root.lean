import NlsGge.Signed.FiniteGapLimit
import NlsGge.Signed.FP06Chain
import NlsGge.InfiniteVolume.Moments.MO13Discharge
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChart
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Spectral.ActualSpectralRemainderE02_38
import NlsGge.Birkhoff.BirkhoffInput38
import NlsGge.Sobolev.PhysicalProjection


/-!

`remainderTermFP`/`remainderLFP` resolve to the existing `NlsGge.Signed.Periodic` constants (FiniteGapLimitEnergy);
the four other statement definitions resolve to the existing `CP7FP12Probe` constants (ExtensivePartitionLowerBound).
Identity with the approved literal text is checked in P2FP12Probe.lean. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.CP7FP12Probe (FourierEnergySummable fourierPartition fourierRelNorm nonlinearRemainderV)

/-- `thm:FP-12`.  `C` depends only on `(p, b, B_S, η)`, uniformly in `S`, `L ≥ 1`, `N`. -/
theorem extensive_reference_partition_lower (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
        ∀ (hSη : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r),
        ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
          letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
            ⟨fun ξ => lt_of_lt_of_le (mul_pos hη (lt_of_lt_of_le one_pos
              (factorialSymbol_one_le (b := b) (by linarith) ξ))) (hSη ξ)⟩
          IsProbabilityMeasure (fourierCoordinateLaw (evenSeries σ) L) ∧
          -- (i) GENUINE nonnegative absolute energy: pointwise summable, Gaussian-integrable, with the
          -- spectral-sector bound `E ∑|s_j|Q_{2j}(P_N U) ≤ (B_S/η)(2N+1) + C L` (established first)
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| * periodCharge j L (fourierPartial L N z))) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) + C * L ∧
          -- (ii) absolute quadratic part, expectation ≤ (B_S/η)(2N+1)
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) ∧
          -- (iii) only now: the signed full energy and the sum of absolute remainders are integrable
          Integrable (fun z => ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j * (periodCharge j L (fourierPartial L N z) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j * (periodCharge j L (fourierPartial L N z) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          Integrable (nonlinearRemainderV σ L N) (fourierCoordinateLaw (evenSeries σ) L) ∧
          |∫ z, nonlinearRemainderV σ L N z ∂(fourierCoordinateLaw (evenSeries σ) L)| ≤ C * L ∧
          ∃ hE : FourierEnergySummable σ L N,
            0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤ ∧
            Real.exp (-(C * L)) ≤ fourierRelNorm σ L N hE) ∧
      (∀ (σ : ℕ → ℝ) (hσ : IsConvexReferenceWith p b σ B_S η),
        ∀ L : ℝ, 1 ≤ L → ∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
        letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
          ⟨IsConvexReference.evenSeries_pos (by linarith) ⟨B_S, η, hσ⟩⟩
        let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
          NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
        ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
          (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
          (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
          IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
          (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
          (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
            NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
          let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
            remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
          let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
          (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
                actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
              (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
              (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
            Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
              (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
          Integrable (fun z => Real.exp (-Rz z)) Γ ∧
          Real.exp (-(C * L)) ≤ Z ∧ Z ≤ 1) :=
  NlsGge.InfiniteVolume.Moments.MO13Reserves.fp12_of_FP04_FP06
    NlsGge.Signed.Periodic.fp04Statement_holds NlsGge.Signed.Periodic.FP06ChainD1.fp06_holds
    p b B_S η hp hb hB hη

end NlsGge.Signed.Periodic
