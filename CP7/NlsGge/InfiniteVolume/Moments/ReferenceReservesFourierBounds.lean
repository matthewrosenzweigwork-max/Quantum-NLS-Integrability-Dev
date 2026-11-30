import NlsGge.InfiniteVolume.Moments.ReferenceReservesFourier
import NlsGge.Signed.FixedChargeReservesConsequences
import NlsGge.Signed.FourierPartitionBoundPlane

/-! The actual typed Fourier relative partitions inherit FP-13's uniform
upper bound through the exact volume-preserving relabeling. FP-13 below is
its COMPLETE approved statement. No positive denominator floor, normalizer
limit or FP-06 statement is assumed or proved here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Hierarchy.Positive
open scoped ENNReal
namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves
open CP7FP11Probe

/-- Exact normalizer transport, with one π/S for each complex mode. -/
theorem fourier_relative_partition_eq_plane
    (β τ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N)
    (hraw : CP7PhysicalPeriodProbe.EnergySummable β L N) :
    (fourierPartition β L hL N hE).toReal /
      (∏ n ∈ modes N, Real.pi / evenSeries τ (physicalFrequency L n)) =
        relativeFourierPartition β τ L N hraw := by
  have hZ : fourierPartition β L hL N hE = CP7PhysicalPeriodProbe.rawCanonical β L N hraw :=
    fourier_partition_eq_raw β L hL N hraw
  have hprod : (∏ n ∈ modes N, Real.pi / evenSeries τ (physicalFrequency L n)) =
      ∏ i : Fin (2 * N + 1), Real.pi /
        evenSeries τ (physicalFrequency L (CP7PhysicalPeriodProbe.mode N i)) := by
    rw [← Finset.prod_coe_sort (modes N)]
    exact ((modeEquiv N).prod_comp (fun n => Real.pi /
      evenSeries τ (physicalFrequency L n))).symm
  rw [hZ, hprod]
  rfl

open CP7PhysicalPeriodProbe

variable (hFP13 : ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L),
    -- (i) `sup_N Z^F_{S;S,L,N} < ∞` (with the finite-energy domain realized for every `N`)
    (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable σ L N, rawCanonical σ L N hE < ⊤ ∧
        relativeFourierPartition σ σ L N hE ≤ C) ∧
    -- (ii) the same after decreasing any one reference coefficient by `ε ω_k`, `0 < ε ≤ η/2`: bound for the
    --      decreased reference against its own Gaussian, and against the ORIGINAL reference's Gaussian
    (∀ (k : ℕ) (B η : ℝ), IsConvexReferenceWith p b σ B η → ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) (decreaseCoeff p b σ k ε) L N hE ≤ C) ∧
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) σ L N hE ≤ C)))

include hFP13

/-- Uniform upper bounds for the actual Fourier partitions. Applying this to
any quarter-decremented convex reference gives the reserve numerator bound.
The denominator floor is a separate open obligation. -/
theorem fourier_uniform_relative_partition_upper_partial_of_FP13
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (hE : CP7FP11Probe.FourierEnergySummable σ L hL N),
      (CP7FP11Probe.fourierPartition σ L hL N hE).toReal /
        (∏ n ∈ CP7FP11Probe.modes N, Real.pi / evenSeries σ (physicalFrequency L n)) ≤ C := by
  obtain ⟨C, hC⟩ := (hFP13 p b hp hb σ hσ L hL).1
  refine ⟨max C 0, le_max_right _ _, fun N hE => ?_⟩
  obtain ⟨hraw, -, hbnd⟩ := hC N
  rw [fourier_relative_partition_eq_plane σ σ L hL N hE hraw]
  exact hbnd.trans (le_max_left _ _)

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
