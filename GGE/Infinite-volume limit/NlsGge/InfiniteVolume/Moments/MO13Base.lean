import NlsGge.InfiniteVolume.Moments.MO13Interface
import NlsGge.InfiniteVolume.Moments.ReferenceReservesEntropyAssembly
import NlsGge.InfiniteVolume.Moments.ReferenceReservesContinuumReserve
import NlsGge.Signed.FiniteTiltsRealization
import NlsGge.Signed.FixedChargeRoot.Props

/-! MO-13 (sonnet-b author, PROPOSED production module, unreviewed): the internal named Props `MO13FourierSameZ`, `MO13ExtensiveLower` (both derived in `MO13Discharge`) and the shared base measure `exists_base` (conditional on `FP11Statement`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteGap
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.MO13Reserves


/-- `Z` is the limit of the finite-gap relative partitions along every increasing exhaustion. -/
def FGLimit (τ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (Z : ℝ) : Prop :=
  ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
    ∀ hE : ∀ k, FiniteGapEnergySummable τ L hL (Λs k),
      Tendsto (fun k => finiteGapRelNorm τ L hL (Λs k) (hE k)) atTop (𝓝 Z)

/-- Named input (now derived from FP04Statement + FP06Statement in part 4): the Fourier-cutoff relative partitions
(with positive finite partitions) converge to the SAME limit `Z`. -/
def MO13FourierSameZ : Prop :=
  ∀ (p b : ℝ) (_hp : 2 < p) (_hb : 0 < b) (τ : ℕ → ℝ) (_hτ : IsConvexReference p b τ)
    (L : ℝ) (hL : 0 < L) (Z : ℝ), FGLimit τ L hL Z →
    ∀ (hE : ∀ N, CP7FP11Probe.FourierEnergySummable τ L hL N)
      (_hpos : ∀ N, 0 < CP7FP11Probe.fourierPartition τ L hL N (hE N))
      (_hfin : ∀ N, CP7FP11Probe.fourierPartition τ L hL N (hE N) < ⊤),
      Tendsto (fun N => (CP7FP11Probe.fourierPartition τ L hL N (hE N)).toReal /
        ∏ n ∈ CP7FP11Probe.modes N, Real.pi / evenSeries τ (physicalFrequency L n))
        atTop (𝓝 Z)

/-- Named input (now derived from FP04Statement + the approved FP-12 statement in part 4): extensive lower bound. -/
def MO13ExtensiveLower : Prop :=
  ∀ (p b : ℝ) (_hp : 2 < p) (_hb : 0 < b) (τ : ℕ → ℝ) (_hτ : IsConvexReference p b τ),
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (Z : ℝ),
      FGLimit τ L (lt_of_lt_of_le zero_lt_one hL) Z → Real.exp (-(C0 * L)) ≤ Z

/-- The shared base measure and, for every polynomial and every choice of guard proofs, the
tilt data; all conclusions are about the SAME `μ0`. -/
theorem exists_base (hFP11 : FP11Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (B η : ℝ) (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) :
    ∃ μ0 : Measure (SmoothPeriodic L), IsProbabilityMeasure μ0 ∧
      ∀ P : ℕ →₀ ℝ,
      ∀ (hES : ∀ N, CP7FP11Probe.FourierEnergySummable σ L hL N)
        (hPS : ∀ N, 0 < CP7FP11Probe.fourierPartition σ L hL N (hES N))
        (hFS : ∀ N, CP7FP11Probe.fourierPartition σ L hL N (hES N) < ⊤)
        (hEPF : ∀ N, CP7FP11Probe.FourierEnergySummable (fun j => σ j + P j) L hL N)
        (hPPF : ∀ N, 0 < CP7FP11Probe.fourierPartition (fun j => σ j + P j) L hL N (hEPF N))
        (hFPF : ∀ N, CP7FP11Probe.fourierPartition (fun j => σ j + P j) L hL N (hEPF N) < ⊤)
        (hEG : ∀ Λ, FiniteGapEnergySummable σ L hL Λ)
        (hPG : ∀ Λ, 0 < finiteGapPartition σ L hL Λ (hEG Λ))
        (hFG : ∀ Λ, finiteGapPartition σ L hL Λ (hEG Λ) < ⊤)
        (hEPG : ∀ Λ, FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ)
        (hPPG : ∀ Λ, 0 < finiteGapPartition (fun j => σ j + P j) L hL Λ (hEPG Λ))
        (hFPG : ∀ Λ, finiteGapPartition (fun j => σ j + P j) L hL Λ (hEPG Λ) < ⊤),
      let F := fun u : SmoothPeriodic L => -FiniteTiltsFP05.polyCharge P L u
      let M := ∫ u, Real.exp (F u) ∂μ0
      Measurable F ∧ Integrable (fun u => Real.exp (F u)) μ0 ∧ 0 < M ∧
      μ0.tilted F = (ENNReal.ofReal M)⁻¹ • μ0.withDensity (fun u => ENNReal.ofReal (Real.exp (F u))) ∧
      IsProbabilityMeasure (μ0.tilted F) ∧
      (∀ N, IsProbabilityMeasure (CP7FP11Probe.fourierLaw (fun j => σ j + P j) L hL N
        (hEPF N) (hPPF N) (hFPF N))) ∧
      (∀ Λ, IsProbabilityMeasure (finiteGapLaw (fun j => σ j + P j) L hL Λ (hEPG Λ) (hPPG Λ) (hFPG Λ))) ∧
      Tendsto (fun N => ∫ u, Real.exp (F u) ∂CP7FP11Probe.fourierLaw σ L hL N (hES N) (hPS N) (hFS N))
        atTop (𝓝 M) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => ∫ u, Real.exp (F u) ∂finiteGapLaw σ L hL (Λs k) (hEG (Λs k)) (hPG (Λs k)) (hFG (Λs k)))
          atTop (𝓝 M)) ∧
      (∀ m (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ),
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u)
            ∂CP7FP11Probe.fourierLaw (fun j => σ j + P j) L hL N (hEPF N) (hPPF N) (hFPF N))
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ0.tilted F)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u)
              ∂finiteGapLaw (fun j => σ j + P j) L hL (Λs k) (hEPG (Λs k)) (hPPG (Λs k)) (hFPG (Λs k)))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ0.tilted F))) := by
  obtain ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, -, hP⟩ :=
    FiniteTilts.shared_physical_canonical_limits_of_FP11 hFP11 p b hp hb σ B η hσ L hL
  refine ⟨μ, hμ, fun P hES hPS hFS hEPF hPPF hFPF hEG' hPG' hFG' hEPG hPPG hFPG => ?_⟩
  obtain ⟨hEPF0, hPPF0, hFPF0, hEPG0, hPPG0, hFPG0, hm, hi, hM, hteq, hprob, hF, hG, hq, hMF, hMG, hweak⟩ :=
    hP P
  exact ⟨hm, hi, hM, hteq, hprob, hF, hG, hMF, hMG, hweak⟩


end NlsGge.InfiniteVolume.Moments.MO13Reserves

