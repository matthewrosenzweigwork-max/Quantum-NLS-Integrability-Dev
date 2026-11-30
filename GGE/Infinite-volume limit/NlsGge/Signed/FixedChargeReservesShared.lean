import NlsGge.Signed.FixedChargeReservesConsequences
import NlsGge.Signed.ReferenceIndependenceTrace

/-!
# One reference law for every fixed-charge reserve

Conditional only on the COMPLETE independently approved FP-11 statement.
Uniqueness of the common Fourier limit identifies every index-dependent law
with the law selected at index zero. This establishes shared-law assembly,
not the unresolved proof of FP-11 or any extensive-in-period estimate.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic
open CP7FP11Probe NlsGge.InfiniteVolume.Moments.ReferenceReserves

variable (hFP11 : ∀
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (k : ℕ),
    let d : ℝ := η * factorialWeight p b k / 4
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      -- Canonical identification of μ, with no assumed convergence or arbitrary choice.
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs j))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      -- Nonnegative expectations remain extended-real until this finiteness conclusion.
      let w : SmoothPeriodic L → ℝ≥0∞ := fun u =>
        ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
      Measurable w ∧
      ((⨆ N : ℕ, ∫⁻ u, w u ∂νF N) +
        (⨆ Λ : Finset ℤ, ∫⁻ u, w u ∂νG Λ) + ∫⁻ u, w u ∂μ < ⊤))

include hFP11

/-- The reference law and both finite-law families are chosen before the
reserve index. Every reserve holds on that SAME law. FP-11 remains explicit. -/
theorem shared_reference_reserves_of_fp11
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) :
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs j))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      ∀ k : ℕ,
        let w : SmoothPeriodic L → ℝ≥0∞ := fun u =>
          ENNReal.ofReal (Real.exp (η * factorialWeight p b k / 4 *
            periodCharge k L u.val.toFun))
        Measurable w ∧
        ((⨆ N : ℕ, ∫⁻ u, w u ∂νF N) +
          (⨆ Λ : Finset ℤ, ∫⁻ u, w u ∂νG Λ) + ∫⁻ u, w u ∂μ < ⊤) := by
  obtain ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak, -, -⟩ :=
    hFP11 p b hp hb σ B η hσ L hL 0
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak, fun k => ?_⟩
  obtain ⟨hEF', hPF', hFF', hEG', hPG', hFG', μ', hμ', -, -, hweak', hw, hres⟩ :=
    hFP11 p b hp hb σ B η hσ L hL k
  have heq : μ' = μ := by
    let := hμ
    let := hμ'
    exact ReferenceIndependence.measure_eq_of_physicalH1_test_limits L hL
      (fun N H => ∫ u, H (physicalSobolevEmbedding L hL 1 u)
        ∂fourierLaw σ L hL N (hEF N) (hPF N) (hFF N))
      (fun H => (hweak' 1 H).1) (fun H => (hweak 1 H).1)
  subst μ'
  exact ⟨hw, hres⟩

/-- The reference law is chosen BEFORE all supports, indices, strengths and
compact parameter sets. The moment and convergence conclusions concern its
actual normalized tilts and those of the two finite reference-law families. -/
theorem shared_compact_tilt_moments_of_fp11
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L)
    :
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      (∀ s : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L s) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL s u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL s u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL s u) ∂νG (Λs j))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL s u) ∂μ))) ∧
      ∀ (m r : ℕ) (J : Fin r → ℕ)
        (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))), IsCompact K →
      ∃ D : ℝ, 0 < D ∧ ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
        let F := fun u : SmoothPeriodic L =>
          -(∑ i : Fin (m + 1), a.1 i * periodCharge i.val L u.val.toFun)
        let A := fun u : SmoothPeriodic L =>
          ∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun
        (∀ ρ : Measure (SmoothPeriodic L),
          (ρ = μ ∨ (∃ N, ρ = νF N) ∨ (∃ Λ, ρ = νG Λ)) →
          Integrable F ρ ∧ Integrable (fun u => Real.exp (F u)) ρ ∧
          D⁻¹ ≤ ∫ u, Real.exp (F u) ∂ρ ∧
          IsProbabilityMeasure (ρ.tilted F) ∧
          Integrable (fun u => Real.exp (A u) ^ 2) (ρ.tilted F) ∧
          (∫ u, Real.exp (A u) ^ 2 ∂ρ.tilted F) ≤ D ∧
          Integrable (fun u => Real.exp (A u)) (ρ.tilted F) ∧
          (∫⁻ u, ENNReal.ofReal (Real.exp (A u)) ∂ρ.tilted F) ≤ ENNReal.ofReal D) ∧
        Tendsto (fun N => ∫ u, Real.exp (A u) ∂(νF N).tilted F) atTop
          (𝓝 (∫ u, Real.exp (A u) ∂μ.tilted F)) ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, Real.exp (A u) ∂(νG (Λs j)).tilted F) atTop
            (𝓝 (∫ u, Real.exp (A u) ∂μ.tilted F))) := by
  obtain ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak, -⟩ :=
    shared_reference_reserves_of_fp11 hFP11 p b hp hb σ B η hσ L hL
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak,
    fun m r J K hK => ?_⟩
  obtain ⟨hEF', hPF', hFF', hEG', hPG', hFG', μ', hμ', -, -, hweak', hD⟩ :=
    compact_tilt_moments_of_fp11 hFP11 p b hp hb σ B η hσ L hL m r J K hK
  have heq : μ' = μ := by
    let := hμ
    let := hμ'
    exact ReferenceIndependence.measure_eq_of_physicalH1_test_limits L hL
      (fun N H => ∫ u, H (physicalSobolevEmbedding L hL 1 u)
        ∂fourierLaw σ L hL N (hEF N) (hPF N) (hFF N))
      (fun H => (hweak' 1 H).1) (fun H => (hweak 1 H).1)
  subst μ'
  exact hD

end NlsGge.Signed.Periodic
