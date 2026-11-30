import NlsGge.Signed.FixedChargeReservesShared
import NlsGge.Signed.FiniteTiltsPhysical
import NlsGge.Signed.FiniteTiltsFP05Reserve

/-!
# Conditional realization of the physical canonical tilt family

The only unproved mathematical input is the complete approved FP-11 statement.
Its common reference law is selected before every finite real polynomial. The
FP-02 guards and the exact finite-plane tilt identities identify the actual
Fourier and finite-gap approximations of each corrected symbol. No claim of
FP-11, MO-04, MO-13 or extensive normalizer bounds is made here.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FiniteTilts
open CP7FP11Probe FiniteTiltsFP05

/-- One reference law carries the uniform absolute-polynomial reserves for
EVERY finite polynomial and every finite nonnegative strength. The input is
exactly the approved FP-11 proposition; this is conditional supporting work. -/
theorem shared_polynomial_reserve_data_of_FP11 (hFP11 : FP11Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) :
    ∃ (hEF : ∀ N, FourierEnergySummable σ L hL N)
      (hPF : ∀ N, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧ (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      (∀ m (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ),
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      ∀ (P : ℕ →₀ ℝ) (q : ℝ), 0 ≤ q → ∃ K : ℝ, 0 ≤ K ∧
        (Integrable (fun u => Real.exp (q * |polyCharge P L u|)) μ ∧
          (∫ u, Real.exp (q * |polyCharge P L u|) ∂μ) ≤ K) ∧
        (∀ N, Integrable (fun u => Real.exp (q * |polyCharge P L u|)) (νF N) ∧
          (∫ u, Real.exp (q * |polyCharge P L u|) ∂νF N) ≤ K) ∧
        (∀ Λ, Integrable (fun u => Real.exp (q * |polyCharge P L u|)) (νG Λ) ∧
          (∫ u, Real.exp (q * |polyCharge P L u|) ∂νG Λ) ≤ K) := by
  obtain ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak, -⟩ :=
    shared_reference_reserves_of_fp11 hFP11 p b hp hb σ B η hσ L hL
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak, fun P q hq => ?_⟩
  obtain ⟨hEF', hPF', hFF', hEG', hPG', hFG', μ', hμ', -, -, hweak', hres⟩ :=
    reserve_data_of_FP11 hFP11 p b hp hb σ B η hσ L hL P
  have heq : μ' = μ := by
    let := hμ
    let := hμ'
    exact ReferenceIndependence.measure_eq_of_physicalH1_test_limits L hL
      (fun N H => ∫ u, H (physicalSobolevEmbedding L hL 1 u)
        ∂fourierLaw σ L hL N (hEF N) (hPF N) (hFF N))
      (fun H => (hweak' 1 H).1) (fun H => (hweak 1 H).1)
  subst μ'
  exact hres q hq

/-- The SAME reference law generates the actual physical canonical limits of
all finite real corrections. The normalizing expectations converge under both
reference approximation schemes; no convergence of relative partitions is
assumed or asserted. All witnesses precede reciprocal use. -/
theorem shared_physical_canonical_limits_of_FP11 (hFP11 : FP11Statement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) :
    ∃ (hEF : ∀ N, FourierEnergySummable σ L hL N)
      (hPF : ∀ N, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
      (∀ m (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ),
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      ∀ P : ℕ →₀ ℝ,
      ∃ (hEPF : ∀ N, FourierEnergySummable (fun j => σ j + P j) L hL N)
        (hPPF : ∀ N, 0 < fourierPartition (fun j => σ j + P j) L hL N (hEPF N))
        (hFPF : ∀ N, fourierPartition (fun j => σ j + P j) L hL N (hEPF N) < ⊤)
        (hEPG : ∀ Λ, FiniteGap.FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ)
        (hPPG : ∀ Λ, 0 < FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ (hEPG Λ))
        (hFPG : ∀ Λ, FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ (hEPG Λ) < ⊤),
      let F := fun u : SmoothPeriodic L => -polyCharge P L u
      let M := ∫ u, Real.exp (F u) ∂μ
      let μP := μ.tilted F
      let νPF := fun N => fourierLaw (fun j => σ j + P j) L hL N (hEPF N) (hPPF N) (hFPF N)
      let νPG := fun Λ => FiniteGap.finiteGapLaw (fun j => σ j + P j) L hL Λ
        (hEPG Λ) (hPPG Λ) (hFPG Λ)
      Measurable F ∧ Integrable (fun u => Real.exp (F u)) μ ∧ 0 < M ∧
      μP = (ENNReal.ofReal M)⁻¹ • μ.withDensity (fun u => ENNReal.ofReal (Real.exp (F u))) ∧
      IsProbabilityMeasure μP ∧ (∀ N, IsProbabilityMeasure (νPF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νPG Λ)) ∧
      (∀ q : ℝ, 0 ≤ q → Integrable (fun u => Real.exp (q * |polyCharge P L u|)) μ) ∧
      Tendsto (fun N => ∫ u, Real.exp (F u) ∂νF N) atTop (𝓝 M) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => ∫ u, Real.exp (F u) ∂νG (Λs k)) atTop (𝓝 M)) ∧
      (∀ m (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ),
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP))) := by
  classical
  obtain ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak, hres⟩ :=
    shared_polynomial_reserve_data_of_FP11 hFP11 p b hp hb σ B η hσ L hL
  let := hμ
  let := hνF
  let := hνG
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hweak, fun P => ?_⟩
  choose hEPF hPPF hFPF using
    (fun N => NlsGge.InfiniteVolume.Moments.ReferenceReserves.fourier_partition_guards
      hp hb σ ⟨B, η, hσ⟩ P L hL N)
  choose hEPG hPPG hFPG using
    (fun Λ => NlsGge.InfiniteVolume.Moments.ReferenceReserves.finiteGap_partition_guards
      hp hb σ ⟨B, η, hσ⟩ P L hL Λ)
  have hF := fun N => fourier_canonical_tilt σ P L hL N
    (hEF N) (hEPF N) (hPF N) (hFF N) (hPPF N) (hFPF N)
  have hG := fun Λ => finiteGap_canonical_tilt σ P L hL Λ
    (hEG Λ) (hEPG Λ) (hPG Λ) (hFG Λ) (hPPG Λ) (hFPG Λ)
  have habs : Integrable (fun u => Real.exp |polyCharge P L u|) μ := by
    simpa only [one_mul] using (hres P 1 zero_le_one).choose_spec.2.1.1
  have hi : Integrable (fun u => Real.exp (-polyCharge P L u)) μ :=
    habs.mono' (Real.measurable_exp.comp (measurable_polyCharge P L).neg).aestronglyMeasurable
      (ae_of_all μ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (neg_le_abs _))
  obtain ⟨K, hK, -, hRF, hRG⟩ := hres P 2 zero_le_two
  refine ⟨hEPF, hPPF, hFPF, hEPG, hPPG, hFPG,
    (measurable_polyCharge P L).neg, hi, integral_exp_pos hi,
    tilted_eq_normalized μ _ hi, isProbabilityMeasure_tilted hi,
    fun N => (hF N).2.1, fun Λ => (hG Λ).2.1,
    fun q hq => (hres P q hq).choose_spec.2.1.1, ?_, ?_, ?_⟩
  · exact tendsto_polyExp hL P _ μ (fun m H => (hweak m H).1)
      K hK (fun N => (hRF N).1) (fun N => (hRF N).2)
  · intro Λs hmono hexh
    let : ∀ k, IsProbabilityMeasure
        (FiniteGap.finiteGapLaw σ L hL (Λs k) (hEG (Λs k)) (hPG (Λs k)) (hFG (Λs k))) :=
      fun k => hνG (Λs k)
    exact tendsto_polyExp hL P _ μ (fun m H => (hweak m H).2 Λs hmono hexh)
      K hK (fun k => (hRG (Λs k)).1) (fun k => (hRG (Λs k)).2)
  · intro m H
    constructor
    · have ht := tendsto_polyTilt' hL P _ μ (fun m H => (hweak m H).1)
        K hK (fun N => (hRF N).1) (fun N => (hRF N).2) m H
      exact ht.congr (fun N => congrArg
        (fun ρ : Measure (SmoothPeriodic L) => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂ρ)
        (hF N).2.2.2.2.2.symm)
    · intro Λs hmono hexh
      let : ∀ k, IsProbabilityMeasure
          (FiniteGap.finiteGapLaw σ L hL (Λs k) (hEG (Λs k)) (hPG (Λs k)) (hFG (Λs k))) :=
        fun k => hνG (Λs k)
      have ht := tendsto_polyTilt' hL P _ μ (fun m H => (hweak m H).2 Λs hmono hexh)
        K hK (fun k => (hRG (Λs k)).1) (fun k => (hRG (Λs k)).2) m H
      exact ht.congr (fun k => congrArg
        (fun ρ : Measure (SmoothPeriodic L) => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂ρ)
        (hG (Λs k)).2.2.2.2.2.symm)

end NlsGge.Signed.Periodic.FiniteTilts
