import NlsGge.Signed.FiniteTiltsRealization
import NlsGge.Signed.FixedChargeReservesShared

/-!
# Partial MO-04: physical compact tilt moments from complete FP-11

One reference law is selected before all finite supports and compact parameter
sets. The moment statements concern the actual full-energy Fourier and finite-gap
laws for σ+P. This fixed-period partial assembly does not assert the extensive
logarithmic bound or the full admissible-base MO-04 root. No FP-06 input is used.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal
namespace NlsGge.Signed.Periodic.FiniteTilts
open CP7FP11Probe FiniteTiltsFP05

/-- Literal finite coefficient vectors evaluate on the complete charges. -/
theorem polyCharge_fin_coefficients (m : ℕ) (a : Fin (m + 1) → ℝ)
    (L : ℝ) (u : SmoothPeriodic L) :
    polyCharge (∑ i : Fin (m + 1), Finsupp.single i.val (a i)) L u =
      ∑ i : Fin (m + 1), a i * periodCharge i.val L u.val.toFun := by
  change (∑ i : Fin (m + 1), Finsupp.single i.val (a i)).sum
    (fun j c => c * periodCharge j L u.val.toFun) = _
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finset.sum_congr rfl (fun i _ => Finsupp.sum_single_index (zero_mul _))

/-- Non-extensive compact fixed-period MO-04 conclusions on the actual
physical approximations, conditional on COMPLETE FP-11. The reference measure
precedes ALL compact parameter sets; D precedes every parameter and cutoff. -/
theorem fixed_charge_exponential_moments_compact_reference_partial_of_FP11
    (hFP11 : FP11Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (B η : ℝ) (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) :
    ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧
      ∀ (m r : ℕ) (J : Fin r → ℕ)
        (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))), IsCompact K →
      ∃ D : ℝ, 0 < D ∧ ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
        let P : ℕ →₀ ℝ := ∑ i : Fin (m + 1), Finsupp.single i.val (a.1 i)
        let F := fun u : SmoothPeriodic L => -polyCharge P L u
        let w := fun u : SmoothPeriodic L =>
          Real.exp (∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun)
        ∃ (hEF : ∀ N, FourierEnergySummable (fun j => σ j + P j) L hL N)
          (hPF : ∀ N, 0 < fourierPartition (fun j => σ j + P j) L hL N (hEF N))
          (hFF : ∀ N, fourierPartition (fun j => σ j + P j) L hL N (hEF N) < ⊤)
          (hEG : ∀ Λ, FiniteGap.FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ)
          (hPG : ∀ Λ, 0 < FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ (hEG Λ))
          (hFG : ∀ Λ, FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ (hEG Λ) < ⊤),
        let νF := fun N => fourierLaw (fun j => σ j + P j) L hL N (hEF N) (hPF N) (hFF N)
        let νG := fun Λ => FiniteGap.finiteGapLaw (fun j => σ j + P j) L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
        Integrable (fun u => Real.exp (F u)) μ ∧ 0 < ∫ u, Real.exp (F u) ∂μ ∧
        IsProbabilityMeasure (μ.tilted F) ∧
        (∀ N, IsProbabilityMeasure (νF N)) ∧ (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
        Measurable w ∧ Integrable w (μ.tilted F) ∧
        (∀ N, Integrable w (νF N)) ∧ (∀ Λ, Integrable w (νG Λ)) ∧
        (∫⁻ u, ENNReal.ofReal (w u) ∂μ.tilted F) ≤ ENNReal.ofReal D ∧
        (∀ N, (∫⁻ u, ENNReal.ofReal (w u) ∂νF N) ≤ ENNReal.ofReal D) ∧
        (∀ Λ, (∫⁻ u, ENNReal.ofReal (w u) ∂νG Λ) ≤ ENNReal.ofReal D) ∧
        0 < ∫ u, w u ∂μ.tilted F ∧
        Tendsto (fun N => ∫ u, w u ∂νF N) atTop (𝓝 (∫ u, w u ∂μ.tilted F)) ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, w u ∂νG (Λs k)) atTop (𝓝 (∫ u, w u ∂μ.tilted F))) := by
  obtain ⟨hESF, hPSF, hFSF, hESG, hPSG, hFSG, μ, hμ, hweak, hP⟩ :=
    shared_physical_canonical_limits_of_FP11 hFP11 p b hp hb σ B η hσ L hL
  let := hμ
  obtain ⟨hESF', hPSF', hFSF', hESG', hPSG', hFSG', μ', hμ', -, -, hweak', hcompact⟩ :=
    shared_compact_tilt_moments_of_fp11 hFP11 p b hp hb σ B η hσ L hL
  have heq : μ' = μ := by
    let := hμ'
    exact ReferenceIndependence.measure_eq_of_physicalH1_test_limits L hL
      (fun N H => ∫ u, H (physicalSobolevEmbedding L hL 1 u)
        ∂fourierLaw σ L hL N (hESF N) (hPSF N) (hFSF N))
      (fun H => (hweak' 1 H).1) (fun H => (hweak 1 H).1)
  subst μ'
  refine ⟨μ, hμ, fun m r J K hK => ?_⟩
  obtain ⟨D, hD, hDa⟩ := hcompact m r J K hK
  refine ⟨D, hD, fun a ha ht => ?_⟩
  intro P F w
  obtain ⟨hEF, hPF, hFF, hEG, hPG, hFG, -, hi, hpos, -, hprob, hprobF, hprobG, -⟩ := hP P
  have hF : (fun u : SmoothPeriodic L =>
      -(∑ i : Fin (m + 1), a.1 i * periodCharge i.val L u.val.toFun)) = F :=
    funext (fun u => congrArg Neg.neg (polyCharge_fin_coefficients m a.1 L u).symm)
  have h := hDa a ha ht
  dsimp only at h
  rw [hF] at h
  have heF : ∀ N,
      (fourierLaw σ L hL N (hESF' N) (hPSF' N) (hFSF' N)).tilted F =
        fourierLaw (fun j => σ j + P j) L hL N (hEF N) (hPF N) (hFF N) := fun N =>
    (fourier_canonical_tilt σ P L hL N (hESF' N) (hEF N) (hPSF' N) (hFSF' N) (hPF N) (hFF N)).2.2.2.2.2.symm
  have heG : ∀ Λ,
      (FiniteGap.finiteGapLaw σ L hL Λ (hESG' Λ) (hPSG' Λ) (hFSG' Λ)).tilted F =
        FiniteGap.finiteGapLaw (fun j => σ j + P j) L hL Λ (hEG Λ) (hPG Λ) (hFG Λ) := fun Λ =>
    (finiteGap_canonical_tilt σ P L hL Λ (hESG' Λ) (hEG Λ) (hPSG' Λ) (hFSG' Λ) (hPG Λ) (hFG Λ)).2.2.2.2.2.symm
  have hμb := h.1 μ (Or.inl rfl)
  have hFb := fun N => h.1 (fourierLaw σ L hL N (hESF' N) (hPSF' N) (hFSF' N))
    (Or.inr (Or.inl ⟨N, rfl⟩))
  have hGb := fun Λ => h.1 (FiniteGap.finiteGapLaw σ L hL Λ (hESG' Λ) (hPSG' Λ) (hFSG' Λ))
    (Or.inr (Or.inr ⟨Λ, rfl⟩))
  have hwm : Measurable w := Real.measurable_exp.comp (Finset.measurable_sum Finset.univ
    (fun i _ => ((FiniteGap.measurable_periodCharge_smoothLocal L (J i)).comp
      measurable_subtype_coe).const_mul (a.2 i)))
  let := hprob
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, hi, hpos, hprob, hprobF, hprobG,
    hwm, hμb.2.2.2.2.2.2.1, ?_, ?_, hμb.2.2.2.2.2.2.2, ?_, ?_,
    integral_exp_pos hμb.2.2.2.2.2.2.1, ?_, fun Λs hmono hexh => ?_⟩
  · intro N
    simpa only [heF N] using (hFb N).2.2.2.2.2.2.1
  · intro Λ
    simpa only [heG Λ] using (hGb Λ).2.2.2.2.2.2.1
  · intro N
    simpa only [heF N] using (hFb N).2.2.2.2.2.2.2
  · intro Λ
    simpa only [heG Λ] using (hGb Λ).2.2.2.2.2.2.2
  · exact h.2.1.congr (fun N => congrArg (fun ν : Measure (SmoothPeriodic L) => ∫ u, w u ∂ν) (heF N))
  · exact (h.2.2 Λs hmono hexh).congr
      (fun k => congrArg (fun ν : Measure (SmoothPeriodic L) => ∫ u, w u ∂ν) (heG (Λs k)))

end NlsGge.Signed.Periodic.FiniteTilts
