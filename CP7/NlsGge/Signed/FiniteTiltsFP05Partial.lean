import NlsGge.Signed.FiniteTiltsFP05Reserve
import NlsGge.Signed.FiniteTiltsPhysical
import NlsGge.InfiniteVolume.Moments.ReferenceReservesPhysical

/-!
# PARTIAL `thm:FP-05`, conditional on the approved FP-11 statement (hard-chain, round 42)

`finite_polynomial_tilt_partial_of_FP11` proves, for a convex reference `σ` and a finite real polynomial `P`
(`β = σ + P`), the FP-05 conjuncts that do NOT involve FP-06 objects, in FP-05's conjunct shapes:
guards of all four families (FP-02), the reference law `μ_S` (FP-11), `M_{P,L} = E_{μ_S} e^{-G_P} > 0`,
`μ_P = M⁻¹ e^{-G_P} μ_S` (conjuncts 1–4, 11, 12, 14), the Sobolev convergence of ALL four families at every order
(conjunct 24), the relative-normalizer limits `Z_{β}/Z_{σ} → M` along Fourier cutoffs and every exhaustion, and the
uniform-integrability conjunct (26).
OPEN (need FP-06, which has NO approved statement; no FP-06 hypothesis is used anywhere):
* conjuncts 5–10, 13, 15–20: the reference likelihood `f_S`, `f_P`, `Z_S`, their measurability/positivity/integrability,
  `μ_S = Z_S⁻¹ f_S γ`, the density relation, the coefficient-law formula, the likelihood integrability and `L¹` limits;
* conjuncts 21–23: `Z^F_{S,L,N} → Z_S`, `Z^F_{S+P} → Z_S M`, finite-gap normalizer limits (we prove the RATIO limits);
* conjunct 25: the weighted-space laws `ρ`.
Objects: the hierarchy's built literal `CP7FP11Probe` copies (`fourierLaw`, …), verbatim-identical to `CP7FP05Probe`.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FiniteTiltsFP05

open NlsGge.Signed.Periodic.CP7FP11Probe

noncomputable section

theorem finite_polynomial_tilt_partial_of_FP11 (hFP11 : FP11Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) :
    let β : ℕ → ℝ := fun j => σ j + P j
    let G : SmoothPeriodic L → ℝ := polyCharge P L
    ∃ (hES : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPS : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hES N))
      (hFS : ∀ N : ℕ, fourierPartition σ L hL N (hES N) < ⊤)
      (hEP : ∀ N : ℕ, FourierEnergySummable β L hL N)
      (hPP : ∀ N : ℕ, 0 < fourierPartition β L hL N (hEP N))
      (hFP : ∀ N : ℕ, fourierPartition β L hL N (hEP N) < ⊤)
      (hGS : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hGPS : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ))
      (hGFS : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ) < ⊤)
      (hGP : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable β L hL Λ)
      (hGPP : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition β L hL Λ (hGP Λ))
      (hGFP : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition β L hL Λ (hGP Λ) < ⊤),
    let νSF := fun N => fourierLaw σ L hL N (hES N) (hPS N) (hFS N)
    let νPF := fun N => fourierLaw β L hL N (hEP N) (hPP N) (hFP N)
    let νSG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)
    let νPG := fun Λ => FiniteGap.finiteGapLaw β L hL Λ (hGP Λ) (hGPP Λ) (hGFP Λ)
    ∃ (μS μP : Measure (SmoothPeriodic L)),
      IsProbabilityMeasure μS ∧ IsProbabilityMeasure μP ∧
      (∀ N, IsProbabilityMeasure (νSF N) ∧ IsProbabilityMeasure (νPF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νSG Λ) ∧ IsProbabilityMeasure (νPG Λ)) ∧
      let M : ℝ := ∫ u, Real.exp (-G u) ∂μS
      Integrable (fun u => Real.exp (-G u)) μS ∧ 0 < M ∧
      μP = (ENNReal.ofReal M)⁻¹ • μS.withDensity (fun u => ENNReal.ofReal (Real.exp (-G u))) ∧
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νSF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νSG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νPG (Λs k))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP))) ∧
      Tendsto (fun N => (fourierPartition β L hL N (hEP N)).toReal / (fourierPartition σ L hL N (hES N)).toReal)
        atTop (𝓝 M) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => (FiniteGap.finiteGapPartition β L hL (Λs k) (hGP (Λs k))).toReal /
            (FiniteGap.finiteGapPartition σ L hL (Λs k) (hGS (Λs k))).toReal) atTop (𝓝 M)) ∧
      (∀ q : ℝ, 0 < q →
        let w : SmoothPeriodic L → ℝ := fun u => Real.exp (q * |G u|)
        Integrable w μS ∧
        (∀ N, Integrable w (νSF N)) ∧ (∀ Λ, Integrable w (νSG Λ)) ∧
        (∃ C : ℝ, (∫ u, w u ∂μS) ≤ C ∧
          (∀ N, (∫ u, w u ∂νSF N) ≤ C) ∧ (∀ Λ, (∫ u, w u ∂νSG Λ) ≤ C)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          (∀ N, (∫ u in {u | R < w u}, w u ∂νSF N) ≤ ε) ∧
          (∀ Λ, (∫ u in {u | R < w u}, w u ∂νSG Λ) ≤ ε))) := by
  intro β G
  obtain ⟨B, η, hW⟩ := hσ
  obtain ⟨hES, hPS, hFS, hGS, hGPS, hGFS, μS, hμS, hνSF, hνSG, hconv, hres⟩ :=
    reserve_data_of_FP11 hFP11 p b hp hb σ B η hW L hL P
  have hσ : IsConvexReference p b σ := ⟨B, η, hW⟩
  have gF := fun N => NlsGge.InfiniteVolume.Moments.ReferenceReserves.fourier_partition_guards hp hb σ hσ P L hL N
  have hEP : ∀ N, FourierEnergySummable β L hL N := fun N => (gF N).1
  have hPP : ∀ N, 0 < fourierPartition β L hL N (hEP N) := fun N => (gF N).2.1
  have hFP : ∀ N, fourierPartition β L hL N (hEP N) < ⊤ := fun N => (gF N).2.2
  choose hGP hGPP hGFP using fun Λ =>
    NlsGge.InfiniteVolume.Moments.ReferenceReserves.finiteGap_partition_guards hp hb σ hσ P L hL Λ
  -- exact finite tilt identities (hierarchy, FiniteTilts)
  have tF := fun N => FiniteTilts.fourier_canonical_tilt σ P L hL N (hES N) (hEP N) (hPS N) (hFS N)
    (hPP N) (hFP N)
  have tG := fun Λ => FiniteTilts.finiteGap_canonical_tilt σ P L hL Λ (hGS Λ) (hGP Λ) (hGPS Λ) (hGFS Λ)
    (hGPP Λ) (hGFP Λ)
  dsimp only at tF tG
  haveI := hμS
  haveI : ∀ N, IsProbabilityMeasure (fourierLaw σ L hL N (hES N) (hPS N) (hFS N)) := hνSF
  haveI : ∀ Λ, IsProbabilityMeasure (FiniteGap.finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)) := hνSG
  obtain ⟨K1, -, hK1μ, -, -⟩ := hres 1 zero_le_one
  obtain ⟨K2, hK2, hK2μ, hK2F, hK2G⟩ := hres 2 zero_le_two
  have hGeq : (fun u : SmoothPeriodic L => -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun)) =
      fun u => -G u := rfl
  have hiμ : Integrable (fun u => Real.exp (-G u)) μS :=
    (by simpa only [one_mul] using hK1μ.1 : Integrable (fun u => Real.exp (|G u|)) μS).mono'
      (Real.measurable_exp.comp (measurable_polyCharge P L).neg).aestronglyMeasurable
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.2 (neg_le_abs _))
  let μP := μS.tilted (fun u => -G u)
  have hμP : IsProbabilityMeasure μP := isProbabilityMeasure_tilted hiμ
  have hweakF : ∀ (M : ℕ) (H : BoundedContinuousFunction (PeriodicSobolev L M) ℝ),
      Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL M u)
        ∂fourierLaw σ L hL n (hES n) (hPS n) (hFS n)) atTop
        (𝓝 (∫ u, H (physicalSobolevEmbedding L hL M u) ∂μS)) := fun M H => (hconv M H).1
  refine ⟨hES, hPS, hFS, hEP, hPP, hFP, hGS, hGPS, hGFS, hGP, hGPP, hGFP, μS, μP, hμS, hμP,
    fun N => ⟨hνSF N, (tF N).2.1⟩, fun Λ => ⟨hνSG Λ, (tG Λ).2.1⟩, hiμ, integral_exp_pos hiμ,
    FiniteTilts.tilted_eq_normalized μS _ hiμ, fun m H => ⟨(hconv m H).1, ?_, fun Λs hmono hexh =>
      ⟨(hconv m H).2 Λs hmono hexh, ?_⟩⟩, ?_, fun Λs hmono hexh => ?_, fun q hq => ?_⟩
  · -- tilted Fourier laws
    have h := tendsto_polyTilt' hL P _ μS hweakF K2 hK2 (fun N => (hK2F N).1) (fun N => (hK2F N).2) m H
    exact h.congr fun N =>
      (congrArg (fun ν => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂ν) (tF N).2.2.2.2.2).symm
  · haveI : ∀ k, IsProbabilityMeasure
        (FiniteGap.finiteGapLaw σ L hL (Λs k) (hGS (Λs k)) (hGPS (Λs k)) (hGFS (Λs k))) := fun k => hνSG _
    have h := tendsto_polyTilt' hL P _ μS (fun M H' => (hconv M H').2 Λs hmono hexh) K2 hK2
      (fun k => (hK2G _).1) (fun k => (hK2G _).2) m H
    exact h.congr fun k =>
      (congrArg (fun ν => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂ν) (tG (Λs k)).2.2.2.2.2).symm
  · have h := tendsto_polyExp hL P _ μS hweakF K2 hK2 (fun N => (hK2F N).1) (fun N => (hK2F N).2)
    exact h.congr fun N => (tF N).2.2.2.2.1
  · haveI : ∀ k, IsProbabilityMeasure
        (FiniteGap.finiteGapLaw σ L hL (Λs k) (hGS (Λs k)) (hGPS (Λs k)) (hGFS (Λs k))) := fun k => hνSG _
    have h := tendsto_polyExp hL P _ μS (fun M H' => (hconv M H').2 Λs hmono hexh) K2 hK2
      (fun k => (hK2G _).1) (fun k => (hK2G _).2)
    exact h.congr fun k => (tG (Λs k)).2.2.2.2.1
  · -- uniform integrability
    obtain ⟨Kq, -, hKqμ, hKqF, hKqG⟩ := hres q hq.le
    obtain ⟨K2q, hK2q, -, hK2qF, hK2qG⟩ := hres (2 * q) (by positivity)
    have hwm : Measurable (fun u => Real.exp (q * |G u|)) :=
      Real.measurable_exp.comp ((measurable_polyCharge P L).abs.const_mul q)
    have hsq : ∀ u, Real.exp (q * |G u|) ^ 2 = Real.exp (2 * q * |G u|) := fun u => by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    refine ⟨hKqμ.1, fun N => (hKqF N).1, fun Λ => (hKqG Λ).1, ⟨Kq, hKqμ.2, fun N => (hKqF N).2,
      fun Λ => (hKqG Λ).2⟩, fun ε hε => ⟨K2q / ε + 1, by positivity, fun N => ?_, fun Λ => ?_⟩⟩
    · have hint : Integrable (fun u => Real.exp (q * |G u|) ^ 2)
          (fourierLaw σ L hL N (hES N) (hPS N) (hFS N)) := by simp_rw [hsq]; exact (hK2qF N).1
      refine (setIntegral_gt_le _ _ hwm (fun _ => Real.exp_nonneg _) hint _ (by positivity)).trans ?_
      have hb2 : (∫ u, Real.exp (q * |G u|) ^ 2 ∂fourierLaw σ L hL N (hES N) (hPS N) (hFS N)) ≤ K2q := by
        simp_rw [hsq]; exact (hK2qF N).2
      calc (K2q / ε + 1)⁻¹ * _ ≤ (K2q / ε + 1)⁻¹ * K2q :=
            mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ ≤ ε := by
            rw [inv_mul_le_iff₀ (by positivity)]
            have : K2q = ε * (K2q / ε) := by field_simp
            nlinarith
    · have hint : Integrable (fun u => Real.exp (q * |G u|) ^ 2)
          (FiniteGap.finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ)) := by simp_rw [hsq]; exact (hK2qG Λ).1
      refine (setIntegral_gt_le _ _ hwm (fun _ => Real.exp_nonneg _) hint _ (by positivity)).trans ?_
      have hb2 : (∫ u, Real.exp (q * |G u|) ^ 2 ∂FiniteGap.finiteGapLaw σ L hL Λ (hGS Λ) (hGPS Λ) (hGFS Λ))
          ≤ K2q := by simp_rw [hsq]; exact (hK2qG Λ).2
      calc (K2q / ε + 1)⁻¹ * _ ≤ (K2q / ε + 1)⁻¹ * K2q :=
            mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ ≤ ε := by
            rw [inv_mul_le_iff₀ (by positivity)]
            have : K2q = ε * (K2q / ε) := by field_simp
            nlinarith

end

end NlsGge.Signed.Periodic.FiniteTiltsFP05
