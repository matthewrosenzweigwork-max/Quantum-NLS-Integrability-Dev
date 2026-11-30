import NlsGge.InfiniteVolume.Moments.ReferenceReservesFP04Partial
import NlsGge.Signed.FiniteTiltsRealization

/-! Partial MO-13 canonical and scalar finite-gap assembly, conditional on the
complete approved FP-04 and FP-11 statements. Fourier SAME-reference normalizer
limits, the common Fourier/finite-gap normalizer identity, extensive bounds,
and the all-index entropy assembly remain open. FP-06 is not a hypothesis. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability
open NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.FiniteTiltsFP05
open scoped ENNReal
namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

variable (hFP04 : ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
      -- Ψ z = physical Fourier coefficients of the physical field Φ_L⁻¹ z (unit class Φ_1⁻¹(√L z))
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      -- the remainder is a genuine nonnegative absolutely convergent sum of interval-integrable gap terms on
      -- Γ-almost every input (established BEFORE its real `tsum` is consumed), and `e^{-Rz}` is integrable
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      Integrable (fun z => Real.exp (-Rz z)) Γ ∧
      -- Z ∈ (0,1] and the integrand is measurable
      (AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      -- finite active sets: the embedding of active coordinates into H exists, is determined by its coefficients,
      -- and Ψ∘embedding is the actual finite-gap chart's physical Fourier coefficient sequence
      (∀ Λ : Finset ℤ, (∃ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s,
          ∀ z n, coeff (e z) n = extZeroFun Λ z n) ∧
        ∀ e : (Λ → ℂ) → GaussianHilbert (evenSeries σ) L s, (∀ z n, coeff (e z) n = extZeroFun Λ z n) →
          ∀ z n, coeff (Ψ (e z)) n = smoothFourierCoefficients L (finiteGapChart L hL Λ z) n) ∧
      -- finite normalizers identified with the guarded chart partition: for every finite Λ and every energy-summability
      -- witness, the remainder along the coordinate projection is summable at EVERY input, `e^{-R(Φ⁻¹P_Λ z)}` is
      -- integrable, and `Z^{fg}_{S;S,L,Λ} = ∫ e^{-R(Φ_L⁻¹ P_Λ z)} dΓ(z)` (the spec's rewriting by the energy identity)
      (∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        (∀ z : GaussianHilbert (evenSeries σ) L s,
          Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) •
            ℓ (weightedRealProjectionContinuous (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z))) n|)) ∧
        Integrable (fun z => Real.exp (-Rz (weightedRealProjectionContinuous
          (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z))) Γ ∧
        finiteGapRelNorm σ L hL Λ hE = ∫ z, Real.exp (-Rz (weightedRealProjectionContinuous
          (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) Λ z)) ∂Γ) ∧
      -- every finite-gap energy-summability domain and partition integral is established (finite, positive)
      (∀ Λ : Finset ℤ, ∃ hE : FiniteGapEnergySummable σ L hL Λ,
        0 < finiteGapPartition σ L hL Λ hE ∧ finiteGapPartition σ L hL Λ hE < ⊤) ∧
      -- every increasing finite-gap exhaustion
      (∀ Λ : ℕ → Finset ℤ, Monotone Λ → (∀ n : ℤ, ∃ k, n ∈ Λ k) →
        ∀ (hE : ∀ k, FiniteGapEnergySummable σ L hL (Λ k))
          (hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λ k) (hE k))
          (hfin : ∀ k, finiteGapPartition σ L hL (Λ k) (hE k) < ⊤)
          (e : ∀ k, (Λ k → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ k z n, coeff (e k z) n = extZeroFun (Λ k) z n) →
        Tendsto (fun k => finiteGapRelNorm σ L hL (Λ k) (hE k)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun k => ∫ x, G x ∂(Measure.map (fun z => Ψ (e k z))
              (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
            atTop (𝓝 (∫ x, G x ∂μ))) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
          (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
          ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
            Tendsto (fun k => ∫ x, G (ιm x) ∂(Measure.map (fun z => Ψ (e k z))
                (finiteGapCoordinateMeasure σ L hL (Λ k) (hE k) (hpos k) (hfin k))))
              atTop (𝓝 (∫ x, G (ιm x) ∂μ)))) ∧
      -- uniform positive lower bound over ALL finite active sets
      (∃ c : ℝ, 0 < c ∧ ∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        c ≤ finiteGapRelNorm σ L hL Λ hE))

include hFP04

/-- The non-Fourier normalizer portion of MO-13 at fixed physical period.
Both relative partitions use the SAME original σ Gaussian; all finite-gap
exhaustions converge to the SAME Z*M. The canonical measures come from FP-11. -/
theorem all_index_reference_reserves_finiteGap_partial_of_FP04_FP11
    (hFP11 : FP11Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    ∃ (μS : Measure (SmoothPeriodic L)) (Z : ℝ),
      IsProbabilityMeasure μS ∧ 0 < Z ∧ Z ≤ 1 ∧ ∀ P : ℕ →₀ ℝ,
    ∃ (hES : ∀ Λ, FiniteGapEnergySummable σ L hL Λ)
      (hPS : ∀ Λ, 0 < finiteGapPartition σ L hL Λ (hES Λ))
      (hFS : ∀ Λ, finiteGapPartition σ L hL Λ (hES Λ) < ⊤)
      (hEP : ∀ Λ, FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ)
      (hPP : ∀ Λ, 0 < finiteGapPartition (fun j => σ j + P j) L hL Λ (hEP Λ))
      (hFP : ∀ Λ, finiteGapPartition (fun j => σ j + P j) L hL Λ (hEP Λ) < ⊤),
    let νS := fun Λ => finiteGapLaw σ L hL Λ (hES Λ) (hPS Λ) (hFS Λ)
    let νP := fun Λ => finiteGapLaw (fun j => σ j + P j) L hL Λ (hEP Λ) (hPP Λ) (hFP Λ)
    let F := fun u : SmoothPeriodic L => -polyCharge P L u
    ∃ μP : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μP ∧
      (∀ Λ, IsProbabilityMeasure (νS Λ) ∧ IsProbabilityMeasure (νP Λ)) ∧
      Integrable (fun u => Real.exp (F u)) μS ∧
      let M := ∫ u, Real.exp (F u) ∂μS
      0 < M ∧
      μP = (ENNReal.ofReal M)⁻¹ • μS.withDensity (fun u => ENNReal.ofReal (Real.exp (F u))) ∧
      ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => finiteGapRelNorm σ L hL (Λs k) (hES (Λs k))) atTop (𝓝 Z) ∧
        Tendsto (fun k => (finiteGapPartition (fun j => σ j + P j) L hL (Λs k) (hEP (Λs k))).toReal /
          ∏ n ∈ Λs k, Real.pi / evenSeries σ (physicalFrequency L n)) atTop (𝓝 (Z * M)) ∧
        ∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νS (Λs k)) atTop
            (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μS)) ∧
          Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νP (Λs k)) atTop
            (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μP)) := by
  obtain ⟨B, η, hW⟩ := hσ
  have hσ : IsConvexReference p b σ := ⟨B, η, hW⟩
  obtain ⟨hESF0, hPSF0, hFSF0, hESG0, hPSG0, hFSG0, μ0, hμ0, hweak0, -⟩ :=
    FiniteTilts.shared_physical_canonical_limits_of_FP11 hFP11 p b hp hb σ B η hW L hL
  obtain ⟨Z, c, hZ, hZhi, -, -, hZlim⟩ :=
    reference_finiteGap_normalizer_partial_of_FP04 hFP04 p b hp hb σ hσ L hL
  refine ⟨μ0, Z, hμ0, hZ, hZhi, fun P => ?_⟩
  obtain ⟨hESF, hPSF, hFSF, hEPF, hPPF, hFPF, hES, hPS, hFS, hEP, hPP, hFP,
      μS, μP, hμS, hμP, hνF, hνG, hi, hM, hμeq, hweak, hratioF, hratioG, hui⟩ :=
    FiniteTiltsFP05.finite_polynomial_tilt_partial_of_FP11 hFP11 p b hp hb σ hσ L hL P
  have heq : μS = μ0 := by
    let := hμS
    let := hμ0
    exact ReferenceIndependence.measure_eq_of_physicalH1_test_limits L hL
      (fun N H => ∫ u, H (physicalSobolevEmbedding L hL 1 u)
        ∂CP7FP11Probe.fourierLaw σ L hL N (hESF0 N) (hPSF0 N) (hFSF0 N))
      (fun H => (hweak 1 H).1) (fun H => (hweak0 1 H).1)
  subst μS
  refine ⟨hES, hPS, hFS, hEP, hPP, hFP, μP, hμP,
    hνG, hi, hM, hμeq, fun Λs hmono hexh => ?_⟩
  have hz := hZlim Λs hmono hexh (fun k => hES (Λs k))
  refine ⟨hz, ?_, fun m H => (hweak m H).2.2 Λs hmono hexh⟩
  have ht := hz.mul (hratioG Λs hmono hexh)
  apply ht.congr
  intro k
  unfold finiteGapRelNorm
  have hn : (finiteGapPartition σ L hL (Λs k) (hES (Λs k))).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hPS (Λs k)).ne' (hFS (Λs k)).ne).ne'
  change (_ / _) * (_ / _) = _ / _
  field_simp [hn]
  simp only [physicalFrequency, mul_comm Real.pi (2 : ℝ)]

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
