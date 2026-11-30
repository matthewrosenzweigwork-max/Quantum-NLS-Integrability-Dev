import NlsGge.InfiniteVolume.Moments.ReferenceReservesGapBounds
import NlsGge.Signed.FiniteGapLimitPsi
import NlsGge.Signed.FiniteTiltsFP05Partial
import NlsGge.InfiniteVolume.Moments.ReferenceReservesNormalizers

/-!
# Partial reference normalizer assembly conditional on complete FP-04

The sole FP-04 hypothesis below is the COMPLETE approved rev3 command, copied
literally with its theorem binders universally quantified. No FP-06 statement
or substitute hypothesis is used. The complete statement is still unproved.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability
open NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FiniteGap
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

/-- The reference finite-gap normalizer has one positive limit on every
exhaustion, a common positive floor for ALL finite sets, and upper bound one.
-/
theorem reference_finiteGap_normalizer_partial_of_FP04
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) :
    ∃ Z c : ℝ, 0 < Z ∧ Z ≤ 1 ∧ 0 < c ∧
      (∀ (Λ : Finset ℤ) (hE : FiniteGapEnergySummable σ L hL Λ),
        c ≤ finiteGapRelNorm σ L hL Λ hE ∧ finiteGapRelNorm σ L hL Λ hE ≤ 1) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        ∀ hE : ∀ k, FiniteGapEnergySummable σ L hL (Λs k),
          Tendsto (fun k => finiteGapRelNorm σ L hL (Λs k) (hE k)) atTop (𝓝 Z)) := by
  have hp0 : 0 < p := by linarith
  have hinv : 1 / p < 1 / 2 := (div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  let s : ℝ := (1 / 2 + (1 - 1 / p)) / 2
  have hs1 : 1 / 2 < s := by dsimp only [s]; linarith
  have hs2 : s < 1 - 1 / p := by dsimp only [s]; linarith
  obtain ⟨Γ, ℓ, Ψ, hΓ, hΓmap, hℓ, hΨm, hΨc, hR, hi, hZ, he, hN, hg, hlim,
      c, hc, hfloor⟩ := hFP04 p b hp hb σ hσ L hL s hs1 hs2
  refine ⟨_, c, hZ.2.1, hZ.2.2, hc, fun Λ hE =>
    ⟨hfloor Λ hE, (finiteGap_relative_partition_pos_le_one hp hb hσ L hL Λ hE).2⟩,
    fun Λs hmono hexh hE => ?_⟩
  choose eg heg using fun k => (he (Λs k)).1
  have hpos : ∀ k, 0 < finiteGapPartition σ L hL (Λs k) (hE k) := fun k => (hg (Λs k)).choose_spec.1
  have hfin : ∀ k, finiteGapPartition σ L hL (Λs k) (hE k) < ⊤ := fun k => (hg (Λs k)).choose_spec.2
  exact (hlim Λs hmono hexh hE hpos hfin eg heg).1


/-- The quarter-decremented OWN-reference normalizers have a single positive
limit ≤1, simultaneously for every reserve index and positive period. The
coefficient bound and curvature margin are uniform in the reserve index. -/
theorem all_index_decremented_finiteGap_normalizers_partial_of_FP04
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) :
    (∀ j : ℕ, IsConvexReferenceWith p b (decrementSeq p b σ j (η / 4))
      (B + η / 4) (3 * η / 4)) ∧
    ∃ Zsub : ∀ L : ℝ, 0 < L → ℕ → ℝ,
      ∀ (L : ℝ) (hL : 0 < L) (j : ℕ),
        0 < Zsub L hL j ∧ Zsub L hL j ≤ 1 ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          ∀ hE : ∀ k, FiniteGapEnergySummable (decrementSeq p b σ j (η / 4)) L hL (Λs k),
            Tendsto (fun k => finiteGapRelNorm (decrementSeq p b σ j (η / 4)) L hL (Λs k) (hE k))
              atTop (𝓝 (Zsub L hL j))) := by
  have hdec := uniform_reference_decrement hp hb hσ
  have h := fun (L : ℝ) (hL : 0 < L) (j : ℕ) =>
    reference_finiteGap_normalizer_partial_of_FP04 hFP04 p b hp hb
      (decrementSeq p b σ j (η / 4)) ⟨_, _, hdec j⟩ L hL
  choose Zsub c hpos hhi hc hbnd hlim using h
  exact ⟨hdec, Zsub, fun L hL j => ⟨hpos L hL j, hhi L hL j, hlim L hL j⟩⟩

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
