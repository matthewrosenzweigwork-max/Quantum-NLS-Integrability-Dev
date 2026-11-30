import NlsGge.Signed.FiniteGapLimitLower
import NlsGge.Signed.GaussianSupport
import NlsGge.Signed.FixedChargeRoot.Props
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChart
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Spectral.ActualSpectralRemainderE02_38
import NlsGge.Birkhoff.BirkhoffInput38
import NlsGge.Sobolev.PhysicalProjection

set_option autoImplicit false
noncomputable section

/-! ===== Round 95 (hard-chain), part F: `thm:FP-04` with the rev3 literal type (byte copy of the theorem

type-equality witness against `FixedChargeRoot.FP04Statement`. -/

namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

/-- `thm:FP-04`.  `H` is the weighted Birkhoff/Fourier coordinate space `𝓔_s ≅ 𝓕⁻¹𝓔_s` in orthonormal physical
Fourier coefficients, `1/2 < s < 1 − 1/p`. -/
theorem finite_gap_limit (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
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
        c ≤ finiteGapRelNorm σ L hL Λ hE) := by
  letI hFact : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  obtain ⟨hS0, hrest⟩ := gaussian_support p b hp hb σ hσ L hL s hs1
  dsimp only at hrest
  obtain ⟨-, -, -, -, -, hEx⟩ := hrest
  obtain ⟨Γ, hP, -⟩ := hEx
  obtain ⟨hΓp, hΓm, -, -, -, hball, -⟩ := hP
  haveI := hΓp
  obtain ⟨ℓ, hℓ⟩ := ell_exists (σ := σ) (by linarith) hb hσ L s (by linarith)
  obtain ⟨Ψ, hΨm, hΨ⟩ := psi_exists hp hb hσ L hL s hs1 hs2 ℓ hℓ
  have hRc := FP04HC.remainder_continuous hp hb hσ L hL s hs1 hs2 ℓ hℓ Ψ hΨ
  have hR0 : ∀ z, 0 ≤ remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) :=
    fun z => (FP04HC.remainder_props hp hb hσ L hL s hs1 hs2 ℓ Ψ hΨ z).2.2
  obtain ⟨hZ0, hZ1⟩ := NlsGge.Signed.FiniteGapAux.normalizer_pos_le_one Γ hRc.measurable.aemeasurable
    (Eventually.of_forall hR0)
  refine ⟨Γ, ℓ, Ψ, hΓp, hΓm, hℓ, hΨm, hΨ, ?_⟩
  refine ⟨Eventually.of_forall fun z => FP04HC.remainder_props hp hb hσ L hL s hs1 hs2 ℓ Ψ hΨ z,
    NlsGge.Signed.FiniteGapAux.integrable_exp_neg_of_nonneg Γ hRc.measurable.aemeasurable
      (Eventually.of_forall hR0),
    ⟨hRc.measurable.aemeasurable, hZ0, hZ1⟩,
    fun Λ => ⟨embed_exists L s Λ, fun e he z n => psi_embed (p := p) (b := b) L hL s ℓ hℓ Ψ hΨ Λ e he z n⟩,
    fun Λ hE => finiteGap_relNorm_eq hp hb hσ L hL s Γ hΓm ℓ hℓ Λ hE,
    fun Λ => finiteGap_guard hp hb hσ L hL Λ,
    fun Λ hΛ hcov hE hpos hfin e he => ⟨FP04HC.relNorm_tendsto hp hb hσ L hL s hs1 hs2 Γ hΓm ℓ hℓ Ψ hΨ Λ hΛ hcov hE,
      fun G => FP04HC.weak_tendsto_H hp hb hσ L hL s hs1 hs2 Γ hΓm ℓ hℓ Ψ hΨ Λ hΛ hcov hE hpos hfin e he G
        G.continuous ‖G‖ (fun x => by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm x),
      fun m _ => ?_⟩,
    FP04HC.relNorm_lower hp hb hσ L hL s hs1 hs2 Γ hΓm hball ℓ hℓ Ψ hΨ⟩
  obtain ⟨ιm, hιm⟩ := iota_exists (σ := σ) (by linarith) hb hσ L s (by linarith) m
  refine ⟨ιm, hιm, fun G => ?_⟩
  exact FP04HC.weak_tendsto_H hp hb hσ L hL s hs1 hs2 Γ hΓm ℓ hℓ Ψ hΨ Λ hΛ hcov hE hpos hfin e he
    (fun x => G (ιm x)) (G.continuous.comp ιm.continuous) ‖G‖
    (fun x => by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm (ιm x))

/-- **type-equality witness**: the theorem's type is exactly `FixedChargeRoot.FP04Statement` (sonnet-a's named Prop) -/
theorem finite_gap_limit_type_eq_FP04Statement :
    (type_of% @finite_gap_limit) = NlsGge.Signed.Periodic.FixedChargeRoot.FP04Statement := rfl

/-- the FP-11 hypothesis, discharged -/
theorem fp04Statement_holds : NlsGge.Signed.Periodic.FixedChargeRoot.FP04Statement := finite_gap_limit

end NlsGge.Signed.Periodic
