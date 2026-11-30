import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.FiniteGapLimitEnergy
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Spectral.ActualSpectralRemainderE02_38
import NlsGge.Birkhoff.BirkhoffInput38
import NlsGge.Sobolev.PhysicalProjection

/-! sonnet-a, FP-11 core root, part 1: the COMPLETE approved FP-04 (rev3, STATEMENT_APPROVED Terra r36) and FP-06
(rev3, statement pass Terra r63) theorem types as NAMED PROPOSITIONS.  Bodies are verbatim copies of

The FP-06 local definitions are verbatim copies placed in a probe namespace; `remainderTermFP`, `remainderLFP`
are the built definitions of `FiniteGapLimitEnergy` (identical bodies).  These are NOT proved here and are used only
as explicit hypotheses of the conditional FP-11 root theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace NlsGge.Signed.Periodic.FixedChargeRoot
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
  NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteGap NlsGge.Hierarchy.Positive

namespace CP7FP06Probe
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap NlsGge.Hierarchy.Positive

open NlsGge.Pilot (symmetricModes) in
/-- Domain witness: the complete charge series converges at every Fourier-plane field of `P_N`. -/
def FourierEnergySummable (β : ℕ → ℝ) (L : ℝ) (N : ℕ) : Prop :=
  ∀ z : (symmetricModes N) → ℂ, Summable (fun j : ℕ =>
    β j * periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z)))

open NlsGge.Pilot (symmetricModes) in
/-- Fourier partition `∫ e^{-E_{S,L}(P_N)} ∏_{|n|≤N} d²z_n` (extended until finiteness is proved). -/
def fourierPartition (β : ℕ → ℝ) (L : ℝ) (N : ℕ) (_hE : FourierEnergySummable β L N) : ℝ≥0∞ :=
  ∫⁻ z : (symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp
    (-NlsGge.Signed.chargeEnergy β (fun j =>
      periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z)))))

open NlsGge.Pilot (symmetricModes) in
/-- Normalized planar coordinate measure of the Fourier ensemble, on its positive finite domain. -/
def fourierCoordinateMeasure (β : ℕ → ℝ) (L : ℝ) (N : ℕ) (hE : FourierEnergySummable β L N)
    (_hpos : 0 < fourierPartition β L N hE) (_hfin : fourierPartition β L N hE < ⊤) :
    Measure ((symmetricModes N) → ℂ) :=
  (fourierPartition β L N hE)⁻¹ • (volume.withDensity fun z => ENNReal.ofReal (Real.exp
    (-NlsGge.Signed.chargeEnergy β (fun j =>
      periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z))))))

open NlsGge.Pilot (symmetricModes) in
/-- Relative Fourier normalizer `Z^F_{S;S,L,N} = Z^F_{S,L,N}/∏_{|n|≤N}(π/S(2πn/L))`. -/
def fourierRelNorm (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (hE : FourierEnergySummable σ L N) : ℝ :=
  (fourierPartition σ L N hE).toReal /
    ∏ n ∈ symmetricModes N, (Real.pi / evenSeries σ (2 * Real.pi * n / L))

open NlsGge.Pilot (symmetricModes) in
/-- Lifted Fourier likelihood `f_{S;S,L,N}(x) = exp(-E_{S,L}(P_N x) + ∑_{|n|≤N} S(ξ_n)|x_n|²)` of the full
coefficient sequence `x` (physical orthonormal Fourier coefficients). -/
def fourierLikelihood (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (x : ℤ → ℂ) : ℝ :=
  Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L (fourierPartial L N x)) +
    ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) * ‖x n‖ ^ 2)

end CP7FP06Probe

section Props
open CP7FP06Probe

/-- Complete approved FP-04 (rev3), as a proposition. NOT proved here. -/
def FP04Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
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
        c ≤ finiteGapRelNorm σ L hL Λ hE)

/-- Complete approved FP-06 (rev3), as a proposition. NOT proved here. -/
def FP06Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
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
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      Integrable (fun z => Real.exp (-Rz z)) Γ ∧
      (AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      -- full charge series of every Fourier-plane field summable (genuine, before any totalized tsum)
      (∀ N : ℕ, ∀ x : GaussianHilbert (evenSeries σ) L s,
        Summable (fun j : ℕ => σ j * periodCharge j L (fourierPartial L N (coeff x)))) ∧
      -- Fourier ensembles: guards established first (finite, positive partitions; characterized embeddings)
      (∀ N : ℕ, ∃ hE : FourierEnergySummable σ L N,
        0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤) ∧
      (∀ N : ℕ, ∃ e : ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s,
        ∀ z n, coeff (e z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) ∧
      -- relative normalizers and Fourier laws converge (to Z and μ), in H and in every H^m
      (∀ (hE : ∀ N, FourierEnergySummable σ L N)
          (hpos : ∀ N, 0 < fourierPartition σ L N (hE N))
          (hfin : ∀ N, fourierPartition σ L N (hE N) < ⊤)
          (e : ∀ N, ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ N z n, coeff (e N z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) →
        Tendsto (fun N => fourierRelNorm σ L N (hE N)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun N => ∫ x, G x ∂(Measure.map (e N)
              (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
            atTop (𝓝 (∫ x, G x ∂μ))) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
          (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
          ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
            Tendsto (fun N => ∫ x, G (ιm x) ∂(Measure.map (e N)
                (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
              atTop (𝓝 (∫ x, G (ιm x) ∂μ)))) ∧
      -- positive finite Borel likelihood, L¹(Γ) limit of the lifted Fourier likelihoods, μ = Z⁻¹ f Γ, equivalence
      (∃ f : GaussianHilbert (evenSeries σ) L s → ℝ, Measurable f ∧ (∀ᵐ x ∂Γ, 0 < f x) ∧
        Integrable f Γ ∧
        (∀ N : ℕ, Integrable (fun x => fourierLikelihood σ L N (coeff x)) Γ) ∧
        Tendsto (fun N : ℕ => ∫⁻ x, ENNReal.ofReal |fourierLikelihood σ L N (coeff x) - f x| ∂Γ)
          atTop (𝓝 0) ∧
        μ = (ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x))) ≪ Γ ∧
        Γ ≪ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x))))

end Props

end NlsGge.Signed.Periodic.FixedChargeRoot

