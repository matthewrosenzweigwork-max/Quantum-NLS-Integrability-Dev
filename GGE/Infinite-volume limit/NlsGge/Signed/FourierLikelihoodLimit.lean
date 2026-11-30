import NlsGge.Signed.FourierLikelihoodLimitGeneric
import NlsGge.Signed.FourierLikelihoodLimitPlane

/-! ===== FP-06 (hard-chain2), part C: the three named source-step propositions, the change-of-variables core,

three named propositions below (section variables), plus type-equality witnesses.

Named propositions (each universally quantified over the SAME characterized `Γ, ℓ, Ψ` of FP-04/FP-06; these
characterizations determine `Γ` (law of the injective coefficient map), `ℓ` and `Ψ` uniquely, so each proposition is
choice-independent):
* `FP06LikelihoodIdentification` (source proof ¶1: weighted smoothing, Gaussian support and IN-GAUSSIAN-JACOBIAN give
  `(T⁻¹)_#γ = J_T γ`; "changing variables in the already constructed finite-gap law defines f_S"):
  `Ψ_#(e^{-Rz}Γ) = f Γ` for a Borel `f > 0` Γ-a.e.
* `FP06LikelihoodInProbability` (source proof ¶2: finite factorization, remainder continuity, CM continuity of `K`,
  finite-section Jacobian convergence, symplectic compression): `f_{S;S,L,N}∘coeff → f` in Γ-measure, for every such `f`.
* `FP06NormalizerLimit` (source proof ¶3: localized identification FP-14 with a cutoff, FP-15 tail, `N → ∞` then
  `R → ∞`): `∫ f_{S;S,L,N}∘coeff dΓ → Z`.
Everything else (prefix from the proved FP-04, FP-02 guards, `Z^F_{S;S,L,N} = ∫ f_N dΓ`, Scheffé/subsequence `L¹`,
law convergence in `H` and every `H^m`, `μ = Z⁻¹ f Γ`, equivalence) is PROVED here.
Route note: the law convergence is derived from the `L¹` convergence and the plane representation (part B), instead of
from FP-14 at each test; mathematically the same limit identification, recorded in log.md. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace NlsGge.Signed.Periodic.FP06HC
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.Probability NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FiniteGap NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
open NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations

/-- Source FP-06 proof ¶1 (change of variables through IN-GAUSSIAN-JACOBIAN): for the characterized `Γ, ℓ, Ψ`,
the pushforward `Ψ_#(e^{-Rz}Γ)` has a Borel density `f > 0` Γ-a.e. with respect to `Γ`. -/
def FP06LikelihoodIdentification : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∀ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ → Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L →
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) → Measurable Ψ →
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) →
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      ∃ f : GaussianHilbert (evenSeries σ) L s → ℝ, Measurable f ∧ (∀ᵐ x ∂Γ, 0 < f x) ∧
        Measure.map Ψ (Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z))) =
          Γ.withDensity (fun x => ENNReal.ofReal (f x))

/-- Source FP-06 proof ¶2: the lifted Fourier likelihoods converge in Γ-probability to the density `f` of ¶1. -/
def FP06LikelihoodInProbability : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∀ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ → Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L →
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) → Measurable Ψ →
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) →
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      ∀ f : GaussianHilbert (evenSeries σ) L s → ℝ, Measurable f → (∀ᵐ x ∂Γ, 0 < f x) →
        Measure.map Ψ (Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z))) =
          Γ.withDensity (fun x => ENNReal.ofReal (f x)) →
        TendstoInMeasure Γ (fun (N : ℕ) x => fourierLikelihood σ L N (coeff x)) atTop f

/-- Source FP-06 proof ¶3 (localized identification + unnormalized tail): `∫ f_{S;S,L,N}∘coeff dΓ → Z`. -/
def FP06NormalizerLimit : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∀ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ → Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L →
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) → Measurable Ψ →
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) →
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      Tendsto (fun N : ℕ => ∫ x, fourierLikelihood σ L N (coeff x) ∂Γ) atTop
        (𝓝 (∫ z, Real.exp (-Rz z) ∂Γ))

/-- change-of-variables core: integrability of `f`, `∫ f dΓ = ∫ e^{-R} dΓ`, and the pushforward identity with any
normalizing constant -/
theorem lik_core {X : Type*} [MeasurableSpace X] (Γ : Measure X) (Ψ : X → X) (hΨm : Measurable Ψ)
    (Rz : X → ℝ) (hint : Integrable (fun z => Real.exp (-Rz z)) Γ) (f : X → ℝ) (hfm : Measurable f)
    (hfpos : ∀ᵐ x ∂Γ, 0 < f x)
    (hid : Measure.map Ψ (Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z))) =
      Γ.withDensity fun x => ENNReal.ofReal (f x)) :
    Integrable f Γ ∧ ∫ x, f x ∂Γ = ∫ z, Real.exp (-Rz z) ∂Γ ∧
      ∀ c : ℝ≥0∞, Measure.map Ψ (c • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z))) =
        c • Γ.withDensity fun x => ENNReal.ofReal (f x) := by
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂Γ = ∫⁻ z, ENNReal.ofReal (Real.exp (-Rz z)) ∂Γ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hid,
      Measure.map_apply hΨm MeasurableSet.univ, Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
  have hnn : ∀ᵐ x ∂Γ, 0 ≤ f x := hfpos.mono fun x hx => hx.le
  have hfi : Integrable f Γ := ⟨hfm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).2 (h1 ▸ hint.lintegral_lt_top)⟩
  refine ⟨hfi, ?_, fun c => by rw [Measure.map_smul, hid]; exact hΨm.aemeasurable⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hfi.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => (Real.exp_pos _).le)
      hint.aestronglyMeasurable, h1]

/-- integrals against `(ofReal Z)⁻¹ • f Γ` -/
theorem integral_smul_withDensity {X : Type*} [MeasurableSpace X] (Γ : Measure X) {Z : ℝ} (hZ : 0 < Z)
    (f : X → ℝ) (hfm : Measurable f) (hnn : ∀ᵐ x ∂Γ, 0 ≤ f x) (G : X → ℝ) :
    ∫ x, G x ∂((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun x => ENNReal.ofReal (f x)) =
      Z⁻¹ * ∫ x, G x * f x ∂Γ := by
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hfm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le,
    smul_eq_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hnn] with x hx
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal hx, mul_comm]

theorem symmetricModes_mono : Monotone (fun N : ℕ => symmetricModes N) := by
  intro a c hac
  simp only [symmetricModes]
  exact Finset.Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hac)) (Nat.cast_le.2 hac)

theorem symmetricModes_cover (n : ℤ) : ∃ k : ℕ, n ∈ symmetricModes k := by
  refine ⟨n.natAbs, ?_⟩
  simp only [symmetricModes, Finset.mem_Icc, Int.natCast_natAbs]
  exact ⟨neg_abs_le n, le_abs_self n⟩

end NlsGge.Signed.Periodic.FP06HC

namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.FixedChargeRoot.CP7FP06Probe
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

section Assembly
variable (hG1 : FP06HC.FP06LikelihoodIdentification) (hG2 : FP06HC.FP06LikelihoodInProbability)
  (hG3 : FP06HC.FP06NormalizerLimit)
include hG1 hG2 hG3

/-- `thm:FP-06` (rev3 literal header), conditional only on the three named source-step propositions. -/
theorem reference_likelihood_l1 (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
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
        Γ ≪ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x)))) := by
  let hFact : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) := ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
  obtain ⟨Γ, ℓ, Ψ, hΓp, hΓm, hℓ, hΨm, hΨ, hrest⟩ := finite_gap_limit p b hp hb σ hσ L hL s hs1 hs2
  dsimp only at hrest
  obtain ⟨hae, hint, ⟨hRm, hZ0, hZ1⟩, -⟩ := hrest
  have h1 := hG1 p b hp hb σ hσ L hL s hs1 hs2 Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ
  dsimp only at h1
  obtain ⟨f, hfm, hfpos, hid⟩ := h1
  have hconv := hG2 p b hp hb σ hσ L hL s hs1 hs2 Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ
  dsimp only at hconv
  have hconv' := hconv f hfm hfpos hid
  have hnorm := hG3 p b hp hb σ hσ L hL s hs1 hs2 Γ ℓ Ψ hΓp hΓm hℓ hΨm hΨ
  dsimp only at hnorm
  obtain ⟨hfi, hfint, hmap⟩ := FP06HC.lik_core Γ Ψ hΨm _ hint f hfm hfpos hid
  have hnn : ∀ᵐ x ∂Γ, 0 ≤ f x := hfpos.mono fun x hx => hx.le
  -- every lifted likelihood is integrable (FP-02 guard + plane representation), established first
  have hfNi : ∀ N : ℕ, Integrable (fun x => fourierLikelihood σ L N
      (NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s x)) Γ := fun N => by
    obtain ⟨hE, -, hfin⟩ := FP06HC.fourier_guard hp hb hσ L hL N
    exact (FP06HC.relNorm_eq_integral L hL s N Γ hΓm hE hfin).1
  have hL1 := FP06HC.lintegral_abs_sub_tendsto_of_tendstoInMeasure hfNi
    (fun N => Eventually.of_forall fun x => (Real.exp_pos _).le) hfi hnn hconv' (by rw [hfint]; exact hnorm)
  have hL1r := FP06HC.integral_abs_sub_tendsto_of_lintegral hfNi hfi hL1
  -- weak convergence through the moving projections, for any bounded continuous test on `H`
  have hweak : ∀ (hE : ∀ N, FourierEnergySummable σ L N)
      (hpos : ∀ N, 0 < fourierPartition σ L N (hE N))
      (hfin : ∀ N, fourierPartition σ L N (hE N) < ⊤)
      (e : ∀ N, ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s),
      (∀ N z n, NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s (e N z) n =
        extZeroFun (NlsGge.Pilot.symmetricModes N) z n) →
      ∀ G : GaussianHilbert (evenSeries σ) L s → ℝ, Continuous G → ∀ B : ℝ, (∀ x, |G x| ≤ B) →
        Tendsto (fun N => ∫ x, G x ∂(Measure.map (e N)
            (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
          atTop (𝓝 (∫ x, G x ∂(Measure.map Ψ ((ENNReal.ofReal (∫ z, Real.exp (-remainderLFP (evenSeries σ) L
            (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ))⁻¹ •
              Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-remainderLFP (evenSeries σ) L
                (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)))))))) := by
    intro hE hpos hfin e he G hGc B hGb
    have hrelT : Tendsto (fun N => fourierRelNorm σ L N (hE N)) atTop (𝓝 (∫ z, Real.exp
        (-remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))) ∂Γ)) := by
      have hrel : ∀ N, fourierRelNorm σ L N (hE N) = ∫ x, fourierLikelihood σ L N
          (NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ :=
        fun N => (FP06HC.relNorm_eq_integral L hL s N Γ hΓm (hE N) (hfin N)).2
      simp_rw [hrel]
      exact hnorm
    rw [hmap, FP06HC.integral_smul_withDensity Γ hZ0 f hfm hnn G]
    simp_rw [FP06HC.law_integral L hL s _ Γ hΓm (hE _) (hpos _) (hfin _) (e _) (he _) G hGc.measurable]
    refine (hrelT.inv₀ hZ0.ne').mul ?_
    refine FP06HC.tendsto_integral_mul_of_L1 hfNi hfi hL1r B
      (fun N => (hGc.comp (weightedRealProjectionContinuous
        (NlsGge.Probability.cmPhysicalAmbientWeight (evenSeries σ) L s) (NlsGge.Pilot.symmetricModes N)).continuous).aestronglyMeasurable)
      (fun N x => hGb _) (Eventually.of_forall fun x => ?_)
    exact (hGc.tendsto x).comp (FP04HC.proj_tendsto (σ := σ) L s (fun N => NlsGge.Pilot.symmetricModes N)
      FP06HC.symmetricModes_mono FP06HC.symmetricModes_cover x)
  refine ⟨Γ, ℓ, Ψ, hΓp, hΓm, hℓ, hΨm, hΨ, ?_⟩
  dsimp only
  refine ⟨hae, hint, ⟨hRm, hZ0, hZ1⟩, fun N x => charge_series_summable p b hp hb σ hσ L hL N _,
    fun N => FP06HC.fourier_guard hp hb hσ L hL N, fun N => embed_exists L s _, ?_, ?_⟩
  · intro hE hpos hfin e he
    refine ⟨?_, fun G => hweak hE hpos hfin e he G G.continuous ‖G‖
      (fun x => by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm x), fun m _ => ?_⟩
    · have hrel : ∀ N, fourierRelNorm σ L N (hE N) = ∫ x, fourierLikelihood σ L N
          (NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s x) ∂Γ :=
        fun N => (FP06HC.relNorm_eq_integral L hL s N Γ hΓm (hE N) (hfin N)).2
      simp_rw [hrel]
      exact hnorm
    · obtain ⟨ιm, hιm⟩ := iota_exists (σ := σ) (by linarith) hb hσ L s (by linarith) m
      refine ⟨ιm, hιm, fun G => ?_⟩
      exact hweak hE hpos hfin e he (fun x => G (ιm x)) (G.continuous.comp ιm.continuous) ‖G‖
        (fun x => by rw [← Real.norm_eq_abs]; exact G.norm_coe_le_norm (ιm x))
  · exact ⟨f, hfm, hfpos, hfi, hfNi, hL1, hmap _, FP06HC.smul_withDensity_ac Γ _ f,
      FP06HC.ac_smul_withDensity Γ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) hfm.aemeasurable hfpos⟩

end Assembly

/-- **type-equality witness** against `FixedChargeRoot.FP06Statement` (sonnet-a's named Prop = complete rev3 FP-06):
the conditional theorem's type is exactly `G1 → G2 → G3 → FP06Statement`. -/
theorem reference_likelihood_l1_type_eq_FP06Statement :
    (type_of% @reference_likelihood_l1) =
      (FP06HC.FP06LikelihoodIdentification → FP06HC.FP06LikelihoodInProbability → FP06HC.FP06NormalizerLimit →
        NlsGge.Signed.Periodic.FixedChargeRoot.FP06Statement) := rfl

/-- FP-06 as `FP06Statement`, conditional only on the three named source-step propositions. -/
theorem fp06Statement_of_gaps (hG1 : FP06HC.FP06LikelihoodIdentification)
    (hG2 : FP06HC.FP06LikelihoodInProbability) (hG3 : FP06HC.FP06NormalizerLimit) :
    NlsGge.Signed.Periodic.FixedChargeRoot.FP06Statement :=
  reference_likelihood_l1 hG1 hG2 hG3

-- FP-11 then follows as `FixedChargeRoot.fixed_charge_reference_reserve_of_FP06 (fp06Statement_of_gaps hG1 hG2 hG3)`.
end NlsGge.Signed.Periodic
