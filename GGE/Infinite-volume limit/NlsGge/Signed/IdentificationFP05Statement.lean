import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.FourierChartIdentification
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! FP-05 approved statement as a NAMED PROPOSITION, for conditional FP-01 lemmas ONLY (hard-chain, round 41).

(sha256 6e23e9ec…, approved r36).  `FP05Statement` is the probe theorem `finite_polynomial_tilt`'s type, its explicit
binders turned into `∀`, body VERBATIM.  It is never a hypothesis of a root theorem; FP-01 lemmas that use it are named
`*_of_FP05` and are conditional work only (AGENTS.md). If the FP-05 owner publishes production definitions, this copy is
to be replaced by that module (identical text). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP05Probe

/-- All Fourier indices -N,...,N, including zero. -/
def modes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
abbrev Coordinates (N : ℕ) := (modes N) → ℂ

/-- Literal Fourier synthesis on a typed finite coordinate plane. The zero extension
is source-defined, not an off-domain fallback for an inverse or a norm. -/
def fourierChart (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Coordinates N) : SmoothPeriodic L :=
  smoothPartial L hL N (FiniteGap.extZeroFun (modes N) z)

def FourierEnergySummable (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) : Prop :=
  ∀ z : Coordinates N, Summable (fun j : ℕ =>
    β j * periodCharge j L (fourierChart L hL N z).val.toFun)

/-- No hierarchy cutoff; the convergence witness is required before real tsum. -/
def fourierEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (_hE : FourierEnergySummable β L hL N) (z : Coordinates N) : ℝ :=
  ∑' j : ℕ, β j * periodCharge j L (fourierChart L hL N z).val.toFun

def fourierPartition (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N) : ℝ≥0∞ :=
  ∫⁻ z : Coordinates N, ENNReal.ofReal (Real.exp (-fourierEnergy β L hL N hE z))

/-- Only positive finite partitions may be inverted to define a canonical law. -/
def fourierLaw (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N)
    (_hpos : 0 < fourierPartition β L hL N hE)
    (_hfin : fourierPartition β L hL N hE < ⊤) : Measure (SmoothPeriodic L) :=
  Measure.map (fourierChart L hL N)
    ((fourierPartition β L hL N hE)⁻¹ •
      (volume.withDensity fun z : Coordinates N =>
        ENNReal.ofReal (Real.exp (-fourierEnergy β L hL N hE z))))

/-- Exact identification with the shared measurable Fourier ensemble chart. -/
theorem fourierChart_eq_shared (L : ℝ) (hL : 0 < L) (N : ℕ) :
    fourierChart L hL N = FourierChart.fourierChart L hL N := rfl

theorem measurable_fourierChart (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measurable (fourierChart L hL N) :=
  FourierChart.measurable_fourierChart L hL N

theorem measurable_fourierCharge (L : ℝ) (hL : 0 < L) (N j : ℕ) :
    Measurable (fun z : Coordinates N =>
      periodCharge j L (fourierChart L hL N z).val.toFun) :=
  FourierChart.measurable_fourierCharge L hL N j

theorem measurable_fourierEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N) :
    Measurable (fourierEnergy β L hL N hE) :=
  FourierChart.measurable_fourierEnergy β L hL N

theorem measurable_fourierDensity (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N) :
    Measurable (fun z : Coordinates N =>
      ENNReal.ofReal (Real.exp (-fourierEnergy β L hL N hE z))) :=
  FourierChart.measurable_fourierDensity β L hL N

/-- Ordinary planar Gaussian product, precision positive at every real frequency. -/
def freePartition (S : ℝ → ℝ) (_hS : ∀ r : ℝ, 0 < S r)
    (L : ℝ) (_hL : 0 < L) (Λ : Finset ℤ) : ℝ :=
  ∏ n ∈ Λ, Real.pi / S (physicalFrequency L n)

/-- Full-space Fourier likelihood relative to the SAME reference S, even for β=S+P. -/
def likelihood (β σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N) (x : ℤ → ℂ) : ℝ :=
  Real.exp (-fourierEnergy β L hL N hE (fun n => x n) +
    ∑ n ∈ modes N, evenSeries σ (physicalFrequency L n) * ‖x n‖ ^ 2)

/-- Finite real physical polynomial; coefficients may have either sign. -/
def polynomialCharge (P : ℕ →₀ ℝ) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  ∑ j ∈ P.support, P j * periodCharge j L u.val.toFun

end NlsGge.Signed.Periodic.CP7FP05Probe

namespace NlsGge.Signed.Periodic
open CP7FP05Probe

/-- `thm:FP-05` (approved statement, as a proposition; NOT proved here). -/
def FP05Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
    let S : ℝ → ℝ := evenSeries σ
    let hS : ∀ r : ℝ, 0 < S r := IsConvexReference.evenSeries_pos (by linarith) hσ
    letI : Fact (∀ r : ℝ, 0 < S r) := ⟨hS⟩
    let β : ℕ → ℝ := fun j => σ j + P j
    let γF : Measure (ℤ → ℂ) := fourierCoordinateLaw S L
    let γ : Measure (SmoothPeriodic L) := physicalGaussianLaw p b hp hb σ hσ L hL
    let G : SmoothPeriodic L → ℝ := polynomialCharge P L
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
    let ZSF := fun N => (fourierPartition σ L hL N (hES N)).toReal /
      freePartition S hS L hL (modes N)
    let ZPF := fun N => (fourierPartition β L hL N (hEP N)).toReal /
      freePartition S hS L hL (modes N)
    let ZSG := fun Λ => (FiniteGap.finiteGapPartition σ L hL Λ (hGS Λ)).toReal /
      freePartition S hS L hL Λ
    let ZPG := fun Λ => (FiniteGap.finiteGapPartition β L hL Λ (hGP Λ)).toReal /
      freePartition S hS L hL Λ
    ∃ (μS μP : Measure (SmoothPeriodic L)) (fS fP : (ℤ → ℂ) → ℝ),
      IsProbabilityMeasure μS ∧ IsProbabilityMeasure μP ∧
      (∀ N, IsProbabilityMeasure (νSF N) ∧ IsProbabilityMeasure (νPF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νSG Λ) ∧ IsProbabilityMeasure (νPG Λ)) ∧
      Measurable fS ∧ Measurable fP ∧
      (∀ᵐ x ∂γF, 0 < fS x ∧ 0 < fP x) ∧
      Integrable fS γF ∧ Integrable fP γF ∧
      let ZS : ℝ := ∫ x, fS x ∂γF
      let M : ℝ := ∫ u, Real.exp (-G u) ∂μS
      0 < ZS ∧ Integrable (fun u => Real.exp (-G u)) μS ∧ 0 < M ∧
      μS = (ENNReal.ofReal ZS)⁻¹ •
        γ.withDensity (fun u => ENNReal.ofReal (fS (smoothFourierCoefficients L u))) ∧
      μP = (ENNReal.ofReal M)⁻¹ •
        μS.withDensity (fun u => ENNReal.ofReal (Real.exp (-G u))) ∧
      -- This ae identity on actual fields defines the product density on the Gaussian
      -- coordinate law without inventing inverse Fourier behavior off its source domain.
      (∀ᵐ u ∂γ, fP (smoothFourierCoefficients L u) =
        Real.exp (-G u) * fS (smoothFourierCoefficients L u)) ∧
      (∫ x, fP x ∂γF) = ZS * M ∧
      μP.map (smoothFourierCoefficients L) = (ENNReal.ofReal (ZS * M))⁻¹ •
        γF.withDensity (fun x => ENNReal.ofReal (fP x)) ∧
      (∀ N, Integrable (likelihood σ σ L hL N (hES N)) γF ∧
        Integrable (likelihood β σ L hL N (hEP N)) γF) ∧
      Tendsto (fun N => ∫ x, |likelihood σ σ L hL N (hES N) x - fS x| ∂γF)
        atTop (𝓝 0) ∧
      Tendsto (fun N => ∫ x, |likelihood β σ L hL N (hEP N) x - fP x| ∂γF)
        atTop (𝓝 0) ∧
      Tendsto ZSF atTop (𝓝 ZS) ∧ Tendsto ZPF atTop (𝓝 (ZS * M)) ∧
      (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
        Tendsto (fun k => ZSG (Λs k)) atTop (𝓝 ZS) ∧
        Tendsto (fun k => ZPG (Λs k)) atTop (𝓝 (ZS * M))) ∧
      -- All fixed Sobolev orders, with the genuine embedding of smooth fields.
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
      -- Weighted laws live on the actual weighted space, and every pushforward is pinned.
      (∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
        ∃ (ρS ρP : Measure (GaussianHilbert S L s))
          (ρSF ρPF : ℕ → Measure (GaussianHilbert S L s))
          (ρSG ρPG : Finset ℤ → Measure (GaussianHilbert S L s)),
          IsProbabilityMeasure ρS ∧ IsProbabilityMeasure ρP ∧
          ρS.map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
            μS.map (smoothFourierCoefficients L) ∧
          ρP.map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
            μP.map (smoothFourierCoefficients L) ∧
          (∀ N, IsProbabilityMeasure (ρSF N) ∧ IsProbabilityMeasure (ρPF N) ∧
            (ρSF N).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νSF N).map (smoothFourierCoefficients L) ∧
            (ρPF N).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νPF N).map (smoothFourierCoefficients L)) ∧
          (∀ Λ, IsProbabilityMeasure (ρSG Λ) ∧ IsProbabilityMeasure (ρPG Λ) ∧
            (ρSG Λ).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νSG Λ).map (smoothFourierCoefficients L) ∧
            (ρPG Λ).map (NlsGge.Probability.cmPhysicalCoefficients S L s) =
              (νPG Λ).map (smoothFourierCoefficients L)) ∧
          ∀ H : BoundedContinuousFunction (GaussianHilbert S L s) ℝ,
            Tendsto (fun N => ∫ x, H x ∂ρSF N) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
            Tendsto (fun N => ∫ x, H x ∂ρPF N) atTop (𝓝 (∫ x, H x ∂ρP)) ∧
            ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
              Tendsto (fun k => ∫ x, H x ∂ρSG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρS)) ∧
              Tendsto (fun k => ∫ x, H x ∂ρPG (Λs k)) atTop (𝓝 (∫ x, H x ∂ρP))) ∧
      -- UI is a tail-integral statement because the reference measures vary with cutoff.
      (∀ q : ℝ, 0 < q →
        let w : SmoothPeriodic L → ℝ := fun u => Real.exp (q * |G u|)
        Integrable w μS ∧
        (∀ N, Integrable w (νSF N)) ∧ (∀ Λ, Integrable w (νSG Λ)) ∧
        (∃ C : ℝ, (∫ u, w u ∂μS) ≤ C ∧
          (∀ N, (∫ u, w u ∂νSF N) ≤ C) ∧ (∀ Λ, (∫ u, w u ∂νSG Λ) ≤ C)) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          (∀ N, (∫ u in {u | R < w u}, w u ∂νSF N) ≤ ε) ∧
          (∀ Λ, (∫ u in {u | R < w u}, w u ∂νSG Λ) ≤ ε)))

end NlsGge.Signed.Periodic
