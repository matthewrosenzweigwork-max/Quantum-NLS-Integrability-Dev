import LiebLiniger.FixedPeriod.Conditional.F0006Conditional
import LiebLiniger.FixedPeriod.Spectral.GGEWeights
import LiebLiniger.FixedPeriod.Spectral.FiniteChemicalPerturbation
import LiebLiniger.FixedPeriod.Quantum.UnitTorusHaar

/-!
Support-only assumption interface for OPEN source-resolution node NLS-004.
No provider, contract instance, consumer conclusion, or source extension is proved.
Missing general-L objects are explicit parameters in `LLFPNls004UnrealizedObjects`.
The action law, Fourier planes/volume/modes, reflected polar coordinates, same-map
inverse, gaps, heights, and finite coefficient perturbation use repository objects.
-/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge NlsGge.Pilot NlsGge.Birkhoff NlsGge.Sobolev38
open LLFPUnitTorusCandidate
open LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open scoped ENNReal NNReal BigOperators Topology

local instance nls004PhysicalMeasurableSpace (L : ℝ) [Fact (0 < L)] :
    MeasurableSpace (LLFPPeriodPhysicalL2 L) := borel _

local instance nls004SobolevMeasurableSpace (s : ℝ) :
    MeasurableSpace (SobolevCarrier38 s) := borel _

/-- Full action sequences; nonnegativity and summability are earned almost surely
by the existing exponential-action-law theorems, not imposed on every sequence. -/
abbrev LLFPNls004Actions := ℤ → ℝ

/-- Product phases. Extra phases at zero actions have no effect on coordinates. -/
abbrev LLFPNls004Angles := ℤ → Circle

/-- Actual countable normalized Haar product, independent of the coefficient family. -/
def nls004AngleLaw : Measure LLFPNls004Angles :=
  Measure.infinitePi (fun _ : ℤ => (circleUniform : Measure Circle))

/-- Reflected physical convention: z_n = sqrt(E_{-n}) theta_n. -/
def nls004PolarCoordinates (p : LLFPNls004Actions × LLFPNls004Angles) (n : ℤ) : ℂ :=
  (Real.sqrt (p.1 (-n)) : ℂ) * (p.2 n : ℂ)

/-- Zero actions remain zero, without any restriction on their unused phase. -/
theorem nls004_polarCoordinates_zero (p : LLFPNls004Actions × LLFPNls004Angles)
    (n : ℤ) (h : p.1 (-n) = 0) : nls004PolarCoordinates p n = 0 := by
  simp only [nls004PolarCoordinates, h, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

/-- The original physical orthonormal Fourier plane, including m=0 and N=0. -/
def nls004FourierField (L : ℝ) [Fact (0 < L)] (N : ℕ)
    (z : FourierPlane N) : LLFPPeriodPhysicalL2 L :=
  ∑ i : Fin (2 * N + 1), z i • physicalFourierMode L (modeIndex N i)

/-- Explicit missing-object boundary. These parameters are NOT identified with
source objects merely by supplying this record. In particular `targetLaw` and
`targetNormalizer` must be independently constructed original Fourier targets;
they must not be defined by the mixture/expectation to claim NLS-004.

`charge j` is the missing general-L local physical Q_(2j), and `fourierEnergy`
is its missing full-series value on the finite plane. `remainder` is a measurable
null-set extension, characterized by absolute gap-difference sums in clause Z.
`inverseActionAngle` is a measurable extension of the SAME repo inverse, with
its equality on every square-summable polar sequence required here. It is
independent of c. Sobolev lifts/embeddings bind physical Fourier coefficients
and physical laws in clause F; no new abstract Sobolev carrier is introduced. -/
structure LLFPNls004UnrealizedObjects (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates) where
  charge : ℕ → LLFPPeriodPhysicalL2 L → ℝ
  fourierEnergy : (ℕ → ℝ) → (N : ℕ) → FourierPlane N → ℝ
  targetLaw : (ℕ → ℝ) → Measure (LLFPPeriodPhysicalL2 L)
  targetNormalizer : (ℕ → ℝ) → ℝ
  remainder : (ℕ → ℝ) → LLFPNls004Actions → ℝ
  inverseActionAngle : LLFPNls004Actions × LLFPNls004Angles → LLFPPeriodPhysicalL2 L
  inverse_measurable : Measurable inverseActionAngle
  same_inverse : ∀ p (hp : Memℓp (nls004PolarCoordinates p) 2),
    inverseActionAngle p = LLFPCond_aux_F6_inv L Φ ⟨nls004PolarCoordinates p, hp⟩
  sobolevEmbedding : (s : ℝ≥0) → SobolevCarrier38 (s : ℝ) → LLFPPeriodPhysicalL2 L
  sobolevFourierField : (s : ℝ≥0) → (N : ℕ) → FourierPlane N → SobolevCarrier38 (s : ℝ)
  sobolevTargetLaw : (ℕ → ℝ) → (s : ℝ≥0) → Measure (SobolevCarrier38 (s : ℝ))

variable {L : ℝ} [Fact (0 < L)] {Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates}

/-- Original raw partition function, used only under the finite-energy and
integrability/positivity obligations in clause F. -/
def nls004RawPartition (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∫ z, Real.exp (-D.fourierEnergy c N z) ∂planeVolume N

/-- Exact free-relative normalization; one factor for each complex coordinate. -/
def nls004RelativePartition (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (N : ℕ) : ℝ :=
  nls004RawPartition D c N /
    ∏ i : Fin (2 * N + 1), Real.pi /
      NlsGge.Weights.weight c (2 * Real.pi * (modeIndex N i : ℝ) / L)

/-- Original finite-plane density with respect to product complex Lebesgue volume. -/
def nls004FourierPlaneLaw (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (N : ℕ) : Measure (FourierPlane N) :=
  (planeVolume N).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-D.fourierEnergy c N z) /
      nls004RawPartition D c N))

/-- Concrete reflected doubled gap G_m=-2 g_(-m) of the same inverse field. -/
def nls004ReflectedGap (D : LLFPNls004UnrealizedObjects L Φ)
    (p : LLFPNls004Actions × LLFPNls004Angles) (m : ℤ) : Set ℝ :=
  (fun x : ℝ => -2 * x) '' rescaledPeriodGap L (D.inverseActionAngle p) (-m)

/-- Literal gap-difference integrand against physical spectral density
(L/pi) v(-r/2). No difference of two infinite energies is formed. -/
def nls004GapIntegrand (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (p : LLFPNls004Actions × LLFPNls004Angles) (m : ℤ) (r : ℝ) : ℝ :=
  (NlsGge.Weights.weight c r -
    NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L)) *
    (L / Real.pi * rescaledPeriodHeight L (D.inverseActionAngle p) (-r / 2))

/-- Single gap difference; integrability precedes its use in clause Z. -/
def nls004GapDifference (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (p : LLFPNls004Actions × LLFPNls004Angles) (m : ℤ) : ℝ :=
  ∫ r in nls004ReflectedGap D p m, nls004GapIntegrand D c p m r

/-- F: full hierarchy on each Fourier cutoff, free-relative normalizer limit,
and weak limits in physical L2 and each nonnegative real Sobolev space.
The latter uses the repo Hilbert carrier with the physical coefficient binding.
The stronger common-Gaussian-space L1 theorem is a separate source obligation. -/
structure LLFPNls004FourierClause (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) : Prop where
  energy_hasSum : ∀ N z,
    HasSum (fun j => coefficient c j * D.charge j (nls004FourierField L N z))
      (D.fourierEnergy c N z)
  energy_locally_uniform : ∀ N,
    TendstoLocallyUniformly
      (fun K z => ∑ j ∈ Finset.range K,
        coefficient c j * D.charge j (nls004FourierField L N z))
      (D.fourierEnergy c N) Filter.atTop
  energy_measurable : ∀ N, Measurable (D.fourierEnergy c N)
  density_integrable : ∀ N,
    Integrable (fun z => Real.exp (-D.fourierEnergy c N z)) (planeVolume N)
  raw_positive : ∀ N, 0 < nls004RawPartition D c N
  plane_probability : ∀ N, IsProbabilityMeasure (nls004FourierPlaneLaw D c N)
  target_probability : IsProbabilityMeasure (D.targetLaw c)
  relative_limit : Filter.Tendsto (nls004RelativePartition D c) Filter.atTop
    (𝓝 (D.targetNormalizer c))
  l2_weak : ∀ f : BoundedContinuousFunction (LLFPPeriodPhysicalL2 L) ℝ,
    Filter.Tendsto (fun N => ∫ z, f (nls004FourierField L N z)
      ∂nls004FourierPlaneLaw D c N) Filter.atTop (𝓝 (∫ u, f u ∂D.targetLaw c))
  sobolev_embedding_measurable : ∀ s, Measurable (D.sobolevEmbedding s)
  sobolev_embedding_coefficients : ∀ s u m,
    periodFourierCoefficient L (D.sobolevEmbedding s u) m = carrierCoe38 (s : ℝ) u m
  sobolev_field_measurable : ∀ s N, Measurable (D.sobolevFourierField s N)
  sobolev_field_binding : ∀ s N z,
    D.sobolevEmbedding s (D.sobolevFourierField s N z) = nls004FourierField L N z
  sobolev_target_probability : ∀ s, IsProbabilityMeasure (D.sobolevTargetLaw c s)
  sobolev_target_binding : ∀ s,
    (D.sobolevTargetLaw c s).map (D.sobolevEmbedding s) = D.targetLaw c
  sobolev_weak : ∀ (s : ℝ≥0) (f : BoundedContinuousFunction (SobolevCarrier38 (s : ℝ)) ℝ),
    Filter.Tendsto (fun N => ∫ z, f (D.sobolevFourierField s N z)
      ∂nls004FourierPlaneLaw D c N) Filter.atTop
      (𝓝 (∫ u, f u ∂D.sobolevTargetLaw c s))

/-- Z: characterize the measurable remainder by absolutely convergent actual gap
sums (all phases, same map), then identify the independently named normalizer.
Positivity is exposed for consumers; it is redundant under these ambient facts. -/
structure LLFPNls004NormalizerClause (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (b : CoefficientBounds c) : Prop where
  remainder_measurable : Measurable (D.remainder c)
  remainder_nonnegative : ∀ᵐ E ∂fullWeightActionLaw b L, 0 ≤ D.remainder c E
  gap_integrable : ∀ᵐ E ∂fullWeightActionLaw b L, ∀ θ m,
    IntegrableOn (nls004GapIntegrand D c (E, θ) m) (nls004ReflectedGap D (E, θ) m)
  gap_absolute_sum : ∀ᵐ E ∂fullWeightActionLaw b L, ∀ θ,
    Summable (fun m => |nls004GapDifference D c (E, θ) m|)
  remainder_hasSum : ∀ᵐ E ∂fullWeightActionLaw b L, ∀ θ,
    HasSum (nls004GapDifference D c (E, θ)) (D.remainder c E)
  exponential_integrable :
    Integrable (fun E => Real.exp (-D.remainder c E)) (fullWeightActionLaw b L)
  identification : D.targetNormalizer c =
    ∫ E, Real.exp (-D.remainder c E) ∂fullWeightActionLaw b L
  positive : 0 < D.targetNormalizer c

/-- M: equality of Borel physical L2 laws, through the same measurable inverse
and actual independent exponential-action/Haar-angle laws. No Fourier-limit
or normalizer-identity assumption is forced upon a consumer of this clause. -/
structure LLFPNls004PhysicalLawClause (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (b : CoefficientBounds c) : Prop where
  identification : D.targetLaw c = Measure.map D.inverseActionAngle
    (((fullWeightActionLaw b L).withDensity
      (fun E => ENNReal.ofReal (Real.exp (-D.remainder c E) / D.targetNormalizer c))).prod
      nls004AngleLaw)

/-- Explicit common signed finite-perturbation margin cMinus / (2 * (B+1)), including
J=0, the constant term, and the zero polynomial. -/
def nls004PerturbationRadius {c : ℕ → ℝ} (b : CoefficientBounds c)
    (J : ℕ) (d : ℕ → ℝ) : ℝ := b.lower / (2 * chemicalPerturbationSize J d)

/-- The finite-perturbation neighborhood is nonempty, including a zero polynomial.
This does not inhabit any Gibbs-identification clause. -/
theorem nls004_perturbationRadius_pos {c : ℕ → ℝ} (b : CoefficientBounds c)
    (J : ℕ) (d : ℕ → ℝ) : 0 < nls004PerturbationRadius b J d := by
  exact div_pos b.lower_pos (mul_pos (by norm_num) (chemicalPerturbationSize_pos J d))

/-- PZ: only the perturbed normalizer identities, over the same data family. -/
structure LLFPNls004PerturbedNormalizerClause (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (b : CoefficientBounds c) : Prop where
  normalizer : ∀ J d t, |t| < nls004PerturbationRadius b J d →
    ∀ bt : CoefficientBounds (chemicalPerturbedCoefficients c J d t),
      LLFPNls004NormalizerClause D (chemicalPerturbedCoefficients c J d t) bt

/-- PM: only the perturbed physical-law identities, with unchanged inverse map. -/
structure LLFPNls004PerturbedPhysicalLawClause (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (b : CoefficientBounds c) : Prop where
  physicalLaw : ∀ J d t, |t| < nls004PerturbationRadius b J d →
    ∀ bt : CoefficientBounds (chemicalPerturbedCoefficients c J d t),
      LLFPNls004PhysicalLawClause D (chemicalPerturbedCoefficients c J d t) bt

/-- PF: the original Fourier assertions for the same finite perturbations. -/
structure LLFPNls004PerturbedFourierClause (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (b : CoefficientBounds c) : Prop where
  fourier : ∀ J d t, |t| < nls004PerturbationRadius b J d →
    LLFPNls004FourierClause D (chemicalPerturbedCoefficients c J d t)

/-- P: full finite-perturbation assertion, split so a consumer can take PZ or PM
alone. Bounds existence prevents vacuous quantification over absent bt. -/
structure LLFPNls004FinitePerturbationClause (D : LLFPNls004UnrealizedObjects L Φ)
    (c : ℕ → ℝ) (b : CoefficientBounds c) : Prop where
  coefficient_bounds : ∀ J d t, |t| < nls004PerturbationRadius b J d →
    ∃ bt : CoefficientBounds (chemicalPerturbedCoefficients c J d t),
      bt.lower = b.lower / 2 ∧ bt.upper = b.upper + b.lower / 2
  normalizer : LLFPNls004PerturbedNormalizerClause D c b
  physicalLaw : LLFPNls004PerturbedPhysicalLawClause D c b
  fourier : LLFPNls004PerturbedFourierClause D c b

/-- Shared fixed-L, fixed-c support contract. Its four clauses are assumptions;
no constructor instance is supplied. Provider and original-node status stay OPEN. -/
structure LLFPExtNls004Contract (L : ℝ) [Fact (0 < L)]
    (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (D : LLFPNls004UnrealizedObjects L Φ) (c : ℕ → ℝ) (b : CoefficientBounds c) : Prop where
  fourier : LLFPNls004FourierClause D c
  normalizer : LLFPNls004NormalizerClause D c b
  physicalLaw : LLFPNls004PhysicalLawClause D c b
  finitePerturbation : LLFPNls004FinitePerturbationClause D c b

end LiebLiniger.FixedPeriod.Conditional
