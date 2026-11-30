import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.SymbolDefinitions
import NlsGge.Signed.ReferenceDefinitions
import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Probability.FourierCameronMartin
import NlsGge.Signed.FiniteGapChartDensity
import NlsGge.Signed.ScalarRemainderTailsCarrier
import NlsGge.Signed.FourierChartIdentification

/-! FP-01 literal definitions (hard-chain, round 40): VERBATIM copy of the definition/identification part of the APPROVED

`signed_fixed_period_identification`.  Shared by the FP-01 proof files and the crosswalk root `NlsGge/Signed/Identification.lean`. -/

/-!
finite-gap chart/law of FiniteGapChart.lean (byte-copied above).

`NlsGge.Signed.Periodic.signed_fixed_period_identification`, module `NlsGge/Signed/Identification.lean`.

Source-facing `μ_{W,L}`: FP-01 asserts EXISTENCE AND UNIQUENESS of the Borel probability on smooth `L`-periodic fields that is the
Sobolev weak limit of the Fourier canonical laws (`IsFourierCanonicalLimit`); consumers (FP-07, FP-08) then use that predicate
(or the unique law it determines) instead of an undefined `μ_{W,L}`.

Literal copies: approved DEF-FINITE-ENSEMBLES helpers (wt/q2/NlsGge/Signed/FiniteEnsembles.lean, sha256 d8b06fa1…) and approved
DEF-RELATIVE-NORMALIZERS helpers (wt/q2/NlsGge/Signed/RelativeDensity.lean, sha256 aa48f28b…; proofs inside copied verbatim);
`fourierSmooth`, `IsFourierCanonicalLimit` byte-identical to the FP-08 probe; NEW `coordsToCircle` (r32; replaces coordsToWeighted). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic.CP7FP01Probe

/-- All Fourier indices `-N,…,N`, including zero. -/
def fourierModes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

/-- Orthonormal complex Fourier coordinates with product Borel structure and planar volume. -/
abbrev FourierCoordinates (N : ℕ) := {n : ℤ // n ∈ fourierModes N} → ℂ

/-- The finite Fourier synthesis, using the admitted orthonormal Fourier summand. -/
def fourierSynthesis (L : ℝ) (N : ℕ) (z : FourierCoordinates N) (x : ℝ) : ℂ :=
  ∑ n : {n : ℤ // n ∈ fourierModes N}, fourierTerm L (z n) n x

/-- `P_N u`, with the admitted orthonormal coefficients, no projection of products. -/
def fourierProjection (L : ℝ) (N : ℕ) (u : ℝ → ℂ) : ℝ → ℂ :=
  fourierSynthesis L N (fun n => periodicFourierCoeff L u n)

/-- The domain of the real full charge energy. This is a convergence obligation, not an
assumption that the target canonical theorem holds. -/
def HasChargeEnergy (β : ℕ → ℝ) (L : ℝ) (u : ℝ → ℂ) : Prop :=
  Summable (fun j : ℕ => β j * periodCharge j L u)

/-- Complete signed charge energy, only on its summability domain. -/
def fullEnergy (β : ℕ → ℝ) (L : ℝ) (u : ℝ → ℂ) (_h : HasChargeEnergy β L u) : ℝ :=
  chargeEnergy β (fun j => periodCharge j L u)

/-- FP-02's Fourier-side convergence obligation, separated from all definitions. -/
def FourierEnergySummable (β : ℕ → ℝ) (L : ℝ) (N : ℕ) : Prop :=
  ∀ z : FourierCoordinates N, HasChargeEnergy β L (fourierSynthesis L N z)

/-- The real density `exp(-E)` relative to ordinary product planar Lebesgue measure. -/
def fourierDensity (β : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (hE : FourierEnergySummable β L N) (z : FourierCoordinates N) : ℝ :=
  Real.exp (-fullEnergy β L (fourierSynthesis L N z) (hE z))

/-- The bare Fourier partition, kept extended-nonnegative until finiteness is proved. -/
def fourierPartition (β : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (hE : FourierEnergySummable β L N) : ℝ≥0∞ :=
  ∫⁻ z : FourierCoordinates N, ENNReal.ofReal (fourierDensity β L N hE z)

/-- INTERNAL coordinate measure on the positive-finite partition domain. This is not
the source-facing smooth-field Fourier ensemble: the measurable inclusion and FP-02
realization must still be proved. Neither an infinite nor zero partition is inverted. -/
def normalizedFourierCoordinateMeasure (β : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (hE : FourierEnergySummable β L N)
    (_hpos : 0 < fourierPartition β L N hE)
    (_hfinite : fourierPartition β L N hE < ⊤) : Measure (FourierCoordinates N) :=
  (fourierPartition β L N hE)⁻¹ •
    (volume.withDensity (fun z => ENNReal.ofReal (fourierDensity β L N hE z)))

/-- INTERNAL arithmetic product, interpreted as a Gaussian partition only on the
positive precision domain. `gaussianPartition_pos` proves positivity there. -/
def gaussianPartition (s : ℕ → ℝ) (L : ℝ) (Λ : Finset ℤ) : ℝ :=
  ∏ n ∈ Λ, Real.pi / evenSeries s (freq L n)

/-- Positive convex precision makes the finite complex Gaussian product positive. -/
theorem gaussianPartition_pos {p b : ℝ} (hp : 0 < p) {s : ℕ → ℝ}
    (hS : IsConvexReference p b s) (L : ℝ) (Λ : Finset ℤ) :
    0 < gaussianPartition s L Λ := by
  unfold gaussianPartition
  exact Finset.prod_pos fun n _ =>
    div_pos Real.pi_pos (IsConvexReference.evenSeries_pos hp hS (freq L n))

/-- INTERNAL Fourier partition quotient on its physical and positive-finite domain.
This formula is not the final source relative partition or its Gaussian integral
identity. FP-02 must realize the numerator guards; smooth inclusion remains open. -/
def relativeFourierPartitionOnDomain (p b : ℝ) (_hp : 2 < p) (_hb : 0 < b)
    (β : ℕ → ℝ) (_hβ : IsAdmissible p b β) (s : ℕ → ℝ)
    (_hS : IsConvexReference p b s) (L : ℝ) (_hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N)
    (_hpos : 0 < fourierPartition β L N hE)
    (_hfinite : fourierPartition β L N hE < ⊤) : ℝ :=
  (fourierPartition β L N hE).toReal / gaussianPartition s L (fourierModes N)

/-- Finite lifted likelihood on the full smooth field space. This is a function, not
a finite-plane field law; Gaussian support and Borel assertions belong to consumers. -/
def liftedFourierDensity (β s : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (hE : FourierEnergySummable β L N) (u : SmoothLocal) : ℝ :=
  Real.exp (-fullEnergy β L (fourierProjection L N u.toFun)
      (hE (fun n => periodicFourierCoeff L u.toFun n)) +
    ∑ n ∈ fourierModes N, evenSeries s (freq L n) * ‖periodicFourierCoeff L u.toFun n‖ ^ 2)

/-- NEW: the finite Fourier synthesis as a smooth `L`-periodic field (`L ≠ 0`). -/
def fourierSmooth (L : ℝ) (hL : L ≠ 0) (N : ℕ) (z : FourierCoordinates N) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff (fourierSynthesis L N z) (by
      unfold fourierSynthesis fourierTerm
      exact ContDiff.sum fun n _ => contDiff_const.mul (contDiff_const.mul
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp))), by
    intro x
    have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL
    change fourierSynthesis L N z (x + L) = fourierSynthesis L N z x
    unfold fourierSynthesis
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold fourierTerm
    congr 2
    rw [show Complex.I * ((freq L n : ℝ) : ℂ) * ((x + L : ℝ) : ℂ) =
        Complex.I * ((freq L n : ℝ) : ℂ) * ((x : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) by
      unfold freq; push_cast; field_simp]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]⟩

/-- NEW: FP-01 limit characterization of `μ_{W,L}`: positive finite normalizers for every cutoff, and for every `m ≥ 1` and every
bounded continuous test `G` on `H^m`, the Fourier canonical expectations converge to the `μ`-expectation. -/
def IsFourierCanonicalLimit (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)) : Prop :=
  ∃ (hE : ∀ N : ℕ, FourierEnergySummable β L N)
    (hpos : ∀ N : ℕ, 0 < fourierPartition β L N (hE N))
    (hfin : ∀ N : ℕ, fourierPartition β L N (hE N) < ⊤),
    ∀ m : ℕ, 1 ≤ m → ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
      Tendsto (fun N : ℕ => ∫ z, G (physicalSobolevEmbedding L hL m (fourierSmooth L hL.ne' N z))
          ∂(normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)))
        atTop (𝓝 (∫ u, G (physicalSobolevEmbedding L hL m u) ∂μ))

/-- NEW: a finite Fourier coordinate vector (orthonormal coefficients of `fourierSynthesis L N z`) as an element of the physical
weighted coefficient space `X_{w,L} = WeightedCircle w L` (DEF-WEIGHTED), extended by zero (finitely supported). -/
def coordsToCircle (w : NlsGge.InfiniteVolume.PositiveWeight) (L : ℝ) (N : ℕ) (z : FourierCoordinates N) :
    NlsGge.InfiniteVolume.WeightedCircle w L :=
  ⟨fun n => if h : n ∈ fourierModes N then z ⟨n, h⟩ else 0, by
    show Memℓp (NlsGge.Pilot.weightedCoordinates _ _) 2
    refine Memℓp.of_exponent_ge (memℓp_zero ?_) (by simp)
    refine (fourierModes N).finite_toSet.subset ?_
    intro n hn
    by_contra h
    apply hn
    simp only [NlsGge.Pilot.weightedCoordinates]
    rw [Finset.mem_coe] at h
    rw [dif_neg h, mul_zero]⟩

end NlsGge.Signed.Periodic.CP7FP01Probe

/-! r36: shared Fourier chart imported from the BUILT module `NlsGge.Signed.FourierChartIdentification` (q1 build job 20261116T152854-3899851). -/

/-! ===== r36: checked identification of THIS probe's Fourier objects with the shared chart (Terra r34 item) ===== -/
namespace NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.Signed.Periodic.FourierChart

/-- The probe's (FP-08's) `fourierSmooth` IS the shared Fourier chart. -/
theorem fourierSmooth_eq_fourierChart (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierCoordinates N) :
    fourierSmooth L hL.ne' N z = FourierChart.fourierChart L hL N z :=
  FourierChart.eq_fourierChart_of_toFun L hL N z _ (fun _ => rfl)

/-- The probe's `coordsToCircle` IS the shared one. -/
theorem coordsToCircle_eq_shared (w : NlsGge.InfiniteVolume.PositiveWeight) (L : ℝ) (N : ℕ)
    (z : FourierCoordinates N) :
    coordsToCircle w L N z = FourierChart.coordsToCircle w L N z :=
  Subtype.ext (funext fun _ => rfl)

/-- **Weighted–Sobolev Fourier identification**: the measurable weighted realization of the coordinate vector used in the weighted
clause is exactly the Fourier field used in `IsFourierCanonicalLimit`. -/
theorem smoothFromCoefficients_coordsToCircle_eq_fourierSmooth {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (s : ℝ) {L : ℝ} (hL : 0 < L) (N : ℕ) (z : FourierCoordinates N) :
    smoothFromCoefficients hp hb hσ s hL (coordsToCircle (convexSobolevWeight hp hσ s) L N z) =
      fourierSmooth L hL.ne' N z := by
  rw [coordsToCircle_eq_shared, fourierSmooth_eq_fourierChart]
  exact FourierChart.smoothFromCoefficients_coordsToCircle hp hb hσ s hL N z

theorem measurable_fourierSmooth (L : ℝ) (hL : 0 < L) (N : ℕ) : Measurable (fourierSmooth L hL.ne' N) := by
  have : fourierSmooth L hL.ne' N = FourierChart.fourierChart L hL N :=
    funext fun z => fourierSmooth_eq_fourierChart L hL N z
  rw [this]
  exact FourierChart.measurable_fourierChart L hL N

/-- The probe's complete-energy Fourier density is Borel measurable (so `withDensity` is the source density). -/
theorem measurable_fourierDensity_probe (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) : Measurable (fourierDensity β L N hE) := by
  have h : fourierDensity β L N hE = fun z => Real.exp (-∑' j : ℕ,
      β j * periodCharge j L (FourierChart.fourierChart L hL N z).val.toFun) := by
    funext z
    unfold fourierDensity fullEnergy chargeEnergy
    rw [← fourierSmooth_eq_fourierChart L hL N z]
    rfl
  rw [h]
  exact Real.measurable_exp.comp (FourierChart.measurable_fourierEnergy β L hL N).neg

end NlsGge.Signed.Periodic.CP7FP01Probe
