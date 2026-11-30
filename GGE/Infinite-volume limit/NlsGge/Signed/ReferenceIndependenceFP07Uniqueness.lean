import NlsGge.Signed.ReferenceIndependenceTrace
import NlsGge.Signed.FourierChartIdentification

/-!
# Conditional full-Fourier-limit uniqueness for FP-07

The Fourier definitions and the statement below are copied literally from the
independently approved FP-07 packet (round 38), retaining its namespace so that
elaborated-type comparison is direct. This proves its explicitly conditional
uniqueness helper only. It asserts no existence of either physical law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff

namespace NlsGge.Signed.Periodic.CP7FP07Probe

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

/-- Finite common-reference likelihood: literal FP-01 formula. -/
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

/-- The approved Fourier field is exactly the shared physical chart. -/
theorem fourierSmooth_eq_shared (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierCoordinates N) :
    fourierSmooth L hL.ne' N z = FourierChart.fourierChart L hL N z :=
  FourierChart.eq_fourierChart_of_toFun L hL N z _ (fun _ => rfl)

end NlsGge.Signed.Periodic.CP7FP07Probe

namespace NlsGge.Signed.Periodic
open CP7FP07Probe

/-- Conditional uniqueness of candidate laws with the approved full-sequence
Fourier-limit characterization; this is not the FP-07 existence theorem. -/
theorem reference_independent_law_of_fourier_limits :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L),
    ∀ a₀₁ a₂₁ : ℝ, IsConvexReference p b (physicalCorrection β a₀₁ a₂₁) →
    ∀ a₀₂ a₂₂ : ℝ, IsConvexReference p b (physicalCorrection β a₀₂ a₂₂) →
    ∀ μ₁ μ₂ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ₁ → IsProbabilityMeasure μ₂ →
      IsFourierCanonicalLimit β L hL μ₁ → IsFourierCanonicalLimit β L hL μ₂ →
      μ₁ = μ₂ := by
  intro p b _hp _hb β _hβ L hL _a₀₁ _a₂₁ _hS₁ _a₀₂ _a₂₂ _hS₂ μ₁ μ₂ hμ₁ hμ₂ hlim₁ hlim₂
  let : IsProbabilityMeasure μ₁ := hμ₁
  let : IsProbabilityMeasure μ₂ := hμ₂
  obtain ⟨hE₁, hpos₁, hfin₁, htests₁⟩ := hlim₁
  obtain ⟨_hE₂, _hpos₂, _hfin₂, htests₂⟩ := hlim₂
  apply ReferenceIndependence.measure_eq_of_physicalH1_test_limits L hL
    (fun N G => ∫ z, G (physicalSobolevEmbedding L hL 1 (fourierSmooth L hL.ne' N z))
      ∂(normalizedFourierCoordinateMeasure β L N (hE₁ N) (hpos₁ N) (hfin₁ N)))
  · exact htests₁ 1 le_rfl
  · exact htests₂ 1 le_rfl

end NlsGge.Signed.Periodic
