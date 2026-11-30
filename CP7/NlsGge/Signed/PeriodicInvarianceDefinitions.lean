import NlsGge.Signed.ReferenceIndependenceTrace
import NlsGge.Signed.FourierChartIdentification
import NlsGge.Signed.SymbolDefinitions

/-! Literal definitions from the independently approved FP-08 r32 packet.

No invariance or existence theorem is asserted by these definitions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal ContDiff
namespace NlsGge.Signed.Periodic.CP7FP08Probe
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

/-- NEW: spatial translation `u ↦ u(· + y)` on smooth `L`-periodic fields. -/
def periodTranslate (L y : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff (fun x => u.val.toFun (x + y))
    ((smoothPeriodic_contDiff L u).comp (contDiff_id.add contDiff_const)), by
    intro x
    change u.val.toFun (x + L + y) = u.val.toFun (x + y)
    rw [add_right_comm, u.property (x + y)]⟩

/-- NEW: constant complex phase rotation `u ↦ e^{iα} u`. -/
def phaseRotate (L α : ℝ) (u : SmoothPeriodic L) : SmoothPeriodic L :=
  ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff
    (fun x => Complex.exp ((α : ℂ) * Complex.I) * u.val.toFun x)
    (contDiff_const.mul (smoothPeriodic_contDiff L u)), by
    intro x
    change Complex.exp ((α : ℂ) * Complex.I) * u.val.toFun (x + L) =
      Complex.exp ((α : ℂ) * Complex.I) * u.val.toFun x
    rw [u.property x]⟩

end NlsGge.Signed.Periodic.CP7FP08Probe
