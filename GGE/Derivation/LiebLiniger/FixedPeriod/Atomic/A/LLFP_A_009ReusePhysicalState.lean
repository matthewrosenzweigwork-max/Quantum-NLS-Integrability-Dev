import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReusePhysicalFourierBridge

/-!
Actual continuous periodic Bethe relative-coordinate profile and its
unnormalized two-particle Fourier coefficient, with no integrability premise.
This uses the physical additive circle of period L and Haar mass L, not the
probability-Haar convention used to define Mathlib's Fourier coefficients.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle

variable (L : ℝ) [Fact (0 < L)]

/-- Physical periodic relative-coordinate Bethe profile from the real
cosine on the Ioc fundamental interval, with no endpoint ambiguity. -/
def bethePhysicalPeriodicProfile (C k : ℝ) : AddCircle L → ℂ :=
  AddCircle.liftIoc L 0 (fun r : ℝ =>
    ((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ))

/-- The physical contact wavefunction is continuous at the period seam.
The *derivative* has a jump, but the endpoint values are equal. -/
theorem bethePhysicalPeriodicProfile_continuous (C k : ℝ) :
    Continuous (bethePhysicalPeriodicProfile L C k) := by
  unfold bethePhysicalPeriodicProfile
  apply AddCircle.liftIoc_zero_continuous
  · congr 1
    have heq : k * (0 - L / 2) = -(k * (L - L / 2)) := by ring
    rw [heq, Real.cos_neg]
  · exact (show Continuous (fun r : ℝ =>
      ((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ)) by fun_prop).continuousOn

/-- No added integrability hypothesis is required for the genuine
continuous symmetric two-coordinate state and a Fourier character. -/
theorem bethePhysicalPeriodicProfile_two_particle_fourier_integrable
    (C k : ℝ) (n : ℤ) :
    Integrable (fun z : AddCircle L × AddCircle L =>
      bethePhysicalPeriodicProfile L C k (z.2 - z.1) *
        fourier (-n) (z.2 - z.1)) (volume.prod volume) := by
  have hc : Continuous (fun z : AddCircle L × AddCircle L =>
      bethePhysicalPeriodicProfile L C k (z.2 - z.1) *
        fourier (-n) (z.2 - z.1)) := by
    have hcF := bethePhysicalPeriodicProfile_continuous L C k
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The exact normalized two-particle physical Fourier coefficient at
antidiagonal frequency (-n,n) equals L times the genuine interval-integral
Fourier coefficient proved in the earlier Wronskian calculation. -/
theorem bethePhysicalPeriodicProfile_two_particle_fourier (C k : ℝ) (n : ℕ) :
    (1 / (L : ℂ)) *
      (∫ z : AddCircle L × AddCircle L,
        bethePhysicalPeriodicProfile L C k (z.2 - z.1) *
          (fourier ((n + 1 : ℕ) : ℤ) z.1 *
            fourier (-((n + 1 : ℕ) : ℤ)) z.2) ∂volume.prod volume) =
      (L : ℂ) * betheFourierComplexMoment C k L n := by
  rw [physicalTorus_fourier_antidiagonal_normalized L
    (bethePhysicalPeriodicProfile L C k) ((n + 1 : ℕ) : ℤ)
    (bethePhysicalPeriodicProfile_two_particle_fourier_integrable L C k _)]
  exact congrArg ((L : ℂ) * ·) (physicalTorus_bethe_fourierCoeff L C k n)

end LLFP.A009Reuse
