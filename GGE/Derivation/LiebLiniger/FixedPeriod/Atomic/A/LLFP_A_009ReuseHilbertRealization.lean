import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseFullFourierEnergy
import Mathlib.MeasureTheory.Function.L2Space

/-!
The original normalized periodic Bethe state as a genuine element of the
complex two-particle Hilbert space with physical unnormalized Haar measure.
No a priori L2 regularity or cutoff is assumed.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle

variable (L : ℝ) [Fact (0 < L)]

/-- The original two-particle Bethe state belongs to the genuine complex
Hilbert L2 space, using the original unnormalized product Haar measure. -/
theorem bethePhysicalTwoParticleState_memLp (C k : ℝ) :
    MemLp (bethePhysicalTwoParticleState L C k) 2
      (volume.prod volume) := by
  have hc : Continuous (bethePhysicalTwoParticleState L C k) := by
    unfold bethePhysicalTwoParticleState
    have hF := bethePhysicalPeriodicProfile_continuous L C k
    fun_prop
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    (bethePhysicalTwoParticleState_norm_integrable L C k)

/-- Genuine physical complex Hilbert vector, without probability-Haar
renormalization. -/
def bethePhysicalTwoParticleLp (C k : ℝ) :
    Lp ℂ 2 ((volume : Measure (AddCircle L)).prod (volume : Measure (AddCircle L))) :=
  (bethePhysicalTwoParticleState_memLp L C k).toLp
    (bethePhysicalTwoParticleState L C k)

/-- Its L2 representative coincides almost everywhere with the previously
proved physically normalized, symmetric Bethe wavefunction. -/
theorem bethePhysicalTwoParticleLp_ae (C k : ℝ) :
    (bethePhysicalTwoParticleLp L C k : AddCircle L × AddCircle L → ℂ)
      =ᵐ[volume.prod volume] bethePhysicalTwoParticleState L C k := by
  exact (bethePhysicalTwoParticleState_memLp L C k).coeFn_toLp

/-- The Hilbert vector has norm exactly one for the original Bethe
amplitude; no change of two-particle measure or carrier occurs. -/
theorem bethePhysicalTwoParticleLp_norm_one (k : ℝ)
    (hL : 0 < L) (hk : 0 < k) (hu : k < Real.pi / L) :
    ‖bethePhysicalTwoParticleLp L (bethePhysicalContactAmplitude k L) k‖ = 1 := by
  let f := bethePhysicalTwoParticleLp L (bethePhysicalContactAmplitude k L) k
  have hnorm :
      ‖f‖ ^ 2 =
        ∫ z : AddCircle L × AddCircle L,
          ‖bethePhysicalTwoParticleState L (bethePhysicalContactAmplitude k L) k z‖ ^ 2
            ∂volume.prod volume := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
    rw [← integral_re]
    · apply integral_congr_ae
      filter_upwards [bethePhysicalTwoParticleLp_ae L
        (bethePhysicalContactAmplitude k L) k] with z hz
      rw [hz]
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
        (bethePhysicalTwoParticleState L
          (bethePhysicalContactAmplitude k L) k z)).symm
    · exact L2.integrable_inner f f
  rw [bethePhysicalTwoParticleState_unit_norm L k hL hk hu] at hnorm
  have hnonneg : 0 ≤ ‖f‖ := norm_nonneg _
  nlinarith

end LLFP.A009Reuse
