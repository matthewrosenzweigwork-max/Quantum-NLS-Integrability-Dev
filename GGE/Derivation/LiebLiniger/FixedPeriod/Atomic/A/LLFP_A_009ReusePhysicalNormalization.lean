import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReusePhysicalState

/-!
The normalized physical Bethe contact eigenfunction as an actual element
of the two-particle complex Hilbert L2 carrier over the unnormalized
periodic torus.  This proves the original two-coordinate norm equals one,
not merely the earlier interval formula for the relative profile.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle

variable (L : ℝ) [Fact (0 < L)]

/-- Norm square of the physically periodic cosine profile has the
expected original real Lebesgue integral, with no probability Haar factor. -/
theorem bethePhysicalPeriodicProfile_norm_integral (C k : ℝ) :
    (∫ r : AddCircle L, ‖bethePhysicalPeriodicProfile L C k r‖ ^ 2) =
      ∫ r in (0 : ℝ)..L, (C * Real.cos (k * (r - L / 2))) ^ 2 := by
  have heq : (fun r : AddCircle L => ‖bethePhysicalPeriodicProfile L C k r‖ ^ 2) =
      AddCircle.liftIoc L 0 (fun r : ℝ =>
        ‖(((C * Real.cos (k * (r - L / 2)) : ℝ) : ℂ))‖ ^ 2) := by
    rfl
  rw [heq, AddCircle.integral_liftIoc_eq_intervalIntegral]
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The *actual* physical two-coordinate symmetric relative-coordinate
wavefunction, before any assumption about the interacting Hamiltonian. -/
def bethePhysicalTwoParticleState (C k : ℝ) :
    AddCircle L × AddCircle L → ℂ :=
  fun z => bethePhysicalPeriodicProfile L C k (z.2 - z.1)

/-- The physical two-particle wavefunction is continuous and therefore
square-integrable with respect to unnormalized product Haar. -/
theorem bethePhysicalTwoParticleState_norm_integrable (C k : ℝ) :
    Integrable (fun z : AddCircle L × AddCircle L =>
      ‖bethePhysicalTwoParticleState L C k z‖ ^ 2)
      (volume.prod volume) := by
  have hc : Continuous (fun z : AddCircle L × AddCircle L =>
      ‖bethePhysicalTwoParticleState L C k z‖ ^ 2) := by
    unfold bethePhysicalTwoParticleState
    have hF := bethePhysicalPeriodicProfile_continuous L C k
    fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Exact physical product Lebesgue normalization: center-of-mass factor
is L, not one. -/
theorem bethePhysicalTwoParticleState_norm_integral (C k : ℝ) :
    (∫ z : AddCircle L × AddCircle L,
       ‖bethePhysicalTwoParticleState L C k z‖ ^ 2 ∂volume.prod volume) =
      L * (∫ r in (0 : ℝ)..L,
        (C * Real.cos (k * (r - L / 2))) ^ 2) := by
  have hf := bethePhysicalTwoParticleState_norm_integrable L C k
  rw [integral_prod _ hf]
  have hi (x : AddCircle L) :
      (∫ y : AddCircle L,
        ‖bethePhysicalPeriodicProfile L C k (y - x)‖ ^ 2) =
      (∫ r : AddCircle L,
        ‖bethePhysicalPeriodicProfile L C k r‖ ^ 2) := by
    exact integral_sub_right_eq_self (fun r : AddCircle L =>
      ‖bethePhysicalPeriodicProfile L C k r‖ ^ 2) x
  simp only [bethePhysicalTwoParticleState]
  simp_rw [hi]
  rw [integral_const, bethePhysicalPeriodicProfile_norm_integral]
  have hL : 0 ≤ L := (Fact.out : 0 < L).le
  simp [AddCircle.measure_univ, Measure.real, hL, smul_eq_mul]

/-- The normalized original Bethe contact state has *exactly* unit norm on
the genuine two-particle Hilbert carrier for every admissible physical
Bethe momentum and period. -/
theorem bethePhysicalTwoParticleState_unit_norm (k : ℝ)
    (hL : 0 < L) (hk : 0 < k) (hkupper : k < Real.pi / L) :
    (∫ z : AddCircle L × AddCircle L,
      ‖bethePhysicalTwoParticleState L (bethePhysicalContactAmplitude k L) k z‖ ^ 2
       ∂volume.prod volume) = 1 := by
  rw [bethePhysicalTwoParticleState_norm_integral]
  exact bethePhysicalContactAmplitude_normalization k L hL hk hkupper

end LLFP.A009Reuse
