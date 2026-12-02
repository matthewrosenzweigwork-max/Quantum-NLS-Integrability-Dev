import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReusePhysicalNormalization

/-!
Actual two-coordinate antidiagonal Fourier-moment divergence of the
physical normalized Bethe profile. This is a theorem about its genuine
Fourier coefficients on the original complex two-torus L2 carrier,
not an assumed unbounded fourth-derivative quadratic-form realization.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle

variable (L : ℝ) [Fact (0 < L)]

/-- The actual antidiagonal Fourier energy of the physical two-particle
Bethe state; the normalized complex Fourier mode has factor L inverse. -/
def bethePhysicalTwoParticleFourierFourthTerm (C k : ℝ) (n : ℕ) : ℝ :=
  betheFourierFrequency L n ^ 4 *
    ‖(1 / (L : ℂ)) *
      (∫ z : AddCircle L × AddCircle L,
        bethePhysicalTwoParticleState L C k z *
          (fourier ((n + 1 : ℕ) : ℤ) z.1 *
            fourier (-((n + 1 : ℕ) : ℤ)) z.2)
          ∂volume.prod volume)‖ ^ 2

/-- The physical two-particle antidiagonal Fourier term is exactly L²
times the earlier true one-particle relative Fourier term. -/
theorem bethePhysicalTwoParticleFourierFourthTerm_eq (C k : ℝ) (n : ℕ) :
    bethePhysicalTwoParticleFourierFourthTerm L C k n =
      L ^ 2 * betheFourierComplexFourthTerm C k L n := by
  unfold bethePhysicalTwoParticleFourierFourthTerm betheFourierComplexFourthTerm
  change betheFourierFrequency L n ^ 4 *
    ‖(1 / (L : ℂ)) *
      (∫ z : AddCircle L × AddCircle L,
        bethePhysicalPeriodicProfile L C k (z.2 - z.1) *
          (fourier ((n + 1 : ℕ) : ℤ) z.1 *
            fourier (-((n + 1 : ℕ) : ℤ)) z.2)
          ∂volume.prod volume)‖ ^ 2 =
    L ^ 2 *
      (betheFourierFrequency L n ^ 4 * ‖betheFourierComplexMoment C k L n‖ ^ 2)
  rw [bethePhysicalPeriodicProfile_two_particle_fourier L C k n]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_pos (Fact.out : 0 < L)]
  ring

/-- Genuine physically unnormalized two-coordinate Fourier coefficients
have infinite fourth-frequency antidiagonal quadratic sum for any positive
Bethe momentum, including the actual contact wavefunction. -/
theorem bethePhysicalTwoParticleFourierFourth_not_summable
    (C k : ℝ) (hC : 0 < C) (hL : 0 < L)
    (hk : 0 < k) (hkupper : k < Real.pi / L) :
    ¬ Summable (bethePhysicalTwoParticleFourierFourthTerm L C k) := by
  intro hs
  have hL2 : L ^ 2 ≠ 0 := ne_of_gt (pow_pos hL 2)
  have hs' := hs.mul_left (L ^ 2)⁻¹
  have hsum : Summable (betheFourierComplexFourthTerm C k L) := by
    convert hs' using 1
    funext n
    rw [bethePhysicalTwoParticleFourierFourthTerm_eq]
    field_simp
  exact (betheFourierComplexFourth_not_summable C k L hC hL hk hkupper) hsum

/-- An unconditional physical period/coupling theorem: the unique genuine
Bethe momentum produces a normalized two-coordinate wavefunction whose
actual antidiagonal complex Fourier fourth-energy series diverges.
It remains to identify the *physical free operator form domain*. -/
theorem existsUnique_normalized_bethe_two_particle_Fourier_obstruction
    (eps : ℝ) (hL : 0 < L) (heps : 0 < eps) :
    ∃! k : ℝ,
      0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      (∫ z : AddCircle L × AddCircle L,
        ‖bethePhysicalTwoParticleState L (bethePhysicalContactAmplitude k L) k z‖ ^ 2
          ∂volume.prod volume) = 1 ∧
      ¬ Summable (bethePhysicalTwoParticleFourierFourthTerm L
        (bethePhysicalContactAmplitude k L) k) := by
  obtain ⟨k, ⟨hk, hu, hroot⟩, huniq⟩ :=
    bethe_positive_root_existsUnique L eps hL heps
  have hC := bethePhysicalContactAmplitude_pos k L hL hk hu
  refine ⟨k, ⟨hk, hu, hroot, ?_, ?_⟩, ?_⟩
  · exact bethePhysicalTwoParticleState_unit_norm L k hL hk hu
  · exact bethePhysicalTwoParticleFourierFourth_not_summable L
      (bethePhysicalContactAmplitude k L) k hC hL hk hu
  · intro y hy
    exact huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩

end LLFP.A009Reuse
