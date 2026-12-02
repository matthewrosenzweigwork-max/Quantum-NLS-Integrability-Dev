import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseProfileNormalization

/-!
The complete normalized one-dimensional Fourier obstruction for the
physical two-particle contact state. The unique Bethe momentum, strictly
positive original Lebesgue normalization, non-C¹ cusp and divergence of
actual fourth-weighted Fourier cosine integrals are all proved together.
The two-body torus Hilbert-space and physical Gibbs operator interfaces
remain required for the original A-014 proposition.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

/-- Complete source-normalized real Fourier component of the two-body
physical contact singularity, with no abstract spectral hypotheses:
for every physical positive period and coupling there is a unique Bethe
momentum whose explicitly normalized cosine profile has its exact
contact cusp and divergent fourth-frequency Fourier cosine energy. -/
theorem existsUnique_normalized_bethe_contact_fourier_obstruction
    (L eps : ℝ) (hL : 0 < L) (heps : 0 < eps) :
    ∃! k : ℝ,
      0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      L * (∫ r in (0 : ℝ)..L,
        (bethePhysicalContactAmplitude k L *
          Real.cos (k * (r - L / 2))) ^ 2) = 1 ∧
      ¬ DifferentiableAt ℝ
        (betheContactLift (bethePhysicalContactAmplitude k L) k L) 0 ∧
      ¬ Summable
        (betheFourierCosFourthTerm (bethePhysicalContactAmplitude k L) k L) := by
  obtain ⟨k, ⟨hk, hkupper, hroot⟩, huniq⟩ :=
    bethe_positive_root_existsUnique L eps hL heps
  have hC := bethePhysicalContactAmplitude_pos k L hL hk hkupper
  refine ⟨k, ⟨hk, hkupper, hroot, ?_, ?_, ?_⟩, ?_⟩
  · exact bethePhysicalContactAmplitude_normalization k L hL hk hkupper
  · exact betheContactLift_not_differentiableAt
      (bethePhysicalContactAmplitude k L) k L eps hC heps
      (bethe_positive_root_phase L k hL hk hkupper) hroot
  · exact betheFourierCosFourth_not_summable
      (bethePhysicalContactAmplitude k L) k L hC hL hk hkupper
  · intro y hy
    exact huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩

end LLFP.A009Reuse
