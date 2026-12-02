import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009ReuseHilbertRealization
import Mathlib.MeasureTheory.Function.L2Space

/-!
The physical two-particle Fourier coefficient is represented here as an actual
Hilbert-space inner product on the original complex L² torus with product
unnormalized Haar measure. This is needed to connect the already proved
divergent Fourier series with the free fourth-derivative quadratic form.

These results do not identify or close the self-adjoint free operator's form
domain. The original A-014 Gibbs and relative-entropy theorem remains open.
-/
set_option autoImplicit false
noncomputable section

namespace LLFP.A009Reuse

open MeasureTheory AddCircle
open scoped InnerProductSpace

variable (L : ℝ) [Fact (0 < L)]

/-- The normalized complex Fourier mode on the original physical two-torus.
Its scale is L inverse because each one-particle circle has Haar mass L. -/
def physicalTwoParticleFourierMode (p : ℤ × ℤ)
    (z : AddCircle L × AddCircle L) : ℂ :=
  (1 / (L : ℂ)) * (fourier p.1 z.1 * fourier p.2 z.2)

/-- A physical Fourier mode belongs to the actual two-coordinate L² space. -/
theorem physicalTwoParticleFourierMode_memLp (p : ℤ × ℤ) :
    MemLp (physicalTwoParticleFourierMode L p) 2 (volume.prod volume) := by
  have hc : Continuous (physicalTwoParticleFourierMode L p) := by
    unfold physicalTwoParticleFourierMode
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  have hcont : Continuous (fun z : AddCircle L × AddCircle L =>
      ‖physicalTwoParticleFourierMode L p z‖ ^ 2) := hc.norm.pow 2
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The physical normalized Fourier mode as a genuine Hilbert vector. -/
def physicalTwoParticleFourierModeLp (p : ℤ × ℤ) :
    Lp ℂ 2 ((volume : Measure (AddCircle L)).prod
      (volume : Measure (AddCircle L))) :=
  (physicalTwoParticleFourierMode_memLp L p).toLp
    (physicalTwoParticleFourierMode L p)

/-- The Fourier Hilbert vector retains exactly the pointwise character a.e. -/
theorem physicalTwoParticleFourierModeLp_ae (p : ℤ × ℤ) :
    (physicalTwoParticleFourierModeLp L p :
      AddCircle L × AddCircle L → ℂ) =ᵐ[volume.prod volume]
        physicalTwoParticleFourierMode L p := by
  exact (physicalTwoParticleFourierMode_memLp L p).coeFn_toLp

/-- Inner product of the genuine physical Hilbert mode and the normalized
Bethe vector equals the previously derived, fully physical Fourier integral. -/
theorem physicalTwoParticleFourierMode_inner_bethe (C k : ℝ) (p : ℤ × ℤ) :
    ⟪physicalTwoParticleFourierModeLp L p,
      bethePhysicalTwoParticleLp L C k⟫_ℂ =
        bethePhysicalFullFourierCoeff L C k p := by
  rw [L2.inner_def]
  have hpoint (z : AddCircle L × AddCircle L) :
      ⟪physicalTwoParticleFourierMode L p z,
        bethePhysicalTwoParticleState L C k z⟫_ℂ =
        (1 / (L : ℂ)) *
          (bethePhysicalTwoParticleState L C k z *
            (fourier (-p.1) z.1 * fourier (-p.2) z.2)) := by
    simp [physicalTwoParticleFourierMode, RCLike.inner_apply,
      mul_comm, mul_left_comm, mul_assoc]
  rw [show
    (∫ z : AddCircle L × AddCircle L,
      ⟪(physicalTwoParticleFourierModeLp L p :
          AddCircle L × AddCircle L → ℂ) z,
        (bethePhysicalTwoParticleLp L C k :
          AddCircle L × AddCircle L → ℂ) z⟫_ℂ ∂volume.prod volume) =
    (∫ z : AddCircle L × AddCircle L,
      ⟪physicalTwoParticleFourierMode L p z,
        bethePhysicalTwoParticleState L C k z⟫_ℂ ∂volume.prod volume) from by
        apply integral_congr_ae
        filter_upwards [physicalTwoParticleFourierModeLp_ae L p,
          bethePhysicalTwoParticleLp_ae L C k] with z hm hs
        rw [hm, hs]]
  simp_rw [hpoint]
  unfold bethePhysicalFullFourierCoeff
  rw [integral_const_mul]

/-- The actual free fourth-derivative Fourier-energy term, now written
entirely as an inner product of vectors in the physical complex L² space.
The vector and the Fourier character both use unnormalized product Haar. -/
def bethePhysicalHilbertFourthTerm (C k : ℝ) (p : ℤ × ℤ) : ℝ :=
  physicalFreeFourthFourierWeight L p *
    ‖⟪physicalTwoParticleFourierModeLp L p,
        bethePhysicalTwoParticleLp L C k⟫_ℂ‖ ^ 2

/-- The original Fourier-integral expression agrees exactly with the
Hilbert-space matrix coefficient expression, not just formally or a.e. -/
theorem bethePhysicalHilbertFourthTerm_eq (C k : ℝ) (p : ℤ × ℤ) :
    bethePhysicalHilbertFourthTerm L C k p =
      bethePhysicalFullFourthTerm L C k p := by
  unfold bethePhysicalHilbertFourthTerm bethePhysicalFullFourthTerm
  rw [physicalTwoParticleFourierMode_inner_bethe]

/-- The normalized physical Bethe L² vector has divergent genuine
Hilbert Fourier fourth-energy. No unbounded-operator domain is presumed. -/
theorem bethePhysicalHilbertFourthTerm_not_summable
    (C k : ℝ) (hC : 0 < C) (hL : 0 < L)
    (hk : 0 < k) (hkupper : k < Real.pi / L) :
    ¬ Summable (bethePhysicalHilbertFourthTerm L C k) := by
  intro hs
  have heq :
      bethePhysicalHilbertFourthTerm L C k =
        bethePhysicalFullFourthTerm L C k := by
    funext p
    exact bethePhysicalHilbertFourthTerm_eq L C k p
  exact (bethePhysicalFullFourthTerm_not_summable L C k hC hL hk hkupper)
    (heq ▸ hs)

/-- For each positive period and coupling, the unique physical Bethe
momentum yields a unit vector in the actual L² two-particle Hilbert space
whose full fourth-frequency spectral series of Hilbert coefficients diverges.
This is not yet an identification of the physical self-adjoint free form. -/
theorem existsUnique_normalized_bethe_hilbert_fourier_obstruction
    (eps : ℝ) (hL : 0 < L) (heps : 0 < eps) :
    ∃! k : ℝ,
      0 < k ∧ k < Real.pi / L ∧
      2 * k * Real.tan (k * L / 2) = eps ∧
      ‖bethePhysicalTwoParticleLp L
        (bethePhysicalContactAmplitude k L) k‖ = 1 ∧
      ¬ Summable (bethePhysicalHilbertFourthTerm L
        (bethePhysicalContactAmplitude k L) k) := by
  obtain ⟨k, ⟨hk, hu, hroot⟩, huniq⟩ :=
    bethe_positive_root_existsUnique L eps hL heps
  have hC := bethePhysicalContactAmplitude_pos k L hL hk hu
  refine ⟨k, ⟨hk, hu, hroot, ?_, ?_⟩, ?_⟩
  · exact bethePhysicalTwoParticleLp_norm_one L k hL hk hu
  · exact bethePhysicalHilbertFourthTerm_not_summable L
      (bethePhysicalContactAmplitude k L) k hC hL hk hu
  · intro y hy
    exact huniq y ⟨hy.1, hy.2.1, hy.2.2.1⟩

end LLFP.A009Reuse
