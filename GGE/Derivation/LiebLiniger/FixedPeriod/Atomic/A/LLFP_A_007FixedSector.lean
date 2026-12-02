import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_007FinTwoPerm
import LiebLiniger.FixedPeriod.Quantum.SymmetricSector

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod

/-- The original two-particle wave, viewed as a continuous function on
the exact Fin 2 coordinate space used by SymmetricSector. -/
def contactFinTwoContinuous (L k C : ℝ) [Fact (0 < L)] :
    C((Fin 2 → AddCircle L), ℂ) :=
  ⟨fun z => contactTwoParticleWave L k C (z 0, z 1), by
    have hc : Continuous (fun z : Fin 2 → AddCircle L => (z 0, z 1)) := by
      fun_prop
    exact (contactTwoParticleWave_continuous L k C).comp hc⟩

/-- The corresponding actual source-sector L² wave. -/
def contactFinTwoDirectLp (L k C : ℝ) [Fact (0 < L)] :
    Quantum.ProductL2 (volume : Measure (AddCircle L)) (Fin 2) :=
  (ContinuousMap.toLp 2
    (Measure.pi fun _ : Fin 2 => (volume : Measure (AddCircle L))) ℂ)
      (contactFinTwoContinuous L k C)

/-- This Fin 2 L² representation coincides with the canonical isometric
coordinate transport of the original product-torus physical wave. -/
theorem contactFinTwoDirectLp_eq_transport (L k C : ℝ) [Fact (0 < L)] :
    contactFinTwoDirectLp L k C = contactFinTwoLp L k C := by
  apply Lp.ext
  have hleft := ContinuousMap.coeFn_toLp (p := 2)
    (Measure.pi fun _ : Fin 2 => (volume : Measure (AddCircle L))) (𝕜 := ℂ)
    (contactFinTwoContinuous L k C)
  have hright := Lp.coeFn_compMeasurePreserving
    (contactTwoParticleLp L k C)
    (measurePreserving_piFinTwo (fun _ : Fin 2 =>
      (volume : Measure (AddCircle L))))
  have hpair := (measurePreserving_piFinTwo (fun _ : Fin 2 =>
      (volume : Measure (AddCircle L)))).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p := 2)
        (volume : Measure (AddCircle L × AddCircle L)) (𝕜 := ℂ)
        (contactTwoParticleContinuous L k C))
  filter_upwards [hleft, hright, hpair] with z hl hr hp
  calc
    contactFinTwoDirectLp L k C z =
        contactTwoParticleWave L k C (z 0, z 1) := hl
    _ = contactTwoParticleLp L k C ((MeasurableEquiv.piFinTwo
        (fun _ : Fin 2 => AddCircle L)) z) := by
        simpa only [Function.comp_apply, contactTwoParticleLp,
          MeasurableEquiv.piFinTwo_apply, contactTwoParticleContinuous,
          ContinuousMap.coe_mk] using hp.symm
    _ = contactFinTwoLp L k C z := hr.symm

/-- Every genuine two-coordinate permutation fixes the actual physical
contact wave in the source Hilbert L² space. -/
theorem contactFinTwoDirectLp_perm (L k C : ℝ) [Fact (0 < L)]
    (σ : Equiv.Perm (Fin 2)) :
    Quantum.permutationL2 (volume : Measure (AddCircle L)) σ
      (contactFinTwoDirectLp L k C) = contactFinTwoDirectLp L k C := by
  apply Lp.ext
  have hleft := Lp.coeFn_compMeasurePreserving
    (contactFinTwoDirectLp L k C)
    (Quantum.coordinatePermutation_measurePreserving
      (volume : Measure (AddCircle L)) σ)
  have hright := ContinuousMap.coeFn_toLp (p := 2)
    (Measure.pi fun _ : Fin 2 => (volume : Measure (AddCircle L))) (𝕜 := ℂ)
    (contactFinTwoContinuous L k C)
  have hcomp := (Quantum.coordinatePermutation_measurePreserving
      (volume : Measure (AddCircle L)) σ).quasiMeasurePreserving.ae_eq_comp hright
  filter_upwards [hleft, hright, hcomp] with z hl hr hc
  calc
    (Quantum.permutationL2 (volume : Measure (AddCircle L)) σ
      (contactFinTwoDirectLp L k C)) z =
        contactFinTwoDirectLp L k C
          (Quantum.coordinatePermutation σ z) := hl
    _ = contactTwoParticleWave L k C (z (σ 0), z (σ 1)) := by
      simpa only [Function.comp_apply, contactFinTwoDirectLp,
        contactFinTwoContinuous, ContinuousMap.coe_mk,
        Quantum.coordinatePermutation_apply] using hc
    _ = contactTwoParticleWave L k C (z 0, z 1) :=
      contactFinTwo_wave_fixed L k C σ z
    _ = contactFinTwoDirectLp L k C z := hr.symm

/-- The original wave is an element of the actual closed symmetric
two-particle Hilbert space, not just a symmetric representative. -/
def contactSymmetricSector (L k C : ℝ) [Fact (0 < L)] :
    Quantum.SymmetricSector (volume : Measure (AddCircle L)) 2 :=
  ⟨contactFinTwoDirectLp L k C,
    (Quantum.mem_symmetricSectorSpace
      (volume : Measure (AddCircle L)) 2 _).mpr
      (Quantum.symmetrizeL2_of_fixed
        (volume : Measure (AddCircle L))
        (contactFinTwoDirectLp L k C)
        (contactFinTwoDirectLp_perm L k C))⟩

/-- The norm of the actual closed symmetric-sector element is exactly the
physical two-particle product-torus norm, including the source measure. -/
theorem contactSymmetricSector_norm (L k C : ℝ) [Fact (0 < L)] :
    ‖contactSymmetricSector L k C‖ =
      ‖contactTwoParticleLp L k C‖ := by
  calc
    ‖contactSymmetricSector L k C‖ = ‖contactFinTwoDirectLp L k C‖ := rfl
    _ = ‖contactFinTwoLp L k C‖ := by
      rw [contactFinTwoDirectLp_eq_transport]
    _ = ‖contactTwoParticleLp L k C‖ := contactFinTwoLp_norm L k C

/-- The entire source A-007 claim on the original closed symmetric
two-particle Hilbert carrier: positive root and amplitude, exact norm one,
periodic exchange-symmetric representative and nonzero contact jump. -/
theorem exists_normalized_symmetric_contactSector (ε L : ℝ)
    [Fact (0 < L)] (hε : 0 < ε) :
    ∃ k C : ℝ, k ∈ Set.Ioo 0 (Real.pi / L) ∧
      2 * k * Real.tan (k * L / 2) = ε ∧
      0 < C ∧ ‖contactSymmetricSector L k C‖ = 1 ∧
      (∀ x y : AddCircle L,
        contactTwoParticleContinuous L k C (x, y) =
          contactTwoParticleContinuous L k C (y, x)) ∧
      (deriv (contactCosineProfile k L C) 0 -
        deriv (contactCosineProfile k L C) L =
          ε * (C * Real.cos (k * L / 2)) ∧
        0 < deriv (contactCosineProfile k L C) 0 -
          deriv (contactCosineProfile k L C) L) := by
  obtain ⟨k, C, hk, hroot, hC, hnorm, hsym, hjump⟩ :=
    exists_normalized_symmetric_contactWave ε L hε
  refine ⟨k, C, hk, hroot, hC, ?_, hsym, hjump⟩
  rw [contactSymmetricSector_norm]
  exact hnorm

end LiebLiniger.FixedPeriod
end
