import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_016Modes
import LiebLiniger.FixedPeriod.Quantum.PhysicalFourierCompactCompression

/-! LLFP-Q2-018 (support): the Q2-017 physical compression is finite-mode supported.

Q2-017 (`compactKernel_compress_norm_tendsto`) compresses a compact kernel `A : Sym^p →L Sym^q` with
the physical tensor-power projections `P_D^{⊗n}` onto the symmetric tensors of the Fourier range
`physicalFourierRange L D` (the modes `-D, …, D`). Q2-016 consumes kernels supported on the first
`d` modes of the nested physical order `q2003PhysicalFourierFrame L d` (`FiniteModeSupported`). Here
the two are matched: the range of `P_D` lies in the span of the first `2D+1` nested modes (the nested
order lists `0,-1,1,-2,2,…`, `q2003PhysicalModeIndex_prefix`), hence the compression
`(Q_D ∘ A) ∘ P_D` is `FiniteModeSupported` on the frame `q2003PhysicalFourierFrame L (2D+1)`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2018

variable (L : ℝ) [Fact (0 < L)]

/-- The Fourier range `{-D,…,D}` lies in the span of the first `2D+1` nested physical modes. -/
theorem physicalFourierRange_le_frameSpace (D : ℕ) :
    physicalFourierRange L D ≤ oneParticleModeSpace (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L (2 * D + 1)) := by
  rintro x ⟨u, rfl⟩
  change physicalFullFourierProjection L D u ∈ _
  rw [physicalFullFourierProjection_sum]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have hlt : Equiv.intEquivNat m < 2 * D + 1 := (q2003PhysicalModeIndex_prefix D m).1 hm
  refine Submodule.subset_span ⟨⟨Equiv.intEquivNat m, hlt⟩, ?_⟩
  simp [q2003PhysicalFourierFrame, q2003PhysicalModeIndex]

/-- The physical tensor cutoff sector lies in the symmetric sector of the first `2D+1` nested modes. -/
theorem physicalFourierSectorSpace_le (D n : ℕ) :
    physicalFourierSectorSpace L D n ≤
      finiteModeSymmetricSpace (volume : Measure (AddCircle L))
        (q2003PhysicalFourierFrame L (2 * D + 1)) n :=
  symmetricSubspace_mono (volume : Measure (AddCircle L)) (physicalFourierRange_le_frameSpace L D) n

/-- **The Q2-017 compression is finite-mode supported.** For every bounded kernel `A` and every
cutoff `D`, `P_D^{⊗q} A P_D^{⊗p}` equals its own compression to the first `2D+1` nested physical
modes. -/
theorem compress_finiteModeSupported (D p q : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    LLFPQ2016.FiniteModeSupported (volume : Measure (AddCircle L))
      (q2003PhysicalFourierFrame L (2 * D + 1))
      (((symmetricFourierProjection L D q).comp A).comp (symmetricFourierProjection L D p)) := by
  unfold LLFPQ2016.FiniteModeSupported
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply]
  have hP : (physicalFourierSectorSpace L D p).starProjection
      ((finiteModeSymmetricSpace (volume : Measure (AddCircle L))
        (q2003PhysicalFourierFrame L (2 * D + 1)) p).starProjection x) =
      (physicalFourierSectorSpace L D p).starProjection x :=
    DFunLike.congr_fun
      (Submodule.starProjection_comp_starProjection_of_le (physicalFourierSectorSpace_le L D p)) x
  have hP' : symmetricFourierProjection L D p
      ((finiteModeSymmetricSpace (volume : Measure (AddCircle L))
        (q2003PhysicalFourierFrame L (2 * D + 1)) p).starProjection x) =
      symmetricFourierProjection L D p x := hP
  rw [hP']
  exact Submodule.starProjection_eq_self_iff.2
    (physicalFourierSectorSpace_le L D q (Submodule.starProjection_apply_mem _ _))

end LLFPQ2018

end LiebLiniger.FixedPeriod.Quantum
end
