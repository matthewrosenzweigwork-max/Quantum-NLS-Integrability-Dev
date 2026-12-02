import LiebLiniger.FixedPeriod.Quantum.FiniteModeWickProduct
import LiebLiniger.FixedPeriod.Quantum.PhysicalFourierCompactCompression
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! LLFP-Q2-027 actual whole source draft. No compiler/review/acceptance claim. -/
/-! SAME actual finite Fourier ranges as orthonormal finite-mode carriers. The
chosen basis only coordinatizes the original subspace; it is not a new cutoff. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

def q2027PhysicalFourierBasis (D : ℕ) :
    Fin (Module.finrank ℂ (physicalFourierRange L D)) →
      Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  fun i => (stdOrthonormalBasis ℂ (physicalFourierRange L D) i :
    Lp ℂ 2 (volume : Measure (AddCircle L)))

theorem q2027PhysicalFourierBasis_orthonormal (D : ℕ) :
    Orthonormal ℂ (q2027PhysicalFourierBasis L D) := by
  change Orthonormal ℂ ((physicalFourierRange L D).subtypeₗᵢ ∘
    (stdOrthonormalBasis ℂ (physicalFourierRange L D)))
  exact (stdOrthonormalBasis ℂ (physicalFourierRange L D)).orthonormal.comp_linearIsometry
    (physicalFourierRange L D).subtypeₗᵢ

theorem q2027PhysicalFourierBasis_span (D : ℕ) :
    oneParticleModeSpace (volume : Measure (AddCircle L))
      (q2027PhysicalFourierBasis L D) = physicalFourierRange L D := by
  let K := physicalFourierRange L D
  let b := stdOrthonormalBasis ℂ K
  change Submodule.span ℂ (Set.range (K.subtype ∘ b)) = K
  have hb : Submodule.span ℂ (Set.range b) = ⊤ := by
    rw [← OrthonormalBasis.coe_toBasis]
    exact b.toBasis.span_eq
  rw [Set.range_comp, Submodule.span_image, hb, Submodule.map_subtype_top]

theorem q2027PhysicalFourierBasis_sectorSpace (D n : ℕ) :
    finiteModeSymmetricSpace (volume : Measure (AddCircle L))
      (q2027PhysicalFourierBasis L D) n = physicalFourierSectorSpace L D n := by
  change symmetricSubspace (volume : Measure (AddCircle L))
    (oneParticleModeSpace (volume : Measure (AddCircle L)) (q2027PhysicalFourierBasis L D)) n =
    symmetricSubspace (volume : Measure (AddCircle L)) (physicalFourierRange L D) n
  rw [q2027PhysicalFourierBasis_span]

theorem q2027PhysicalFourierBasis_projection (D n : ℕ) :
    (finiteModeSymmetricSpace (volume : Measure (AddCircle L))
      (q2027PhysicalFourierBasis L D) n).starProjection = symmetricFourierProjection L D n := by
  apply ContinuousLinearMap.ext
  intro x
  change (finiteModeSymmetricSpace (volume : Measure (AddCircle L))
      (q2027PhysicalFourierBasis L D) n).starProjection x =
    (physicalFourierSectorSpace L D n).starProjection x
  symm
  apply (physicalFourierSectorSpace L D n).eq_starProjection_of_mem_of_inner_eq_zero
  · rw [← q2027PhysicalFourierBasis_sectorSpace]
    exact Submodule.starProjection_apply_mem _ x
  · intro y hy
    apply (finiteModeSymmetricSpace (volume : Measure (AddCircle L))
      (q2027PhysicalFourierBasis L D) n).starProjection_inner_eq_zero
    rw [q2027PhysicalFourierBasis_sectorSpace]
    exact hy

/-- Q2-024 applied to the exact physical Fourier-compressed kernels. -/
theorem q2027PhysicalFourier_wick_product (D : ℕ) (epsilon : ℝ)
    (hepsilon : 0 < epsilon) (p q r s : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s) :
    let Ad := ((symmetricFourierProjection L D q).comp A).comp
      (symmetricFourierProjection L D p)
    let Bd := ((symmetricFourierProjection L D s).comp B).comp
      (symmetricFourierProjection L D r)
    sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon Ad *
      sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon Bd =
      ∑ j ∈ Finset.range (min p s + 1), ((epsilon : ℂ) ^ j / (j.factorial : ℂ)) •
        sourceFiniteParticleWick (volume : Measure (AddCircle L)) epsilon
          (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) Ad Bd j) := by
  have h := sourceFiniteParticleWick_finiteMode_product (volume : Measure (AddCircle L))
    epsilon hepsilon (q2027PhysicalFourierBasis L D)
    (q2027PhysicalFourierBasis_orthonormal L D) p q r s A B
  dsimp only at h ⊢
  simpa only [q2027PhysicalFourierBasis_projection] using h
end LiebLiniger.FixedPeriod.Quantum
end

