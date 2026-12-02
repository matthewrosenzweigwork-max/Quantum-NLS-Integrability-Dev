import LiebLiniger.FixedPeriod.Quantum.Q0005FiniteSectorField
import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedOperator

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped DirectSum ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The literal vacuum is an algebraic zero-particle vector, not an
abstract chosen vector. -/
def sourceFiniteParticleVacuum : SourceFiniteParticleSpace μ :=
  DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) 0
    (pureSymmetricTensor μ 0 (0 : H))

theorem sourceFiniteParticleVacuum_embedding :
    sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleVacuum μ) = vacuum μ := by
  rw [sourceFiniteParticleVacuum, sourceFiniteParticleFockEmbedding_lof]
  rfl

/-- The original source field applied to vacuum lives entirely in the first
particle sector, with the actual unscaled source Wick-creation operator. -/
theorem sourceFiniteParticleField_vacuum (f : H) :
    sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f (sourceFiniteParticleVacuum μ)) =
    lp.single 2 1
      (sourceWickCreation μ 1 f 0 (pureSymmetricTensor μ 0 (0 : H))) := by
  simp only [sourceFiniteParticleVacuum, sourceFiniteParticleField,
    LinearMap.add_apply, sourceFiniteParticleCreation_lof,
    sourceFiniteParticleAnnihilation_lof_zero, add_zero,
    sourceFiniteParticleFockEmbedding_lof]


/-- Coherent-state matrix element of the source field acting on the actual
vacuum. It has the correct normalization in the complete one-particle sector. -/
theorem sourceFiniteParticleField_vacuum_matrix (f h : H) :
    inner ℂ (exponentialVector μ h)
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (sourceFiniteParticleVacuum μ))) =
    inner ℂ h f := by
  rw [sourceFiniteParticleField_vacuum, lp.inner_single_right]
  change inner ℂ (exponentialSector μ 1 h)
      (sourceWickCreation μ 1 f 0 (pureSymmetricTensor μ 0 (0 : H))) = _
  have he : exponentialSector μ 1 h = pureSymmetricTensor μ 1 h := by
    simp [exponentialSector, factorialWeight]
  rw [he, sourceWickCreation_pairing]
  simp [sourceWickElementaryCoefficient]


/-- The original Fock Weyl infinitesimal generator, evaluated on the
vacuum, equals i times the literal source creation-plus-annihilation field
on that vacuum. The equality is of FULL Fock vectors, not merely a vacuum
expectation or a sectorwise conjecture. -/
theorem coherentWeylDerivative_vacuum_sourceField (f : H) :
    coherentWeylDerivative μ f (0 : H) =
      Complex.I • (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (sourceFiniteParticleVacuum μ))) := by
  let d : FockSpace μ := coherentWeylDerivative μ f (0 : H) -
    Complex.I • (sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f (sourceFiniteParticleVacuum μ)))
  have htest (h : H) : inner ℂ (exponentialVector μ h) d = 0 := by
    dsimp [d]
    rw [inner_sub_right, inner_smul_right,
      coherentWeylDerivative_matrix, sourceFiniteParticleField_vacuum_matrix]
    simp
  have hrev (h : H) : inner ℂ d (exponentialVector μ h) = 0 := by
    rw [← inner_conj_symm]
    rw [htest h]
    simp
  have hfun : (innerSL ℂ d : FockSpace μ →L[ℂ] ℂ) = 0 := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (exponentialVector_total μ))
    rintro _ ⟨h, rfl⟩
    simpa only [innerSL_apply_apply, zero_apply] using hrev h
  have hd : d = 0 := by
    have hdd : inner ℂ d d = 0 := by
      have hh := congrArg (fun T : FockSpace μ →L[ℂ] ℂ => T d) hfun
      simpa only [innerSL_apply_apply, zero_apply] using hh
    exact inner_self_eq_zero.mp hdd
  exact sub_eq_zero.mp hd


/-- The original vacuum is in the domain of the FULL closed Weyl generator,
and the generator acts there as i times the literal source finite-particle
field. This identifies one genuine common domain vector and its graph. -/
theorem sourceFiniteParticleVacuum_in_closedWeyl_graph (f : H) :
    (sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleVacuum μ),
      Complex.I • (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (sourceFiniteParticleVacuum μ)))) ∈
      coherentSpanGeneratorClosedGraph μ f := by
  have h := coherentSpanGeneratorClosedGraph_original μ f
    (coherentVectorInSpan μ (0 : H))
  rw [coherentSpanGenerator_coherentVector,
    coherentWeylDerivative_vacuum_sourceField] at h
  simpa only [coherentVectorInSpan, Subtype.coe_mk,
    exponentialVector_zero, sourceFiniteParticleVacuum_embedding] using h

end LiebLiniger.FixedPeriod.Quantum
