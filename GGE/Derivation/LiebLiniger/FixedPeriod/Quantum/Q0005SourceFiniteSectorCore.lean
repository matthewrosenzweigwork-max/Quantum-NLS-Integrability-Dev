import LiebLiniger.FixedPeriod.Quantum.Q0005PhysicalClosedField
import LiebLiniger.FixedPeriod.Quantum.Q0005SourceEpsilonScaling

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- EVERY original algebraic finite-particle vector lies in the domain
of the closed Weyl generator, with exactly i times the literal
source creation-plus-annihilation field action. This includes arbitrary
vectors in every complete fixed-particle sector, not just pure tensors. -/
theorem sourceFiniteParticleField_in_closedWeyl_graph
    (f : H) (v : SourceFiniteParticleSpace μ) :
    (sourceFiniteParticleFockEmbedding μ v,
      Complex.I • sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f v)) ∈
      coherentSpanGeneratorClosedGraph μ f :=
  sourceFiniteParticleFieldClosedGraph_into_closedWeyl μ f
    (sourceFiniteParticleFockEmbedding μ v)
    (sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleField μ f v))
    (sourceFiniteParticleFieldClosedGraph_original μ f v)

/-- A complete fixed-particle sector is contained in the physical
closed Weyl generator domain, with the ORIGINAL source field
as its exact generator action at epsilon one. -/
theorem sourceFixedSector_in_closedWeyl_graph
    (f : H) (n : ℕ) (x : SymmetricSector μ n) :
    (sourceFiniteParticleFockEmbedding μ
      (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n x),
     Complex.I • sourceFiniteParticleFockEmbedding μ
       (sourceFiniteParticleField μ f
         (DirectSum.lof ℂ ℕ (fun j => SymmetricSector μ j) n x))) ∈
      coherentSpanGeneratorClosedGraph μ f :=
  sourceFiniteParticleField_in_closedWeyl_graph μ f _

/-- For EVERY nonnegative epsilon, the literal epsilon-dependent
finite-particle field equals the exact square-root rescaling of the
source field whose closed graph is now identified with the Weyl generator.
This statement preserves the zero-coupling endpoint and every sector. -/
theorem sourceFiniteParticleFieldAt_closedWeyl_graph_action
    (epsilon : ℝ) (he : 0 ≤ epsilon) (f : H)
    (v : SourceFiniteParticleSpace μ) :
    ∃ Av : FockSpace μ,
      (sourceFiniteParticleFockEmbedding μ v, Av) ∈
        coherentSpanGeneratorClosedGraph μ f ∧
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleFieldAt μ epsilon f v) =
        ((Real.sqrt epsilon : ℂ) * (-Complex.I)) • Av := by
  refine ⟨Complex.I • sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f v),
    sourceFiniteParticleField_in_closedWeyl_graph μ f v, ?_⟩
  rw [sourceFiniteParticleFieldAt_epsilon_sqrt μ epsilon he f]
  simp only [LinearMap.smul_apply, map_smul, smul_smul]
  have hi : (-Complex.I) * Complex.I = (1 : ℂ) := by
    simp [Complex.I_mul_I]
  rw [mul_assoc, hi, mul_one]

/-- Exact sector-domain and source-field action on the physical circle
for every strictly positive period, retaining the unnormalized volume. -/
theorem physicalCircle_sourceFixedSector_in_closedWeyl_graph
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (n : ℕ) (x : SymmetricSector (volume : Measure (AddCircle L)) n) :
    (sourceFiniteParticleFockEmbedding (volume : Measure (AddCircle L))
      (DirectSum.lof ℂ ℕ (fun j => SymmetricSector
        (volume : Measure (AddCircle L)) j) n x),
      Complex.I • sourceFiniteParticleFockEmbedding
        (volume : Measure (AddCircle L))
        (sourceFiniteParticleField (volume : Measure (AddCircle L)) f
          (DirectSum.lof ℂ ℕ (fun j => SymmetricSector
            (volume : Measure (AddCircle L)) j) n x))) ∈
      coherentSpanGeneratorClosedGraph
        (volume : Measure (AddCircle L)) f :=
  sourceFixedSector_in_closedWeyl_graph
    (volume : Measure (AddCircle L)) f n x

end LiebLiniger.FixedPeriod.Quantum
