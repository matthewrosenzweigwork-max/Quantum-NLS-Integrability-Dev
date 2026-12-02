import LiebLiniger.FixedPeriod.Quantum.Q0005SourceFieldClosedIdentification
import LiebLiniger.FixedPeriod.Quantum.CircleIntervalL2

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

/-- Every closed Weyl generator graph point has a sequence of ORIGINAL
finite-particle source-field graph points, with simultaneous strong norm
convergence of the input and exact creation-plus-annihilation field output.
This is the genuine finite-particle graph-core theorem. -/
theorem closedWeylGraph_has_sourceFiniteParticle_core
    {X : Type} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] [IsFiniteMeasure μ]
    (f : Lp ℂ 2 μ) (v Av : FockSpace μ)
    (h : (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f) :
    ∃ w : ℕ → SourceFiniteParticleSpace μ,
      Tendsto (fun n => sourceFiniteParticleFockEmbedding μ (w n))
        atTop (𝓝 v) ∧
      Tendsto (fun n => sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (w n)))
        atTop (𝓝 ((-Complex.I) • Av)) :=
  (sourceFiniteParticleFieldClosedGraph_mem_iff μ f v ((-Complex.I) • Av)).mp
    (sourceFiniteParticleFieldClosedGraph_contains_closedWeyl μ f v Av h)

/-- The graph closure of the literal creation-plus-annihilation field on
the unnormalized circle of arbitrary positive period agrees EXACTLY with
the closed physical Weyl generator, after multiplication by i. -/
theorem physicalCircle_sourceFiniteParticleFieldClosedGraph_iff_closedWeyl
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (v Fv : FockSpace (volume : Measure (AddCircle L))) :
    (v, Fv) ∈
      sourceFiniteParticleFieldClosedGraph (volume : Measure (AddCircle L)) f ↔
    (v, Complex.I • Fv) ∈
      coherentSpanGeneratorClosedGraph (volume : Measure (AddCircle L)) f :=
  sourceFiniteParticleFieldClosedGraph_iff_closedWeyl
    (volume : Measure (AddCircle L)) f v Fv

/-- Source finite-particle vectors form an exact GRAPH CORE of the closed
physical field on every positive-period unnormalized circle. -/
theorem physicalCircle_closedWeylGraph_has_sourceFiniteParticle_core
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (v Av : FockSpace (volume : Measure (AddCircle L)))
    (h : (v, Av) ∈
      coherentSpanGeneratorClosedGraph (volume : Measure (AddCircle L)) f) :
    ∃ w : ℕ → SourceFiniteParticleSpace (volume : Measure (AddCircle L)),
      Tendsto (fun n => sourceFiniteParticleFockEmbedding
        (volume : Measure (AddCircle L)) (w n))
        atTop (𝓝 v) ∧
      Tendsto (fun n => sourceFiniteParticleFockEmbedding
        (volume : Measure (AddCircle L))
        (sourceFiniteParticleField (volume : Measure (AddCircle L)) f (w n)))
        atTop (𝓝 ((-Complex.I) • Av)) :=
  closedWeylGraph_has_sourceFiniteParticle_core
    (volume : Measure (AddCircle L)) f v Av h

end LiebLiniger.FixedPeriod.Quantum
