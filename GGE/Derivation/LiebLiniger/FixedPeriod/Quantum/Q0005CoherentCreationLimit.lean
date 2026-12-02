import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentAnnihilation

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The literal coherent source creation limit, defined by removing the
independently identified annihilation component from the absolutely
convergent source-field image. -/
def sourceCoherentCreationLimit (f u : H) : FockSpace μ :=
  sourceCoherentFieldLimit μ f u -
    (inner ℂ f u) • exponentialVector μ u

/-- The actual original finite-particle CREATION maps applied to coherent
truncations converge in the full infinite-dimensional Fock Hilbert space.
The annihilation component is independently identified, with the exact
source Wick sqrt(number) normalization. -/
theorem tendsto_sourceFiniteParticleCreation_coherentTruncation
    (f u : H) :
    Tendsto (fun N : ℕ => sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleCreation μ 1 f
        (sourceFockTruncation μ (exponentialVector μ u) (N + 1))))
      atTop (𝓝 (sourceCoherentCreationLimit μ f u)) := by
  have hField := (tendsto_sourceCoherentFieldTruncation μ f u).comp
    (tendsto_add_atTop_nat 1)
  have hAnnih := tendsto_sourceFiniteParticleAnnihilation_coherentTruncation μ f u
  have hsub := hField.sub hAnnih
  have heq (N : ℕ) :
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleCreation μ 1 f
          (sourceFockTruncation μ (exponentialVector μ u) (N + 1))) =
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (sourceFockTruncation μ (exponentialVector μ u) (N + 1))) -
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleAnnihilation μ 1 f
          (sourceFockTruncation μ (exponentialVector μ u) (N + 1))) := by
    simp [sourceFiniteParticleField, LinearMap.add_apply, map_add]
  simpa only [Function.comp_def, heq, sourceCoherentCreationLimit] using hsub

end LiebLiniger.FixedPeriod.Quantum
