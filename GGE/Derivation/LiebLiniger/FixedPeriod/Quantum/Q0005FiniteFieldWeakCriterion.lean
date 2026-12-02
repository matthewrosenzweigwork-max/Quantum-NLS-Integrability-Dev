import LiebLiniger.FixedPeriod.Quantum.Q0005VacuumFieldBridge
import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedAdjoint

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Testing the Hilbert adjoint only against the original concrete coherent
span suffices: graph closure passes the identity to the full domain, and
the already proved two physical resolvent conditions identify the adjoint.
There is no assumed Stone generator, no new axiom and no artificial domain. -/
theorem coherentSpanGeneratorClosedOperator_weakAdjoint_from_coherentSpan
    (f : H) (w z : FockSpace μ)
    (hcoh : ∀ u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
      inner ℂ (coherentSpanGenerator μ f u) w =
        inner ℂ (u : FockSpace μ) z) :
    ∃ u : coherentSpanGeneratorClosedDomain μ f,
      (u : FockSpace μ) = w ∧
      coherentSpanGeneratorClosedOperator μ f u = -z := by
  apply coherentSpanGeneratorClosedOperator_weakAdjoint μ f w z
  intro u
  obtain ⟨v, hv, hAv⟩ :=
    (coherentSpanGeneratorClosedGraph_mem_iff μ f
      (u : FockSpace μ) (coherentSpanGeneratorClosedOperator μ f u)).mp
      (coherentSpanGeneratorClosedOperator_graph μ f u)
  have hleft : Tendsto
      (fun n => inner ℂ (coherentSpanGenerator μ f (v n)) w)
        atTop (𝓝 (inner ℂ (coherentSpanGeneratorClosedOperator μ f u) w)) :=
    hAv.inner tendsto_const_nhds
  have hright : Tendsto
      (fun n => inner ℂ ((v n :
        (Finsupp.linearCombination ℂ (exponentialVector μ)).range) : FockSpace μ) z)
        atTop (𝓝 (inner ℂ (u : FockSpace μ) z)) :=
    hv.inner tendsto_const_nhds
  have hright' : Tendsto
      (fun n => inner ℂ (coherentSpanGenerator μ f (v n)) w)
        atTop (𝓝 (inner ℂ (u : FockSpace μ) z)) := by
    apply hright.congr'
    filter_upwards [] with n
    exact (hcoh (v n)).symm
  exact tendsto_nhds_unique hleft hright'

/-- Precise remaining source-equivalence criterion. For a PARTICULAR actual
finite-particle vector, the indicated coherent scalar pairing implies its
membership in the closed Weyl-generator graph with the exact +i source field.
The pairing is NOT assumed globally as a theorem: the vacuum case is already
proved independently, while higher-sector instances remain to be proved. -/
theorem sourceFiniteParticleField_in_closedWeyl_graph_of_coherent_pair
    (f : H) (v : SourceFiniteParticleSpace μ)
    (hcoh : ∀ u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
      inner ℂ (coherentSpanGenerator μ f u)
        (sourceFiniteParticleFockEmbedding μ v) =
      inner ℂ (u : FockSpace μ)
        (-(Complex.I • sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleField μ f v)))) :
    (sourceFiniteParticleFockEmbedding μ v,
       Complex.I • (sourceFiniteParticleFockEmbedding μ
         (sourceFiniteParticleField μ f v))) ∈
      coherentSpanGeneratorClosedGraph μ f := by
  obtain ⟨u, hu, hAu⟩ :=
    coherentSpanGeneratorClosedOperator_weakAdjoint_from_coherentSpan μ f
      (sourceFiniteParticleFockEmbedding μ v)
      (-(Complex.I • sourceFiniteParticleFockEmbedding μ
         (sourceFiniteParticleField μ f v))) hcoh
  have hgraph := coherentSpanGeneratorClosedOperator_graph μ f u
  simpa only [hu, hAu, neg_neg] using hgraph


/-- The coherent weak-adjoint criterion is genuinely satisfied by the
ORIGINAL source vacuum. This is derived from the independently established
full vector equality, not used as a premise in its proof. -/
theorem sourceFiniteParticleVacuum_coherent_field_pair
    (f : H)
    (u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    inner ℂ (coherentSpanGenerator μ f u)
      (sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleVacuum μ)) =
    inner ℂ (u : FockSpace μ)
      (-(Complex.I • sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (sourceFiniteParticleVacuum μ)))) := by
  have h := coherentSpanGeneratorClosedGraph_skew_pair μ f
    (u : FockSpace μ) (coherentSpanGenerator μ f u)
    (sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleVacuum μ))
    (Complex.I • sourceFiniteParticleFockEmbedding μ
      (sourceFiniteParticleField μ f (sourceFiniteParticleVacuum μ)))
    (coherentSpanGeneratorClosedGraph_original μ f u)
    (sourceFiniteParticleVacuum_in_closedWeyl_graph μ f)
  simpa only [inner_neg_right] using h

end LiebLiniger.FixedPeriod.Quantum
