import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedStrongDerivativeProof
import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedAdjoint

/-! Exact strong differentiability domain of the original physical Weyl
group. The reverse inclusion uses the *proved* weak-adjoint characterization
of the concrete closed Fock generator, not Stone's theorem. -/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- If the actual Weyl difference quotient converges in Fock norm,
its vector belongs to the domain of the original closed coherent-span
generator, and the closed action equals that very norm limit. -/
theorem strong_weyl_derivative_in_closed_generator_domain
    (f : H) (v Av : FockSpace μ)
    (hv : Tendsto (fun t : ℝ => weylDifferenceQuotient μ f t v)
      (𝓝[≠] (0 : ℝ)) (𝓝 Av)) :
    ∃ u : coherentSpanGeneratorClosedDomain μ f,
      (u : FockSpace μ) = v ∧
      coherentSpanGeneratorClosedOperator μ f u = Av := by
  have hadj (u : coherentSpanGeneratorClosedDomain μ f) :
      inner ℂ (coherentSpanGeneratorClosedOperator μ f u) v =
        inner ℂ (u : FockSpace μ) (-Av) := by
    have hu := coherent_closed_graph_has_strong_derivative μ f
      (u : FockSpace μ) (coherentSpanGeneratorClosedOperator μ f u)
      (coherentSpanGeneratorClosedOperator_graph μ f u)
    have hskew := weylStrongDerivative_skew_pair μ f
      (u : FockSpace μ) v (coherentSpanGeneratorClosedOperator μ f u) Av
      (by simpa only [weylDifferenceQuotient] using hu)
      (by simpa only [weylDifferenceQuotient] using hv)
    simpa only [inner_neg_right] using hskew
  obtain ⟨u, hu, hAu⟩ :=
    coherentSpanGeneratorClosedOperator_weakAdjoint μ f v (-Av) hadj
  refine ⟨u, hu, ?_⟩
  simpa only [neg_neg] using hAu

/-- The complete strong-derivative domain of the concrete infinite Fock Weyl
group equals the norm-graph-closure domain of its coherent-span generator. -/
theorem strong_weyl_derivative_iff_closed_graph
    (f : H) (v Av : FockSpace μ) :
    Tendsto (fun t : ℝ => weylDifferenceQuotient μ f t v)
      (𝓝[≠] (0 : ℝ)) (𝓝 Av) ↔
      (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f := by
  constructor
  · intro h
    obtain ⟨u, hu, hAu⟩ :=
      strong_weyl_derivative_in_closed_generator_domain μ f v Av h
    subst v
    rw [← hAu]
    exact coherentSpanGeneratorClosedOperator_graph μ f u
  · exact coherent_closed_graph_has_strong_derivative μ f v Av

/-- In the source-field convention, the original Weyl differentiability
condition is equivalent to belonging to the genuine self-adjoint physical
creation-plus-annihilation field closure, with derivative `i Phi(f)`. -/
theorem strong_weyl_derivative_iff_source_closed_field
    (f : H) (v Fv : FockSpace μ) :
    Tendsto (fun t : ℝ => weylDifferenceQuotient μ f t v)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.I • Fv)) ↔
      (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f := by
  rw [strong_weyl_derivative_iff_closed_graph]
  exact (sourceFiniteParticleFieldClosedGraph_iff_closedWeyl μ f v Fv).symm

/-- Arbitrary positive physical circle period and unnormalized volume. -/
theorem physicalCircle_strong_weyl_derivative_iff_source_closed_field
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (v Fv : FockSpace (volume : Measure (AddCircle L))) :
    Tendsto (fun t : ℝ => weylDifferenceQuotient
        (volume : Measure (AddCircle L)) f t v)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.I • Fv)) ↔
      (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph
        (volume : Measure (AddCircle L)) f :=
  strong_weyl_derivative_iff_source_closed_field
    (volume : Measure (AddCircle L)) f v Fv

end LiebLiniger.FixedPeriod.Quantum
