import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentGraphInclusion
import LiebLiniger.FixedPeriod.Quantum.Q0005FiniteFieldWeakCriterion

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

private theorem complex_eq_negI_mul_I_mul (z : ℂ) :
    z = (-Complex.I) * (Complex.I * z) := by
  have hi : (-Complex.I) * Complex.I = (1 : ℂ) := by
    simp [Complex.I_mul_I]
  calc
    z = (1 : ℂ) * z := by ring
    _ = ((-Complex.I) * Complex.I) * z := by rw [hi]
    _ = (-Complex.I) * (Complex.I * z) := by ring

/-- Maximality of the actual closed Weyl generator and source-field
symmetry force EVERY point in the closed physical source-field graph
to belong to the Weyl generator graph after the exact i scaling.
The proof uses the already established coherent-span weak-adjoint criterion,
not an assumed generator identity or an external Stone theorem. -/
theorem sourceFiniteParticleFieldClosedGraph_into_closedWeyl
    (f : H) (v Fv : FockSpace μ)
    (hv : (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f) :
    (v, Complex.I • Fv) ∈ coherentSpanGeneratorClosedGraph μ f := by
  have hcoh (u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
      inner ℂ (coherentSpanGenerator μ f u) v =
        inner ℂ (u : FockSpace μ) (-(Complex.I • Fv)) := by
    have hsource :=
      sourceFiniteParticleFieldClosedGraph_coherentSpanGenerator μ f u
    have hh := sourceFiniteParticleFieldClosedGraph_symmetric_pair μ f
      (u : FockSpace μ) ((-Complex.I) • coherentSpanGenerator μ f u)
      v Fv hsource hv
    rw [inner_smul_left] at hh
    have hconj : conj (-Complex.I) = Complex.I := by simp
    rw [hconj] at hh
    calc
      inner ℂ (coherentSpanGenerator μ f u) v =
          (-Complex.I) * (Complex.I *
            inner ℂ (coherentSpanGenerator μ f u) v) :=
              complex_eq_negI_mul_I_mul _
      _ = (-Complex.I) * inner ℂ (u : FockSpace μ) Fv :=
        congrArg (fun z : ℂ => (-Complex.I) * z) hh
      _ = inner ℂ (u : FockSpace μ) (-(Complex.I • Fv)) := by
        rw [inner_neg_right, inner_smul_right]
        ring
  obtain ⟨u, hu, hAu⟩ :=
    coherentSpanGeneratorClosedOperator_weakAdjoint_from_coherentSpan μ f
      v (-(Complex.I • Fv)) hcoh
  have hm := coherentSpanGeneratorClosedOperator_graph μ f u
  simpa only [hu, hAu, neg_neg] using hm

/-- EXACT identification of the norm-graph closure of the physical
finite-particle creation-plus-annihilation field with minus i times
the independently constructed skew-adjoint physical Weyl generator.
This proves the graph-core and essential self-adjointness identification
on the original complete symmetric-sector Fock carrier, with
no alteration of source normalization or particles. -/
theorem sourceFiniteParticleFieldClosedGraph_iff_closedWeyl
    (f : H) (v Fv : FockSpace μ) :
    (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f ↔
      (v, Complex.I • Fv) ∈ coherentSpanGeneratorClosedGraph μ f := by
  constructor
  · exact sourceFiniteParticleFieldClosedGraph_into_closedWeyl μ f v Fv
  · intro h
    have hh := sourceFiniteParticleFieldClosedGraph_contains_closedWeyl μ f
      v (Complex.I • Fv) h
    simpa only [smul_smul, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul] using hh

end LiebLiniger.FixedPeriod.Quantum
