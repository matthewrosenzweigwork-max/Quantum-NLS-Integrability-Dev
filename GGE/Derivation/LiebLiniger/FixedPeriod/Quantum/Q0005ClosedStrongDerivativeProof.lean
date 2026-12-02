import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedDomainStrongDerivative
import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedGraphDifference

/-! Strong differentiability of the original physical Weyl group on the
norm-graph closure of its concrete coherent-span generator. -/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Uniform control of the difference between the original Weyl quotients
of a closed-graph vector and an actual coherent-span vector. -/
theorem coherent_closed_graph_quotient_approximation
    (f : H) (v Av : FockSpace μ)
    (hv : (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f)
    (u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (t : ℝ) (ht : t ≠ 0) :
    ‖weylDifferenceQuotient μ f t v -
      weylDifferenceQuotient μ f t (u : FockSpace μ)‖ ≤
      ‖Av - coherentSpanGenerator μ f u‖ := by
  have hgraph := coherentSpanGeneratorClosedGraph_sub_original μ f v Av hv u
  have hinc := coherentSpanGeneratorClosedGraph_weyl_increment_bound μ f
    (v - (u : FockSpace μ)) (Av - coherentSpanGenerator μ f u) hgraph t
  calc
    ‖weylDifferenceQuotient μ f t v -
        weylDifferenceQuotient μ f t (u : FockSpace μ)‖ =
        ‖(t⁻¹ : ℝ) •
          (weylOperator μ t f (v - (u : FockSpace μ)) -
             (v - (u : FockSpace μ)))‖ := by
      exact congrArg norm (weylOperator_quotient_sub μ f v (u : FockSpace μ) t)
    _ ≤ ‖Av - coherentSpanGenerator μ f u‖ :=
      norm_inv_smul_le_of_abs_mul_norm t ht _ _ hinc

/-- The closed graph generator is the true norm-strong infinitesimal
Weyl generator on the full (not merely coherent-span) physical Fock domain. -/
theorem coherent_closed_graph_has_strong_derivative
    (f : H) (v Av : FockSpace μ)
    (hv : (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f) :
    Tendsto (fun t : ℝ => weylDifferenceQuotient μ f t v)
      (𝓝[≠] (0 : ℝ)) (𝓝 Av) := by
  obtain ⟨u, hu, hAu⟩ :=
    (coherentSpanGeneratorClosedGraph_mem_iff μ f v Av).mp hv
  exact tendsto_of_uniform_graph_approx
    (fun t : ℝ => weylDifferenceQuotient μ f t v)
    (fun n t => weylDifferenceQuotient μ f t (u n : FockSpace μ))
    Av (fun n => coherentSpanGenerator μ f (u n)) hAu
    (fun n => coherentSpanGenerator_strong_derivative μ f (u n))
    (fun n t ht => coherent_closed_graph_quotient_approximation
      μ f v Av hv (u n) t ht)

/-- On the graph closure of the literal source creation-annihilation field,
the original Weyl quotient converges with the exact positive-imaginary sign. -/
theorem source_field_closed_graph_has_strong_derivative
    (f : H) (v Fv : FockSpace μ)
    (hv : (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f) :
    Tendsto (fun t : ℝ => weylDifferenceQuotient μ f t v)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.I • Fv)) := by
  exact coherent_closed_graph_has_strong_derivative μ f v (Complex.I • Fv)
    ((sourceFiniteParticleFieldClosedGraph_iff_closedWeyl μ f v Fv).mp hv)

end LiebLiniger.FixedPeriod.Quantum
