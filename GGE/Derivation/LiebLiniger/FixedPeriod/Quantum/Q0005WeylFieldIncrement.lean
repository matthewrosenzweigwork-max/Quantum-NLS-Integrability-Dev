import LiebLiniger.FixedPeriod.Quantum.Q0005SourceFiniteSectorCore
import Mathlib.Analysis.Calculus.MeanValue

/-!
The source-field graph identification gives the concrete Weyl increment
estimate, directly from the strong physical Fock generator and the real
mean-value theorem. No unbounded functional calculus is assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The norm of an actual Weyl increment is controlled by its strong
infinitesimal generator on the exact dense coherent span. -/
theorem coherentSpanGenerator_weyl_increment_bound
    (f : H)
    (u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range)
    (t : ℝ) :
    ‖weylOperator μ t f (u : FockSpace μ) - (u : FockSpace μ)‖ ≤
      |t| * ‖coherentSpanGenerator μ f u‖ := by
  let φ : ℝ → FockSpace μ := fun s => weylOperator μ s f (u : FockSpace μ)
  have hderiv (s : ℝ) :
      HasDerivAt φ (weylOperator μ s f (coherentSpanGenerator μ f u)) s := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    simpa only [φ] using coherentSpanGenerator_all_times μ f u s
  have hb (s : ℝ) :
      ‖weylOperator μ s f (coherentSpanGenerator μ f u)‖ ≤
        ‖coherentSpanGenerator μ f u‖ := by
    rw [norm_weylOperator]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := φ)
    (f' := fun s => weylOperator μ s f (coherentSpanGenerator μ f u))
    (C := ‖coherentSpanGenerator μ f u‖)
    (fun s _ => (hderiv s).hasDerivWithinAt)
    (fun s _ => hb s)
    convex_univ (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [φ, weylOperator_realParameter_zero, one_apply_eq_self,
    Real.norm_eq_abs, sub_zero, mul_comm] using h


/-- The preceding Weyl increment estimate extends to EVERY point of the
closed strong-generator graph, using simultaneous graph convergence in the
original Fock Hilbert space. -/
theorem coherentSpanGeneratorClosedGraph_weyl_increment_bound
    (f : H) (v Av : FockSpace μ)
    (h : (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f) (t : ℝ) :
    ‖weylOperator μ t f v - v‖ ≤ |t| * ‖Av‖ := by
  obtain ⟨u, hu, hAu⟩ :=
    (coherentSpanGeneratorClosedGraph_mem_iff μ f v Av).mp h
  have ht : Tendsto
      (fun n => weylOperator μ t f (u n : FockSpace μ))
      atTop (𝓝 (weylOperator μ t f v)) :=
    ((weylOperator μ t f).continuous.tendsto v).comp hu
  have hleft : Tendsto
      (fun n => ‖weylOperator μ t f (u n : FockSpace μ) - (u n : FockSpace μ)‖)
      atTop (𝓝 ‖weylOperator μ t f v - v‖) := (ht.sub hu).norm
  have hright : Tendsto
      (fun n => |t| * ‖coherentSpanGenerator μ f (u n)‖)
      atTop (𝓝 (|t| * ‖Av‖)) :=
    tendsto_const_nhds.mul hAu.norm
  exact le_of_tendsto_of_tendsto hleft hright
    (Filter.Eventually.of_forall
      (fun n => coherentSpanGenerator_weyl_increment_bound μ f (u n) t))

/-- Every vector in the closed graph of the literal source field satisfies
the Weyl increment bound. This uses the proved exact graph identity with
the concrete Fock infinitesimal generator and no spectral calculus. -/
theorem sourceFiniteParticleFieldClosedGraph_weyl_increment_bound
    (f : H) (v Fv : FockSpace μ)
    (h : (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f)
    (t : ℝ) :
    ‖weylOperator μ t f v - v‖ ≤ |t| * ‖Fv‖ := by
  have hgraph :=
    (sourceFiniteParticleFieldClosedGraph_iff_closedWeyl μ f v Fv).mp h
  have hbound := coherentSpanGeneratorClosedGraph_weyl_increment_bound
    μ f v (Complex.I • Fv) hgraph t
  simpa only [norm_smul, Complex.norm_I, one_mul] using hbound

/-- The physical source-field graph controls the exact positive-square-root
semiclassical Weyl increment for ALL nonnegative epsilon, including zero. -/
theorem sourceFiniteParticleFieldClosedGraph_weyl_sqrt_increment_bound
    (f : H) (v Fv : FockSpace μ)
    (h : (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f)
    (ε : ℝ) (_hε : 0 ≤ ε) :
    ‖weylOperator μ (Real.sqrt ε) f v - v‖ ≤
      Real.sqrt ε * ‖Fv‖ := by
  simpa only [abs_of_nonneg (Real.sqrt_nonneg ε)] using
    sourceFiniteParticleFieldClosedGraph_weyl_increment_bound
      μ f v Fv h (Real.sqrt ε)


/-- The squared Weyl-field increment estimate in the ORIGINAL source
normalization: all epsilon>=0, the exact physical Fock field and the
unscaled squared norm of its graph value. -/
theorem sourceFiniteParticleFieldClosedGraph_weyl_squared_increment_bound
    (f : H) (v Fv : FockSpace μ)
    (h : (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ‖weylOperator μ (Real.sqrt ε) f v - v‖ ^ 2 ≤
      ε * ‖Fv‖ ^ 2 := by
  have hh := sourceFiniteParticleFieldClosedGraph_weyl_sqrt_increment_bound
    μ f v Fv h ε hε
  have he : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
  have hn := norm_nonneg (weylOperator μ (Real.sqrt ε) f v - v)
  have hf := norm_nonneg Fv
  have hs := Real.sqrt_nonneg ε
  nlinarith [sq_nonneg (Real.sqrt ε * ‖Fv‖ -
    ‖weylOperator μ (Real.sqrt ε) f v - v‖)]

/-- Specialization to the unnormalized physical circle with arbitrary
positive circumference L. The same source-field graph and norm are used. -/
theorem physicalCircle_sourceFieldClosedGraph_weyl_squared_increment_bound
    (L : ℝ) [Fact (0 < L)]
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (v Fv : FockSpace (volume : Measure (AddCircle L)))
    (h : (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph
      (volume : Measure (AddCircle L)) f)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ‖weylOperator (volume : Measure (AddCircle L)) (Real.sqrt ε) f v - v‖ ^ 2 ≤
      ε * ‖Fv‖ ^ 2 :=
  sourceFiniteParticleFieldClosedGraph_weyl_squared_increment_bound
    (volume : Measure (AddCircle L)) f v Fv h ε hε

end LiebLiniger.FixedPeriod.Quantum
