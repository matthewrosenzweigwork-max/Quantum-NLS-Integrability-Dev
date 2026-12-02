import LiebLiniger.FixedPeriod.Atomic.Q0.LLFP_Q0_005Field
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONE
import LiebLiniger.FixedPeriod.Quantum.Q0005ExactStrongGeneratorDomain
import LiebLiniger.FixedPeriod.Quantum.Q0005AllTimeCore

/-! # LLFP-Q0-005, part 2: the Weyl group as a Stone group and its generator

`llfpQ0005WeylGroup μ f` packages the ORIGINAL bounded Weyl operators
`U_f(t) = weylOperator μ t f = V_{1, t f}` of Q0-003/Q0-004 as an accepted-Stone-interface
`StronglyContinuousUnitaryGroup (FockSpace μ)`.  Every field is PROVED from the constructed
operators (zero, additive law, unitarity, strong continuity).

The Stone `generator` of this group has graph equal to the graph of Φ(f) (closure of the source
field), using the proved exact derivative-domain equivalence
`strong_weyl_derivative_iff_source_closed_field` of the helper chain.  Hence
`Φ(f) = generator` and Φ(f) is self-adjoint by the accepted Stone theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open LiebLiniger.FixedPeriod.EXT.Stone
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- `U_f(t) = V_{1,tf}` as a strongly continuous unitary group on the Fock space. -/
def llfpQ0005WeylGroup (f : H) : StronglyContinuousUnitaryGroup (FockSpace μ) where
  U t := weylOperator μ t f
  map_zero := weylOperator_realParameter_zero μ f
  map_add s t := (weylOperator_parameter_add μ f s t).symm
  unitary t := weylOperator_mem_unitary μ t f
  continuous x := by
    simpa only [weylOperator_realParameter_eq] using
      continuous_weylOperator_realParameter μ f x

@[simp] theorem llfpQ0005WeylGroup_U (f : H) (t : ℝ) :
    (llfpQ0005WeylGroup μ f).U t = weylOperator μ t f := rfl

/-- The Stone group is the source group `U_f(t) = V_{1, t f}` of Q0-003/Q0-004. -/
theorem llfpQ0005WeylGroup_U_eq_exponentialWeyl (f : H) (t : ℝ) :
    (llfpQ0005WeylGroup μ f).U t = exponentialWeyl μ 1 ((t : ℂ) • f) := by
  rw [llfpQ0005WeylGroup_U, exponentialWeyl, Real.sqrt_one,
    weylOperator_realParameter_eq]

theorem llfpQ0005WeylGroup_U_eq_oneParameterWeyl (f : H) (t : ℝ) :
    (llfpQ0005WeylGroup μ f).U t = oneParameterWeyl μ f t :=
  llfpQ0005WeylGroup_U_eq_exponentialWeyl μ f t

/-- Differentiability of the Weyl orbit at `0` with derivative `i w` is the same as
`(v, w)` lying in the graph closure of the source field `A_f`. -/
theorem llfpQ0005_hasDerivAt_iff_mem_closedGraph (f : H) (v w : FockSpace μ) :
    HasDerivAt (fun t : ℝ => weylOperator μ t f v) (Complex.I • w) 0 ↔
      (v, w) ∈ sourceFiniteParticleFieldClosedGraph μ f := by
  rw [hasDerivAt_iff_tendsto_slope_zero,
    ← strong_weyl_derivative_iff_source_closed_field]
  simp only [weylDifferenceQuotient, zero_add, weylOperator_realParameter_zero,
    one_apply_eq_self]

/-- The Stone generator of the Weyl group has exactly the graph of Φ(f). -/
theorem llfpQ0005WeylGroup_generator_graph (f : H) :
    (llfpQ0005WeylGroup μ f).generator.graph = (llfpQ0005Field μ f).graph := by
  ext ⟨v, w⟩
  rw [llfpQ0005Field_graph, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, rfl, rfl⟩
    exact (llfpQ0005_hasDerivAt_iff_mem_closedGraph μ f _ _).mp
      ((llfpQ0005WeylGroup μ f).generator_hasDerivAt y)
  · intro h
    have hd := (llfpQ0005_hasDerivAt_iff_mem_closedGraph μ f v w).mpr h
    have hmem : v ∈ (llfpQ0005WeylGroup μ f).generator.domain := ⟨_, hd⟩
    have hdU : (llfpQ0005WeylGroup μ f).dU v = Complex.I • w :=
      (llfpQ0005WeylGroup μ f).dU_eq hd
    refine ⟨⟨v, hmem⟩, rfl, ?_⟩
    change (-Complex.I) • (llfpQ0005WeylGroup μ f).dU v = w
    rw [hdU, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- **Φ(f) is the Stone generator of the Weyl group** (domain = strong-differentiability
domain at `0` of `t ↦ U_f(t) v`, derivative `i Φ(f) v`). -/
theorem llfpQ0005Field_eq_generator (f : H) :
    llfpQ0005Field μ f = (llfpQ0005WeylGroup μ f).generator :=
  (LinearPMap.eq_of_eq_graph (llfpQ0005WeylGroup_generator_graph μ f)).symm

end LiebLiniger.FixedPeriod.Quantum
