import LiebLiniger.FixedPeriod.Quantum.Q0005SourceFieldGraphClosure
import Mathlib.Topology.Algebra.Module.LinearPMap

/-! # LLFP-Q0-005, part 1: the closure Φ(f) of the source field A_f = a†(f) + a(f)

`llfpQ0005FieldOperator μ f` is the ORIGINAL source field
`A_f = a†(f) + a(f)` (`sourceFiniteParticleField`, creation plus annihilation with the
source Wick sector coefficients at ε = 1) as an unbounded operator
`FockSpace μ →ₗ.[ℂ] FockSpace μ` (Mathlib's `LinearPMap`) on the dense algebraic
finite-particle domain `range sourceFiniteParticleFockEmbedding`.

`llfpQ0005Field μ f` is Mathlib's `LinearPMap.closure` of it: the unique operator whose graph is
the topological closure of the graph of `A_f`.  Its closability is PROVED from the proved sector
adjoint pairing (`sourceFiniteParticleFieldClosedGraph_unique`), not assumed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The source field `A_f = a†(f) + a(f)` on the dense algebraic finite-particle domain
(the algebraic direct sum of all complete symmetric particle sectors, embedded in the
Hilbert Fock space), as an unbounded operator on `FockSpace μ`. -/
def llfpQ0005FieldOperator (f : H) : FockSpace μ →ₗ.[ℂ] FockSpace μ where
  domain := LinearMap.range (sourceFiniteParticleFockEmbedding μ)
  toFun :=
    ((sourceFiniteParticleFockEmbedding μ) ∘ₗ (sourceFiniteParticleField μ f)) ∘ₗ
      (LinearEquiv.ofInjective (sourceFiniteParticleFockEmbedding μ)
        (sourceFiniteParticleFockEmbedding_injective μ)).symm.toLinearMap

theorem llfpQ0005FieldOperator_domain (f : H) :
    (llfpQ0005FieldOperator μ f).domain =
      LinearMap.range (sourceFiniteParticleFockEmbedding μ) := rfl

/-- On the embedded finite-particle vector `v` the operator `A_f` acts by the source
creation-plus-annihilation field. -/
theorem llfpQ0005FieldOperator_apply (f : H) (v : SourceFiniteParticleSpace μ) :
    llfpQ0005FieldOperator μ f
        ⟨sourceFiniteParticleFockEmbedding μ v, LinearMap.mem_range_self _ v⟩ =
      sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleField μ f v) := by
  change sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleField μ f
    ((LinearEquiv.ofInjective (sourceFiniteParticleFockEmbedding μ)
      (sourceFiniteParticleFockEmbedding_injective μ)).symm
        ⟨sourceFiniteParticleFockEmbedding μ v, LinearMap.mem_range_self _ v⟩)) = _
  have hsymm : (LinearEquiv.ofInjective (sourceFiniteParticleFockEmbedding μ)
      (sourceFiniteParticleFockEmbedding_injective μ)).symm
        ⟨sourceFiniteParticleFockEmbedding μ v, LinearMap.mem_range_self _ v⟩ = v := by
    apply sourceFiniteParticleFockEmbedding_injective μ
    exact LinearEquiv.ofInjective_symm_apply (sourceFiniteParticleFockEmbedding μ)
      (h := sourceFiniteParticleFockEmbedding_injective μ) _
  rw [hsymm]

/-- The graph of `A_f` is the range of the source-field graph map. -/
theorem llfpQ0005FieldOperator_graph (f : H) :
    (llfpQ0005FieldOperator μ f).graph =
      LinearMap.range (sourceFiniteParticleFieldGraphMap μ f) := by
  ext ⟨x, y⟩
  rw [LinearPMap.mem_graph_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨z, hz⟩, hx, hy⟩
    obtain ⟨v, rfl⟩ := hz
    refine ⟨v, Prod.ext hx ?_⟩
    have hy' : llfpQ0005FieldOperator μ f
        ⟨sourceFiniteParticleFockEmbedding μ v, LinearMap.mem_range_self _ v⟩ = y := hy
    rw [← hy', llfpQ0005FieldOperator_apply]
    rfl
  · rintro ⟨v, hv⟩
    have h1 := congrArg Prod.fst hv
    have h2 := congrArg Prod.snd hv
    refine ⟨⟨sourceFiniteParticleFockEmbedding μ v, LinearMap.mem_range_self _ v⟩, h1, ?_⟩
    rw [llfpQ0005FieldOperator_apply]
    exact h2

/-- The graph closure of `A_f` is a graph: `A_f` is closable. -/
theorem llfpQ0005FieldOperator_isClosable (f : H) :
    (llfpQ0005FieldOperator μ f).IsClosable := by
  have hg : ∀ (x : FockSpace μ × FockSpace μ)
      (_ : x ∈ sourceFiniteParticleFieldClosedGraph μ f) (_ : x.fst = 0), x.snd = 0 := by
    rintro ⟨x, y⟩ hx hx0
    simp only at hx0
    subst hx0
    exact sourceFiniteParticleFieldClosedGraph_unique μ f 0 y 0 hx
      ((sourceFiniteParticleFieldClosedGraph μ f).zero_mem)
  refine ⟨(sourceFiniteParticleFieldClosedGraph μ f).toLinearPMap, ?_⟩
  rw [Submodule.toLinearPMap_graph_eq _ hg, llfpQ0005FieldOperator_graph]
  rfl

/-- **Φ(f)**: the closure of the source field `A_f = a†(f) + a(f)`. -/
def llfpQ0005Field (f : H) : FockSpace μ →ₗ.[ℂ] FockSpace μ :=
  (llfpQ0005FieldOperator μ f).closure

/-- The graph of `Φ(f)` is the topological closure of the graph of `A_f`; it is the
source-field closed graph of the helper chain. -/
theorem llfpQ0005Field_graph (f : H) :
    (llfpQ0005Field μ f).graph = sourceFiniteParticleFieldClosedGraph μ f := by
  unfold llfpQ0005Field
  rw [← (llfpQ0005FieldOperator_isClosable μ f).graph_closure_eq_closure_graph,
    llfpQ0005FieldOperator_graph]
  rfl

/-- `Φ(f)` extends `A_f`. -/
theorem llfpQ0005FieldOperator_le_field (f : H) :
    llfpQ0005FieldOperator μ f ≤ llfpQ0005Field μ f :=
  LinearPMap.le_closure _

/-- Membership in the graph of `Φ(f)`, by sequences of finite-particle vectors. -/
theorem llfpQ0005Field_mem_graph_iff (f : H) (v Fv : FockSpace μ) :
    (v, Fv) ∈ (llfpQ0005Field μ f).graph ↔
      ∃ w : ℕ → SourceFiniteParticleSpace μ,
        Tendsto (fun n => sourceFiniteParticleFockEmbedding μ (w n)) atTop (𝓝 v) ∧
        Tendsto (fun n => sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleField μ f (w n))) atTop (𝓝 Fv) := by
  rw [llfpQ0005Field_graph]
  exact sourceFiniteParticleFieldClosedGraph_mem_iff μ f v Fv

end LiebLiniger.FixedPeriod.Quantum
