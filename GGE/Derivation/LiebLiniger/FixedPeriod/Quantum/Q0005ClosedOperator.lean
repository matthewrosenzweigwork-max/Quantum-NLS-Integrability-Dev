import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedGraph

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The actual norm-graph-closure domain of the infinitesimal Weyl
operator in the original bosonic Fock Hilbert space. -/
def coherentSpanGeneratorClosedDomain (f : H) : Submodule ℂ (FockSpace μ) :=
  (coherentSpanGeneratorClosedGraph μ f).map
    (LinearMap.fst ℂ (FockSpace μ) (FockSpace μ))

/-- Membership of the closed operator domain is equivalent to the
existence of a physical graph-limit output. -/
theorem coherentSpanGeneratorClosedDomain_mem_iff
    (f : H) (v : FockSpace μ) :
    v ∈ coherentSpanGeneratorClosedDomain μ f ↔
      ∃ Av : FockSpace μ,
        (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f := by
  constructor
  · intro hv
    obtain ⟨p, hp, heq⟩ := hv
    refine ⟨p.2, ?_⟩
    change p.1 = v at heq
    rw [← heq]
    exact hp
  · rintro ⟨Av, hAv⟩
    exact ⟨(v, Av), hAv, rfl⟩

/-- The unique action at a member of the completed graph domain.
Uniqueness is the earlier noncircular Fock-space closability theorem. -/
def coherentSpanGeneratorClosedAction (f : H)
    (v : coherentSpanGeneratorClosedDomain μ f) : FockSpace μ :=
  Classical.choose
    ((coherentSpanGeneratorClosedDomain_mem_iff μ f
      (v : FockSpace μ)).mp v.property)

/-- The constructed action belongs to the actual closed graph. -/
theorem coherentSpanGeneratorClosedAction_mem
    (f : H) (v : coherentSpanGeneratorClosedDomain μ f) :
    ((v : FockSpace μ), coherentSpanGeneratorClosedAction μ f v) ∈
      coherentSpanGeneratorClosedGraph μ f :=
  Classical.choose_spec
    ((coherentSpanGeneratorClosedDomain_mem_iff μ f
      (v : FockSpace μ)).mp v.property)

/-- The completed physical Weyl infinitesimal operator is complex
linear on its genuine norm-closed-graph domain. -/
def coherentSpanGeneratorClosedOperator (f : H) :
    coherentSpanGeneratorClosedDomain μ f →ₗ[ℂ] FockSpace μ where
  toFun := coherentSpanGeneratorClosedAction μ f
  map_add' := by
    intro v w
    apply coherentSpanGeneratorClosedGraph_unique μ f
      ((v : FockSpace μ) + (w : FockSpace μ))
    · simpa only [Submodule.coe_add] using
        (coherentSpanGeneratorClosedAction_mem μ f (v + w))
    · have h := (coherentSpanGeneratorClosedGraph μ f).add_mem
        (coherentSpanGeneratorClosedAction_mem μ f v)
        (coherentSpanGeneratorClosedAction_mem μ f w)
      simpa only [Prod.mk_add_mk] using h
  map_smul' := by
    intro c v
    apply coherentSpanGeneratorClosedGraph_unique μ f
      (c • (v : FockSpace μ))
    · simpa only [Submodule.coe_smul] using
        (coherentSpanGeneratorClosedAction_mem μ f (c • v))
    · have h := (coherentSpanGeneratorClosedGraph μ f).smul_mem c
        (coherentSpanGeneratorClosedAction_mem μ f v)
      simpa only [Prod.smul_mk, RingHom.id_apply] using h

/-- The fully constructed operator has exactly the originally defined
closed graph; no other extension or replacement operator intervenes. -/
theorem coherentSpanGeneratorClosedOperator_graph
    (f : H) (v : coherentSpanGeneratorClosedDomain μ f) :
    ((v : FockSpace μ), coherentSpanGeneratorClosedOperator μ f v) ∈
      coherentSpanGeneratorClosedGraph μ f :=
  coherentSpanGeneratorClosedAction_mem μ f v

/-- The closed generator agrees exactly with the original strong
Weyl derivative on every actual coherent-span vector. -/
theorem coherentSpanGeneratorClosedOperator_extends
    (f : H)
    (u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ∃ v : coherentSpanGeneratorClosedDomain μ f,
      (v : FockSpace μ) = (u : FockSpace μ) ∧
      coherentSpanGeneratorClosedOperator μ f v =
        coherentSpanGenerator μ f u := by
  have horig := coherentSpanGeneratorClosedGraph_original μ f u
  have hdom : (u : FockSpace μ) ∈
      coherentSpanGeneratorClosedDomain μ f :=
    (coherentSpanGeneratorClosedDomain_mem_iff μ f _).mpr
      ⟨coherentSpanGenerator μ f u, horig⟩
  let v : coherentSpanGeneratorClosedDomain μ f := ⟨u, hdom⟩
  refine ⟨v, rfl, ?_⟩
  exact coherentSpanGeneratorClosedGraph_unique μ f
    (u : FockSpace μ)
    (coherentSpanGeneratorClosedOperator μ f v)
    (coherentSpanGenerator μ f u)
    (coherentSpanGeneratorClosedOperator_graph μ f v)
    horig

/-- Both real shifts of the genuine completed operator are surjective
onto the whole Fock Hilbert space, not merely dense in it. -/
theorem coherentSpanGeneratorClosedOperator_two_surjective
    (f : H) (w : FockSpace μ) :
    (∃ v : coherentSpanGeneratorClosedDomain μ f,
      coherentSpanGeneratorClosedOperator μ f v -
        (v : FockSpace μ) = w) ∧
    (∃ v : coherentSpanGeneratorClosedDomain μ f,
      coherentSpanGeneratorClosedOperator μ f v +
        (v : FockSpace μ) = w) := by
  obtain ⟨⟨v, Av, hv, heq⟩, ⟨v', Av', hv', heq'⟩⟩ :=
    coherentSpanGeneratorClosedGraph_two_surjective μ f w
  constructor
  · have hdom : v ∈ coherentSpanGeneratorClosedDomain μ f :=
      (coherentSpanGeneratorClosedDomain_mem_iff μ f v).mpr ⟨Av, hv⟩
    let x : coherentSpanGeneratorClosedDomain μ f := ⟨v, hdom⟩
    refine ⟨x, ?_⟩
    have hident := coherentSpanGeneratorClosedGraph_unique μ f v
      (coherentSpanGeneratorClosedOperator μ f x) Av
      (coherentSpanGeneratorClosedOperator_graph μ f x) hv
    simpa only [hident] using heq
  · have hdom : v' ∈ coherentSpanGeneratorClosedDomain μ f :=
      (coherentSpanGeneratorClosedDomain_mem_iff μ f v').mpr ⟨Av', hv'⟩
    let x : coherentSpanGeneratorClosedDomain μ f := ⟨v', hdom⟩
    refine ⟨x, ?_⟩
    have hident := coherentSpanGeneratorClosedGraph_unique μ f v'
      (coherentSpanGeneratorClosedOperator μ f x) Av'
      (coherentSpanGeneratorClosedOperator_graph μ f x) hv'
    simpa only [hident] using heq'

end LiebLiniger.FixedPeriod.Quantum
