import LiebLiniger.FixedPeriod.Quantum.Q0005TwoResolvents

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The graph of the actual infinitesimal Weyl operator, formed within
the original infinite-dimensional Fock Hilbert space. -/
def coherentSpanGeneratorGraphMap (f : H) :
    (Finsupp.linearCombination ℂ (exponentialVector μ)).range →ₗ[ℂ] (FockSpace μ × FockSpace μ) where
  toFun := fun u => ((u : FockSpace μ), coherentSpanGenerator μ f u)
  map_add' := by
    intro u v
    apply Prod.ext
    · simp
    · simp
  map_smul' := by
    intro c u
    apply Prod.ext
    · simp
    · simp

/-- The sequentially closed graph of the physical Weyl infinitesimal
operator, defined as the true norm-topological graph closure. -/
def coherentSpanGeneratorClosedGraph (f : H) :
    Submodule ℂ (FockSpace μ × FockSpace μ) :=
  (coherentSpanGeneratorGraphMap μ f).range.topologicalClosure

/-- A point lies in the operator's graph closure exactly when it is
approximated simultaneously in input and output by actual coherent-span
vectors. No abstract replacement domain or generator is assumed. -/
theorem coherentSpanGeneratorClosedGraph_mem_iff
    (f : H) (v Av : FockSpace μ) :
    (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f ↔
      ∃ u : ℕ → (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
        Tendsto (fun n => (u n : FockSpace μ)) atTop (𝓝 v) ∧
        Tendsto (fun n => coherentSpanGenerator μ f (u n))
          atTop (𝓝 Av) := by
  change (v, Av) ∈ closure
    (((coherentSpanGeneratorGraphMap μ f).range) :
      Set (FockSpace μ × FockSpace μ)) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨q, hq, hqt⟩
    have hpre : ∀ n : ℕ, ∃ u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range,
        coherentSpanGeneratorGraphMap μ f u = q n := by
      intro n
      exact hq n
    choose u hu using hpre
    have hfst : Tendsto (fun n => (q n).1) atTop (𝓝 v) :=
      (continuous_fst.tendsto (v, Av)).comp hqt
    have hsnd : Tendsto (fun n => (q n).2) atTop (𝓝 Av) :=
      (continuous_snd.tendsto (v, Av)).comp hqt
    refine ⟨u, ?_, ?_⟩
    · convert hfst using 1
      funext n
      exact congrArg Prod.fst (hu n)
    · convert hsnd using 1
      funext n
      exact congrArg Prod.snd (hu n)
  · rintro ⟨u, hu, hAu⟩
    refine ⟨fun n => coherentSpanGeneratorGraphMap μ f (u n), ?_, ?_⟩
    · intro n
      exact ⟨u n, rfl⟩
    · change Tendsto (fun n => ((u n : FockSpace μ),
        coherentSpanGenerator μ f (u n))) atTop (𝓝 (v, Av))
      simpa only [nhds_prod_eq] using (hu.prodMk hAu)

/-- The graph closure has a unique output for any fixed Fock input.
This is the substantive operator well-definedness theorem: it uses the
previously proved Fock-space skew-symmetry and coherent-vector density. -/
theorem coherentSpanGeneratorClosedGraph_unique
    (f : H) (v Av Bv : FockSpace μ)
    (ha : (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f)
    (hb : (v, Bv) ∈ coherentSpanGeneratorClosedGraph μ f) :
    Av = Bv := by
  obtain ⟨u, hu, hAu⟩ :=
    (coherentSpanGeneratorClosedGraph_mem_iff μ f v Av).mp ha
  obtain ⟨w, hw, hBw⟩ :=
    (coherentSpanGeneratorClosedGraph_mem_iff μ f v Bv).mp hb
  have hzero : Tendsto (fun n => ((u n - w n : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) : FockSpace μ))
      atTop (𝓝 (0 : FockSpace μ)) := by
    have hh := hu.sub hw
    simpa only [Submodule.coe_sub, sub_self] using hh
  have haction : Tendsto
      (fun n => coherentSpanGenerator μ f (u n - w n))
      atTop (𝓝 (Av - Bv)) := by
    simpa only [map_sub] using hAu.sub hBw
  have h := coherentSpanGenerator_sequential_graph_at_zero μ f
    (fun n => u n - w n) (Av - Bv) hzero haction
  exact sub_eq_zero.mp h

/-- The completed graph is genuinely closed in the product norm
topology of the original Fock Hilbert space. -/
theorem coherentSpanGeneratorClosedGraph_isClosed (f : H) :
    IsClosed (coherentSpanGeneratorClosedGraph μ f :
      Set (FockSpace μ × FockSpace μ)) :=
  by simpa only [coherentSpanGeneratorClosedGraph] using
    (Submodule.isClosed_topologicalClosure
      (coherentSpanGeneratorGraphMap μ f).range)

/-- The original coherent-span field is contained in its physical
norm-graph closure with exactly its original action. -/
theorem coherentSpanGeneratorClosedGraph_original
    (f : H) (u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ((u : FockSpace μ), coherentSpanGenerator μ f u) ∈
      coherentSpanGeneratorClosedGraph μ f := by
  apply (coherentSpanGeneratorGraphMap μ f).range.le_topologicalClosure
  exact ⟨u, rfl⟩

/-- Both real shifts of the completed physical generator are surjective.
The witnesses are in the unique closed graph, not merely formal limits. -/
theorem coherentSpanGeneratorClosedGraph_two_surjective
    (f : H) (w : FockSpace μ) :
    (∃ v Av : FockSpace μ,
       (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f ∧
       Av - v = w) ∧
    (∃ v Av : FockSpace μ,
       (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f ∧
       Av + v = w) := by
  obtain ⟨⟨v, Av, u, hu, hAu, heq⟩,
    ⟨v', Av', u', hu', hAu', heq'⟩⟩ :=
    coherentSpanGenerator_two_graph_surjective μ f w
  constructor
  · exact ⟨v, Av,
      (coherentSpanGeneratorClosedGraph_mem_iff μ f v Av).mpr
        ⟨u, hu, hAu⟩, heq⟩
  · exact ⟨v', Av',
      (coherentSpanGeneratorClosedGraph_mem_iff μ f v' Av').mpr
        ⟨u', hu', hAu'⟩, heq'⟩

end LiebLiniger.FixedPeriod.Quantum
