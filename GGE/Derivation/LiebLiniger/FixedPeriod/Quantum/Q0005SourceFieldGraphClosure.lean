import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentGraphTail
import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedGraph

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The graph of the ORIGINAL source creation-plus-annihilation field, on
the complete-sector finite-particle domain in the original Hilbert Fock space. -/
def sourceFiniteParticleFieldGraphMap (f : H) :
    SourceFiniteParticleSpace μ →ₗ[ℂ] (FockSpace μ × FockSpace μ) where
  toFun := fun v =>
    (sourceFiniteParticleFockEmbedding μ v,
      sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleField μ f v))
  map_add' := by
    intro v w
    apply Prod.ext <;> simp
  map_smul' := by
    intro c v
    apply Prod.ext <;> simp

/-- The genuine norm-graph closure of the physical finite-particle field.
It is not identified with the independently constructed Weyl generator here. -/
def sourceFiniteParticleFieldClosedGraph (f : H) :
    Submodule ℂ (FockSpace μ × FockSpace μ) :=
  (sourceFiniteParticleFieldGraphMap μ f).range.topologicalClosure

/-- The original creation-plus-annihilation graph is contained in its
topological closure, retaining exactly the same finite-particle operator. -/
theorem sourceFiniteParticleFieldClosedGraph_original
    (f : H) (v : SourceFiniteParticleSpace μ) :
    (sourceFiniteParticleFockEmbedding μ v,
      sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleField μ f v)) ∈
      sourceFiniteParticleFieldClosedGraph μ f := by
  apply (sourceFiniteParticleFieldGraphMap μ f).range.le_topologicalClosure
  exact ⟨v, rfl⟩

/-- All genuine coherent exponential vectors lie in the graph domain of
the closure of the ORIGINAL finite-particle creation-plus-annihilation
field. Their graph value is constructed as the absolutely convergent
untruncated series of source-field images. No Weyl-operator identity is
used to obtain this result. -/
theorem sourceFiniteParticleFieldClosedGraph_exponential
    (f u : H) :
    (exponentialVector μ u, sourceCoherentFieldLimit μ f u) ∈
      sourceFiniteParticleFieldClosedGraph μ f := by
  change (exponentialVector μ u, sourceCoherentFieldLimit μ f u) ∈
    closure (((sourceFiniteParticleFieldGraphMap μ f).range) :
      Set (FockSpace μ × FockSpace μ))
  have hv := exists_sourceCoherentField_graph_limit μ f u
  have hpair : Tendsto (fun N : ℕ =>
      (sourceFiniteParticleFockEmbedding μ
        (sourceFockTruncation μ (exponentialVector μ u) N),
       sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f
          (sourceFockTruncation μ (exponentialVector μ u) N))))
      atTop (𝓝 (exponentialVector μ u, sourceCoherentFieldLimit μ f u)) := by
    simpa only [nhds_prod_eq] using hv.1.prodMk hv.2
  apply mem_closure_of_tendsto hpair
  exact Filter.Eventually.of_forall fun N =>
    ⟨sourceFockTruncation μ (exponentialVector μ u) N, rfl⟩

/-- Every pair in the original field's closed graph is represented by a
sequence of ACTUAL finite-particle field values. -/
theorem sourceFiniteParticleFieldClosedGraph_mem_iff
    (f : H) (v Fv : FockSpace μ) :
    (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f ↔
      ∃ w : ℕ → SourceFiniteParticleSpace μ,
        Tendsto (fun n => sourceFiniteParticleFockEmbedding μ (w n))
          atTop (𝓝 v) ∧
        Tendsto (fun n => sourceFiniteParticleFockEmbedding μ
          (sourceFiniteParticleField μ f (w n))) atTop (𝓝 Fv) := by
  change (v, Fv) ∈ closure
    (((sourceFiniteParticleFieldGraphMap μ f).range) :
      Set (FockSpace μ × FockSpace μ)) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨q, hq, hqt⟩
    have hpre : ∀ n : ℕ, ∃ w : SourceFiniteParticleSpace μ,
        sourceFiniteParticleFieldGraphMap μ f w = q n := by
      intro n
      exact hq n
    choose w hw using hpre
    have hf : Tendsto (fun n => (q n).1) atTop (𝓝 v) :=
      (continuous_fst.tendsto (v, Fv)).comp hqt
    have hg : Tendsto (fun n => (q n).2) atTop (𝓝 Fv) :=
      (continuous_snd.tendsto (v, Fv)).comp hqt
    refine ⟨w, ?_, ?_⟩
    · convert hf using 1
      funext n
      exact congrArg Prod.fst (hw n)
    · convert hg using 1
      funext n
      exact congrArg Prod.snd (hw n)
  · rintro ⟨w, hw, hFw⟩
    refine ⟨fun n => sourceFiniteParticleFieldGraphMap μ f (w n), ?_, ?_⟩
    · intro n
      exact ⟨w n, rfl⟩
    · change Tendsto (fun n =>
        (sourceFiniteParticleFockEmbedding μ (w n),
          sourceFiniteParticleFockEmbedding μ
            (sourceFiniteParticleField μ f (w n))))
        atTop (𝓝 (v, Fv))
      simpa only [nhds_prod_eq] using hw.prodMk hFw

/-- The source-field closure is a single-valued operator graph, proved
using actual source-field symmetry, graph closability and density,
not essential self-adjointness or an assumed Weyl-field correspondence. -/
theorem sourceFiniteParticleFieldClosedGraph_unique
    (f : H) (v Fv Gv : FockSpace μ)
    (hF : (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f)
    (hG : (v, Gv) ∈ sourceFiniteParticleFieldClosedGraph μ f) :
    Fv = Gv := by
  obtain ⟨w, hw, hFw⟩ :=
    (sourceFiniteParticleFieldClosedGraph_mem_iff μ f v Fv).mp hF
  obtain ⟨z, hz, hGz⟩ :=
    (sourceFiniteParticleFieldClosedGraph_mem_iff μ f v Gv).mp hG
  have hzero : Tendsto (fun n =>
      sourceFiniteParticleFockEmbedding μ (w n - z n))
      atTop (𝓝 (0 : FockSpace μ)) := by
    simpa only [map_sub, sub_self] using hw.sub hz
  have himage : Tendsto (fun n =>
      sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (w n - z n)))
      atTop (𝓝 (Fv - Gv)) := by
    simpa only [map_sub] using hFw.sub hGz
  have hh := sourceFiniteParticleField_sequential_graph_at_zero μ f
    (fun n => w n - z n) (Fv - Gv) hzero himage
  exact sub_eq_zero.mp hh

/-- The physical finite-particle field really has a closed graph after
taking the prescribed graph closure. -/
theorem sourceFiniteParticleFieldClosedGraph_isClosed (f : H) :
    IsClosed (sourceFiniteParticleFieldClosedGraph μ f :
      Set (FockSpace μ × FockSpace μ)) := by
  simpa only [sourceFiniteParticleFieldClosedGraph] using
    (Submodule.isClosed_topologicalClosure
      (sourceFiniteParticleFieldGraphMap μ f).range)

/-- The entire genuine coherent-vector linear span belongs to the graph
closure of the original source field. The action is an actual finite linear
combination of convergent source-field images, not an assumed generator. -/
theorem sourceFiniteParticleFieldClosedGraph_coherent_span
    (f : H) (v : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ∃ Fv : FockSpace μ,
      ((v : FockSpace μ), Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f := by
  obtain ⟨c, hc⟩ := v.property
  let Fv : FockSpace μ :=
    (Finsupp.linearCombination ℂ (sourceCoherentFieldLimit μ f)) c
  refine ⟨Fv, ?_⟩
  have hsum : (∑ u ∈ c.support,
        (c u) • (exponentialVector μ u, sourceCoherentFieldLimit μ f u)) ∈
      sourceFiniteParticleFieldClosedGraph μ f := by
    apply Submodule.sum_mem
    intro u hu
    exact (sourceFiniteParticleFieldClosedGraph μ f).smul_mem (c u)
      (sourceFiniteParticleFieldClosedGraph_exponential μ f u)
  have hsum' :
      ((Finsupp.linearCombination ℂ (exponentialVector μ)) c,
       (Finsupp.linearCombination ℂ (sourceCoherentFieldLimit μ f)) c) ∈
      sourceFiniteParticleFieldClosedGraph μ f := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum,
      Prod.smul_def, prod_mk_sum] using hsum
  simpa only [hc, Fv] using hsum' 

/-- Symmetry extends from the original complete-sector finite-particle
field to its ACTUAL norm-graph closure. This uses sequential approximation
and the source adjoint pairing, without invoking essential self-adjointness. -/
theorem sourceFiniteParticleFieldClosedGraph_symmetric_pair
    (f : H) (v Fv w Fw : FockSpace μ)
    (hv : (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f)
    (hw : (w, Fw) ∈ sourceFiniteParticleFieldClosedGraph μ f) :
    inner ℂ Fv w = inner ℂ v Fw := by
  obtain ⟨a, ha, hFa⟩ :=
    (sourceFiniteParticleFieldClosedGraph_mem_iff μ f v Fv).mp hv
  obtain ⟨b, hb, hFb⟩ :=
    (sourceFiniteParticleFieldClosedGraph_mem_iff μ f w Fw).mp hw
  have hleft : Tendsto (fun n => inner ℂ
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (a n)))
      (sourceFiniteParticleFockEmbedding μ (b n)))
      atTop (𝓝 (inner ℂ Fv w)) := hFa.inner hb
  have hright : Tendsto (fun n => inner ℂ
      (sourceFiniteParticleFockEmbedding μ (a n))
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (b n))))
      atTop (𝓝 (inner ℂ v Fw)) := ha.inner hFb
  have hright' : Tendsto (fun n => inner ℂ
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleField μ f (a n)))
      (sourceFiniteParticleFockEmbedding μ (b n)))
      atTop (𝓝 (inner ℂ v Fw)) := by
    apply hright.congr'
    filter_upwards [] with n
    exact (sourceFiniteParticleField_symmetric_pair μ f (a n) (b n)).symm
  exact tendsto_nhds_unique hleft hright'

/-- The actual source-field closure remains a densely defined symmetric
operator graph: it contains the unchanged finite-particle domain. -/
theorem sourceFiniteParticleFieldClosedGraph_dense_domain (f : H) :
    Dense {v : FockSpace μ |
      ∃ Fv : FockSpace μ, (v, Fv) ∈ sourceFiniteParticleFieldClosedGraph μ f} := by
  apply (denseRange_sourceFiniteParticleFockEmbedding μ).mono
  rintro v ⟨w, rfl⟩
  exact ⟨sourceFiniteParticleFockEmbedding μ (sourceFiniteParticleField μ f w),
    sourceFiniteParticleFieldClosedGraph_original μ f w⟩

end LiebLiniger.FixedPeriod.Quantum
