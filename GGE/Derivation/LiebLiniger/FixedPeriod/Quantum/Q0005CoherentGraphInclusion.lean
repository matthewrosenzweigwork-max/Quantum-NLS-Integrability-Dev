import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentSourceWeylIdentification
import LiebLiniger.FixedPeriod.Quantum.Q0005ClosedGraph

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The original source-field closure contains the ENTIRE finite coherent
linear combination with its explicitly calculated source-field action. -/
theorem sourceFiniteParticleFieldClosedGraph_finiteCombination
    (f : H) (c : H →₀ ℂ) :
    ((Finsupp.linearCombination ℂ (exponentialVector μ)) c,
       (Finsupp.linearCombination ℂ (sourceCoherentFieldLimit μ f)) c) ∈
      sourceFiniteParticleFieldClosedGraph μ f := by
  have hsum : (∑ u ∈ c.support,
        (c u) • (exponentialVector μ u, sourceCoherentFieldLimit μ f u)) ∈
      sourceFiniteParticleFieldClosedGraph μ f := by
    apply Submodule.sum_mem
    intro u hu
    exact (sourceFiniteParticleFieldClosedGraph μ f).smul_mem (c u)
      (sourceFiniteParticleFieldClosedGraph_exponential μ f u)
  simpa [Finsupp.linearCombination_apply, Finsupp.sum,
    Prod.smul_def, prod_mk_sum] using hsum

/-- On all finite coherent combinations, multiplication by -i converts the
ACTUAL Weyl strong infinitesimal generator to the graph value of the
source creation-plus-annihilation field. -/
theorem sourceFiniteParticleFieldClosedGraph_coherentSpanGenerator
    (f : H)
    (u : (Finsupp.linearCombination ℂ (exponentialVector μ)).range) :
    ((u : FockSpace μ), (-Complex.I) • coherentSpanGenerator μ f u) ∈
      sourceFiniteParticleFieldClosedGraph μ f := by
  rcases u with ⟨u, hu⟩
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hu
  have h := sourceFiniteParticleFieldClosedGraph_finiteCombination μ f c
  rw [coherentSpanGenerator_finiteCombination μ f c]
  have hscalar :
      (-Complex.I) •
        (Finsupp.linearCombination ℂ (coherentWeylDerivative μ f)) c =
      (Finsupp.linearCombination ℂ (sourceCoherentFieldLimit μ f)) c := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [coherentWeylDerivative_eq_sourceCoherentFieldLimit]
    simp only [smul_smul]
    congr 1
    calc
      (-Complex.I) * (c g * Complex.I) =
          ((-Complex.I) * Complex.I) * c g := by ring
      _ = c g := by simp [Complex.I_mul_I]
  simpa only [hscalar] using h

/-- Norm-graph inclusion: the COMPLETE CLOSED Weyl infinitesimal generator,
scaled by -i, is contained in the actual closed source-field graph. This
passes from coherent span to its closure by norm convergence, and does not
invoke an external self-adjointness theorem. -/
theorem sourceFiniteParticleFieldClosedGraph_contains_closedWeyl
    (f : H) (v Av : FockSpace μ)
    (h : (v, Av) ∈ coherentSpanGeneratorClosedGraph μ f) :
    (v, (-Complex.I) • Av) ∈ sourceFiniteParticleFieldClosedGraph μ f := by
  obtain ⟨u, hu, hAu⟩ :=
    (coherentSpanGeneratorClosedGraph_mem_iff μ f v Av).mp h
  have hlim : Tendsto (fun n : ℕ =>
      ((u n : FockSpace μ), (-Complex.I) • coherentSpanGenerator μ f (u n)))
      atTop (𝓝 (v, (-Complex.I) • Av)) := by
    have hscale := (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => (-Complex.I)) atTop (𝓝 (-Complex.I))).smul hAu
    simpa only [nhds_prod_eq] using hu.prodMk hscale
  exact (sourceFiniteParticleFieldClosedGraph_isClosed μ f).mem_of_tendsto
    hlim (Filter.Eventually.of_forall fun n =>
      sourceFiniteParticleFieldClosedGraph_coherentSpanGenerator μ f (u n))

end LiebLiniger.FixedPeriod.Quantum
