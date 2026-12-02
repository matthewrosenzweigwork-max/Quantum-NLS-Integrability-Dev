import LiebLiniger.FixedPeriod.Quantum.Q0005CoherentCreationMatrix
import LiebLiniger.FixedPeriod.Quantum.Q0005VacuumFieldBridge

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- Every finite-particle truncation of the actual source creation operator
has precisely the original Gaussian exponential-series matrix coefficient.
No infinite operation is exchanged before the finite identity is proved. -/
theorem sourceFiniteParticleCreation_coherentTruncation_matrix
    (f g h : H) (N : ℕ) :
    inner ℂ (exponentialVector μ h)
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleCreation μ 1 f
          (sourceFockTruncation μ (exponentialVector μ g) N))) =
    ∑ n ∈ Finset.range N,
      inner ℂ h f * (inner ℂ h g) ^ n / (n.factorial : ℂ) := by
  simp only [sourceFockTruncation, map_sum, inner_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [sourceFiniteParticleCreation_lof, sourceFiniteParticleFockEmbedding_lof,
    lp.inner_single_right]
  simpa only [exponentialVector_apply] using
    sourceWickCreation_exponentialSector_matrix μ f g h n

/-- Exact coherent matrix element for the GRAPH-NORM LIMIT of the literal
source creation map on the complete infinite-dimensional Fock carrier. -/
theorem sourceCoherentCreationLimit_matrix (f g h : H) :
    inner ℂ (exponentialVector μ h) (sourceCoherentCreationLimit μ f g) =
      inner ℂ h f * Complex.exp (inner ℂ h g) := by
  have hlim : Tendsto (fun N : ℕ => inner ℂ (exponentialVector μ h)
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleCreation μ 1 f
          (sourceFockTruncation μ (exponentialVector μ g) (N + 1)))))
      atTop (𝓝 (inner ℂ (exponentialVector μ h)
        (sourceCoherentCreationLimit μ f g))) :=
    tendsto_const_nhds.inner
      (tendsto_sourceFiniteParticleCreation_coherentTruncation μ f g)
  have hs : HasSum (fun n : ℕ => (inner ℂ h g)^n / (n.factorial : ℂ))
      (Complex.exp (inner ℂ h g)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hsum := hs.tendsto_sum_nat
  have hscaled :
      Tendsto (fun N : ℕ =>
        ∑ n ∈ Finset.range (N + 1),
          inner ℂ h f * (inner ℂ h g)^n / (n.factorial : ℂ))
        atTop (𝓝 (inner ℂ h f * Complex.exp (inner ℂ h g))) := by
    have hh := (tendsto_const_nhds : Tendsto
      (fun _ : ℕ => inner ℂ h f) atTop (𝓝 (inner ℂ h f))).mul
        (hsum.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, Finset.mul_sum, mul_div_assoc] using hh
  have hlim' : Tendsto (fun N : ℕ => inner ℂ (exponentialVector μ h)
      (sourceFiniteParticleFockEmbedding μ
        (sourceFiniteParticleCreation μ 1 f
          (sourceFockTruncation μ (exponentialVector μ g) (N + 1)))))
      atTop (𝓝 (inner ℂ h f * Complex.exp (inner ℂ h g))) := by
    simpa only [sourceFiniteParticleCreation_coherentTruncation_matrix]
      using hscaled
  exact tendsto_nhds_unique hlim hlim'

/-- The literal source creation-plus-annihilation field has the exact
coherent Gaussian matrix element on its graph-limit vector, including
both creation and annihilation and the unnormalized vacuum sector. -/
theorem sourceCoherentFieldLimit_matrix (f g h : H) :
    inner ℂ (exponentialVector μ h) (sourceCoherentFieldLimit μ f g) =
      Complex.exp (inner ℂ h g) *
        (inner ℂ f g + inner ℂ h f) := by
  have hdec : sourceCoherentFieldLimit μ f g =
      sourceCoherentCreationLimit μ f g +
        (inner ℂ f g) • exponentialVector μ g := by
    simp [sourceCoherentCreationLimit]
  rw [hdec]
  rw [inner_add_right, sourceCoherentCreationLimit_matrix,
    inner_smul_right, exponentialVector_inner]
  ring

end LiebLiniger.FixedPeriod.Quantum
