import LiebLiniger.FixedPeriod.Quantum.Q0005StrongDerivative

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The actual Weyl group is strongly differentiable at zero on every
finite complex-linear combination of coherent Fock vectors. -/
theorem finiteCoherentSpan_weyl_strong_limit
    {ι : Type*} (S : Finset ι) (f : H) (g : ι → H) (c : ι → ℂ) :
    ∃ w : FockSpace μ,
      Tendsto
        (fun t : ℝ => (t⁻¹ : ℝ) •
          (weylOperator μ t f (∑ i ∈ S, c i • exponentialVector μ (g i)) -
            ∑ i ∈ S, c i • exponentialVector μ (g i)))
        (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
  classical
  have hall : ∀ i : ι, ∃ w : FockSpace μ,
      Tendsto (coherentOrbitQuotient μ f (g i))
        (𝓝[≠] (0 : ℝ)) (𝓝 w) :=
    fun i => coherentOrbitQuotient_strong_limit μ f (g i)
  choose w hw using hall
  have hsum : Tendsto
      (fun t : ℝ => ∑ i ∈ S, c i • coherentOrbitQuotient μ f (g i) t)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∑ i ∈ S, c i • w i)) := by
    apply tendsto_finsetSum
    intro i hi
    exact (hw i).const_smul (c i)
  refine ⟨∑ i ∈ S, c i • w i, ?_⟩
  convert hsum using 1
  funext t
  change (t⁻¹ : ℝ) •
    (weylOperator μ t f (∑ i ∈ S, c i • exponentialVector μ (g i)) -
      ∑ i ∈ S, c i • exponentialVector μ (g i)) =
      ∑ i ∈ S, c i • ((t⁻¹ : ℝ) •
        (weylOperator μ t f (exponentialVector μ (g i)) -
          exponentialVector μ (g i)))
  rw [map_sum]
  simp only [map_smul]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  module

end LiebLiniger.FixedPeriod.Quantum
