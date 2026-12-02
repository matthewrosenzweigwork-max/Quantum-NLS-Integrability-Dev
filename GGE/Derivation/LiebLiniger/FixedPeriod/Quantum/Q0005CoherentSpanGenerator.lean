import LiebLiniger.FixedPeriod.Quantum.Q0005AllTimeCore

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- The unique strong derivative at zero of the concrete Fock Weyl orbit
through an unnormalized exponential vector. Defined from a proved existence
theorem, not from an assumed Stone generator. -/
def coherentWeylDerivative (f g : H) : FockSpace μ :=
  Classical.choose (coherentOrbitQuotient_strong_limit_matrix μ f g)

/-- The actual Fock Weyl difference quotients converge to the constructed
strong derivative. -/
theorem coherentWeylDerivative_tendsto (f g : H) :
    Tendsto (coherentOrbitQuotient μ f g)
      (𝓝[≠] (0 : ℝ)) (𝓝 (coherentWeylDerivative μ f g)) :=
  (Classical.choose_spec (coherentOrbitQuotient_strong_limit_matrix μ f g)).1

/-- All coherent matrix elements of the actual derivative have the precise
physical creation-plus-annihilation coefficient. -/
theorem coherentWeylDerivative_matrix (f g h : H) :
    inner ℂ (exponentialVector μ h) (coherentWeylDerivative μ f g) =
      Complex.exp (inner ℂ h g) *
        (Complex.I * (inner ℂ f g + inner ℂ h f)) :=
  (Classical.choose_spec (coherentOrbitQuotient_strong_limit_matrix μ f g)).2 h

/-- The actual Weyl derivative acts termwise on a finite coherent
combination. The chosen strong derivatives give the uniquely determined
limit of the physical Weyl difference quotients. -/
theorem finiteCoherentDerivative_tendsto
    {ι : Type*} (S : Finset ι) (f : H) (g : ι → H) (c : ι → ℂ) :
    Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) •
        (weylOperator μ t f
          (∑ i ∈ S, c i • exponentialVector μ (g i)) -
          ∑ i ∈ S, c i • exponentialVector μ (g i)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∑ i ∈ S, c i • coherentWeylDerivative μ f (g i))) := by
  classical
  have hsum : Tendsto
      (fun t : ℝ => ∑ i ∈ S,
        c i • coherentOrbitQuotient μ f (g i) t)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∑ i ∈ S, c i • coherentWeylDerivative μ f (g i))) := by
    apply tendsto_finsetSum
    intro i hi
    exact (coherentWeylDerivative_tendsto μ f (g i)).const_smul (c i)
  convert hsum using 1
  funext t
  change (t⁻¹ : ℝ) •
    (weylOperator μ t f (∑ i ∈ S, c i • exponentialVector μ (g i)) -
      ∑ i ∈ S, c i • exponentialVector μ (g i)) =
      ∑ i ∈ S, c i •
        ((t⁻¹ : ℝ) •
          (weylOperator μ t f (exponentialVector μ (g i)) -
            exponentialVector μ (g i)))
  rw [map_sum]
  simp only [map_smul]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  module

/-- The infinitesimal Weyl action preserves every finite linear relation
among the actual coherent vectors. Consequently it is intrinsically defined
on the genuine coherent linear span, independently of the chosen finite
representation. This is a noncircular unbounded-generator construction. -/
theorem finiteCoherentDerivative_respects_relations
    {ι : Type*} (S : Finset ι) (f : H) (g : ι → H) (c : ι → ℂ)
    (hzero : (∑ i ∈ S, c i • exponentialVector μ (g i)) =
      (0 : FockSpace μ)) :
    ∑ i ∈ S, c i • coherentWeylDerivative μ f (g i) = 0 := by
  have h := finiteCoherentDerivative_tendsto μ S f g c
  have hz : Tendsto
      (fun t : ℝ => (t⁻¹ : ℝ) •
        (weylOperator μ t f (∑ i ∈ S, c i • exponentialVector μ (g i)) -
          ∑ i ∈ S, c i • exponentialVector μ (g i)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : FockSpace μ)) := by
    simpa only [hzero, map_zero, sub_self, smul_zero] using
      (tendsto_const_nhds (x := (0 : FockSpace μ)) (f := (𝓝[≠] (0 : ℝ))))
  exact tendsto_nhds_unique h hz

/-- The relation-independent infinitesimal Weyl field has exactly the
finite-sum coherent matrix elements of the source field. -/
theorem finiteCoherentDerivative_matrix
    {ι : Type*} (S : Finset ι) (f h : H) (g : ι → H) (c : ι → ℂ) :
    inner ℂ (exponentialVector μ h)
      (∑ i ∈ S, c i • coherentWeylDerivative μ f (g i)) =
      ∑ i ∈ S, c i *
        (Complex.exp (inner ℂ h (g i)) *
          (Complex.I * (inner ℂ f (g i) + inner ℂ h f))) := by
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_smul_right, coherentWeylDerivative_matrix]

/-- Physical circle version with its unnormalized length measure. -/
theorem physicalCircle_finiteCoherentDerivative_respects_relations
    (L : ℝ) [Fact (0 < L)]
    {ι : Type*} (S : Finset ι)
    (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
    (g : ι → Lp ℂ 2 (volume : Measure (AddCircle L)))
    (c : ι → ℂ)
    (hzero : (∑ i ∈ S, c i •
      exponentialVector (volume : Measure (AddCircle L)) (g i)) =
        (0 : FockSpace (volume : Measure (AddCircle L)))) :
    ∑ i ∈ S, c i •
      coherentWeylDerivative (volume : Measure (AddCircle L)) f (g i) = 0 :=
  finiteCoherentDerivative_respects_relations
    (volume : Measure (AddCircle L)) S f g c hzero

end LiebLiniger.FixedPeriod.Quantum
