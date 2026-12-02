import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientOperator
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Sequences

/-!
Actual finite-rank separated-kernel approximation and compactness of the SAME
physical coefficient. This uses the already proved product-kernel density and
Cauchy--Schwarz operator bound. No compactness or HS identity is assumed, and no
new HS definition is introduced. Author candidate; root lane B validates.
-/
noncomputable section
open MeasureTheory Filter
open scoped TensorProduct InnerProductSpace ComplexConjugate Topology
namespace LiebLiniger.FixedPeriod.Quantum

section KernelLinearity
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]

@[simp] theorem integralKernelOperator_zero :
    integralKernelOperator μ ν (0 : Lp ℂ 2 (μ.prod ν)) = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change inner ℂ v (integralKernelOperator μ ν 0 u) = inner ℂ v 0
  simp only [inner_integralKernelOperator, inner_zero_right]

theorem integralKernelOperator_add (K K' : Lp ℂ 2 (μ.prod ν)) :
    integralKernelOperator μ ν (K + K') =
      integralKernelOperator μ ν K + integralKernelOperator μ ν K' := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change inner ℂ v (integralKernelOperator μ ν (K + K') u) =
    inner ℂ v (integralKernelOperator μ ν K u + integralKernelOperator μ ν K' u)
  simp only [inner_integralKernelOperator, inner_add_right]

theorem integralKernelOperator_smul (c : ℂ) (K : Lp ℂ 2 (μ.prod ν)) :
    integralKernelOperator μ ν (c • K) = c • integralKernelOperator μ ν K := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  change inner ℂ v (integralKernelOperator μ ν (c • K) u) =
    inner ℂ v (c • integralKernelOperator μ ν K u)
  simp only [inner_integralKernelOperator, inner_smul_right]

/-- The actual kernel-to-operator assignment is complex-linear. -/
def integralKernelOperatorLinear :
    Lp ℂ 2 (μ.prod ν) →ₗ[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) where
  toFun := integralKernelOperator μ ν
  map_add' := integralKernelOperator_add μ ν
  map_smul' := fun c K => by
    simpa only [RingHom.id_apply] using integralKernelOperator_smul μ ν c K

/-- Cauchy--Schwarz supplies norm continuity of the actual kernel-to-operator map. -/
def integralKernelOperatorCLM :
    Lp ℂ 2 (μ.prod ν) →L[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ) :=
  (integralKernelOperatorLinear μ ν).mkContinuous 1 (fun K => by
    change ‖integralKernelOperator μ ν K‖ ≤ 1 * ‖K‖
    simpa only [one_mul] using norm_integralKernelOperator_le μ ν K)

@[simp] theorem integralKernelOperatorCLM_apply (K : Lp ℂ 2 (μ.prod ν)) :
    integralKernelOperatorCLM μ ν K = integralKernelOperator μ ν K := rfl

/-- The two conjugate pairings agree by their literal L² integrands. -/
theorem inner_conjugateL2_comm (u g : Lp ℂ 2 ν) :
    inner ℂ (conjugateL2 ν u) g = inner ℂ (conjugateL2 ν g) u := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [conjugateL2_coeFn ν u, conjugateL2_coeFn ν g] with y hu hg
  rw [hu, hg]
  simp only [RCLike.inner_apply, starRingEnd_self_apply]
  ring

/-- A genuine separated kernel acts as an actual rank-one operator. The
conjugation on g is forced by the source convention for the inner product. -/
theorem integralKernelOperator_separatedL2 (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    integralKernelOperator μ ν (separatedL2 μ ν f g) =
      InnerProductSpace.rankOne ℂ f (conjugateL2 ν g) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [inner_integralKernelOperator, separatedL2_inner,
    InnerProductSpace.rankOne_apply, inner_smul_right, inner_conjugateL2_comm ν u g]
  ring

/-- Every algebraic spatial tensor produces a finite-rank operator; the
finiteness conclusion is proved by actual tensor induction. -/
theorem finiteDimensional_range_integralKernelOperator_spatialTensor
    (z : Lp ℂ 2 μ ⊗[ℂ] Lp ℂ 2 ν) :
    FiniteDimensional ℂ (integralKernelOperator μ ν (spatialTensorLinear μ ν z)).range := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, integralKernelOperator_zero]
    change FiniteDimensional ℂ (LinearMap.range (0 : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 μ))
    rw [LinearMap.range_zero]
    infer_instance
  | tmul f g =>
    rw [spatialTensorLinear_tmul, integralKernelOperator_separatedL2]
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f})
    rintro y ⟨u, rfl⟩
    change inner ℂ (conjugateL2 ν g) u • f ∈ Submodule.span ℂ {f}
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton f))
  | add x y hx hy =>
    letI := hx
    letI := hy
    rw [map_add, integralKernelOperator_add]
    exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le _ _)

end KernelLinearity

section FiniteRankComposition
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem finiteDimensional_range_precompose (A : E →L[ℂ] F) (J : G →L[ℂ] E)
    [FiniteDimensional ℂ A.range] : FiniteDimensional ℂ (A ∘L J).range :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range J.toLinearMap A.toLinearMap)

theorem finiteDimensional_range_postcompose (A : E →L[ℂ] F) (P : F →L[ℂ] G)
    [FiniteDimensional ℂ A.range] : FiniteDimensional ℂ (P ∘L A).range := by
  change FiniteDimensional ℂ (LinearMap.range (P.toLinearMap.comp A.toLinearMap))
  rw [LinearMap.range_comp]
  infer_instance

/-- Finite-dimensional range proves compactness through the actual range
restriction and its continuous inclusion. -/
theorem isCompactOperator_of_finiteDimensional_range (A : E →L[ℂ] F)
    [FiniteDimensional ℂ A.range] : IsCompactOperator A := by
  have hc := isCompactOperator_of_locallyCompactSpace_dom A.rangeRestrict
  exact hc.clm_comp A.range.subtypeL

end FiniteRankComposition

section KernelApproximation
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The checked product-kernel density gives an actual sequence of algebraic
separated kernels, not a density premise. Its operator images have finite rank. -/
theorem exists_spatialTensorKernel_approx (K : Lp ℂ 2 (μ.prod ν)) :
    ∃ Kn : ℕ → Lp ℂ 2 (μ.prod ν),
      (∀ n, Kn n ∈ LinearMap.range (spatialTensorLinear μ ν)) ∧
      (∀ n, FiniteDimensional ℂ (integralKernelOperator μ ν (Kn n)).range) ∧
      Tendsto Kn atTop (𝓝 K) := by
  have hK : K ∈ closure (Set.range (spatialTensorLinear μ ν)) := by
    change K ∈ (LinearMap.range (spatialTensorLinear μ ν)).topologicalClosure
    rw [spatialTensorLinear_dense μ ν]
    trivial
  obtain ⟨Kn, hKn, hlim⟩ := mem_closure_iff_seq_limit.mp hK
  refine ⟨Kn, hKn, ?_, hlim⟩
  intro n
  obtain ⟨z, hz⟩ := hKn n
  rw [← hz]
  exact finiteDimensional_range_integralKernelOperator_spatialTensor μ ν z

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fixed actual output/input maps preserve continuous dependence on K. -/
def kernelSandwichMap (P : Lp ℂ 2 μ →L[ℂ] F) (J : E →L[ℂ] Lp ℂ 2 ν) :
    Lp ℂ 2 (μ.prod ν) →L[ℂ] (E →L[ℂ] F) :=
  (ContinuousLinearMap.compL ℂ E (Lp ℂ 2 μ) F P).comp
    (((ContinuousLinearMap.compL ℂ E (Lp ℂ 2 ν) (Lp ℂ 2 μ)).flip J).comp
      (integralKernelOperatorCLM μ ν))

@[simp] theorem kernelSandwichMap_apply (P : Lp ℂ 2 μ →L[ℂ] F)
    (J : E →L[ℂ] Lp ℂ 2 ν) (K : Lp ℂ 2 (μ.prod ν)) :
    kernelSandwichMap μ ν P J K = P ∘L integralKernelOperator μ ν K ∘L J := rfl

/-- Explicit finite-rank approximation in operator norm after actual fixed
input/output maps, so it applies to the SAME compressed physical coefficient. -/
theorem exists_finiteRank_kernelSandwich_approx (P : Lp ℂ 2 μ →L[ℂ] F)
    (J : E →L[ℂ] Lp ℂ 2 ν) (K : Lp ℂ 2 (μ.prod ν)) :
    ∃ A : ℕ → E →L[ℂ] F,
      (∀ n, FiniteDimensional ℂ (A n).range) ∧
      Tendsto A atTop (𝓝 (kernelSandwichMap μ ν P J K)) := by
  obtain ⟨Kn, _, hfin, hlim⟩ := exists_spatialTensorKernel_approx μ ν K
  refine ⟨fun n => kernelSandwichMap μ ν P J (Kn n), ?_,
    (kernelSandwichMap μ ν P J).continuous.continuousAt.tendsto.comp hlim⟩
  intro n
  letI := hfin n
  letI := finiteDimensional_range_precompose (integralKernelOperator μ ν (Kn n)) J
  exact finiteDimensional_range_postcompose (integralKernelOperator μ ν (Kn n) ∘L J) P

variable [CompleteSpace F]

/-- Compactness follows from the proved finite-rank approximation in operator
norm, using the standard closedness theorem for compact operators. -/
theorem kernelSandwichMap_isCompact (P : Lp ℂ 2 μ →L[ℂ] F)
    (J : E →L[ℂ] Lp ℂ 2 ν) (K : Lp ℂ 2 (μ.prod ν)) :
    IsCompactOperator (kernelSandwichMap μ ν P J K) := by
  obtain ⟨A, hfin, hlim⟩ := exists_finiteRank_kernelSandwich_approx μ ν P J K
  apply isCompactOperator_of_tendsto hlim
  exact Filter.Eventually.of_forall fun n => by
    letI := hfin n
    exact isCompactOperator_of_finiteDimensional_range (A n)

/-- In particular the actual literal L²-kernel operator is compact. -/
theorem integralKernelOperator_isCompact (K : Lp ℂ 2 (μ.prod ν)) :
    IsCompactOperator (integralKernelOperator μ ν K) :=
  kernelSandwichMap_isCompact μ ν (ContinuousLinearMap.id ℂ (Lp ℂ 2 μ))
    (ContinuousLinearMap.id ℂ (Lp ℂ 2 ν)) K

end KernelApproximation

section PhysicalCoefficient
variable (L : ℝ) [Fact (0 < L)]

/-- The actual fixed output projection and inverse physical sector unitary. -/
def physicalKernelOutputMap (r : ℕ) :
    ProductL2 (transferIntervalMeasure L) (Fin r) →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r :=
  (circleIntervalSymmetricSectorEquiv L r).symm.toLinearIsometry.toContinuousLinearMap ∘L
    symmetricSectorProjection (transferIntervalMeasure L) r

/-- The actual physical sector unitary followed by the spatial inclusion. -/
def physicalKernelInputMap (r : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      ProductL2 (transferIntervalMeasure L) (Fin r) :=
  (symmetricSectorInclusion (transferIntervalMeasure L) r).toContinuousLinearMap ∘L
    (circleIntervalSymmetricSectorEquiv L r).toLinearIsometry.toContinuousLinearMap

/-- The kernel sandwich is definitionally the SAME physical coefficient
previously constructed from the literal separately symmetrized KA/KD kernel. -/
theorem transferCoefficientOperator_eq_kernelSandwich (ζ : ℂ) (r : ℕ) :
    transferCoefficientOperator L ζ r =
      kernelSandwichMap (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
        (physicalKernelOutputMap L r) (physicalKernelInputMap L r)
        (transferCoefficientKernelL2 (Fact.out : 0 < L).le ζ r) := rfl

/-- Genuine finite-rank operator-norm approximation of the actual physical
coefficient, with no compactness premise. -/
theorem transferCoefficientOperator_exists_finiteRank_approx (ζ : ℂ) (r : ℕ) :
    ∃ A : ℕ → (SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) r),
      (∀ n, FiniteDimensional ℂ (A n).range) ∧
      Tendsto A atTop (𝓝 (transferCoefficientOperator L ζ r)) := by
  rw [transferCoefficientOperator_eq_kernelSandwich]
  exact exists_finiteRank_kernelSandwich_approx _ _ _ _ _

/-- The SAME actual physical transfer coefficient is compact. The proof uses
only actual finite-rank separated-kernel approximants and their norm limit. -/
theorem transferCoefficientOperator_isCompact (ζ : ℂ) (r : ℕ) :
    IsCompactOperator (transferCoefficientOperator L ζ r) := by
  rw [transferCoefficientOperator_eq_kernelSandwich]
  exact kernelSandwichMap_isCompact _ _ _ _ _

end PhysicalCoefficient
end LiebLiniger.FixedPeriod.Quantum
