import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientOperator
import NlsGge.Analysis.ComplexHilbertSchmidtFiniteBasis
import Mathlib.Analysis.InnerProductSpace.Orthonormal

 









noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

section ConjugateInner
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Pointwise conjugation reverses the actual complex L² inner product. -/
theorem conjugateL2_inner (u v : Lp ℂ 2 μ) :
    inner ℂ (conjugateL2 μ u) (conjugateL2 μ v) = inner ℂ v u := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [conjugateL2_coeFn μ u, conjugateL2_coeFn μ v] with x hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, starRingEnd_self_apply]
  ring

/-- The genuinely conjugated family stays orthonormal; its inner product is
reversed, which is harmless for the exact Kronecker delta. -/
theorem orthonormal_conjugateL2 {ι : Type*} {u : ι → Lp ℂ 2 μ}
    (hu : Orthonormal ℂ u) : Orthonormal ℂ (fun i => conjugateL2 μ (u i)) := by
  constructor
  · intro i
    rw [norm_conjugateL2]
    exact hu.norm_eq_one i
  · intro i j hij
    rw [conjugateL2_inner]
    exact hu.inner_eq_zero hij.symm

end ConjugateInner

section BesselKernel
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
variable {ι κ : Type*}

/-- The matrix tests are actual orthonormal separated kernels. No assertion
that they span the product space is needed for Bessel's inequality. -/
theorem orthonormal_kernelMatrixTests (u : ι → Lp ℂ 2 ν) (v : κ → Lp ℂ 2 μ)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun p : ι × κ => separatedL2 μ ν (v p.2) (conjugateL2 ν (u p.1))) := by
  have hcu := orthonormal_conjugateL2 ν hu
  constructor
  · intro p
    rw [norm_separatedL2, hv.norm_eq_one, norm_conjugateL2, hu.norm_eq_one, one_mul]
  · intro p q hpq
    rw [separatedL2_inner]
    by_cases hi : p.1 = q.1
    · have hk : p.2 ≠ q.2 := by
        intro hk
        exact hpq (Prod.ext hi hk)
      rw [hv.inner_eq_zero hk, zero_mul]
    · rw [hcu.inner_eq_zero hi, mul_zero]

/-- Bessel controls the extended nonnegative matrix sum. The real sum is
proved summable before any `ofReal_tsum` identity is used. -/
theorem kernel_orthonormal_matrix_energy_le (K : Lp ℂ 2 (μ.prod ν))
    (u : ι → Lp ℂ 2 ν) (v : κ → Lp ℂ 2 μ)
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    (∑' i, ∑' k, ENNReal.ofReal
      (‖inner ℂ (separatedL2 μ ν (v k) (conjugateL2 ν (u i))) K‖^2)) ≤
      ENNReal.ofReal (‖K‖^2) := by
  let w : ι × κ → Lp ℂ 2 (μ.prod ν) :=
    fun p => separatedL2 μ ν (v p.2) (conjugateL2 ν (u p.1))
  have hw : Orthonormal ℂ w := orthonormal_kernelMatrixTests μ ν u v hu hv
  have hs : Summable (fun p : ι × κ => ‖inner ℂ (w p) K‖^2) :=
    hw.inner_products_summable K
  calc
    _ = ∑' p : ι × κ, ENNReal.ofReal (‖inner ℂ (w p) K‖^2) :=
      ENNReal.tsum_prod.symm
    _ = ENNReal.ofReal (∑' p : ι × κ, ‖inner ℂ (w p) K‖^2) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs).symm
    _ ≤ ENNReal.ofReal (‖K‖^2) := ENNReal.ofReal_le_ofReal (hw.tsum_inner_products_le K)

/-- Matrix energy of the constructed integral operator, with actual kernel
entries rather than a supplied matrix-energy premise. -/
theorem integralKernelOperator_matrix_energy_le (K : Lp ℂ 2 (μ.prod ν))
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (d : HilbertBasis κ ℂ (Lp ℂ 2 μ)) :
    (∑' i, ∑' k, ENNReal.ofReal
      (‖inner ℂ (d k) (integralKernelOperator μ ν K (b i))‖^2)) ≤
      ENNReal.ofReal (‖K‖^2) := by
  simp only [inner_integralKernelOperator]
  exact kernel_orthonormal_matrix_energy_le μ ν K b d b.orthonormal d.orthonormal

/-- The actual generic L²-kernel operator is Hilbert--Schmidt. Its genuine
basis-independent HS norm is at most the L²-kernel norm. -/
theorem integralKernelOperator_hilbertSchmidt (K : Lp ℂ 2 (μ.prod ν)) :
    NlsGge.Pilot.IsComplexHilbertSchmidt (integralKernelOperator μ ν K) ∧
      NlsGge.Pilot.complexHilbertSchmidtNorm (integralKernelOperator μ ν K) ≤ ‖K‖ := by
  let b := NlsGge.Pilot.chosenComplexHilbertBasis (E := Lp ℂ 2 ν)
  let d := NlsGge.Pilot.chosenComplexHilbertBasis (E := Lp ℂ 2 μ)
  exact NlsGge.Pilot.complexHilbertSchmidt_of_matrix_bound b d (norm_nonneg K)
    (integralKernelOperator_matrix_energy_le μ ν K b d)

end BesselKernel

section PhysicalCoefficient
variable (L : ℝ) [Fact (0 < L)]

/-- The actual source sector unitary followed by actual spatial inclusion.
This is only a composition of existing maps, not a new physical realization. -/
def physicalIntervalSectorInclusion (r : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) r →ₗᵢ[ℂ]
      ProductL2 (transferIntervalMeasure L) (Fin r) :=
  (symmetricSectorInclusion (transferIntervalMeasure L) r).comp
    (circleIntervalSymmetricSectorEquiv L r).toLinearIsometry

/-- The SAME physical coefficient has exactly the separated-kernel matrix
entry used in Bessel's inequality. -/
theorem transferCoefficientOperator_inner_eq_kernel (ζ : ℂ) (r : ℕ)
    (u v : SymmetricSector (volume : Measure (AddCircle L)) r) :
    inner ℂ v (transferCoefficientOperator L ζ r u) =
      inner ℂ (separatedL2 (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
        (physicalIntervalSectorInclusion L r v)
        (conjugateL2 (transferCoordinateMeasure L r) (physicalIntervalSectorInclusion L r u)))
        (transferCoefficientKernelL2 (Fact.out : 0 < L).le ζ r) := by
  have hp := transferCoefficientOperator_pairing L ζ r u v
  have hk := inner_integralKernelOperator_eq_integral
    (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
    (transferCoefficientKernelL2 (Fact.out : 0 < L).le ζ r)
    (physicalIntervalSectorInclusion L r u) (physicalIntervalSectorInclusion L r v)
  rw [inner_integralKernelOperator] at hk
  exact hp.trans hk.symm

/-- Bessel applies to any genuine Hilbert bases of the source symmetric
physical sector; their transported spatial families remain orthonormal. -/
theorem transferCoefficientOperator_matrix_energy_le {ι κ : Type*}
    (ζ : ℂ) (r : ℕ)
    (b : HilbertBasis ι ℂ (SymmetricSector (volume : Measure (AddCircle L)) r))
    (d : HilbertBasis κ ℂ (SymmetricSector (volume : Measure (AddCircle L)) r)) :
    (∑' i, ∑' k, ENNReal.ofReal
      (‖inner ℂ (d k) (transferCoefficientOperator L ζ r (b i))‖^2)) ≤
      ENNReal.ofReal (‖transferCoefficientKernelL2 (Fact.out : 0 < L).le ζ r‖^2) := by
  have hb := b.orthonormal.comp_linearIsometry (physicalIntervalSectorInclusion L r)
  have hd := d.orthonormal.comp_linearIsometry (physicalIntervalSectorInclusion L r)
  simp only [transferCoefficientOperator_inner_eq_kernel]
  exact kernel_orthonormal_matrix_energy_le _ _ _
    ((physicalIntervalSectorInclusion L r) ∘ b) ((physicalIntervalSectorInclusion L r) ∘ d) hb hd

/-- The actual physical transfer coefficient is Hilbert--Schmidt, with the
first honest HS bound by its literal separately symmetrized L² kernel. -/
theorem transferCoefficientOperator_hilbertSchmidt (ζ : ℂ) (r : ℕ) :
    NlsGge.Pilot.IsComplexHilbertSchmidt (transferCoefficientOperator L ζ r) ∧
      NlsGge.Pilot.complexHilbertSchmidtNorm (transferCoefficientOperator L ζ r) ≤
        ‖transferCoefficientKernelL2 (Fact.out : 0 < L).le ζ r‖ := by
  let b := NlsGge.Pilot.chosenComplexHilbertBasis
    (E := SymmetricSector (volume : Measure (AddCircle L)) r)
  exact NlsGge.Pilot.complexHilbertSchmidt_of_matrix_bound b b (norm_nonneg _)
    (transferCoefficientOperator_matrix_energy_le L ζ r b b)

/-- The genuine HS bound remains valid with the raw KA+KD kernel because the
actual independent permutation average is a contraction. -/
theorem transferCoefficientOperator_hilbertSchmidt_norm_le_raw (ζ : ℂ) (r : ℕ) :
    NlsGge.Pilot.complexHilbertSchmidtNorm (transferCoefficientOperator L ζ r) ≤
      ‖transferCoefficientRawKernelL2 (Fact.out : 0 < L).le ζ r‖ :=
  (transferCoefficientOperator_hilbertSchmidt L ζ r).2.trans
    (norm_symmetrizeKernelL2_apply_le _ _)

end PhysicalCoefficient
end LiebLiniger.FixedPeriod.Quantum
