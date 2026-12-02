import LiebLiniger.FixedPeriod.Quantum.VlaarSelectedOperator
import LiebLiniger.FixedPeriod.Quantum.WickTensorAdjoints

/-!
# LLFP-Q1-018 support: generic Hilbert adjoints of the Vlaar selected-slot operators

SUPPORT module (no original node is closed here).  For a finite measure `μ`
(on a `Type`), this file proves, with no hypothesis on the kernel beyond
`Lp ℂ 2`:

* the mixed tensors are total (their span is dense) in `ProductL2 μ ι`;
* `adjoint (fullTensorLift μ B k) = fullTensorLift μ (adjoint B) k`;
* the Hilbert adjoint of `integralKernelOperator μ ν K` is the integral kernel
  operator of the conjugate-swapped kernel `kernelDagger K`;
* the adjoint of the actual selected-slot operator `vlaarSelectedKernelOperator`
  (for the SAME selected injection) is the selected-slot operator of
  `kernelDagger K`.

No Bethe vector, eigenvalue or symmetric-restriction fact is used.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace LiebLiniger.FixedPeriod.Quantum

section Totality
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mixed product tensors span a dense subspace of the full product `L²`. -/
theorem mixedTensorL2_span_dense :
    Dense ((Submodule.span ℂ (Set.range (mixedTensorL2 μ (ι := ι))) :
      Submodule ℂ (ProductL2 μ ι)) : Set (ProductL2 μ ι)) := by
  let K := Submodule.span ℂ (Set.range (mixedTensorL2 μ (ι := ι)))
  have horth : Kᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro w hw
    have hzero : w = 0 := by
      apply mixedTensorL2_eq_zero_of_inner μ w
      intro u
      have hu : mixedTensorL2 μ u ∈ K := Submodule.subset_span ⟨u, rfl⟩
      exact inner_eq_zero_symm.mp (K.inner_right_of_mem_orthogonal hu hw)
    simpa only [Submodule.mem_bot] using hzero
  have hclosure : K.topologicalClosureᗮ = ⊥ := by
    simpa only [Submodule.orthogonal_closure] using horth
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.orthogonal_eq_bot_iff.mp hclosure)

/-- Adjoint of the genuine `B ⊗ 1` map on the complete product `L²`. -/
theorem fullTensorLift_adjoint {p q : ℕ}
    (B : ProductL2 μ (Fin p) →L[ℂ] ProductL2 μ (Fin q)) (k : ℕ) :
    ContinuousLinearMap.adjoint (fullTensorLift μ B k) =
      fullTensorLift μ (ContinuousLinearMap.adjoint B) k := by
  apply ContinuousLinearMap.ext_on (mixedTensorL2_span_dense μ)
  rintro _ ⟨h, rfl⟩
  let h₁ : Fin q → Lp ℂ 2 μ := fun i => h (Fin.castAdd k i)
  let h₂ : Fin k → Lp ℂ 2 μ := fun i => h (Fin.natAdd q i)
  have hh : h = tensorFamilyAppend μ h₁ h₂ := by
    funext i
    obtain ⟨i, rfl⟩ := (finSumFinEquiv : Fin q ⊕ Fin k ≃ Fin (q + k)).surjective i
    cases i <;> simp only [tensorFamilyAppend, h₁, h₂,
      Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  have hm : mixedTensorL2 μ h = unregroupL2 μ q k
      (separatedL2 (sectorMeasure μ q) (sectorMeasure μ k)
        (mixedTensorL2 μ h₁) (mixedTensorL2 μ h₂)) := by
    apply (regroupL2 μ q k).injective
    rw [hh, regroupL2_mixedTensorL2, regroupL2_unregroupL2]
  change (ContinuousLinearMap.adjoint (fullTensorLift μ B k)) (mixedTensorL2 μ h) =
    (fullTensorLift μ (ContinuousLinearMap.adjoint B) k) (mixedTensorL2 μ h)
  rw [hm, fullTensorLift_adjoint_separated, fullTensorLift_separated]

end Totality

section KernelAdjoint
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]

/-- The adjoint kernel `K†(y,x) = conj (K(x,y))`, as a class in `L²(ν × μ)`. -/
def kernelDagger (K : Lp ℂ 2 (μ.prod ν)) : Lp ℂ 2 (ν.prod μ) :=
  conjugateL2 (ν.prod μ)
    (Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := ν) (ν := μ)) K)

theorem kernelDagger_coeFn (K : Lp ℂ 2 (μ.prod ν)) :
    kernelDagger μ ν K =ᵐ[ν.prod μ] fun z => conj (K z.swap) := by
  have h2 := Lp.coeFn_compMeasurePreserving K
    (Measure.measurePreserving_swap (μ := ν) (ν := μ))
  filter_upwards [conjugateL2_coeFn (ν.prod μ)
    (Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := ν) (ν := μ)) K),
    h2] with z h1 h2
  rw [kernelDagger, h1, h2]
  rfl

/-- The Hilbert adjoint of the `L²`-kernel operator is the kernel operator of the
conjugate-transposed kernel. -/
theorem integralKernelOperator_adjoint (K : Lp ℂ 2 (μ.prod ν)) :
    ContinuousLinearMap.adjoint (integralKernelOperator μ ν K) =
      integralKernelOperator ν μ (kernelDagger μ ν K) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v u
  rw [← inner_conj_symm (integralKernelOperator ν μ (kernelDagger μ ν K) v) u,
    inner_integralKernelOperator_eq_integral ν μ (kernelDagger μ ν K) v u,
    inner_integralKernelOperator_eq_integral μ ν K u v, ← integral_conj]
  rw [← integral_prod_swap (μ := μ) (ν := ν)
    (fun z : X × Y => conj (v z.1) * K z * u z.2)]
  apply integral_congr_ae
  filter_upwards [kernelDagger_coeFn μ ν K] with z hz
  rw [hz]
  simp only [Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_conj]
  ring

end KernelAdjoint

section SelectedAdjoint
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem permutationL2_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    ContinuousLinearMap.adjoint (permutationL2 μ σ).toContinuousLinearMap =
      (permutationL2 μ σ.symm).toContinuousLinearMap := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  exact inner_permutationL2 μ σ.symm x y

variable (r k : ℕ)

/-- The selected-slot operator of `K` has, as Hilbert adjoint, the selected-slot
operator of `K†` with the SAME selected injection. -/
theorem vlaarSelectedKernelOperator_adjoint
    (K : Lp ℂ 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))
    (e : Fin r ↪ Fin (r + k)) :
    ContinuousLinearMap.adjoint (vlaarSelectedKernelOperator μ r k K e) =
      vlaarSelectedKernelOperator μ r k
        (kernelDagger (sectorMeasure μ r) (sectorMeasure μ r) K) e := by
  unfold vlaarSelectedKernelOperator
  simp only [ContinuousLinearMap.adjoint_comp, permutationL2_adjoint,
    fullTensorLift_adjoint, integralKernelOperator_adjoint, Equiv.symm_symm,
    ContinuousLinearMap.comp_assoc]

end SelectedAdjoint

end LiebLiniger.FixedPeriod.Quantum
