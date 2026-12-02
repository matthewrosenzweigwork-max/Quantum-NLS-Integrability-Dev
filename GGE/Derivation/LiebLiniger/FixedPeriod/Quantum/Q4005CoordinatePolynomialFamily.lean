import LiebLiniger.FixedPeriod.Quantum.Q4005CoordinatePolynomialKernel

/-! Finite-family consumption of the actual coordinate polynomial kernel
construction. Source candidate only, not yet compiled or independently reviewed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private instance familyCoordinateComplete {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (n : ℕ) :
    CompleteSpace (finiteModeSymmetricSpace μ e n) := by
  change CompleteSpace (symmetricSubspace μ (oneParticleModeSpace μ e) n)
  exact symmetricSubspace_completeSpace μ (oneParticleModeSpace μ e) n

private instance familyCoordinateProjection {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (n : ℕ) :
    (finiteModeSymmetricSpace μ e n).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (finiteModeSymmetricSpace μ e n)

/-- Exact support enumeration and its source bidegrees. -/
def coordinateFamilyIndex {d : ℕ} (P : FiniteModeTestPolynomial d) : Fin P.support.card → P.support :=
  P.support.equivFin.symm

def coordinateFamilyInput {d : ℕ} (P : FiniteModeTestPolynomial d) (i : Fin P.support.card) : Fin d → ℕ :=
  fun j => (coordinateFamilyIndex P i).val (Sum.inl j)

def coordinateFamilyOutput {d : ℕ} (P : FiniteModeTestPolynomial d) (i : Fin P.support.card) : Fin d → ℕ :=
  fun j => (coordinateFamilyIndex P i).val (Sum.inr j)

/-- Actual coefficient-absorbed rank-one kernel, explicitly exposed for consumers. -/
def coordinateFamilyKernel {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (P : FiniteModeTestPolynomial d) (i : Fin P.support.card) :
    SymmetricSector μ (coordinateDegree (coordinateFamilyInput P i)) →L[ℂ]
      SymmetricSector μ (coordinateDegree (coordinateFamilyOutput P i)) :=
  P.coeff (coordinateFamilyIndex P i).val •
    coordinateBidegreeKernel μ e (coordinateFamilyInput P i) (coordinateFamilyOutput P i)

/-- Every literal finite-coordinate polynomial is a finite family of actual
compressed sector kernels. No representation, compactness, or target premise
is supplied by the caller. -/
theorem finiteModeTestFunction_exists_kernel_family {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (P : FiniteModeTestPolynomial d) :
    ∃ (k : ℕ) (p q : Fin k → ℕ)
      (B : ∀ i : Fin k, SymmetricSector μ (p i) →L[ℂ] SymmetricSector μ (q i)),
      (∀ i, ((finiteModeSymmetricSpace μ e (q i)).starProjection.comp (B i)).comp
        (finiteModeSymmetricSpace μ e (p i)).starProjection = B i) ∧
      ∀ u : Lp ℂ 2 μ,
        finiteModeTestFunction P (fun j => inner ℂ (e j) u) =
          ∑ i : Fin k, wickKernelPolynomial μ (B i) u := by
  classical
  let k := P.support.card
  let γ : Fin k → P.support := coordinateFamilyIndex P
  let a : Fin k → Fin d → ℕ := coordinateFamilyInput P
  let b : Fin k → Fin d → ℕ := coordinateFamilyOutput P
  let p : Fin k → ℕ := fun i => coordinateDegree (a i)
  let q : Fin k → ℕ := fun i => coordinateDegree (b i)
  let B : ∀ i : Fin k, SymmetricSector μ (p i) →L[ℂ] SymmetricSector μ (q i) := fun i =>
    coordinateFamilyKernel μ e P i
  refine ⟨k, p, q, B, ?_, ?_⟩
  · intro i
    exact coordinateBidegreeKernel_smul_compression μ e (a i) (b i) (P.coeff (γ i).val)
  · intro u
    rw [finiteModeTestFunction_eq_scaledCoordinateKernel_sum]
    have h := P.support.equivFin.symm.sum_comp (fun v : P.support =>
      wickKernelPolynomial μ (P.coeff v.val • coordinateBidegreeKernel μ e
        (fun j => v.val (Sum.inl j)) (fun j => v.val (Sum.inr j))) u)
    rw [← Finset.sum_coe_sort]
    exact h.symm

/-- Concrete family support is proved, not an external representation premise. -/
theorem coordinateFamilyKernel_compression {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (P : FiniteModeTestPolynomial d) (i : Fin P.support.card) :
    ((finiteModeSymmetricSpace μ e (coordinateDegree (coordinateFamilyOutput P i))).starProjection.comp
      (coordinateFamilyKernel μ e P i)).comp
      (finiteModeSymmetricSpace μ e (coordinateDegree (coordinateFamilyInput P i))).starProjection =
        coordinateFamilyKernel μ e P i := by
  exact coordinateBidegreeKernel_smul_compression μ e (coordinateFamilyInput P i)
    (coordinateFamilyOutput P i) (P.coeff (coordinateFamilyIndex P i).val)

/-- Exposed concrete family for downstream bracket differentiability and sector
estimates; it is the exact same family in the coordinate-polynomial identity. -/
theorem finiteModeTestFunction_eq_coordinateFamily_sum {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (P : FiniteModeTestPolynomial d) (u : Lp ℂ 2 μ) :
    finiteModeTestFunction P (fun j => inner ℂ (e j) u) =
      ∑ i : Fin P.support.card, wickKernelPolynomial μ (coordinateFamilyKernel μ e P i) u := by
  rw [finiteModeTestFunction_eq_scaledCoordinateKernel_sum]
  have h := P.support.equivFin.symm.sum_comp (fun v : P.support =>
    wickKernelPolynomial μ (P.coeff v.val • coordinateBidegreeKernel μ e
      (fun j => v.val (Sum.inl j)) (fun j => v.val (Sum.inr j))) u)
  rw [← Finset.sum_coe_sort]
  exact h.symm

end LiebLiniger.FixedPeriod.Quantum
end
