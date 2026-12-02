import LiebLiniger.FixedPeriod.Atomic.Q1.LLFP_Q1_018SupportTensor
import LiebLiniger.FixedPeriod.Quantum.VlaarWholeIdentification

/-!
# LLFP-Q1-018 support (operator clause): `adjoint τ̂_ε(ζ) = τ̂_ε(ζ̄)` on each sector

SUPPORT module; no original node is closed by this file alone.  The accepted
`quantumTransferSector` (finite Wick sum on the physical circle sector) is the
Vlaar physical transfer (`quantumTransferSector_eq_vlaarPhysicalTransfer`);
this file proves the Hilbert adjoint of that operator:

1. a.e. kernel identity `conj K^A_ζ(y;x) = K^D_{ζ̄}(x;y)` for the actual Vlaar
   plus/minus kernels (the reflected-decreasing-chamber definitions of
   `VlaarElementaryBlockOperator`);
2. selected-slot adjoint (from `LLFP_Q1_018SupportTensor`), then the
   permutation-equivariant symmetric restriction, then the finite sums of
   `vlaarFiniteIntervalA/D` and the circle-interval unitary conjugation.

No Bethe vector, eigenvalue or completeness statement is used.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace LiebLiniger.FixedPeriod.Quantum

/-! ### Kernel identity -/

theorem vlaar_plus_swap_mem_iff_minus {L : ℝ} {r : ℕ}
    (z : TransferCoordinate r × TransferCoordinate r)
    (hx : ∀ i, z.1 i ∈ Ioo (-L / 2) (L / 2))
    (hy : ∀ i, z.2 i ∈ Ioo (-L / 2) (L / 2)) :
    z.swap ∈ vlaarPlusRegion L r ↔ z ∈ vlaarMinusRegion L r := by
  constructor
  · rintro ⟨hb, hab, hc⟩
    exact ⟨fun i j hij => ((hab j).2).trans (hc i j hij),
      fun i => ⟨(hab i).2, (hy i).2⟩, hc⟩
  · rintro ⟨ha, hab, hc⟩
    exact ⟨fun i j hij => (hc i j hij).trans (hab i).1,
      fun i => ⟨(hx i).1, (hab i).1⟩, hc⟩

theorem conj_vlaarPlusKernel_swap_ae (L : ℝ) (ζ : ℂ) (r : ℕ) :
    (fun z : TransferCoordinate r × TransferCoordinate r =>
      conj (vlaarPlusKernel L ζ r z.swap)) =ᵐ[transferKernelMeasure L r]
      vlaarMinusKernel L (conj ζ) r := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_transferCoordinate_mem_Ioo L r),
    Measure.quasiMeasurePreserving_snd.ae (ae_transferCoordinate_mem_Ioo L r)] with z hx hy
  have hmem := vlaar_plus_swap_mem_iff_minus z hx hy
  by_cases hz : z ∈ vlaarMinusRegion L r
  · rw [vlaarPlusKernel, vlaarMinusKernel, Set.indicator_of_mem hz,
      Set.indicator_of_mem (hmem.mpr hz)]
    have hs : ∑ i, (z.swap.1 i - z.swap.2 i) = -∑ i, (z.1 i - z.2 i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun i _ => by simp)
    simp only [map_mul, ← Complex.exp_conj, hs, Complex.conj_I, Complex.conj_ofReal]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  · rw [vlaarPlusKernel, vlaarMinusKernel, Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (fun h => hz (hmem.mp h))]
    simp

theorem kernelDagger_vlaarPlusKernelL2 {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    kernelDagger (sectorMeasure (transferIntervalMeasure L) r)
      (sectorMeasure (transferIntervalMeasure L) r) (vlaarPlusKernelL2 hL ζ r) =
      vlaarMinusKernelL2 hL (conj ζ) r := by
  apply Lp.ext
  have hsw := (Measure.measurePreserving_swap (μ := transferCoordinateMeasure L r)
    (ν := transferCoordinateMeasure L r)).quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp (memLp_vlaarPlusKernel hL ζ r))
  filter_upwards [kernelDagger_coeFn (sectorMeasure (transferIntervalMeasure L) r)
      (sectorMeasure (transferIntervalMeasure L) r) (vlaarPlusKernelL2 hL ζ r), hsw,
    conj_vlaarPlusKernel_swap_ae L ζ r,
    MemLp.coeFn_toLp (memLp_vlaarMinusKernel hL (conj ζ) r)] with z h1 h2 h3 h4
  rw [h1]
  change conj ((vlaarPlusKernelL2 hL ζ r) z.swap) = (vlaarMinusKernelL2 hL (conj ζ) r) z
  have h2' : (vlaarPlusKernelL2 hL ζ r) z.swap = vlaarPlusKernel L ζ r z.swap := h2
  rw [h2']
  exact h3.trans h4.symm

/-! ### Symmetric restriction -/

section Symmetric
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ] (r k : ℕ)

/-- Adjoint of the permutation-equivariant symmetric restriction (57): the
restriction of the pointwise adjoint tuple sum, for any pair of kernels that are
adjoint as `L²` classes. -/
theorem vlaarSymmetricTupleOperator_adjoint
    (κ κ' : (Fin r → X) × (Fin r → X) → ℂ)
    (hκ : MemLp κ 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))
    (hκ' : MemLp κ' 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))
    (hdag : kernelDagger (sectorMeasure μ r) (sectorMeasure μ r) (hκ.toLp κ) =
      hκ'.toLp κ') :
    ContinuousLinearMap.adjoint (vlaarSymmetricTupleOperator μ r k κ hκ) =
      vlaarSymmetricTupleOperator μ r k κ' hκ' := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  change inner ℂ (vlaarSymmetricTupleOperator μ r k κ' hκ' u : ProductL2 μ (Fin (r + k)))
      (v : ProductL2 μ (Fin (r + k))) =
    inner ℂ (u : ProductL2 μ (Fin (r + k)))
      (vlaarSymmetricTupleOperator μ r k κ hκ v : ProductL2 μ (Fin (r + k)))
  rw [vlaarSymmetricTupleOperator_coe, vlaarSymmetricTupleOperator_coe, sum_inner, inner_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← hdag, ← vlaarSelectedKernelOperator_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

end Symmetric

/-! ### Fixed order, finite sums, physical transfer -/

section Orders
variable {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (r k : ℕ)

theorem vlaarPlusSymmetricOrder_adjoint :
    ContinuousLinearMap.adjoint (vlaarPlusSymmetricOrder hL γ ζ r k) =
      vlaarMinusSymmetricOrder hL γ (conj ζ) r k := by
  unfold vlaarPlusSymmetricOrder vlaarMinusSymmetricOrder
  rw [map_smulₛₗ, vlaarSymmetricTupleOperator_adjoint (transferIntervalMeasure L) r k
    (vlaarPlusKernel L ζ r) (vlaarMinusKernel L (conj ζ) r) (memLp_vlaarPlusKernel hL ζ r)
    (memLp_vlaarMinusKernel hL (conj ζ) r) (kernelDagger_vlaarPlusKernelL2 hL ζ r)]
  simp only [map_pow, Complex.conj_ofReal]

end Orders

section IsometricAdjoint
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem isometricConjugateOperator_adjoint (e : E ≃ₗᵢ[ℂ] F) (A : F →L[ℂ] F) :
    ContinuousLinearMap.adjoint (isometricConjugateOperator e A) =
      isometricConjugateOperator e (ContinuousLinearMap.adjoint A) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [isometricConjugateOperator_apply, isometricConjugateOperator_apply]
  calc inner ℂ (e.symm ((ContinuousLinearMap.adjoint A) (e x))) y
      = inner ℂ ((ContinuousLinearMap.adjoint A) (e x)) (e y) := by
        rw [← e.inner_map_map (e.symm ((ContinuousLinearMap.adjoint A) (e x))) y,
          e.apply_symm_apply]
    _ = inner ℂ (e x) (A (e y)) := ContinuousLinearMap.adjoint_inner_left A (e y) (e x)
    _ = inner ℂ x (e.symm (A (e y))) := by
        rw [← e.inner_map_map x (e.symm (A (e y))), e.apply_symm_apply]

end IsometricAdjoint

section FiniteInterval
variable {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (n : ℕ)

/-- `A_ζ* = D_ζ̄` for the actual finite-interval Vlaar operators. -/
theorem vlaarFiniteIntervalA_adjoint :
    ContinuousLinearMap.adjoint (vlaarFiniteIntervalA hL γ ζ n) =
      vlaarFiniteIntervalD hL γ (conj ζ) n := by
  unfold vlaarFiniteIntervalA vlaarFiniteIntervalD
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [isometricConjugateOperator_adjoint, vlaarPlusSymmetricOrder_adjoint]

/-- `D_ζ* = A_ζ̄`. -/
theorem vlaarFiniteIntervalD_adjoint :
    ContinuousLinearMap.adjoint (vlaarFiniteIntervalD hL γ ζ n) =
      vlaarFiniteIntervalA hL γ (conj ζ) n := by
  have h := congrArg ContinuousLinearMap.adjoint
    (vlaarFiniteIntervalA_adjoint hL γ (conj ζ) n)
  rw [ContinuousLinearMap.adjoint_adjoint, Complex.conj_conj] at h
  exact h.symm

theorem vlaarFiniteIntervalTransfer_adjoint :
    ContinuousLinearMap.adjoint (vlaarFiniteIntervalTransfer hL γ ζ n) =
      vlaarFiniteIntervalTransfer hL γ (conj ζ) n := by
  unfold vlaarFiniteIntervalTransfer
  rw [map_add, vlaarFiniteIntervalA_adjoint, vlaarFiniteIntervalD_adjoint, add_comm]

end FiniteInterval

section Physical
variable (L : ℝ) [Fact (0 < L)] (γ : ℝ) (ζ : ℂ) (n : ℕ)

theorem vlaarPhysicalTransfer_adjoint :
    ContinuousLinearMap.adjoint (vlaarPhysicalTransfer L γ ζ n) =
      vlaarPhysicalTransfer L γ (conj ζ) n := by
  unfold vlaarPhysicalTransfer
  rw [isometricConjugateOperator_adjoint, vlaarFiniteIntervalTransfer_adjoint]

/-- Operator clause of Q1-018: the Hilbert adjoint of the actual finite-sector
quantum transfer operator on the physical circle `n`-particle sector is the same
operator at `ζ̄`. -/
theorem quantumTransferSector_adjoint (ε : ℝ) (ζ : ℂ) (n : ℕ) :
    ContinuousLinearMap.adjoint (quantumTransferSector L ε ζ n) =
      quantumTransferSector L ε (conj ζ) n := by
  rw [quantumTransferSector_eq_vlaarPhysicalTransfer,
    quantumTransferSector_eq_vlaarPhysicalTransfer, vlaarPhysicalTransfer_adjoint]

end Physical

end LiebLiniger.FixedPeriod.Quantum
