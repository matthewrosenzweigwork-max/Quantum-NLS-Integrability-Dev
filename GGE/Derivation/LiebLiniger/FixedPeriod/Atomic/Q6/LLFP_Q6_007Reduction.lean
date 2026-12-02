import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_007Generic
import LiebLiniger.FixedPeriod.Quantum.WickSectorMap
import LiebLiniger.FixedPeriod.Quantum.Q2003CompletedTensorObservableColumns
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelAction

/-! LLFP-Q6-007, physical reduction step (source lines 1193-1199, `fld:eq:traces`).

For `ψ` in the symmetric `(k+m)`-particle sector, the spatial Hilbert tensor
realization `L²(X^(k+m)) ≅ L²(X^k) ⊗̂ L²(X^m)` (the same one used by the Q1-010
Wick map `fullTensorLift`) turns `|ψ><ψ|` into a vector of the completed tensor.
Its right partial bras against a Hilbert basis `c` of the environment `L²(X^m)`
are the columns of the reduced operator; the symmetric-sector projection of a
column is the column itself because `ψ` is symmetric. The reduced operator is
the positive nuclear synthesis of these columns (the construction of the
Q2-003 same-state partial trace), and its basis-trace duality against an
arbitrary bounded observable is proved from complete tensor Parseval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct ENNReal
namespace LiebLiniger.FixedPeriod.Q6007
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.TraceCompression

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The completed Hilbert tensor `L²(X^k) ⊗̂ L²(X^m)` of unsymmetrized wave functions. -/
abbrev SplitTensor (k m : ℕ) :=
  UniformSpace.Completion (ProductL2 μ (Fin k) ⊗[ℂ] ProductL2 μ (Fin m))

/-- Spatial tensor realization of a wave function split into its first `k` and last `m`
coordinates; it is the inverse of the identification used in `fullTensorLift`. -/
def splitTensor (k m : ℕ) (f : ProductL2 μ (Fin (k + m))) : SplitTensor μ k m :=
  (spatialTensorEquiv (sectorMeasure μ k) (sectorMeasure μ m)).symm (regroupL2 μ k m f)

theorem norm_splitTensor (k m : ℕ) (f : ProductL2 μ (Fin (k + m))) :
    ‖splitTensor μ k m f‖ = ‖f‖ := by
  unfold splitTensor
  rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

/-- The Q1-010 observable lift is the completed `B ⊗ 1`. -/
theorem completedTensorLeftObservable_eq_rTensor_completion (k m : ℕ)
    (B : ProductL2 μ (Fin k) →L[ℂ] ProductL2 μ (Fin k)) :
    completedTensorLeftObservable (F := ProductL2 μ (Fin m)) B =
      (B.rTensor (ProductL2 μ (Fin m))).completion := by
  apply ContinuousLinearMap.ext
  intro x
  refine UniformSpace.Completion.induction_on x
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) ?_
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [UniformSpace.Completion.coe_zero, map_zero]
  | tmul u w =>
      rw [completedTensorLeftObservable_tmul, ContinuousLinearMap.completion_apply_coe,
        ContinuousLinearMap.rTensor_tmul]
  | add a b ha hb => simp only [UniformSpace.Completion.coe_add, map_add, ha, hb]

/-- Quadratic form of the Q1-010 lift equals that of `B ⊗ 1` on the split tensor. -/
theorem inner_fullTensorLift_eq (k m : ℕ)
    (B : ProductL2 μ (Fin k) →L[ℂ] ProductL2 μ (Fin k)) (f : ProductL2 μ (Fin (k + m))) :
    inner ℂ f (fullTensorLift μ B m f) =
      inner ℂ (splitTensor μ k m f)
        (completedTensorLeftObservable (F := ProductL2 μ (Fin m)) B (splitTensor μ k m f)) := by
  rw [completedTensorLeftObservable_eq_rTensor_completion]
  have hf : f = unregroupL2 μ k m
      (spatialTensorEquiv (sectorMeasure μ k) (sectorMeasure μ m) (splitTensor μ k m f)) := by
    unfold splitTensor
    rw [LinearIsometryEquiv.apply_symm_apply, unregroupL2_regroupL2]
  have key : fullTensorLift μ B m f = unregroupL2 μ k m
      (spatialTensorEquiv (sectorMeasure μ k) (sectorMeasure μ m)
        ((B.rTensor (ProductL2 μ (Fin m))).completion (splitTensor μ k m f))) := rfl
  have h1 := LinearIsometry.inner_map_map (unregroupL2 μ k m)
    (spatialTensorEquiv (sectorMeasure μ k) (sectorMeasure μ m) (splitTensor μ k m f))
    (spatialTensorEquiv (sectorMeasure μ k) (sectorMeasure μ m)
      ((B.rTensor (ProductL2 μ (Fin m))).completion (splitTensor μ k m f)))
  have h2 := LinearIsometryEquiv.inner_map_map
    (spatialTensorEquiv (sectorMeasure μ k) (sectorMeasure μ m)) (splitTensor μ k m f)
    ((B.rTensor (ProductL2 μ (Fin m))).completion (splitTensor μ k m f))
  rw [← h2, ← h1, ← hf, key]

/-- The split tensor of a symmetric vector is fixed by the first-block symmetrizer. -/
theorem partialInner_symmetric (k m : ℕ) (ψ : SymmetricSector μ (k + m))
    (y : ProductL2 μ (Fin m)) :
    symmetrizeL2 (ι := Fin k) μ (completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) y
      (splitTensor μ k m (ψ : ProductL2 μ (Fin (k + m))))) =
    completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) y
      (splitTensor μ k m (ψ : ProductL2 μ (Fin (k + m)))) := by
  rw [← completedTensorRightPartialInner_leftObservable (symmetrizeL2 (ι := Fin k) μ) y,
    completedTensorLeftObservable_eq_rTensor_completion]
  exact congrArg _ (firstBlockTensorSymmetrization_fixed μ k m ψ)

variable {κ : Type*}

/-- The columns of the reduced operator: right partial bras of the split tensor of `ψ`
against a Hilbert basis `c` of the environment, as vectors of `Sym^k`. -/
def reducedColumn (k m : ℕ) (c : HilbertBasis κ ℂ (ProductL2 μ (Fin m)))
    (ψ : SymmetricSector μ (k + m)) (g : κ) : SymmetricSector μ k :=
  symmetricSectorProjection μ k
    (completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) (c g)
      (splitTensor μ k m (ψ : ProductL2 μ (Fin (k + m)))))

theorem reducedColumn_coe (k m : ℕ) (c : HilbertBasis κ ℂ (ProductL2 μ (Fin m)))
    (ψ : SymmetricSector μ (k + m)) (g : κ) :
    (reducedColumn μ k m c ψ g : ProductL2 μ (Fin k)) =
      completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) (c g)
        (splitTensor μ k m (ψ : ProductL2 μ (Fin (k + m)))) := by
  unfold reducedColumn
  rw [symmetricSectorProjection_coe]
  exact partialInner_symmetric μ k m ψ (c g)

/-- Column energy equals `‖ψ‖²`: a convergent real series. -/
theorem reducedColumn_energy (k m : ℕ) (c : HilbertBasis κ ℂ (ProductL2 μ (Fin m)))
    (ψ : SymmetricSector μ (k + m)) :
    HasSum (fun g => ‖reducedColumn μ k m c ψ g‖ ^ 2) (‖ψ‖ ^ 2) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (ProductL2 μ (Fin k))
  have hnorm : ∀ g, ‖reducedColumn μ k m c ψ g‖ =
      ‖completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) (c g)
        (splitTensor μ k m (ψ : ProductL2 μ (Fin (k + m))))‖ := by
    intro g
    rw [← reducedColumn_coe]
    rfl
  simp_rw [hnorm]
  have hE := completedTensorRightPartialInner_energy b c
    (splitTensor μ k m (ψ : ProductL2 μ (Fin (k + m))))
  rw [norm_splitTensor] at hE
  have hne : (∑' g, ENNReal.ofReal (‖completedTensorRightPartialInner
      (E := ProductL2 μ (Fin k)) (c g)
        (splitTensor μ k m (ψ : ProductL2 μ (Fin (k + m))))‖ ^ 2)) ≠ ⊤ := by
    rw [hE]
    exact ENNReal.ofReal_ne_top
  have hs := ENNReal.summable_toReal hne
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  have hv : (∑' g, ‖completedTensorRightPartialInner (E := ProductL2 μ (Fin k)) (c g)
      (splitTensor μ k m (ψ : ProductL2 μ (Fin (k + m))))‖ ^ 2) = ‖(ψ : ProductL2 μ (Fin (k + m)))‖ ^ 2 := by
    have h2 := ENNReal.ofReal_tsum_of_nonneg (fun g => sq_nonneg _) hs
    rw [hE] at h2
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
      (sq_nonneg _)).mp (by rw [h2])
  have hψ : ‖(ψ : ProductL2 μ (Fin (k + m)))‖ = ‖ψ‖ := rfl
  rw [← hψ, ← hv]
  exact hs.hasSum

/-- The reduced operator (unnormalized partial trace of `|ψ><ψ|` over the last `m`
particles) built from the environment basis `c`. -/
def reducedOperator (k m : ℕ) (c : HilbertBasis κ ℂ (ProductL2 μ (Fin m)))
    (ψ : SymmetricSector μ (k + m)) : SymmetricSector μ k →L[ℂ] SymmetricSector μ k :=
  positiveNuclearSynthesis (reducedColumn μ k m c ψ)

theorem reducedOperator_isPositive (k m : ℕ) (c : HilbertBasis κ ℂ (ProductL2 μ (Fin m)))
    (ψ : SymmetricSector μ (k + m)) : (reducedOperator μ k m c ψ).IsPositive :=
  positiveNuclearSynthesis_isPositive _ (reducedColumn_energy μ k m c ψ).summable

/-- Bounded-observable trace duality for the reduced operator on every Hilbert basis
of `Sym^k`: `Tr(A ρ_ψ) = <ψ, (A ⊗ 1) ψ>` in the sector tensor realization. -/
theorem reducedOperator_trace_duality {ι : Type*} (k m : ℕ)
    (c : HilbertBasis κ ℂ (ProductL2 μ (Fin m))) (ψ : SymmetricSector μ (k + m))
    (b : HilbertBasis ι ℂ (SymmetricSector μ k))
    (A : SymmetricSector μ k →L[ℂ] SymmetricSector μ k) :
    HasSum (fun a => inner ℂ (b a) (A (reducedOperator μ k m c ψ (b a))))
      (inner ℂ (ψ : ProductL2 μ (Fin (k + m)))
        (fullTensorLift μ (fullSectorExtension μ A) m (ψ : ProductL2 μ (Fin (k + m))))) := by
  obtain ⟨s, b', -⟩ := exists_hilbertBasis ℂ (ProductL2 μ (Fin k))
  have h := nuclearSynthesis_tracePair_hasSum b (reducedColumn μ k m c ψ)
    (reducedColumn_energy μ k m c ψ).summable A
  have hval : (∑' g, inner ℂ (reducedColumn μ k m c ψ g) (A (reducedColumn μ k m c ψ g))) =
      inner ℂ (ψ : ProductL2 μ (Fin (k + m)))
        (fullTensorLift μ (fullSectorExtension μ A) m (ψ : ProductL2 μ (Fin (k + m)))) := by
    rw [inner_fullTensorLift_eq,
      completedTensorLeftObservable_inner_eq_columns b' c (fullSectorExtension μ A)]
    apply tsum_congr
    intro g
    have hcol := reducedColumn_coe μ k m c ψ g
    have hext : fullSectorExtension μ A (reducedColumn μ k m c ψ g : ProductL2 μ (Fin k)) =
        (A (reducedColumn μ k m c ψ g) : ProductL2 μ (Fin k)) :=
      fullSectorExtension_on_symmetric μ A _
    rw [← hcol, hext]
    rfl
  rw [hval] at h
  exact h

end LiebLiniger.FixedPeriod.Q6007

end
