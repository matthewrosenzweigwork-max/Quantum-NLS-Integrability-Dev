import LiebLiniger.FixedPeriod.Quantum.Q2027PhysicalFourierProduct
import LiebLiniger.FixedPeriod.Quantum.Q2027ContractionContinuity
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-! Genuine compactness of actual derivative-contraction kernels. Finite-mode
kernels are expanded in actual mixed rank-ones; their contractions are the
finite physical matching-kernel sums, hence compact. The SAME two-sided physical
Fourier approximants then converge in operator norm by the actual contraction
bound, and the compact-operator class is closed. No compact tensor-with-identity
assertion is used. SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

private theorem physical_rankOne_isCompact {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : F) (y : E) :
    IsCompactOperator (InnerProductSpace.rankOne ℂ x y) := by
  have h := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    ((ContinuousLinearMap.id ℂ ℂ).smulRight x)
  change IsCompactOperator (fun z : E => inner ℂ y z • x) at h
  exact h

private theorem compact_cast_smul_rankOne {a b c d : ℕ}
    (hin : a = b) (hout : c = d) (z : ℂ)
    (x : SymmetricSector μ c) (y : SymmetricSector μ b) :
    IsCompactOperator (z •
      ((symmetricSectorCast μ hout).toLinearIsometry.toContinuousLinearMap ∘L
        InnerProductSpace.rankOne ℂ x y ∘L
        (symmetricSectorCast μ hin).toLinearIsometry.toContinuousLinearMap)) :=
  (((physical_rankOne_isCompact x y).comp_clm
    (symmetricSectorCast μ hin).toLinearIsometry.toContinuousLinearMap).clm_comp
    (symmetricSectorCast μ hout).toLinearIsometry.toContinuousLinearMap).smul z

private theorem compact_list_sum {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ts : List (E →L[ℂ] F)) (h : ∀ T ∈ ts, IsCompactOperator T) :
    IsCompactOperator ts.sum := by
  induction ts with
  | nil => exact isCompactOperator_zero
  | cons T ts ih =>
    exact (h T (List.mem_cons_self)).add
      (ih (fun S hS => h S (List.mem_cons_of_mem T hS)))

/-- Every actual independent-field mixed rank-one contraction is compact:
its actual kernel is j! times a finite list of genuine physical rank-ones.
This includes overlarge j, repeated/zero fields, all empty slots and vacuum. -/
theorem sourceDerivativeContractionKernel_mixed_rankOne_isCompact (p q r s j : ℕ)
    (gs : Fin p → Lp ℂ 2 μ) (as : Fin q → Lp ℂ 2 μ)
    (hs : Fin s → Lp ℂ 2 μ) (ks : Fin r → Lp ℂ 2 μ) :
    IsCompactOperator (sourceDerivativeContractionKernel μ
      (InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ q as)
        (symmetricTensorContinuousMultilinear μ p gs))
      (InnerProductSpace.rankOne ℂ (symmetricTensorContinuousMultilinear μ s hs)
        (symmetricTensorContinuousMultilinear μ r ks)) j) := by
  rw [sourceDerivativeContractionKernel_mixed_rankOne]
  have hk : IsCompactOperator (sourceWickMixedMatchingKernel μ p q r s j gs as hs ks) := by
    unfold sourceWickMixedMatchingKernel
    apply compact_list_sum
    intro T hT
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hT
    unfold sourceWickMixedMatchingTermKernel
    exact compact_cast_smul_rankOne μ _ _ _ _ _
  simpa only [FunLike.coe_smul] using hk.smul (j.factorial : ℂ)

private theorem contraction_compact_of_finite_mixed_spans {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (p q r s j : ℕ)
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s)
    (hA : A ∈ Submodule.span ℂ (Set.range (fun fg : (Fin q → Fin d) × (Fin p → Fin d) =>
      InnerProductSpace.rankOne ℂ
        (symmetricTensorContinuousMultilinear μ q (fun i => e (fg.1 i)))
        (symmetricTensorContinuousMultilinear μ p (fun i => e (fg.2 i))))))
    (hB : B ∈ Submodule.span ℂ (Set.range (fun fg : (Fin s → Fin d) × (Fin r → Fin d) =>
      InnerProductSpace.rankOne ℂ
        (symmetricTensorContinuousMultilinear μ s (fun i => e (fg.1 i)))
        (symmetricTensorContinuousMultilinear μ r (fun i => e (fg.2 i)))))) :
    IsCompactOperator (sourceDerivativeContractionKernel μ A B j) := by
  classical
  refine Submodule.span_induction₂
    (p := fun A B _ _ => IsCompactOperator (sourceDerivativeContractionKernel μ A B j))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB
  · intro A B hA hB
    obtain ⟨fg, rfl⟩ := hA
    obtain ⟨hk, rfl⟩ := hB
    exact sourceDerivativeContractionKernel_mixed_rankOne_isCompact μ p q r s j
      (fun i => e (fg.2 i)) (fun i => e (fg.1 i))
      (fun i => e (hk.1 i)) (fun i => e (hk.2 i))
  · intro B hB
    rw [sourceDerivativeContractionKernel_zero_left]
    exact isCompactOperator_zero
  · intro A hA
    rw [sourceDerivativeContractionKernel_zero_right]
    exact isCompactOperator_zero
  · intro A B C hA hB hC hAC hBC
    rw [sourceDerivativeContractionKernel_add_left]
    exact hAC.add hBC
  · intro A B C hA hB hC hAB hAC
    rw [sourceDerivativeContractionKernel_add_right]
    exact hAB.add hAC
  · intro c A B hA hB hAB
    rw [sourceDerivativeContractionKernel_smul_left]
    exact hAB.smul c
  · intro c A B hA hB hAB
    rw [sourceDerivativeContractionKernel_smul_right]
    exact hAB.smul c

/-- The two ACTUAL finite-mode compressions have compact contraction kernel,
proved through their earned finite mixed rank-one spans, not by tensoring a
compact map with identity. No compactness premise on the original A/B is needed. -/
theorem finiteModeCompressed_sourceKernel_isCompact {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (p q r s j : ℕ)
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
    IsCompactOperator (sourceDerivativeContractionKernel μ
      (((finiteModeSymmetricSpace μ e q).starProjection.comp A).comp
        (finiteModeSymmetricSpace μ e p).starProjection)
      (((finiteModeSymmetricSpace μ e s).starProjection.comp B).comp
        (finiteModeSymmetricSpace μ e r).starProjection) j) :=
  contraction_compact_of_finite_mixed_spans μ e p q r s j _ _
    (finiteModeKernelCompression_mem_mixedRankOne_span μ e he p q A)
    (finiteModeKernelCompression_mem_mixedRankOne_span μ e he r s B)

/-- Norm convergence preserves compactness on the same Banach operator space. -/
private theorem q2027_compact_of_norm_limit {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (T : ℕ → E →L[ℂ] F) (T0 : E →L[ℂ] F)
    (hT : Tendsto (fun n => ‖T n - T0‖) atTop (𝓝 (0 : ℝ)))
    (hc : ∀ n, IsCompactOperator (T n)) : IsCompactOperator T0 :=
  isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hT)
    (Filter.Eventually.of_forall hc)

variable (L : ℝ) [Fact (0 < L)]

/-- Compactness of the SAME source finite full-Fourier contraction approximant. -/
theorem physicalFourierCompressed_sourceKernel_isCompact (D p q r s j : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s) :
    IsCompactOperator (sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
      (((symmetricFourierProjection L D q).comp A).comp (symmetricFourierProjection L D p))
      (((symmetricFourierProjection L D s).comp B).comp (symmetricFourierProjection L D r)) j) := by
  have h := finiteModeCompressed_sourceKernel_isCompact (volume : Measure (AddCircle L))
    (q2027PhysicalFourierBasis L D)
    (q2027PhysicalFourierBasis_orthonormal L D) p q r s j A B
  simpa only [q2027PhysicalFourierBasis_projection] using h

/-- Whole compactness component of Q2-027: ACTUAL original-degree source
contractions of the two independent compact physical kernels are compact for
every j. Compactness is obtained only AFTER the actual finite-mode contraction
norm limit has been earned. The product-identity passage remains separate. -/
theorem compactKernel_sourceDerivativeContraction_isCompact (p q r s j : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    IsCompactOperator (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j) := by
  refine q2027_compact_of_norm_limit
    (E := SymmetricSector (volume : Measure (AddCircle L)) (p + r - j))
    (F := SymmetricSector (volume : Measure (AddCircle L)) (q + s - j))
    (fun D => sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
      (((symmetricFourierProjection L D q).comp A).comp (symmetricFourierProjection L D p))
      (((symmetricFourierProjection L D s).comp B).comp (symmetricFourierProjection L D r)) j)
    (sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j) ?_ ?_
  · exact compactKernel_contraction_compress_norm_tendsto L p q r s j A B hA hB
  · intro D
    exact physicalFourierCompressed_sourceKernel_isCompact L D p q r s j A B
end LiebLiniger.FixedPeriod.Quantum

end
