import LiebLiniger.FixedPeriod.Quantum.Q2003NestedOccupationConcat
import LiebLiniger.FixedPeriod.Quantum.NestedFixedNOneParticle
import LiebLiniger.FixedPeriod.Quantum.NestedFixedNSymmetricCoherence
import LiebLiniger.FixedPeriod.Quantum.NestedPhysicalNormalization

/-! Literal kept/added occupation concatenation and the actual normalized
spatial occupation-product identity needed by the two-stage coefficient map.
Source-only author candidate. No matrix marginal or factorization premise. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

private lemma nestedOccupationCount_sum {n d : ℕ} (f : Fin n → Fin d) (j : Fin d) :
    occupationWordCount f j = ∑ i, if f i = j then (1 : ℕ) else 0 := by
  simp only [occupationWordCount, Finset.sum_boole, Fintype.card_subtype, Nat.cast_id]

/-- Append the actual representative particle words, injecting mode labels
into the literal kept and added coordinate blocks. -/
def nestedOccupationConcatWord {p q d k : ℕ}
    (α : RealizedOccupation p d) (γ : RealizedOccupation q k) :
    Fin (p + q) → Fin (d + k) :=
  Fin.addCases (fun i => Fin.castAdd k (occupationRepresentative α i))
    (fun i => Fin.natAdd d (occupationRepresentative γ i))

/-- The actual appended particle word has exactly the concatenated occupation
counts, including empty mode spaces and vacuum blocks. -/
theorem nestedOccupationConcatWord_count {p q d k : ℕ}
    (α : RealizedOccupation p d) (γ : RealizedOccupation q k) :
    occupationWordCount (nestedOccupationConcatWord α γ) =
      (nestedOccupationConcat α γ).val := by
  classical
  funext j
  refine Fin.addCases (fun a => ?_) (fun c => ?_) j
  · have hcross (i : Fin q) :
        Fin.natAdd d (occupationRepresentative γ i) ≠ Fin.castAdd k a := by
      intro hi
      have h := congrArg Fin.val hi
      have ha := a.isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h
      omega
    rw [nestedOccupationCount_sum, Fin.sum_univ_add]
    simp only [nestedOccupationConcatWord, nestedOccupationConcat, Fin.addCases_left,
      Fin.addCases_right, Fin.castAdd_inj, hcross, ↓reduceIte, Finset.sum_const_zero,
      add_zero]
    exact (nestedOccupationCount_sum (occupationRepresentative α) a).symm.trans
      (congrFun (occupationRepresentative_count α) a)
  · have hcross (i : Fin p) :
        Fin.castAdd k (occupationRepresentative α i) ≠ Fin.natAdd d c := by
      intro hi
      have h := congrArg Fin.val hi
      have hi' := (occupationRepresentative α i).isLt
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h
      omega
    have hinj : Function.Injective (Fin.natAdd d : Fin k → Fin (d + k)) := by
      intro a b hab
      apply Fin.ext
      have h := congrArg Fin.val hab
      simpa using Nat.add_left_cancel h
    rw [nestedOccupationCount_sum, Fin.sum_univ_add]
    simp only [nestedOccupationConcatWord, nestedOccupationConcat, Fin.addCases_left,
      Fin.addCases_right, hinj.eq_iff, hcross, ↓reduceIte, Finset.sum_const_zero,
      zero_add]
    exact (nestedOccupationCount_sum (occupationRepresentative γ) c).symm.trans
      (congrFun (occupationRepresentative_count γ) c)

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The global projection absorbs the actual left-factor projection. -/
lemma nestedSpatialSymmetricJoin_symmetrize_left (p q : ℕ)
    (f : ProductL2 μ (Fin p)) (g : ProductL2 μ (Fin q)) :
    nestedSpatialSymmetricJoin μ p q (symmetrizeL2 μ f) g =
      nestedSpatialSymmetricJoin μ p q f g := by
  have h := symmetricSectorProjection_fullTensorLift_symmetrizer μ p q
    (unregroupL2 μ p q (separatedL2 (sectorMeasure μ p) (sectorMeasure μ q) f g))
  rw [fullTensorLift_separated] at h
  exact h

/-- Actual symmetrized spatial multiplication of two mixed symmetric words
is the symmetrized concatenation, without an assumed symmetric-algebra rule. -/
theorem symmetricSectorMultiplication_word_blocks {p q d k : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (f : Fin k → Lp ℂ 2 μ)
    (a : Fin p → Fin d) (b : Fin q → Fin k) :
    symmetricSectorMultiplication μ p q
      (((occupationWordVector μ e a) ⊗ₜ[ℂ] (occupationWordVector μ f b) :
        SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :
        UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q)) =
      symmetricTensorContinuousMultilinear μ (p + q)
        (tensorFamilyAppend μ (fun i => e (a i)) (fun i => f (b i))) := by
  apply Subtype.ext
  rw [symmetricSectorMultiplication_tmul]
  change (nestedSpatialSymmetricJoin μ p q
      (symmetrizeL2 μ (mixedTensorL2 μ (fun i => e (a i)) ))
      (symmetrizeL2 μ (mixedTensorL2 μ (fun i => f (b i)))) :
        ProductL2 μ (Fin (p + q))) = _
  rw [nestedSpatialSymmetricJoin_symmetrize_right,
    nestedSpatialSymmetricJoin_symmetrize_left]
  change symmetrizeL2 μ (unregroupL2 μ p q
      (separatedL2 (sectorMeasure μ p) (sectorMeasure μ q)
        (mixedTensorL2 μ (fun i => e (a i)))
        (mixedTensorL2 μ (fun i => f (b i))))) = _
  rw [wickUnregroup_mixed]
  rfl

/-- The chosen representative of the full concatenated occupation gives the
SAME source-normalized spatial vector as the actual appended particle word. -/
theorem occupationBasisVector_nested_concat {p q d k : ℕ}
    (E : Fin (d + k) → Lp ℂ 2 μ)
    (α : RealizedOccupation p d) (γ : RealizedOccupation q k) :
    occupationBasisVector μ E (nestedOccupationConcat α γ) =
      normalizedOccupationWordVector μ E (nestedOccupationConcatWord α γ) := by
  apply normalizedOccupationWordVector_eq_of_count_eq
  rw [occupationRepresentative_count, nestedOccupationConcatWord_count]

/-- The actual normalized spatial product of kept and added occupation vectors
is the SAME full-frame occupation vector. All square-root binomial and
occupation factorial factors are proved, with no extra multiplicity. -/
theorem binomialSymmetricSectorMultiplication_nested_occupations {p q d k : ℕ}
    (E : Fin (d + k) → Lp ℂ 2 μ)
    (α : RealizedOccupation p d) (γ : RealizedOccupation q k) :
    binomialSymmetricSectorMultiplication μ p q
      (((occupationBasisVector μ (nestedKeptFrame μ E) α) ⊗ₜ[ℂ]
          (occupationBasisVector μ (nestedAddedFrame μ E) γ) :
        SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :
        UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q)) =
      occupationBasisVector μ E (nestedOccupationConcat α γ) := by
  letI : InnerProductSpace ℂ
      (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :=
    TensorProduct.instInnerProductSpace
  letI : NormedSpace ℂ
      (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :=
    InnerProductSpace.toNormedSpace
  letI : IsBoundedSMul ℂ
      (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :=
    IsBoundedSMul.of_norm_smul_le
      (fun c x => NormedSpace.norm_smul_le c x)
  letI : UniformContinuousConstSMul ℂ
      (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :=
    ⟨fun c => (lipschitzWith_smul c).uniformContinuous⟩
  rw [occupationBasisVector_nested_concat]
  simp only [occupationBasisVector, normalizedOccupationWordVector,
    occupationRepresentative_count, nestedOccupationConcatWord_count,
    nestedOccupationConcat]
  rw [TensorProduct.smul_tmul_smul, UniformSpace.Completion.coe_smul]
  simp only [binomialSymmetricSectorMultiplication, ContinuousLinearMap.smul_apply,
    map_smul, smul_smul]
  rw [symmetricSectorMultiplication_word_blocks]
  have hfamily : tensorFamilyAppend μ
      (fun i => nestedKeptFrame μ E (occupationRepresentative α i))
      (fun i => nestedAddedFrame μ E (occupationRepresentative γ i)) =
      fun i => E (nestedOccupationConcatWord α γ i) := by
    funext i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p + q)).surjective i
    cases j <;> simp [tensorFamilyAppend, nestedOccupationConcatWord,
      nestedKeptFrame, nestedAddedFrame]
  rw [hfamily]
  simp only [Nat.cast_prod] 
  change (((Real.sqrt ((p.factorial : ℝ) /
          ∏ j : Fin d, ((α.val j).factorial : ℝ)) : ℂ) *
        (Real.sqrt ((q.factorial : ℝ) /
          ∏ j : Fin k, ((γ.val j).factorial : ℝ)) : ℂ)) *
      (Real.sqrt (((p + q).choose p : ℕ) : ℝ) : ℂ)) •
      occupationWordVector μ E (nestedOccupationConcatWord α γ) =
    (Real.sqrt (((p + q).factorial : ℝ) /
      ∏ j : Fin (d + k), (((Fin.addCases α.val γ.val : Fin (d + k) → ℕ) j).factorial : ℝ)) : ℂ) •
      occupationWordVector μ E (nestedOccupationConcatWord α γ)
  congr 1
  have hn := congrArg (fun x : ℝ => (x : ℂ)) (nestedOccupationNormalization α γ)
  push_cast at hn
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hn

end LiebLiniger.FixedPeriod.Quantum
end
