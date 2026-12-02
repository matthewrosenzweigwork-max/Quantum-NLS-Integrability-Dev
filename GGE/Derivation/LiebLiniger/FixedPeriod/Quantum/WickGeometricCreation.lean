import LiebLiniger.FixedPeriod.Quantum.WickTensorComposition
import LiebLiniger.FixedPeriod.Quantum.OccupationBasisCompletion

/-! Actual geometric creation on physical symmetric sectors. This constructs
symmetrized tensor insertion and proves its action on every mode word. The
normalized occupation coefficient and Uε intertwining are further identities;
no weighted-shift or CCR assumption replaces the geometric operator. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum

/-- Literal occupation counts as a finite indicator sum. -/
theorem occupationWordCount_eq_sum {n d : ℕ} (f : Fin n → Fin d) (i : Fin d) :
    occupationWordCount f i = ∑ k : Fin n, if f k = i then 1 else 0 := by
  classical
  simp only [occupationWordCount, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

/-- Adding an actual particle in mode a increments exactly its occupation. -/
theorem occupationWordCount_cons {n d : ℕ} (f : Fin n → Fin d) (a i : Fin d) :
    occupationWordCount (Fin.cons a f) i = occupationWordCount f i + if a = i then 1 else 0 := by
  classical
  rw [occupationWordCount_eq_sum, Fin.sum_univ_succ, occupationWordCount_eq_sum]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

/-- Right insertion has the same literal occupation increment. -/
theorem occupationWordCount_snoc {n d : ℕ} (f : Fin n → Fin d) (a i : Fin d) :
    occupationWordCount (Fin.snoc f a) i = occupationWordCount f i + if a = i then 1 else 0 := by
  classical
  rw [occupationWordCount_eq_sum, Fin.sum_univ_castSucc, occupationWordCount_eq_sum]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The globally embedded first-block permutation has the literal separated action. -/
theorem wickUnregroup_firstBlockPermutation (p k : ℕ) (σ : Equiv.Perm (Fin p))
    (f : ProductL2 μ (Fin p)) (g : ProductL2 μ (Fin k)) :
    permutationL2 μ (firstBlockPermutation p k σ)
      (unregroupL2 μ p k (separatedL2 (sectorMeasure μ p) (sectorMeasure μ k) f g)) =
    unregroupL2 μ p k (separatedL2 (sectorMeasure μ p) (sectorMeasure μ k)
      (permutationL2 μ σ f) g) := by
  apply (regroupL2 μ p k).injective
  rw [regroupL2_firstBlockPermutation, regroupL2_unregroupL2,
    firstBlockPermutationL2_separated, regroupL2_unregroupL2]

/-- Global symmetrization absorbs symmetrization of the genuine first tensor block. -/
theorem wickSymmetrize_firstBlock_absorb (p k : ℕ)
    (f : ProductL2 μ (Fin p)) (g : ProductL2 μ (Fin k)) :
    symmetrizeL2 μ
      (unregroupL2 μ p k (separatedL2 (sectorMeasure μ p) (sectorMeasure μ k)
        (symmetrizeL2 μ f) g)) =
    symmetrizeL2 μ
      (unregroupL2 μ p k (separatedL2 (sectorMeasure μ p) (sectorMeasure μ k) f g)) := by
  let T : ProductL2 μ (Fin p) →L[ℂ] ProductL2 μ (Fin (p + k)) :=
    symmetrizeL2 μ ∘L (unregroupL2 μ p k).toContinuousLinearMap ∘L
      wickSeparatedLeft (sectorMeasure μ p) (sectorMeasure μ k) g
  have hσ (σ : Equiv.Perm (Fin p)) : T (permutationL2 μ σ f) = T f := by
    change symmetrizeL2 μ
      (unregroupL2 μ p k (separatedL2 (sectorMeasure μ p) (sectorMeasure μ k)
        (permutationL2 μ σ f) g)) = _
    rw [← wickUnregroup_firstBlockPermutation, symmetrizeL2_permutationL2]
    rfl
  have hc : (Fintype.card (Equiv.Perm (Fin p)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  change T (symmetrizeL2 μ f) = T f
  rw [symmetrizeL2_apply, map_smul, map_sum]
  simp only [hσ, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The actual geometric ε-scaled creation operator on the n-particle sector.
The insertion is followed by the physical orthogonal symmetrizer, with its
source coefficient sqrt ε sqrt(n+1). -/
def geometricCreationSector (epsilon : ℝ) (h : Lp ℂ 2 μ) (n : ℕ) :
    SymmetricSector μ n →L[ℂ] SymmetricSector μ (n + 1) :=
  ((Real.sqrt epsilon * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) •
    (symmetricSectorProjection μ (n + 1) ∘L (unregroupL2 μ n 1).toContinuousLinearMap ∘L
      wickSeparatedLeft (sectorMeasure μ n) (sectorMeasure μ 1)
        (pureTensorL2 (ι := Fin 1) μ h) ∘L
      (symmetricSectorInclusion μ n).toContinuousLinearMap)

/-- Actual geometric creation acts on every physical mode word by adjoining
that mode, with the displayed √ε√(n+1) coefficient. -/
theorem geometricCreationSector_word {n d : ℕ} (epsilon : ℝ)
    (e : Fin d → Lp ℂ 2 μ) (f : Fin n → Fin d) (i : Fin d) :
    geometricCreationSector μ epsilon (e i) n (occupationWordVector μ e f) =
      ((Real.sqrt epsilon * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) •
        occupationWordVector μ e (Fin.snoc f i) := by
  change ((Real.sqrt epsilon * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) •
    (symmetricSectorProjection μ (n + 1)
      (unregroupL2 μ n 1 (separatedL2 (sectorMeasure μ n) (sectorMeasure μ 1)
        (symmetrizeL2 μ (mixedTensorL2 μ (fun k => e (f k))))
        (pureTensorL2 (ι := Fin 1) μ (e i))))) = _
  apply congrArg (fun z : SymmetricSector μ (n + 1) =>
    ((Real.sqrt epsilon * Real.sqrt (n + 1 : ℕ) : ℝ) : ℂ) • z)
  apply Subtype.ext
  change symmetrizeL2 μ
    (unregroupL2 μ n 1 (separatedL2 (sectorMeasure μ n) (sectorMeasure μ 1)
      (symmetrizeL2 μ (mixedTensorL2 μ (fun k => e (f k))))
      (pureTensorL2 (ι := Fin 1) μ (e i)))) =
    symmetrizeL2 μ (mixedTensorL2 μ (fun k : Fin (n + 1) => e (@Fin.snoc n (fun _ : Fin (n + 1) => Fin d) f i k)))
  rw [wickSymmetrize_firstBlock_absorb, ← mixedTensorL2_diagonal μ (e i), wickUnregroup_mixed]
  have hf : tensorFamilyAppend μ (fun k => e (f k)) (fun _ : Fin 1 => e i) =
      fun k => e (@Fin.snoc n (fun _ : Fin (n + 1) => Fin d) f i k) := by
    rw [tensorFamilyAppend_eq_finAppend, Fin.append_right_eq_snoc]
    exact (Fin.comp_snoc e f i).symm
  rw [hf]

end LiebLiniger.FixedPeriod.Quantum
