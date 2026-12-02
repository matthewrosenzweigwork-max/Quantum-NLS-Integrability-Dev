import LiebLiniger.FixedPeriod.Quantum.VlaarElementaryBlockOperator

/-! The actual source chamber reversal, including its integration variables.
ALL distinct descending selected tuples become ALL distinct increasing selected
tuples by a genuine measure-preserving coordinate permutation. Literal KA/KD
support then leaves one tuple for each subset. No r! occurs. These identities
are for raw wavefunctions; their use on L² classes is supplied by the preceding
actual operator/action/integrability leaves, not assumed here.
UNCOMPILED author source. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- Reverse selected tuple labels, retaining the actual particle labels. -/
def vlaarReverseTupleEquiv (r n : ℕ) : (Fin r ↪ Fin n) ≃ (Fin r ↪ Fin n) where
  toFun e := Fin.revPerm.toEmbedding.trans e
  invFun e := Fin.revPerm.toEmbedding.trans e
  left_inv e := by
    apply Function.Embedding.ext
    intro i
    exact congrArg e (Fin.rev_rev i)
  right_inv e := by
    apply Function.Embedding.ext
    intro i
    exact congrArg e (Fin.rev_rev i)

theorem selectedCoordinateReplacement_reverse_selected {X : Type*} {r n : ℕ}
    (e : Fin r ↪ Fin n) (x : Fin n → X) (y : Fin r → X) :
    selectedCoordinateReplacement e x (y ∘ Fin.rev) =
      selectedCoordinateReplacement (vlaarReverseTupleEquiv r n e) x y := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    rw [selectedCoordinateReplacement_selected]
    have h := selectedCoordinateReplacement_selected (vlaarReverseTupleEquiv r n e) x y i.rev
    simpa only [vlaarReverseTupleEquiv, Equiv.coe_fn_mk,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_rev, Function.comp_apply]
      using h.symm
  · have hj' : ¬ ∃ i, (vlaarReverseTupleEquiv r n e) i = j := by
      rintro ⟨i, hi⟩
      exact hj ⟨i.rev, hi⟩
    rw [selectedCoordinateReplacement_unselected _ _ _ _ hj,
      selectedCoordinateReplacement_unselected _ _ _ _ hj']

theorem vlaarPlus_selected_integral_reverse (L : ℝ) (ζ : ℂ) {r n : ℕ}
    (e : Fin r ↪ Fin n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioo (-L / 2) (L / 2))
    (φ : (Fin n → ℝ) → ℂ) :
    (∫ y, vlaarPlusKernel L ζ r (x ∘ e, y) * φ (selectedCoordinateReplacement e x y)
      ∂transferCoordinateMeasure L r) =
    ∫ y, transferKernelA L ζ r (x ∘ (vlaarReverseTupleEquiv r n e), y) *
      φ (selectedCoordinateReplacement (vlaarReverseTupleEquiv r n e) x y)
      ∂transferCoordinateMeasure L r := by
  let f := fun y => vlaarPlusKernel L ζ r (x ∘ e, y) *
    φ (selectedCoordinateReplacement e x y)
  have hchange := (coordinatePermutation_measurePreserving
    (transferIntervalMeasure L) (Fin.revPerm : Equiv.Perm (Fin r))).integral_comp
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) Fin.revPerm.symm).measurableEmbedding f
  calc
    _ = ∫ y, f (coordinatePermutation Fin.revPerm y) ∂transferCoordinateMeasure L r :=
      hchange.symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        have hrev : coordinatePermutation Fin.revPerm y = y ∘ Fin.rev := by
          funext i
          exact coordinatePermutation_apply Fin.revPerm y i
        have hkernel := vlaarPlusKernel_eq_reversed ζ (x ∘ e, y ∘ Fin.rev)
          (fun i => hx (e i))
        have hkernel' : vlaarPlusKernel L ζ r (x ∘ e, y ∘ Fin.rev) =
            transferKernelA L ζ r (x ∘ (vlaarReverseTupleEquiv r n e), y) := by
          simpa only [vlaarSelectedReverse, vlaarReverseTupleEquiv, Function.comp_def,
            Function.Embedding.trans_apply, Equiv.coe_fn_mk, Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_rev]
            using hkernel
        dsimp only [f]
        rw [hrev, hkernel', selectedCoordinateReplacement_reverse_selected]

theorem vlaarMinus_selected_integral_reverse (L : ℝ) (ζ : ℂ) {r n : ℕ}
    (e : Fin r ↪ Fin n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioo (-L / 2) (L / 2))
    (φ : (Fin n → ℝ) → ℂ) :
    (∫ y, vlaarMinusKernel L ζ r (x ∘ e, y) * φ (selectedCoordinateReplacement e x y)
      ∂transferCoordinateMeasure L r) =
    ∫ y, transferKernelD L ζ r (x ∘ (vlaarReverseTupleEquiv r n e), y) *
      φ (selectedCoordinateReplacement (vlaarReverseTupleEquiv r n e) x y)
      ∂transferCoordinateMeasure L r := by
  let f := fun y => vlaarMinusKernel L ζ r (x ∘ e, y) *
    φ (selectedCoordinateReplacement e x y)
  have hchange := (coordinatePermutation_measurePreserving
    (transferIntervalMeasure L) (Fin.revPerm : Equiv.Perm (Fin r))).integral_comp
      (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) Fin.revPerm.symm).measurableEmbedding f
  calc
    _ = ∫ y, f (coordinatePermutation Fin.revPerm y) ∂transferCoordinateMeasure L r :=
      hchange.symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        have hrev : coordinatePermutation Fin.revPerm y = y ∘ Fin.rev := by
          funext i
          exact coordinatePermutation_apply Fin.revPerm y i
        have hkernel := vlaarMinusKernel_eq_reversed ζ (x ∘ e, y ∘ Fin.rev)
          (fun i => hx (e i))
        have hkernel' : vlaarMinusKernel L ζ r (x ∘ e, y ∘ Fin.rev) =
            transferKernelD L ζ r (x ∘ (vlaarReverseTupleEquiv r n e), y) := by
          simpa only [vlaarSelectedReverse, vlaarReverseTupleEquiv, Function.comp_def,
            Function.Embedding.trans_apply, Equiv.coe_fn_mk, Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_rev]
            using hkernel
        dsimp only [f]
        rw [hrev, hkernel', selectedCoordinateReplacement_reverse_selected]

/-- The genuine external plus tuple sum on an increasing chamber, with ONE
term per subset. This proves the absence of an additional factorial locally. -/
theorem vlaarPlus_chamber_sum (L : ℝ) (ζ : ℂ) (r n : ℕ)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hinterval : ∀ i, x i ∈ Set.Ioo (-L / 2) (L / 2))
    (φ : (Fin n → ℝ) → ℂ) :
    (∑ e : Fin r ↪ Fin n, ∫ y,
      vlaarPlusKernel L ζ r (x ∘ e, y) * φ (selectedCoordinateReplacement e x y)
      ∂transferCoordinateMeasure L r) =
    ∑ s : Set.powersetCard (Fin n) r, ∫ y,
      transferKernelA L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
        φ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y)
      ∂transferCoordinateMeasure L r := by
  classical
  let F := fun e : Fin r ↪ Fin n => ∫ y, transferKernelA L ζ r (x ∘ e, y) *
    φ (selectedCoordinateReplacement e x y) ∂transferCoordinateMeasure L r
  calc
    _ = ∑ e : Fin r ↪ Fin n, F (vlaarReverseTupleEquiv r n e) := by
      apply Finset.sum_congr rfl
      intro e he
      exact vlaarPlus_selected_integral_reverse L ζ e x hinterval φ
    _ = ∑ e : Fin r ↪ Fin n, F e := Equiv.sum_comp (vlaarReverseTupleEquiv r n) F
    _ = ∑ e : Fin r ↪ Fin n, if StrictMono e then F e else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hmono : StrictMono e
      · rw [if_pos hmono]
      · rw [if_neg hmono]
        simp only [F, transferKernelA_selected_eq_zero ζ x hx _ e hmono,
          zero_mul, integral_zero]
    _ = _ := sum_increasing_selected_subsets r n F

theorem vlaarMinus_chamber_sum (L : ℝ) (ζ : ℂ) (r n : ℕ)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hinterval : ∀ i, x i ∈ Set.Ioo (-L / 2) (L / 2))
    (φ : (Fin n → ℝ) → ℂ) :
    (∑ e : Fin r ↪ Fin n, ∫ y,
      vlaarMinusKernel L ζ r (x ∘ e, y) * φ (selectedCoordinateReplacement e x y)
      ∂transferCoordinateMeasure L r) =
    ∑ s : Set.powersetCard (Fin n) r, ∫ y,
      transferKernelD L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
        φ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y)
      ∂transferCoordinateMeasure L r := by
  classical
  let F := fun e : Fin r ↪ Fin n => ∫ y, transferKernelD L ζ r (x ∘ e, y) *
    φ (selectedCoordinateReplacement e x y) ∂transferCoordinateMeasure L r
  calc
    _ = ∑ e : Fin r ↪ Fin n, F (vlaarReverseTupleEquiv r n e) := by
      apply Finset.sum_congr rfl
      intro e he
      exact vlaarMinus_selected_integral_reverse L ζ e x hinterval φ
    _ = ∑ e : Fin r ↪ Fin n, F e := Equiv.sum_comp (vlaarReverseTupleEquiv r n) F
    _ = ∑ e : Fin r ↪ Fin n, if StrictMono e then F e else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hmono : StrictMono e
      · rw [if_pos hmono]
      · rw [if_neg hmono]
        simp only [F, transferKernelD_selected_eq_zero ζ x hx _ e hmono,
          zero_mul, integral_zero]
    _ = _ := sum_increasing_selected_subsets r n F

end LiebLiniger.FixedPeriod.Quantum
