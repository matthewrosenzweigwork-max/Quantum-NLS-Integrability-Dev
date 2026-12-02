import LiebLiniger.FixedPeriod.Quantum.OrderedDysonIntegrals
import LiebLiniger.FixedPeriod.Quantum.VolterraTransferSwitches
import LiebLiniger.FixedPeriod.Quantum.OrderingSimplex

/-! Literal source interleaving, endpoint null sets and interaction phases.
The equalities below connect actual ordered integrals to the original KA/KD
functions on the same product of centered interval measures. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations

theorem orderedScalarCut_ae_eq_simplex (L : ℝ) (n : ℕ) :
    orderedScalarCut n (L/2) =ᵐ[transferCoordinateMeasure L n] orderingSimplex L n := by
  have hbase : ∀ᵐ s ∂transferIntervalMeasure L, -L/2 < s := by
    have hm : ∀ᵐ s ∂transferIntervalMeasure L, s ∈ Icc (-L/2) (L/2) :=
      ae_restrict_mem measurableSet_Icc
    have hn : ∀ᵐ s ∂transferIntervalMeasure L, s ≠ -L/2 := by
      have hz : transferIntervalMeasure L {-L/2} = 0 := by
        apply le_antisymm _ bot_le
        change (volume.restrict (Icc (-L/2) (L/2))) {-L/2} ≤ 0
        exact (Measure.restrict_apply_le _ _).trans_eq (measure_singleton _)
      simpa [ae_iff] using hz
    filter_upwards [hm, hn] with s hs hne
    exact lt_of_le_of_ne hs.1 (Ne.symm hne)
  have hall : ∀ᵐ x ∂transferCoordinateMeasure L n, ∀ i, -L/2 < x i :=
    Filter.eventually_all.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => transferIntervalMeasure L)).eventually hbase
  filter_upwards [hall] with x hx
  apply propext
  constructor
  · rintro ⟨hm, hu⟩
    exact ⟨fun i => ⟨hx i, hu i⟩, hm⟩
  · rintro ⟨hc, hm⟩
    exact ⟨hm, fun i => (hc i).2⟩

theorem alternatingProduct_interleave (r : ℕ) (a b : ℝ → ℂ)
    (z : TransferCoordinate r × TransferCoordinate r) :
    (∏ i : Fin (2*r), if Even i.val then a (transferInterleaveA r z i)
      else b (transferInterleaveA r z i)) =
      (∏ i, b (z.1 i)) * ∏ i, a (z.2 i) := by
  classical
  rw [← (orderingInterlaceIndex r).prod_comp, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have ho : ¬Even (2*i.val+1) := by rintro ⟨k, hk⟩; omega
    simp only [orderingInterlaceIndex_inl_val, ho, ↓reduceIte, transferInterleaveA_inl]
  · apply Finset.prod_congr rfl
    intro i hi
    have he : Even (2*i.val) := ⟨i.val, by omega⟩
    simp only [orderingInterlaceIndex_inr_val, he, ↓reduceIte, transferInterleaveA_inr]

/-- Actual ordered chronological integral, interleaved into the literal A region. -/
theorem orderedAlternatingIntegral_eq_A_integral (L : ℝ) (r : ℕ) (a b : ℝ → ℂ) :
    orderedAlternatingIntegral (transferIntervalMeasure L) a b (2*r) (L/2) =
      ∫ z, (transferOrderingA L r).indicator
        (fun z => (∏ i, b (z.1 i)) * ∏ i, a (z.2 i)) z ∂transferKernelMeasure L r := by
  classical
  let f : (Fin (2*r) → ℝ) → ℂ := fun x =>
    ∏ i : Fin (2*r), if Even i.val then a (x i) else b (x i)
  have hsimplex : orderedAlternatingIntegral (transferIntervalMeasure L) a b (2*r) (L/2) =
      ∫ x, (orderingSimplex L (2*r)).indicator f x ∂transferCoordinateMeasure L (2*r) := by
    apply integral_congr_ae
    filter_upwards [orderedScalarCut_ae_eq_simplex L (2*r)] with x hx
    change (orderedScalarCut (2*r) (L/2)).indicator f x = _
    by_cases hs : x ∈ orderedScalarCut (2*r) (L/2)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hx.mp hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h => hs (hx.mpr h))]
  rw [hsimplex, ← (transferInterleaveA_measurePreserving L r).integral_comp']
  apply integral_congr_ae
  filter_upwards [] with z
  have hmem : z ∈ transferOrderingA L r ↔ transferInterleaveA r z ∈ orderingSimplex L (2*r) := by
    rw [transferOrderingA_eq_preimage_simplex]
    rfl
  by_cases hz : z ∈ transferOrderingA L r
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mp hz)]
    exact alternatingProduct_interleave r a b z
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz (hmem.mpr h))]

/-- Reversing the starting row swaps the two physical coordinate blocks. -/
theorem orderedAlternatingIntegral_eq_D_integral (L : ℝ) (r : ℕ) (a b : ℝ → ℂ) :
    orderedAlternatingIntegral (transferIntervalMeasure L) b a (2*r) (L/2) =
      ∫ z, (transferOrderingD L r).indicator
        (fun z => (∏ i, b (z.1 i)) * ∏ i, a (z.2 i)) z ∂transferKernelMeasure L r := by
  classical
  rw [orderedAlternatingIntegral_eq_A_integral]
  rw [← (Measure.measurePreserving_swap (μ := transferCoordinateMeasure L r)
    (ν := transferCoordinateMeasure L r)).integral_comp
    (MeasurableEquiv.prodComm (α := TransferCoordinate r)
      (β := TransferCoordinate r)).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [] with z
  have hmem : z.swap ∈ transferOrderingA L r ↔ z ∈ transferOrderingD L r := Iff.rfl
  by_cases hz : z ∈ transferOrderingD L r
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.mpr hz)]
    exact mul_comm _ _
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h => hz (hmem.mp h))]

variable (L : ℝ) [Fact (0 < L)]

/-- The actual first chronological switch for a row-one trace path. -/
def transferChronologicalA (ζ : ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) : ℂ :=
  transferInteractionCoefficient L ζ u (x + L/2) 1 0
/-- Its actual second switch, with the conjugate source potential. -/
def transferChronologicalB (ζ : ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (x : ℝ) : ℂ :=
  transferInteractionCoefficient L ζ u (x + L/2) 0 1

/-- Multiplying every actual two-switch factor produces the literal source phase. -/
theorem transferChronological_product (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (r : ℕ)
    (z : TransferCoordinate r × TransferCoordinate r) :
    (∏ i, transferChronologicalB L ζ u (z.1 i)) *
      (∏ i, transferChronologicalA L ζ u (z.2 i)) =
      Complex.exp (Complex.I * ζ * (transferDisplacement z : ℂ)) *
        (∏ i, conj (transferIntervalPotential L u (z.1 i))) *
        (∏ i, transferIntervalPotential L u (z.2 i)) := by
  rw [← Finset.prod_mul_distrib]
  simp_rw [transferChronologicalA, transferChronologicalB,
    transferInteractionCoefficient_pair_A]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have he : (∏ i, Complex.exp (Complex.I * ζ * ((z.1 i - z.2 i : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ζ * (transferDisplacement z : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [transferDisplacement, Complex.ofReal_sum, Finset.mul_sum]
  rw [he]

/-- The row-one free factor and ordered switches are the literal KA pairing. -/
theorem transferOrderedIntegral_A_eq_kernelIntegral (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (r : ℕ) :
    Complex.exp (-Complex.I * ζ * (L : ℂ) / 2) *
      orderedAlternatingIntegral (transferIntervalMeasure L)
        (transferChronologicalA L ζ u) (transferChronologicalB L ζ u) (2*r) (L/2) =
      ∫ z, (∏ i, conj (transferIntervalPotential L u (z.1 i))) *
        transferKernelA L ζ r z * (∏ i, transferIntervalPotential L u (z.2 i))
        ∂transferKernelMeasure L r := by
  classical
  rw [orderedAlternatingIntegral_eq_A_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ transferOrderingA L r
  · rw [Set.indicator_of_mem hz, transferKernelA, Set.indicator_of_mem hz,
      transferChronological_product]
    unfold transferPhaseA
    ring
  · rw [Set.indicator_of_notMem hz, transferKernelA, Set.indicator_of_notMem hz]
    simp

/-- Starting in the other row gives literal KD with its original x-y sign. -/
theorem transferOrderedIntegral_D_eq_kernelIntegral (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (r : ℕ) :
    Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
      orderedAlternatingIntegral (transferIntervalMeasure L)
        (transferChronologicalB L ζ u) (transferChronologicalA L ζ u) (2*r) (L/2) =
      ∫ z, (∏ i, conj (transferIntervalPotential L u (z.1 i))) *
        transferKernelD L ζ r z * (∏ i, transferIntervalPotential L u (z.2 i))
        ∂transferKernelMeasure L r := by
  classical
  rw [orderedAlternatingIntegral_eq_D_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ transferOrderingD L r
  · rw [Set.indicator_of_mem hz, transferKernelD, Set.indicator_of_mem hz,
      transferChronological_product]
    unfold transferPhaseD
    ring
  · rw [Set.indicator_of_notMem hz, transferKernelD, Set.indicator_of_notMem hz]
    simp

end LiebLiniger.FixedPeriod.Quantum
