import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import Mathlib.Data.Fin.Rev

 











set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The source plus elementary region: decreasing x, and y_i lies between
the next selected x (or alpha) and x_i. All-pairs bounds are equivalent to
adjacent bounds because the selected x tuple is decreasing. -/
def vlaarPlusRegion (L : ℝ) (r : ℕ) :
    Set (TransferCoordinate r × TransferCoordinate r) :=
  {z | StrictAnti z.1 ∧
    (∀ i, -L / 2 < z.2 i ∧ z.2 i < z.1 i) ∧
    ∀ i j, i < j → z.1 j < z.2 i}

/-- The source minus elementary region: y_i lies between x_i and the
preceding selected x (or beta). Neither kernel changes the sign of x-y. -/
def vlaarMinusRegion (L : ℝ) (r : ℕ) :
    Set (TransferCoordinate r × TransferCoordinate r) :=
  {z | StrictAnti z.1 ∧
    (∀ i, z.1 i < z.2 i ∧ z.2 i < L / 2) ∧
    ∀ i j, i < j → z.2 j < z.1 i}

/-- Literal plus elementary kernel with free factor exp(i*zeta*alpha). -/
def vlaarPlusKernel (L : ℝ) (ζ : ℂ) (r : ℕ) :
    TransferCoordinate r × TransferCoordinate r → ℂ :=
  (vlaarPlusRegion L r).indicator
    (fun z => Complex.exp (Complex.I * ζ * ((-L / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ζ * (∑ i, (z.1 i - z.2 i) : ℝ)))

/-- Literal minus elementary kernel with free factor exp(i*zeta*beta). -/
def vlaarMinusKernel (L : ℝ) (ζ : ℂ) (r : ℕ) :
    TransferCoordinate r × TransferCoordinate r → ℂ :=
  (vlaarMinusRegion L r).indicator
    (fun z => Complex.exp (Complex.I * ζ * ((L / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ζ * (∑ i, (z.1 i - z.2 i) : ℝ)))

/-- Reverse the selected labels, not their spatial values. -/
def vlaarSelectedReverse {r : ℕ}
    (z : TransferCoordinate r × TransferCoordinate r) :
    TransferCoordinate r × TransferCoordinate r :=
  (z.1 ∘ Fin.rev, z.2 ∘ Fin.rev)

theorem vlaar_plus_region_reverse_iff {L : ℝ} {r : ℕ}
    (z : TransferCoordinate r × TransferCoordinate r)
    (hx : ∀ i, z.1 i ∈ Ioo (-L / 2) (L / 2)) :
    z ∈ vlaarPlusRegion L r ↔ vlaarSelectedReverse z ∈ transferOrderingA L r := by
  constructor
  · rintro ⟨hanti, hxy, hcross⟩
    refine ⟨fun i => ⟨(hxy i.rev).1, (hxy i.rev).2, (hx i.rev).2⟩, ?_⟩
    intro i j hij
    exact hcross j.rev i.rev (Fin.rev_lt_rev.mpr hij)
  · rintro ⟨hxy, hcross⟩
    have hxy' : ∀ i, -L / 2 < z.2 i ∧ z.2 i < z.1 i := by
      intro i
      have hi := hxy i.rev
      simp only [vlaarSelectedReverse, Function.comp_apply, Fin.rev_rev] at hi
      exact ⟨hi.1, hi.2.1⟩
    have hcross' : ∀ i j, i < j → z.1 j < z.2 i := by
      intro i j hij
      simpa only [vlaarSelectedReverse, Function.comp_apply, Fin.rev_rev]
        using hcross j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    exact ⟨fun i j hij => (hcross' i j hij).trans (hxy' i).2, hxy', hcross'⟩

theorem vlaar_minus_region_reverse_iff {L : ℝ} {r : ℕ}
    (z : TransferCoordinate r × TransferCoordinate r)
    (hx : ∀ i, z.1 i ∈ Ioo (-L / 2) (L / 2)) :
    z ∈ vlaarMinusRegion L r ↔ vlaarSelectedReverse z ∈ transferOrderingD L r := by
  constructor
  · rintro ⟨hanti, hxy, hcross⟩
    refine ⟨fun i => ⟨(hx i.rev).1, (hxy i.rev).1, (hxy i.rev).2⟩, ?_⟩
    intro i j hij
    exact hcross j.rev i.rev (Fin.rev_lt_rev.mpr hij)
  · rintro ⟨hxy, hcross⟩
    have hxy' : ∀ i, z.1 i < z.2 i ∧ z.2 i < L / 2 := by
      intro i
      simpa only [vlaarSelectedReverse, Function.comp_apply, Fin.rev_rev]
        using (hxy i.rev).2
    have hcross' : ∀ i j, i < j → z.2 j < z.1 i := by
      intro i j hij
      simpa only [vlaarSelectedReverse, Function.comp_apply, Fin.rev_rev]
        using hcross j.rev i.rev (Fin.rev_lt_rev.mpr hij)
    exact ⟨fun i j hij => (hxy' j).1.trans (hcross' i j hij), hxy', hcross'⟩

theorem transferDisplacement_vlaarSelectedReverse {r : ℕ}
    (z : TransferCoordinate r × TransferCoordinate r) :
    transferDisplacement (vlaarSelectedReverse z) = transferDisplacement z := by
  exact Equiv.sum_comp Fin.revPerm (fun i => z.1 i - z.2 i)

theorem vlaarPlusKernel_eq_reversed {L : ℝ} (ζ : ℂ) {r : ℕ}
    (z : TransferCoordinate r × TransferCoordinate r)
    (hx : ∀ i, z.1 i ∈ Ioo (-L / 2) (L / 2)) :
    vlaarPlusKernel L ζ r z = transferKernelA L ζ r (vlaarSelectedReverse z) := by
  have hmem := vlaar_plus_region_reverse_iff z hx
  by_cases hz : z ∈ vlaarPlusRegion L r
  · rw [vlaarPlusKernel, Set.indicator_of_mem hz,
      transferKernelA, Set.indicator_of_mem (hmem.mp hz),
      transferPhaseA, transferDisplacement_vlaarSelectedReverse]
    congr 1
    congr 1
    push_cast
    ring
  · rw [vlaarPlusKernel, Set.indicator_of_notMem hz,
      transferKernelA, Set.indicator_of_notMem (fun h => hz (hmem.mpr h))]

theorem vlaarMinusKernel_eq_reversed {L : ℝ} (ζ : ℂ) {r : ℕ}
    (z : TransferCoordinate r × TransferCoordinate r)
    (hx : ∀ i, z.1 i ∈ Ioo (-L / 2) (L / 2)) :
    vlaarMinusKernel L ζ r z = transferKernelD L ζ r (vlaarSelectedReverse z) := by
  have hmem := vlaar_minus_region_reverse_iff z hx
  by_cases hz : z ∈ vlaarMinusRegion L r
  · rw [vlaarMinusKernel, Set.indicator_of_mem hz,
      transferKernelD, Set.indicator_of_mem (hmem.mp hz),
      transferPhaseD, transferDisplacement_vlaarSelectedReverse]
    congr 1
    congr 1
    push_cast
    ring
  · rw [vlaarMinusKernel, Set.indicator_of_notMem hz,
      transferKernelD, Set.indicator_of_notMem (fun h => hz (hmem.mpr h))]

/-- Only the two endpoint hyperplanes are discarded, using the actual
unnormalized interval measure. This also holds for zero/negative L. -/
theorem ae_transferCoordinate_mem_Ioo (L : ℝ) (r : ℕ) :
    ∀ᵐ x ∂transferCoordinateMeasure L r, ∀ i, x i ∈ Ioo (-L / 2) (L / 2) :=
  ae_transferCoordinates_mem_Ioo L r

theorem vlaarPlusKernel_ae_eq_reversed (L : ℝ) (ζ : ℂ) (r : ℕ) :
    vlaarPlusKernel L ζ r =ᵐ[transferKernelMeasure L r]
      fun z => transferKernelA L ζ r (vlaarSelectedReverse z) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_transferCoordinate_mem_Ioo L r)] with z hz
  exact vlaarPlusKernel_eq_reversed ζ z hz

theorem vlaarMinusKernel_ae_eq_reversed (L : ℝ) (ζ : ℂ) (r : ℕ) :
    vlaarMinusKernel L ζ r =ᵐ[transferKernelMeasure L r]
      fun z => transferKernelD L ζ r (vlaarSelectedReverse z) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_transferCoordinate_mem_Ioo L r)] with z hz
  exact vlaarMinusKernel_eq_reversed ζ z hz

theorem measurable_vlaarPlusKernel (L : ℝ) (ζ : ℂ) (r : ℕ) :
    Measurable (vlaarPlusKernel L ζ r) := by
  apply Measurable.indicator
  · fun_prop
  · unfold vlaarPlusRegion StrictAnti
    apply measurableSet_setOfPred.mpr
    fun_prop

theorem measurable_vlaarMinusKernel (L : ℝ) (ζ : ℂ) (r : ℕ) :
    Measurable (vlaarMinusKernel L ζ r) := by
  apply Measurable.indicator
  · fun_prop
  · unfold vlaarMinusRegion StrictAnti
    apply measurableSet_setOfPred.mpr
    fun_prop

theorem memLp_vlaarPlusKernel {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    MemLp (vlaarPlusKernel L ζ r) 2 (transferKernelMeasure L r) := by
  apply MemLp.of_bound (measurable_vlaarPlusKernel L ζ r).aestronglyMeasurable
    (Real.exp (L * |ζ.im| / 2))
  filter_upwards [vlaarPlusKernel_ae_eq_reversed L ζ r] with z hz
  rw [hz]
  exact transferKernelA_norm_le hL ζ r _

theorem memLp_vlaarMinusKernel {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    MemLp (vlaarMinusKernel L ζ r) 2 (transferKernelMeasure L r) := by
  apply MemLp.of_bound (measurable_vlaarMinusKernel L ζ r).aestronglyMeasurable
    (Real.exp (L * |ζ.im| / 2))
  filter_upwards [vlaarMinusKernel_ae_eq_reversed L ζ r] with z hz
  rw [hz]
  exact transferKernelD_norm_le hL ζ r _

def vlaarPlusKernelL2 {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    Lp ℂ 2 (transferKernelMeasure L r) :=
  (memLp_vlaarPlusKernel hL ζ r).toLp (vlaarPlusKernel L ζ r)

def vlaarMinusKernelL2 {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    Lp ℂ 2 (transferKernelMeasure L r) :=
  (memLp_vlaarMinusKernel hL ζ r).toLp (vlaarMinusKernel L ζ r)

/-- The genuine full selected-block source elementary operator. No output
symmetrization or Wick coefficient occurs in its definition. -/
def vlaarPlusBlockOperator {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    ProductL2 (transferIntervalMeasure L) (Fin r) →L[ℂ]
      ProductL2 (transferIntervalMeasure L) (Fin r) :=
  integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
    (vlaarPlusKernelL2 hL ζ r)

def vlaarMinusBlockOperator {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    ProductL2 (transferIntervalMeasure L) (Fin r) →L[ℂ]
      ProductL2 (transferIntervalMeasure L) (Fin r) :=
  integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
    (vlaarMinusKernelL2 hL ζ r)

/-- Joint L¹ is earned before Fubini or the literal replacement integral. -/
theorem vlaarPlusBlockOperator_integrable_and_apply {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (r : ℕ) (u : ProductL2 (transferIntervalMeasure L) (Fin r)) :
    Integrable (fun z => vlaarPlusKernel L ζ r z * u z.2) (transferKernelMeasure L r) ∧
    vlaarPlusBlockOperator hL ζ r u =ᵐ[transferCoordinateMeasure L r]
      fun x => ∫ y, vlaarPlusKernel L ζ r (x, y) * u y
        ∂transferCoordinateMeasure L r := by
  have hK := MemLp.coeFn_toLp (memLp_vlaarPlusKernel hL ζ r)
  have hprod : (fun z => vlaarPlusKernelL2 hL ζ r z * u z.2) =ᵐ[
      transferKernelMeasure L r] fun z => vlaarPlusKernel L ζ r z * u z.2 :=
    hK.mono fun z hz => congrArg (fun c : ℂ => c * u z.2) hz
  refine ⟨(integrable_kernelApplicationIntegrand _ _ _ u).congr hprod, ?_⟩
  filter_upwards [integralKernelOperator_coeFn (transferCoordinateMeasure L r)
    (transferCoordinateMeasure L r) (vlaarPlusKernelL2 hL ζ r) u,
    Measure.ae_ae_of_ae_prod hprod] with x hx hxy
  exact hx.trans (integral_congr_ae hxy)

theorem vlaarMinusBlockOperator_integrable_and_apply {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (r : ℕ) (u : ProductL2 (transferIntervalMeasure L) (Fin r)) :
    Integrable (fun z => vlaarMinusKernel L ζ r z * u z.2) (transferKernelMeasure L r) ∧
    vlaarMinusBlockOperator hL ζ r u =ᵐ[transferCoordinateMeasure L r]
      fun x => ∫ y, vlaarMinusKernel L ζ r (x, y) * u y
        ∂transferCoordinateMeasure L r := by
  have hK := MemLp.coeFn_toLp (memLp_vlaarMinusKernel hL ζ r)
  have hprod : (fun z => vlaarMinusKernelL2 hL ζ r z * u z.2) =ᵐ[
      transferKernelMeasure L r] fun z => vlaarMinusKernel L ζ r z * u z.2 :=
    hK.mono fun z hz => congrArg (fun c : ℂ => c * u z.2) hz
  refine ⟨(integrable_kernelApplicationIntegrand _ _ _ u).congr hprod, ?_⟩
  filter_upwards [integralKernelOperator_coeFn (transferCoordinateMeasure L r)
    (transferCoordinateMeasure L r) (vlaarMinusKernelL2 hL ζ r) u,
    Measure.ae_ae_of_ae_prod hprod] with x hx hxy
  exact hx.trans (integral_congr_ae hxy)

theorem norm_vlaarPlusBlockOperator_le {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    ‖vlaarPlusBlockOperator hL ζ r‖ ≤ ‖vlaarPlusKernelL2 hL ζ r‖ :=
  norm_integralKernelOperator_le _ _ _

theorem norm_vlaarMinusBlockOperator_le {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r : ℕ) :
    ‖vlaarMinusBlockOperator hL ζ r‖ ≤ ‖vlaarMinusKernelL2 hL ζ r‖ :=
  norm_integralKernelOperator_le _ _ _

end LiebLiniger.FixedPeriod.Quantum
