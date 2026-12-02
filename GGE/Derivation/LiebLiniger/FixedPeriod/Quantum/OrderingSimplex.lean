import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.WellFounded

/-!
Q1-002 concrete finite order chambers in the centered interval cube. The
partition is proved outside the actual null coordinate diagonals; all degree
indices are finite source indices, including n=0.
-/
noncomputable section
open MeasureTheory Set Function
open scoped BigOperators ENNReal

namespace LiebLiniger.FixedPeriod.Quantum

/-- The source centered open cube, before selecting a coordinate order. -/
def orderingCube (L : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ Ioo (-L / 2) (L / 2)}

/-- The source simplex α<x₀<⋯<x_(n-1)<β, also defined for n=0. -/
def orderingSimplex (L : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | x ∈ orderingCube L n ∧ StrictMono x}

/-- One of the n! actual coordinate-order chambers in the same cube. -/
def orderingChamber (L : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) : Set (Fin n → ℝ) :=
  {x | x ∈ orderingCube L n ∧ StrictMono (fun i => x (σ i))}

theorem measurableSet_orderingCube (L : ℝ) (n : ℕ) : MeasurableSet (orderingCube L n) := by
  unfold orderingCube
  apply measurableSet_setOfPred.mpr
  apply Measurable.forall
  intro i
  exact measurableSet_setOfPred.mp (measurableSet_Ioo.preimage (measurable_pi_apply i))

theorem measurableSet_orderingChamber (L : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (orderingChamber L n σ) := by
  change MeasurableSet {x : Fin n → ℝ | (∀ i, x i ∈ Ioo (-L / 2) (L / 2)) ∧
    ∀ i j, i < j → x (σ i) < x (σ j)}
  apply measurableSet_setOfPred.mpr
  refine Measurable.and (measurableSet_setOfPred.mp (measurableSet_orderingCube L n)) ?_
  apply Measurable.forall
  intro i
  apply Measurable.forall
  intro j
  exact measurable_const.imp (measurableSet_setOfPred.mp
    (measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))))

theorem measurableSet_orderingSimplex (L : ℝ) (n : ℕ) :
    MeasurableSet (orderingSimplex L n) :=
  measurableSet_orderingChamber L n (Equiv.refl _)

/-- Each actual diagonal xi=xj is a proper linear subspace, hence null. -/
theorem volume_coordinate_diagonal (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (volume : Measure (Fin n → ℝ)) {x | x i = x j} = 0 := by
  let D : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have hproper : D.ker ≠ ⊤ := by
    intro htop
    have hv : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ D.ker := by rw [htop]; exact Submodule.mem_top
    change (Pi.single i (1 : ℝ) : Fin n → ℝ) i -
      (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 0 at hv
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero, one_ne_zero] at hv
  have he : {x : Fin n → ℝ | x i = x j} = (D.ker : Set (Fin n → ℝ)) := by
    ext x
    change x i = x j ↔ x i - x j = 0
    exact sub_eq_zero.symm
  rw [he]
  exact Measure.addHaar_submodule volume D.ker hproper

theorem ae_injective_coordinates (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂volume, Function.Injective x := by
  have hpair (i j : Fin n) : ∀ᵐ x : Fin n → ℝ ∂volume, i ≠ j → x i ≠ x j := by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hne : ∀ᵐ x : Fin n → ℝ ∂volume, x i ≠ x j := by
        rw [ae_iff]
        simpa only [not_not] using volume_coordinate_diagonal n i j hij
      exact hne.mono fun _ hx _ => hx
  have hall := Filter.eventually_all.mpr fun i =>
    Filter.eventually_all.mpr fun j => hpair i j
  filter_upwards [hall] with x hx
  intro i j he
  by_contra hij
  exact hx i j hij he

/-- Sorting the finite image produces an actual coordinate permutation. -/
theorem exists_sorting_permutation (n : ℕ) (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (fun i => x (σ i)) := by
  classical
  let e : Fin n ≃ Set.range x := Equiv.ofInjective x hx
  letI : Fintype (Set.range x) := Fintype.ofEquiv (Fin n) e
  have hc : Fintype.card (Set.range x) = n :=
    (Fintype.card_congr e).symm.trans (Fintype.card_fin n)
  let o : Fin n ≃o Set.range x := monoEquivOfFin (Set.range x) hc
  let σ : Equiv.Perm (Fin n) := o.toEquiv.trans e.symm
  refine ⟨σ, ?_⟩
  have he (i : Fin n) : x (σ i) = (o i : ℝ) :=
    congrArg Subtype.val (e.apply_symm_apply (o i))
  intro i j hij
  change x (σ i) < x (σ j)
  rw [he, he]
  exact o.strictMono hij

theorem sorting_permutation_unique (n : ℕ) (x : Fin n → ℝ)
    (σ τ : Equiv.Perm (Fin n)) (hσ : StrictMono (fun i => x (σ i)))
    (hτ : StrictMono (fun i => x (τ i))) : σ = τ := by
  have hxin : Function.Injective x := by
    intro i j he
    have h := hσ.injective (show x (σ (σ.symm i)) = x (σ (σ.symm j)) by simpa using he)
    exact σ.symm.injective h
  have hr : Set.range (fun i => x (σ i)) = Set.range (fun i => x (τ i)) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨τ.symm (σ i), by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm (τ i), by simp⟩
  have he := (hσ.range_inj_of_wellFoundedLT hτ).mp hr
  apply Equiv.ext
  intro i
  exact hxin (congrFun he i)

theorem orderingChambers_pairwiseDisjoint (L : ℝ) (n : ℕ) :
    Pairwise (Disjoint on orderingChamber L n) := by
  intro σ τ hστ
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hστ (sorting_permutation_unique n x σ τ hx.2 hy.2)

/-- The finite union of order chambers fills the cube outside the null diagonals. -/
theorem orderingChambers_ae_eq_cube (L : ℝ) (n : ℕ) :
    (⋃ σ : Equiv.Perm (Fin n), orderingChamber L n σ) =ᵐ[volume] orderingCube L n := by
  filter_upwards [ae_injective_coordinates n] with x hx
  apply propext
  constructor
  · intro h
    rcases Set.mem_iUnion.mp h with ⟨σ, hσ⟩
    exact hσ.1
  · intro hc
    obtain ⟨σ, hσ⟩ := exists_sorting_permutation n x hx
    exact Set.mem_iUnion.mpr ⟨σ, hc, hσ⟩

/-- Each chamber is the literal coordinate-permutation preimage of the simplex. -/
theorem orderingChamber_eq_preimage (L : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    orderingChamber L n σ = coordinatePermutation σ ⁻¹' orderingSimplex L n := by
  ext x
  have hp : coordinatePermutation σ x = fun i => x (σ i) := by
    funext i
    exact coordinatePermutation_apply σ x i
  change (x ∈ orderingCube L n ∧ StrictMono (fun i => x (σ i))) ↔
    (coordinatePermutation σ x ∈ orderingCube L n ∧ StrictMono (coordinatePermutation σ x))
  rw [hp]
  constructor
  · intro hx
    exact ⟨fun i => hx.1 (σ i), hx.2⟩
  · intro hx
    constructor
    · intro i
      simpa only [Equiv.apply_symm_apply] using hx.1 (σ.symm i)
    · exact hx.2

theorem volume_orderingChamber (L : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (volume : Measure (Fin n → ℝ)) (orderingChamber L n σ) = volume (orderingSimplex L n) := by
  rw [orderingChamber_eq_preimage]
  exact (coordinatePermutation_measurePreserving (volume : Measure ℝ) σ).measure_preimage
    (measurableSet_orderingSimplex L n).nullMeasurableSet

theorem volume_orderingCube (L : ℝ) (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) (orderingCube L n) = ENNReal.ofReal L ^ n := by
  have he : orderingCube L n = Set.pi univ (fun _ : Fin n => Ioo (-L / 2) (L / 2)) := by
    ext x
    constructor
    · intro hx i _
      exact hx i
    · intro hx i
      exact hx i (mem_univ i)
  rw [he, Real.volume_pi_Ioo]
  simp only [show L / 2 - (-L / 2) = L by ring, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Finite additivity on the proved disjoint chamber partition supplies n!. -/
theorem orderingSimplex_measure_mul_factorial (L : ℝ) (n : ℕ) :
    (n.factorial : ℝ≥0∞) * (volume : Measure (Fin n → ℝ)) (orderingSimplex L n) =
      volume (orderingCube L n) := by
  classical
  symm
  calc
    volume (orderingCube L n) =
        volume (⋃ σ : Equiv.Perm (Fin n), orderingChamber L n σ) :=
      (measure_congr (orderingChambers_ae_eq_cube L n)).symm
    _ = ∑' σ : Equiv.Perm (Fin n), volume (orderingChamber L n σ) :=
      measure_iUnion (orderingChambers_pairwiseDisjoint L n) (measurableSet_orderingChamber L n)
    _ = ∑' _σ : Equiv.Perm (Fin n), volume (orderingSimplex L n) :=
      tsum_congr (volume_orderingChamber L n)
    _ = _ := by
      rw [tsum_fintype]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_perm,
        Fintype.card_fin]

/-- The source simplex-volume formula in every finite degree, including zero. -/
theorem orderingSimplex_volume {L : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) (orderingSimplex L n) =
      ENNReal.ofReal (L ^ n / (n.factorial : ℝ)) := by
  have hfact : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hfact0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [ENNReal.ofReal_div_of_pos hfact, ENNReal.ofReal_pow hL, ENNReal.ofReal_natCast]
  apply (ENNReal.eq_div_iff hfact0 (by simp)).mpr
  exact (orderingSimplex_measure_mul_factorial L n).trans (volume_orderingCube L n)

/-- The two original coordinate blocks are assigned their source parity:
x_i has position 2i+1 and y_i has position 2i. -/
def orderingBlockSlotEquiv (r : ℕ) : (Fin r ⊕ Fin r) ≃ (Fin r × Fin 2) where
  toFun := Sum.elim (fun i => (i, 1)) (fun i => (i, 0))
  invFun z := if z.2 = 0 then Sum.inr z.1 else Sum.inl z.1
  left_inv z := by cases z <;> simp
  right_inv z := by rcases z with ⟨i, j⟩; fin_cases j <;> rfl

def orderingInterlaceIndex (r : ℕ) : (Fin r ⊕ Fin r) ≃ Fin (2 * r) :=
  (orderingBlockSlotEquiv r).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2)))

theorem orderingInterlaceIndex_inl_val (r : ℕ) (i : Fin r) :
    ((orderingInterlaceIndex r) (Sum.inl i)).val = 2 * i.val + 1 := by
  change 1 + 2 * i.val = 2 * i.val + 1
  omega

theorem orderingInterlaceIndex_inr_val (r : ℕ) (i : Fin r) :
    ((orderingInterlaceIndex r) (Sum.inr i)).val = 2 * i.val := by
  change 0 + 2 * i.val = 2 * i.val
  omega

/-- Literal concatenation followed by the permutation that interlaces y,x. -/
def transferInterleaveA (r : ℕ) :
    ((Fin r → ℝ) × (Fin r → ℝ)) ≃ᵐ (Fin (2 * r) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * r) => ℝ) (orderingInterlaceIndex r))

theorem transferInterleaveA_inl (r : ℕ) (z : (Fin r → ℝ) × (Fin r → ℝ)) (i : Fin r) :
    transferInterleaveA r z ((orderingInterlaceIndex r) (Sum.inl i)) = z.1 i := by
  change Equiv.piCongrLeft (fun _ : Fin (2 * r) => ℝ) (orderingInterlaceIndex r)
    ((Equiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => ℝ)).symm z)
      ((orderingInterlaceIndex r) (Sum.inl i)) = z.1 i
  exact Equiv.piCongrLeft_sumInl (fun _ : Fin (2 * r) => ℝ) (orderingInterlaceIndex r) z.1 z.2 i

theorem transferInterleaveA_inr (r : ℕ) (z : (Fin r → ℝ) × (Fin r → ℝ)) (i : Fin r) :
    transferInterleaveA r z ((orderingInterlaceIndex r) (Sum.inr i)) = z.2 i := by
  change Equiv.piCongrLeft (fun _ : Fin (2 * r) => ℝ) (orderingInterlaceIndex r)
    ((Equiv.sumPiEquivProdPi (fun _ : Fin r ⊕ Fin r => ℝ)).symm z)
      ((orderingInterlaceIndex r) (Sum.inr i)) = z.2 i
  exact Equiv.piCongrLeft_sumInr (fun _ : Fin (2 * r) => ℝ) (orderingInterlaceIndex r) z.1 z.2 i

theorem transferInterleaveA_measurePreserving (L : ℝ) (r : ℕ) :
    MeasurePreserving (transferInterleaveA r) (transferKernelMeasure L r)
      (transferCoordinateMeasure L (2 * r)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (2 * r) => transferIntervalMeasure L)
    (orderingInterlaceIndex r)).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Fin r => transferIntervalMeasure L))

/-- The actual A ordering region is exactly the interleaving preimage of the
source simplex, without changing its endpoints or coordinate order. -/
theorem transferOrderingA_eq_preimage_simplex (L : ℝ) (r : ℕ) :
    transferOrderingA L r = (transferInterleaveA r) ⁻¹' orderingSimplex L (2 * r) := by
  ext z
  constructor
  · intro hz
    constructor
    · intro k
      obtain ⟨a, rfl⟩ := (orderingInterlaceIndex r).surjective k
      cases a with
      | inl i =>
        rw [transferInterleaveA_inl]
        exact ⟨(hz.1 i).1.trans (hz.1 i).2.1, (hz.1 i).2.2⟩
      | inr i =>
        rw [transferInterleaveA_inr]
        exact ⟨(hz.1 i).1, (hz.1 i).2.1.trans (hz.1 i).2.2⟩
    · intro a b hab
      obtain ⟨ia, rfl⟩ := (orderingInterlaceIndex r).surjective a
      obtain ⟨ib, rfl⟩ := (orderingInterlaceIndex r).surjective b
      change ((orderingInterlaceIndex r) ia).val < ((orderingInterlaceIndex r) ib).val at hab
      cases ia with
      | inl i =>
        cases ib with
        | inl j =>
          rw [orderingInterlaceIndex_inl_val, orderingInterlaceIndex_inl_val] at hab
          have hij : i < j := by change i.val < j.val; omega
          simpa only [transferInterleaveA_inl] using (hz.2 i j hij).trans (hz.1 j).2.1
        | inr j =>
          rw [orderingInterlaceIndex_inl_val, orderingInterlaceIndex_inr_val] at hab
          have hij : i < j := by change i.val < j.val; omega
          simpa only [transferInterleaveA_inl, transferInterleaveA_inr] using hz.2 i j hij
      | inr i =>
        cases ib with
        | inl j =>
          rw [orderingInterlaceIndex_inr_val, orderingInterlaceIndex_inl_val] at hab
          have hij : i ≤ j := by change i.val ≤ j.val; omega
          rcases eq_or_lt_of_le hij with he | hlt
          · subst j
            simpa only [transferInterleaveA_inl, transferInterleaveA_inr] using (hz.1 i).2.1
          · simpa only [transferInterleaveA_inl, transferInterleaveA_inr] using
              ((hz.1 i).2.1.trans (hz.2 i j hlt)).trans (hz.1 j).2.1
        | inr j =>
          rw [orderingInterlaceIndex_inr_val, orderingInterlaceIndex_inr_val] at hab
          have hij : i < j := by change i.val < j.val; omega
          simpa only [transferInterleaveA_inr] using (hz.1 i).2.1.trans (hz.2 i j hij)
  · intro hz
    constructor
    · intro i
      have hy := hz.1 ((orderingInterlaceIndex r) (Sum.inr i))
      have hx := hz.1 ((orderingInterlaceIndex r) (Sum.inl i))
      rw [transferInterleaveA_inr] at hy
      rw [transferInterleaveA_inl] at hx
      have hi : (orderingInterlaceIndex r) (Sum.inr i) < (orderingInterlaceIndex r) (Sum.inl i) := by
        change ((orderingInterlaceIndex r) (Sum.inr i)).val <
          ((orderingInterlaceIndex r) (Sum.inl i)).val
        rw [orderingInterlaceIndex_inr_val, orderingInterlaceIndex_inl_val]
        omega
      have hxy := hz.2 hi
      rw [transferInterleaveA_inr, transferInterleaveA_inl] at hxy
      exact ⟨hy.1, hxy, hx.2⟩
    · intro i j hij
      have hi : (orderingInterlaceIndex r) (Sum.inl i) < (orderingInterlaceIndex r) (Sum.inr j) := by
        change ((orderingInterlaceIndex r) (Sum.inl i)).val <
          ((orderingInterlaceIndex r) (Sum.inr j)).val
        rw [orderingInterlaceIndex_inl_val, orderingInterlaceIndex_inr_val]
        have hv : i.val < j.val := hij
        omega
      simpa only [transferInterleaveA_inl, transferInterleaveA_inr] using hz.2 hi

/-- The D chamber is the actual x/y swap followed by the same permutation. -/
theorem transferOrderingD_eq_preimage_simplex (L : ℝ) (r : ℕ) :
    transferOrderingD L r =
      (fun z => transferInterleaveA r (Prod.swap z)) ⁻¹' orderingSimplex L (2 * r) := by
  change Prod.swap ⁻¹' transferOrderingA L r = _
  rw [transferOrderingA_eq_preimage_simplex]
  rfl

theorem transferCoordinateMeasure_eq_restrict_closedCube (L : ℝ) (n : ℕ) :
    transferCoordinateMeasure L n = (volume : Measure (Fin n → ℝ)).restrict
      (Set.pi univ (fun _ : Fin n => Icc (-L / 2) (L / 2))) := by
  change (Measure.pi fun _ : Fin n => volume.restrict (Icc (-L / 2) (L / 2))) =
    (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict _
  exact (Measure.restrict_pi_pi (μ := fun _ : Fin n => (volume : Measure ℝ))
    (fun _ => Icc (-L / 2) (L / 2))).symm

theorem transferCoordinateMeasure_simplex (L : ℝ) (n : ℕ) :
    transferCoordinateMeasure L n (orderingSimplex L n) =
      (volume : Measure (Fin n → ℝ)) (orderingSimplex L n) := by
  rw [transferCoordinateMeasure_eq_restrict_closedCube,
    Measure.restrict_apply (measurableSet_orderingSimplex L n)]
  congr 1
  apply Set.inter_eq_left.mpr
  intro x hx i _
  exact ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩

theorem transferOrderingA_volume {L : ℝ} (hL : 0 ≤ L) (r : ℕ) :
    transferKernelMeasure L r (transferOrderingA L r) =
      ENNReal.ofReal (L ^ (2 * r) / ((2 * r).factorial : ℝ)) := by
  rw [transferOrderingA_eq_preimage_simplex,
    (transferInterleaveA_measurePreserving L r).measure_preimage
      (measurableSet_orderingSimplex L (2 * r)).nullMeasurableSet,
    transferCoordinateMeasure_simplex]
  exact orderingSimplex_volume hL (2 * r)

theorem transferOrderingD_volume {L : ℝ} (hL : 0 ≤ L) (r : ℕ) :
    transferKernelMeasure L r (transferOrderingD L r) =
      ENNReal.ofReal (L ^ (2 * r) / ((2 * r).factorial : ℝ)) := by
  change ((transferCoordinateMeasure L r).prod (transferCoordinateMeasure L r))
    (Prod.swap ⁻¹' transferOrderingA L r) = _
  rw [(Measure.measurePreserving_swap (μ := transferCoordinateMeasure L r)
    (ν := transferCoordinateMeasure L r)).measure_preimage
      (measurableSet_transferOrderingA L r).nullMeasurableSet]
  exact transferOrderingA_volume hL r

end LiebLiniger.FixedPeriod.Quantum
