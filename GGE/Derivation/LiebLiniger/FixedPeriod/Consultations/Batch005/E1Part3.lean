/-
Batch005 E1, Part 3 of 5 (support-only, not rooted, no node credit). Status: all ten heads PROVED (322, 323, 325, 332, 333, 334, 344, 345, 347, 348); no unproved head remains in this part.
Pieces: B4-0012-322, B4-0012-323, B4-0012-344, B4-0012-345, B4-0012-347, B4-0012-348, B4-0012-325, B4-0012-332, B4-0012-333, B4-0012-334.
`E1Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E1P3_*` and lie between `-- AUX-BEGIN` / `-- AUX-END` lines.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNRestrictForm
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNBridgeCarrier
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiSector
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiNorm
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part1
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part2

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal
open MeasureTheory
open LiebLiniger.FixedPeriod.EXT
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0012-322
-- NEW: increasing open simplex; no factorial in its measure.
def LLFPB4_B5_simplex (α β : ℝ) (N : ℕ) : Set (Fin N → ℝ) :=
  {x | StrictMono x ∧ ∀ j, α < x j ∧ x j < β}
-- NEW: insert t into position p and retain the order of every other slot.
def LLFPB4_B5_insert {n : ℕ} (p : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) : Fin (n + 1) → ℝ :=
  fun j => if h : j.val < p.val then y ⟨j.val, by omega⟩
    else if h' : j.val = p.val then t else y ⟨j.val - 1, by omega⟩
def LLFPB4_B5_sliceLo {n : ℕ} (α : ℝ) (p : Fin (n + 1)) (y : Fin n → ℝ) : ℝ :=
  if h : p.val = 0 then α else y ⟨p.val - 1, by omega⟩
def LLFPB4_B5_sliceHi {n : ℕ} (β : ℝ) (p : Fin (n + 1)) (y : Fin n → ℝ) : ℝ :=
  if h : p.val = n then β else y ⟨p.val, by omega⟩
-- AUX-BEGIN LLFPB4_B5_simplex_fubini_slice
theorem LLFPB5_aux_E1P3_insert_self {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    LLFPB4_B5_insert p y t p = t := by
  simp [LLFPB4_B5_insert]

theorem LLFPB5_aux_E1P3_insert_update {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    LLFPB4_B5_insert p y t = Function.update (LLFPB4_B5_insert p y 0) p t := by
  funext j
  by_cases hj : j = p
  · subst hj
    rw [Function.update_self, LLFPB5_aux_E1P3_insert_self]
  · rw [Function.update_of_ne hj]
    have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
    simp [LLFPB4_B5_insert, hv]

theorem LLFPB5_aux_E1P3_insert_mem {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ)
    (j : Fin (n + 1)) (hj : j ≠ p) : ∃ i, LLFPB4_B5_insert p y t j = y i := by
  have hv : j.val ≠ p.val := fun h => hj (Fin.ext h)
  by_cases h : j.val < p.val
  · exact ⟨⟨j.val, by omega⟩, by simp [LLFPB4_B5_insert, h]⟩
  · exact ⟨⟨j.val - 1, by omega⟩, by simp [LLFPB4_B5_insert, h, hv]⟩

theorem LLFPB5_aux_E1P3_insert_inj {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ)
    (hy : Function.Injective y) (i j : Fin (n + 1)) (hi : i ≠ p) (hj : j ≠ p)
    (h : LLFPB4_B5_insert p y t i = LLFPB4_B5_insert p y t j) : i = j := by
  have hiv : i.val ≠ p.val := fun h => hi (Fin.ext h)
  have hjv : j.val ≠ p.val := fun h => hj (Fin.ext h)
  apply Fin.ext
  by_cases h1 : i.val < p.val <;> by_cases h2 : j.val < p.val
  · simp only [LLFPB4_B5_insert, h1, h2, dif_pos] at h
    have := congrArg Fin.val (hy h)
    simpa using this
  · simp only [LLFPB4_B5_insert, h1, h2, dif_pos, dif_neg, hjv, not_false_eq_true] at h
    have := congrArg Fin.val (hy h)
    simp at this
    omega
  · simp only [LLFPB4_B5_insert, h1, h2, dif_pos, dif_neg, hiv, not_false_eq_true] at h
    have := congrArg Fin.val (hy h)
    simp at this
    omega
  · simp only [LLFPB4_B5_insert, h1, h2, dif_neg, hiv, hjv, not_false_eq_true] at h
    have := congrArg Fin.val (hy h)
    simp at this
    omega
theorem LLFPB5_aux_E1P3_simplex_meas (α β : ℝ) (N : ℕ) :
    MeasurableSet (LLFPB4_B5_simplex α β N) := by
  have h1 : {x : Fin N → ℝ | StrictMono x} =
      ⋂ a, ⋂ b, ⋂ (_ : a < b), {x | x a < x b} := by
    ext x; simp [StrictMono]
  have h2 : {x : Fin N → ℝ | ∀ j, α < x j ∧ x j < β} =
      ⋂ j, ({x | α < x j} ∩ {x | x j < β}) := by
    ext x; simp
  have hm1 : MeasurableSet {x : Fin N → ℝ | StrictMono x} := by
    rw [h1]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  have hm2 : MeasurableSet {x : Fin N → ℝ | ∀ j, α < x j ∧ x j < β} := by
    rw [h2]
    exact MeasurableSet.iInter fun j => (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_lt (measurable_pi_apply j) measurable_const)
  exact hm1.inter hm2

theorem LLFPB5_aux_E1P3_ins_lt {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ)
    (j : Fin (n + 1)) (i : Fin n) (hj : j.val < p.val) (hi : i.val = j.val) :
    LLFPB4_B5_insert p y t j = y i := by
  simp only [LLFPB4_B5_insert, hj, dite_true]
  congr 1; exact Fin.ext hi.symm

theorem LLFPB5_aux_E1P3_ins_gt {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ)
    (j : Fin (n + 1)) (i : Fin n) (hj : p.val < j.val) (hi : i.val + 1 = j.val) :
    LLFPB4_B5_insert p y t j = y i := by
  have h1 : ¬ j.val < p.val := by omega
  have h2 : ¬ j.val = p.val := by omega
  simp only [LLFPB4_B5_insert, h1, h2, dite_false]
  congr 1; apply Fin.ext; simp; omega

theorem LLFPB5_aux_E1P3_insert_eq {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    LLFPB4_B5_insert p y t = Fin.insertNth p t y := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove p j with rfl | ⟨i, rfl⟩
  · rw [Fin.insertNth_apply_same, LLFPB5_aux_E1P3_insert_self]
  · rw [Fin.insertNth_apply_succAbove]
    by_cases h : i.castSucc < p
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      exact LLFPB5_aux_E1P3_ins_lt p y t _ i (by simpa [Fin.lt_def] using h) rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)]
      refine LLFPB5_aux_E1P3_ins_gt p y t _ i ?_ rfl
      have := not_lt.1 h
      simp [Fin.le_def] at this ⊢
      omega

theorem LLFPB5_aux_E1P3_lo_ge {n : ℕ} (α β : ℝ) (p : Fin (n + 1)) (y : Fin n → ℝ)
    (hy : y ∈ LLFPB4_B5_simplex α β n) : α ≤ LLFPB4_B5_sliceLo α p y := by
  unfold LLFPB4_B5_sliceLo
  split_ifs with h
  · exact le_rfl
  · exact (hy.2 _).1.le

theorem LLFPB5_aux_E1P3_hi_le {n : ℕ} (α β : ℝ) (p : Fin (n + 1)) (y : Fin n → ℝ)
    (hy : y ∈ LLFPB4_B5_simplex α β n) : LLFPB4_B5_sliceHi β p y ≤ β := by
  unfold LLFPB4_B5_sliceHi
  split_ifs with h
  · exact le_rfl
  · exact (hy.2 _).2.le

theorem LLFPB5_aux_E1P3_insert_mem_simplex {n : ℕ} (α β : ℝ) (p : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    LLFPB4_B5_insert p y t ∈ LLFPB4_B5_simplex α β (n + 1) ↔
      y ∈ LLFPB4_B5_simplex α β n ∧
        LLFPB4_B5_sliceLo α p y < t ∧ t < LLFPB4_B5_sliceHi β p y := by
  constructor
  · rintro ⟨hmono, hb⟩
    have hs : ∀ i, y i = LLFPB4_B5_insert p y t (p.succAbove i) := by
      intro i
      rw [LLFPB5_aux_E1P3_insert_eq, Fin.insertNth_apply_succAbove]
    refine ⟨⟨?_, fun i => ?_⟩, ?_, ?_⟩
    · intro i j hij
      rw [hs i, hs j]
      exact hmono ((Fin.strictMono_succAbove p) hij)
    · rw [hs i]; exact hb _
    · unfold LLFPB4_B5_sliceLo
      split_ifs with h
      · have := (hb p).1
        rwa [LLFPB5_aux_E1P3_insert_self] at this
      · have := hmono (show (⟨p.val - 1, by omega⟩ : Fin (n + 1)) < p from by
          show p.val - 1 < p.val; omega)
        rw [LLFPB5_aux_E1P3_insert_self] at this
        rwa [LLFPB5_aux_E1P3_ins_lt p y t ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩
          (show p.val - 1 < p.val by omega) rfl] at this
    · unfold LLFPB4_B5_sliceHi
      split_ifs with h
      · have := (hb p).2
        rwa [LLFPB5_aux_E1P3_insert_self] at this
      · have := hmono (show p < (⟨p.val + 1, by omega⟩ : Fin (n + 1)) from by
          show p.val < p.val + 1; omega)
        rw [LLFPB5_aux_E1P3_insert_self] at this
        rwa [LLFPB5_aux_E1P3_ins_gt p y t ⟨p.val + 1, by omega⟩ ⟨p.val, by omega⟩
          (by simp) rfl] at this
  · rintro ⟨hy, hlo, hhi⟩
    have hlo' := LLFPB5_aux_E1P3_lo_ge α β p y hy
    have hhi' := LLFPB5_aux_E1P3_hi_le α β p y hy
    have hm := hy.1
    have hbd := hy.2
    refine ⟨?_, fun j => ?_⟩
    · intro i j hij
      have hij' : i.val < j.val := hij
      by_cases hi1 : i.val < p.val <;> by_cases hj1 : j.val < p.val
      · rw [LLFPB5_aux_E1P3_ins_lt p y t i ⟨i.val, by omega⟩ hi1 rfl,
          LLFPB5_aux_E1P3_ins_lt p y t j ⟨j.val, by omega⟩ hj1 rfl]
        exact hm (show (⟨i.val, _⟩ : Fin n) < ⟨j.val, _⟩ from hij')
      · by_cases hj2 : j.val = p.val
        · have hjp : j = p := Fin.ext hj2
          have hjt : LLFPB4_B5_insert p y t j = t := by
            rw [hjp, LLFPB5_aux_E1P3_insert_self]
          rw [LLFPB5_aux_E1P3_ins_lt p y t i ⟨i.val, by omega⟩ hi1 rfl, hjt]
          have hp0 : ¬ p.val = 0 := by omega
          have h1 : y ⟨i.val, by omega⟩ ≤ y ⟨p.val - 1, by omega⟩ :=
            hm.monotone (show (⟨i.val, _⟩ : Fin n) ≤ ⟨p.val - 1, _⟩ from Fin.mk_le_mk.2 (by omega))
          have h2 := hlo
          unfold LLFPB4_B5_sliceLo at h2
          rw [dif_neg hp0] at h2
          linarith
        · have hjp : p.val < j.val := by omega
          rw [LLFPB5_aux_E1P3_ins_lt p y t i ⟨i.val, by omega⟩ hi1 rfl,
            LLFPB5_aux_E1P3_ins_gt p y t j ⟨j.val - 1, by omega⟩ hjp (by simp; omega)]
          exact hm (show (⟨i.val, _⟩ : Fin n) < ⟨j.val - 1, _⟩ from Fin.mk_lt_mk.2 (by omega))
      · omega
      · by_cases hi2 : i.val = p.val
        · have hip : i = p := Fin.ext hi2
          have hjp : p.val < j.val := by omega
          rw [hip, LLFPB5_aux_E1P3_insert_self,
            LLFPB5_aux_E1P3_ins_gt p y t j ⟨j.val - 1, by omega⟩ hjp (by simp; omega)]
          have hpn : ¬ p.val = n := by omega
          have h1 : y ⟨p.val, by omega⟩ ≤ y ⟨j.val - 1, by omega⟩ :=
            hm.monotone (show (⟨p.val, _⟩ : Fin n) ≤ ⟨j.val - 1, _⟩ from Fin.mk_le_mk.2 (by omega))
          have h2 := hhi
          unfold LLFPB4_B5_sliceHi at h2
          rw [dif_neg hpn] at h2
          linarith
        · have hip : p.val < i.val := by omega
          have hjp : p.val < j.val := by omega
          rw [LLFPB5_aux_E1P3_ins_gt p y t i ⟨i.val - 1, by omega⟩ hip (by simp; omega),
            LLFPB5_aux_E1P3_ins_gt p y t j ⟨j.val - 1, by omega⟩ hjp (by simp; omega)]
          exact hm (show (⟨i.val - 1, _⟩ : Fin n) < ⟨j.val - 1, _⟩ from Fin.mk_lt_mk.2 (by omega))
    · by_cases hj1 : j.val < p.val
      · rw [LLFPB5_aux_E1P3_ins_lt p y t j ⟨j.val, by omega⟩ hj1 rfl]
        exact hbd _
      · by_cases hj2 : j.val = p.val
        · have hjp : j = p := Fin.ext hj2
          rw [hjp, LLFPB5_aux_E1P3_insert_self]
          constructor <;> linarith
        · have hjp : p.val < j.val := by omega
          rw [LLFPB5_aux_E1P3_ins_gt p y t j ⟨j.val - 1, by omega⟩ hjp (by simp; omega)]
          exact hbd _

theorem LLFPB5_aux_E1P3_simplex_subset_Icc (α β : ℝ) (N : ℕ) :
    LLFPB4_B5_simplex α β N ⊆ Set.Icc (fun _ : Fin N => α) (fun _ => β) := by
  intro x hx
  exact ⟨fun j => (hx.2 j).1.le, fun j => (hx.2 j).2.le⟩

theorem LLFPB5_aux_E1P3_integrableOn_simplex {N : ℕ} (α β : ℝ) (f : (Fin N → ℝ) → ℂ)
    (hf : Continuous f) :
    IntegrableOn f (LLFPB4_B5_simplex α β N) (Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  have h : IntegrableOn f (Set.Icc (fun _ : Fin N => α) (fun _ => β))
      (volume : Measure (Fin N → ℝ)) := hf.integrableOn_Icc
  exact h.mono_set (LLFPB5_aux_E1P3_simplex_subset_Icc α β N)

theorem LLFPB5_aux_E1P3_fubini {n : ℕ} (α β : ℝ) (p : Fin (n + 1))
    (f : (Fin (n + 1) → ℝ) → ℂ) (hf : Continuous f) :
    (∫ x in LLFPB4_B5_simplex α β (n + 1), f x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ∫ y in LLFPB4_B5_simplex α β n,
      (∫ t in Set.Ioo (LLFPB4_B5_sliceLo α p y) (LLFPB4_B5_sliceHi β p y),
        f (LLFPB4_B5_insert p y t))
      ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  set S := LLFPB4_B5_simplex α β (n + 1) with hS
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p with he
  have hmp : MeasureTheory.MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) p
  have hsymm : ∀ q : ℝ × (Fin n → ℝ), e.symm q = LLFPB4_B5_insert p q.2 q.1 := by
    intro q
    rw [he, MeasurableEquiv.piFinSuccAbove_symm_apply, LLFPB5_aux_E1P3_insert_eq]
    rfl
  have hSm : MeasurableSet S := LLFPB5_aux_E1P3_simplex_meas α β (n + 1)
  rw [← integral_indicator hSm]
  have hFint : Integrable (S.indicator f) (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) :=
    (LLFPB5_aux_E1P3_integrableOn_simplex α β f hf).integrable_indicator hSm
  have h1 : (∫ x, S.indicator f x ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
      ∫ q, S.indicator f (e.symm q) ∂((volume : Measure ℝ).prod
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) := by
    rw [← hmp.integral_comp' (fun q => S.indicator f (e.symm q))]
    simp
  have hint : Integrable (fun q => S.indicator f (e.symm q)) ((volume : Measure ℝ).prod
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have hc : (fun q => S.indicator f (e.symm q)) ∘ e = S.indicator f := by
      funext x; simp
    rw [hc]; exact hFint
  rw [h1, integral_prod_symm _ hint]
  have hS'm : MeasurableSet (LLFPB4_B5_simplex α β n) := LLFPB5_aux_E1P3_simplex_meas α β n
  rw [← integral_indicator hS'm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ LLFPB4_B5_simplex α β n
  · rw [Set.indicator_of_mem hy, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show S.indicator f (e.symm (t, y)) = _
    rw [hsymm]
    simp only [Set.indicator, Set.mem_Ioo]
    by_cases ht : LLFPB4_B5_sliceLo α p y < t ∧ t < LLFPB4_B5_sliceHi β p y
    · rw [if_pos ht, if_pos ((LLFPB5_aux_E1P3_insert_mem_simplex α β p y t).2 ⟨hy, ht⟩)]
    · rw [if_neg ht, if_neg (fun h => ht ((LLFPB5_aux_E1P3_insert_mem_simplex α β p y t).1 h).2)]
  · rw [Set.indicator_of_notMem hy]
    have : ∀ t : ℝ, S.indicator f (e.symm (t, y)) = 0 := by
      intro t
      rw [hsymm]
      refine Set.indicator_of_notMem (fun h => hy ?_) _
      exact ((LLFPB5_aux_E1P3_insert_mem_simplex α β p y t).1 h).1
    simp [this]

-- AUX-END LLFPB4_B5_simplex_fubini_slice
theorem LLFPB4_B5_simplex_fubini_slice
    (n : ℕ) (α β : ℝ) (hαβ : α < β) (p : Fin (n + 1))
    (f : (Fin (n + 1) → ℝ) → ℂ) (hf : Continuous f) :
    (∫ x in LLFPB4_B5_simplex α β (n + 1), f x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ∫ y in LLFPB4_B5_simplex α β n,
      (∫ t in Set.Ioo (LLFPB4_B5_sliceLo α p y) (LLFPB4_B5_sliceHi β p y),
        f (LLFPB4_B5_insert p y t))
      ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  exact LLFPB5_aux_E1P3_fubini α β p f hf

-- B4-0012-323
-- AUX-BEGIN LLFPB4_B5_simplex_coordinate_ftc
theorem LLFPB5_aux_E1P3_lo_lt_hi {n : ℕ} (α β : ℝ) (hαβ : α < β) (p : Fin (n + 1))
    (y : Fin n → ℝ) (hy : y ∈ LLFPB4_B5_simplex α β n) :
    LLFPB4_B5_sliceLo α p y < LLFPB4_B5_sliceHi β p y := by
  unfold LLFPB4_B5_sliceLo LLFPB4_B5_sliceHi
  by_cases h0 : p.val = 0 <;> by_cases hn : p.val = n
  · rw [dif_pos h0, dif_pos hn]; exact hαβ
  · rw [dif_pos h0, dif_neg hn]; exact (hy.2 _).1
  · rw [dif_neg h0, dif_pos hn]; exact (hy.2 _).2
  · rw [dif_neg h0, dif_neg hn]
    exact hy.1 (show (⟨p.val - 1, by omega⟩ : Fin n) < ⟨p.val, by omega⟩ from Fin.mk_lt_mk.2 (by omega))

theorem LLFPB5_aux_E1P3_insert_hasDerivAt {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => LLFPB4_B5_insert p y s) (Pi.single p (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = p
  · subst hj
    simp only [LLFPB5_aux_E1P3_insert_self, Pi.single_eq_same]
    exact hasDerivAt_id t
  · have : ∀ s : ℝ, LLFPB4_B5_insert p y s j = LLFPB4_B5_insert p y 0 j := by
      intro s
      rw [LLFPB5_aux_E1P3_insert_update p y s, Function.update_of_ne hj,
        LLFPB5_aux_E1P3_insert_update p y 0, Function.update_of_ne hj]
    simp only [this, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t _

theorem LLFPB5_aux_E1P3_update_hasDerivAt {N : ℕ} (x : Fin N → ℝ) (p : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x p s) (Pi.single p (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = p
  · subst hj
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id t
  · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t _

theorem LLFPB5_aux_E1P3_insert_update_same {n : ℕ} (p : Fin (n + 1)) (y : Fin n → ℝ) (t s : ℝ) :
    Function.update (LLFPB4_B5_insert p y t) p s = LLFPB4_B5_insert p y s := by
  rw [LLFPB5_aux_E1P3_insert_update p y s, LLFPB5_aux_E1P3_insert_update p y t,
    Function.update_idem]

theorem LLFPB5_aux_E1P3_ftc_line {n : ℕ} (α β : ℝ) (hαβ : α < β) (p : Fin (n + 1))
    (g d : (Fin (n + 1) → ℝ) → ℂ) (hd : Continuous d)
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ => g (Function.update x p t)) (d x) (x p)) :
    (∫ x in LLFPB4_B5_simplex α β (n + 1), d x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ∫ y in LLFPB4_B5_simplex α β n,
      (g (LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y)) -
       g (LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y)))
      ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  rw [LLFPB5_aux_E1P3_fubini α β p d hd]
  refine setIntegral_congr_fun (LLFPB5_aux_E1P3_simplex_meas α β n) (fun y hy => ?_)
  have hlt := LLFPB5_aux_E1P3_lo_lt_hi α β hαβ p y hy
  have hder : ∀ t, HasDerivAt (fun s : ℝ => g (LLFPB4_B5_insert p y s))
      (d (LLFPB4_B5_insert p y t)) t := by
    intro t
    have h1 := hderiv (LLFPB4_B5_insert p y t)
    simp only [LLFPB5_aux_E1P3_insert_update_same, LLFPB5_aux_E1P3_insert_self] at h1
    exact h1
  have hcont : Continuous (fun t : ℝ => LLFPB4_B5_insert p y t) :=
    continuous_iff_continuousAt.2 fun t => (LLFPB5_aux_E1P3_insert_hasDerivAt p y t).continuousAt
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      ((hd.comp hcont).intervalIntegrable _ _)]

-- AUX-END LLFPB4_B5_simplex_coordinate_ftc
theorem LLFPB4_B5_simplex_coordinate_ftc
    (n : ℕ) (α β : ℝ) (hαβ : α < β) (p : Fin (n + 1))
    (g : (Fin (n + 1) → ℝ) → ℂ)
    (Dg : (Fin (n + 1) → ℝ) → ((Fin (n + 1) → ℝ) →L[ℝ] ℂ))
    (hg : Continuous g) (hDg : Continuous Dg)
    (hderiv : ∀ x, HasFDerivAt g (Dg x) x) :
    (∫ x in LLFPB4_B5_simplex α β (n + 1), Dg x (Pi.single p 1)
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ∫ y in LLFPB4_B5_simplex α β n,
      (g (LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y)) -
       g (LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y)))
      ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  refine LLFPB5_aux_E1P3_ftc_line α β hαβ p g _ (hDg.clm_apply continuous_const) (fun x => ?_)
  have hD : HasFDerivAt g (Dg x) ((fun s : ℝ => Function.update x p s) (x p)) := by
    simpa using hderiv x
  exact hD.comp_hasDerivAt (x p) (LLFPB5_aux_E1P3_update_hasDerivAt x p (x p))

-- B4-0012-344
-- NEW: physical ordering cell associated with σ, using the same increasing simplex.
def LLFPB4_B5_chamberCell {N : ℕ} (L : ℝ)
    (σ : Equiv.Perm (Fin N)) : Set (Fin N → ℝ) :=
  {x | x ∘ σ ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N}
-- AUX-BEGIN LLFPB4_B5_chamber_partition
theorem LLFPB5_aux_E1P3_perm_unique {N : ℕ} (x : Fin N → ℝ) (σ τ : Equiv.Perm (Fin N))
    (hσ : StrictMono (x ∘ σ)) (hτ : StrictMono (x ∘ τ)) : σ = τ := by
  have h1 : σ = Tuple.sort x := by
    rw [Tuple.eq_sort_iff]
    refine ⟨hσ.monotone, fun i j hij heq => ?_⟩
    exact absurd heq (ne_of_lt (hσ hij))
  have h2 : τ = Tuple.sort x := by
    rw [Tuple.eq_sort_iff]
    refine ⟨hτ.monotone, fun i j hij heq => ?_⟩
    exact absurd heq (ne_of_lt (hτ hij))
  rw [h1, h2]

-- AUX-END LLFPB4_B5_chamber_partition
theorem LLFPB4_B5_chamber_partition
    {N : ℕ} (L : ℝ) (hL : 0 < L) :
    (∀ (σ τ : Equiv.Perm (Fin N)), σ ≠ τ →
      Disjoint (LLFPB4_B5_chamberCell L σ) (LLFPB4_B5_chamberCell L τ)) ∧
    (∀ σ : Equiv.Perm (Fin N), MeasurableSet (LLFPB4_B5_chamberCell L σ)) ∧
    (∀ᵐ x ∂transferCoordinateMeasure L N,
      ∃! σ : Equiv.Perm (Fin N), x ∈ LLFPB4_B5_chamberCell L σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ τ hστ
    rw [Set.disjoint_left]
    intro x hσ hτ
    exact hστ (LLFPB5_aux_E1P3_perm_unique x σ τ hσ.1 hτ.1)
  · intro σ
    exact (LLFPB5_aux_E1P3_simplex_meas _ _ _).preimage
      (Measurable.of_eval fun j => measurable_pi_apply (σ j))
  · filter_upwards [LLFPB4_B5_generic_retained_outer_face N L hL] with x hx
    obtain ⟨hinj, hint⟩ := hx
    have hmono : StrictMono (x ∘ Tuple.sort x) :=
      (Tuple.monotone_sort x).strictMono_of_injective (hinj.comp (Tuple.sort x).injective)
    refine ⟨Tuple.sort x, ⟨hmono, fun j => hint _⟩, fun τ hτ => ?_⟩
    exact LLFPB5_aux_E1P3_perm_unique x τ _ hτ.1 hmono

-- B4-0012-345
-- NEW: chart of the p,p+1 collision face, with one duplicate coordinate inserted.
def LLFPB4_B5_dupFace (n : ℕ) (p : Fin (n + 2))
    (hp : p.val + 1 < n + 2) (y : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  LLFPB4_B5_insert p y (y ⟨p.val, by omega⟩)
theorem LLFPB4_B5_face_extra_collisions_null
    (n : ℕ) (L : ℝ) (p : Fin (n + 2)) (hp : p.val + 1 < n + 2) :
    ∀ᵐ y ∂transferCoordinateMeasure L (n + 1),
      ∀ a b : Fin (n + 2),
        LLFPB4_B5_dupFace n p hp y a = LLFPB4_B5_dupFace n p hp y b ↔
          a = b ∨ (a = p ∧ b = ⟨p.val + 1, hp⟩) ∨
            (a = ⟨p.val + 1, hp⟩ ∧ b = p) := by
  filter_upwards [LLFPB5_aux_E1P2_ae_inj (n + 1) L] with y hy a b
  have hpp : LLFPB4_B5_dupFace n p hp y p = LLFPB4_B5_dupFace n p hp y ⟨p.val + 1, hp⟩ := by
    simp [LLFPB4_B5_dupFace, LLFPB4_B5_insert]
  constructor
  · intro h
    simp only [LLFPB4_B5_dupFace, LLFPB4_B5_insert] at h
    simp only [Fin.ext_iff]
    split_ifs at h with h1 h2 h3 h4 h5 h6 <;>
      first
      | (have := congrArg Fin.val (hy h); simp at this; omega)
      | skip
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact hpp
    · exact hpp.symm

-- B4-0012-347
-- NEW: physical image of the sorted p,p+1 collision chart.
def LLFPB4_B5_physicalFace (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (p : Fin (n + 1)) (y : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  fun j => LLFPB4_B5_dupFace n p.castSucc (by have := p.isLt; simp only [Fin.val_castSucc]; omega) y (σ.symm j)
-- NEW: delete the first copy of the merged slot after returning to σ-order.
def LLFPB4_B5_retainedFace (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (p : Fin (n + 1)) (x : Fin (n + 2) → ℝ) : Fin (n + 1) → ℝ :=
  fun j => x (σ ⟨if j.val < p.val then j.val else j.val + 1, by
    split_ifs <;> omega⟩)
theorem LLFPB4_B5_physical_face_inverse
    (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 1)) :
    (∀ y : Fin (n + 1) → ℝ,
      LLFPB4_B5_retainedFace n σ p (LLFPB4_B5_physicalFace n σ p y) = y) ∧
    (∀ x : Fin (n + 2) → ℝ,
      x (σ p.castSucc) = x (σ ⟨p.val + 1, by omega⟩) →
      LLFPB4_B5_physicalFace n σ p (LLFPB4_B5_retainedFace n σ p x) = x) ∧
    (∀ (G : (Fin (n + 2) → ℝ) → ℂ) (x : Fin (n + 2) → ℝ),
      x (σ p.castSucc) = x (σ ⟨p.val + 1, by omega⟩) →
      G (LLFPB4_B5_physicalFace n σ p (LLFPB4_B5_retainedFace n σ p x)) = G x) := by
  have h2 : ∀ x : Fin (n + 2) → ℝ, x (σ p.castSucc) = x (σ ⟨p.val + 1, by omega⟩) →
      LLFPB4_B5_physicalFace n σ p (LLFPB4_B5_retainedFace n σ p x) = x := by
    intro x hx
    funext j
    obtain ⟨i, rfl⟩ : ∃ i, j = σ i := ⟨σ.symm j, (σ.apply_symm_apply j).symm⟩
    have key : ∀ (a : ℕ) (h : a < n + 2), a = i.val → σ ⟨a, h⟩ = σ i :=
      fun a h e => by congr 1; exact Fin.ext e
    simp only [LLFPB4_B5_physicalFace, LLFPB4_B5_retainedFace, Equiv.symm_apply_apply,
      LLFPB4_B5_dupFace, LLFPB4_B5_insert, Fin.val_castSucc]
    have hip : ↑i = p.val → i = p.castSucc := fun h => Fin.ext (by simp; omega)
    split_ifs
    all_goals first
      | (exfalso; omega)
      | (rw [key _ _ (by omega)])
      | (rw [hip (by omega)]; exact hx.symm)
  refine ⟨?_, h2, fun G x hx => by rw [h2 x hx]⟩
  intro y
  funext j
  simp only [LLFPB4_B5_retainedFace, LLFPB4_B5_physicalFace, Equiv.symm_apply_apply,
    LLFPB4_B5_dupFace, LLFPB4_B5_insert, Fin.val_castSucc]
  split_ifs
  all_goals first | (exfalso; omega) | (congr 1) | skip

-- AUX-BEGIN LLFPB4_B5_chamber_second_ibp
theorem LLFPB5_aux_E1P3_chi_cont {N : ℕ} (h : ℂ) (K : Fin N → ℂ) :
    Continuous (LLFPB4_chi h K) := by
  unfold LLFPB4_chi
  fun_prop

theorem LLFPB5_aux_E1P3_dChi_cont {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (p : Fin N) :
    Continuous (LLFPB4_B5_dChi h K p) := by
  unfold LLFPB4_B5_dChi
  fun_prop

theorem LLFPB5_aux_E1P3_ddChi_cont {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (p : Fin N) :
    Continuous (LLFPB4_B5_ddChi h K p) := by
  unfold LLFPB4_B5_ddChi
  fun_prop

theorem LLFPB5_aux_E1P3_line_phi {N : ℕ} (φ : (Fin N → ℝ) → ℂ)
    (Dφ : (Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] ℂ)) (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (x : Fin N → ℝ) (p : Fin N) :
    HasDerivAt (fun t : ℝ => φ (Function.update x p t)) (Dφ x (Pi.single p 1)) (x p) := by
  have hD : HasFDerivAt φ (Dφ x) ((fun s : ℝ => Function.update x p s) (x p)) := by
    simpa using hdφ x
  exact hD.comp_hasDerivAt (x p) (LLFPB5_aux_E1P3_update_hasDerivAt x p (x p))

theorem LLFPB5_aux_E1P3_second_p {n : ℕ} (α β : ℝ) (hαβ : α < β) (h : ℂ) (K : Fin (n + 1) → ℂ)
    (φ : (Fin (n + 1) → ℝ) → ℂ)
    (Dφ : (Fin (n + 1) → ℝ) → ((Fin (n + 1) → ℝ) →L[ℝ] ℂ))
    (hφ : Continuous φ) (hDφ : Continuous Dφ)
    (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x) (p : Fin (n + 1)) :
    (∫ x in LLFPB4_B5_simplex α β (n + 1),
        conj (Dφ x (Pi.single p 1)) * LLFPB4_B5_dChi h K p x
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) +
      (∫ x in LLFPB4_B5_simplex α β (n + 1),
        conj (φ x) * LLFPB4_B5_ddChi h K p x
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ∫ y in LLFPB4_B5_simplex α β n,
      (conj (φ (LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y))) *
          LLFPB4_B5_dChi h K p (LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y)) -
       conj (φ (LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y))) *
          LLFPB4_B5_dChi h K p (LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y)))
      ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  have hc1 : Continuous (fun x : Fin (n + 1) → ℝ =>
      conj (Dφ x (Pi.single p 1)) * LLFPB4_B5_dChi h K p x) :=
    (Complex.continuous_conj.comp (hDφ.clm_apply continuous_const)).mul
      (LLFPB5_aux_E1P3_dChi_cont h K p)
  have hc2 : Continuous (fun x : Fin (n + 1) → ℝ =>
      conj (φ x) * LLFPB4_B5_ddChi h K p x) :=
    (Complex.continuous_conj.comp hφ).mul (LLFPB5_aux_E1P3_ddChi_cont h K p)
  rw [← integral_add (LLFPB5_aux_E1P3_integrableOn_simplex α β _ hc1)
    (LLFPB5_aux_E1P3_integrableOn_simplex α β _ hc2)]
  refine LLFPB5_aux_E1P3_ftc_line α β hαβ p (fun x => conj (φ x) * LLFPB4_B5_dChi h K p x) _
    (hc1.add hc2) (fun x => ?_)
  have hφ0 := LLFPB5_aux_E1P3_line_phi φ Dφ hdφ x p
  have hφ' : HasDerivAt (fun t : ℝ => conj (φ (Function.update x p t)))
      (conj (Dφ x (Pi.single p 1))) (x p) := hφ0.star
  have hd1 : HasDerivAt (fun t : ℝ => LLFPB4_B5_dChi h K p (Function.update x p t))
      (LLFPB4_B5_ddChi h K p x) (x p) := ((LLFPB4_B5_chamber_derivatives h K x).1 p).2
  have hm := hφ'.mul hd1
  rw [Function.update_eq_self] at hm
  exact hm

-- AUX-END LLFPB4_B5_chamber_second_ibp
-- AUX-BEGIN LLFPB4_B5_box_first_derivative_ibp
theorem LLFPB5_aux_E1P3_fubini_full {n : ℕ} (p : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℂ)
    (hF : Integrable F (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) :
    (∫ x, F x ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ∫ y, (∫ t, F (LLFPB4_B5_insert p y t))
      ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) p with he
  have hmp : MeasureTheory.MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) p
  have hsymm : ∀ q : ℝ × (Fin n → ℝ), e.symm q = LLFPB4_B5_insert p q.2 q.1 := by
    intro q
    rw [he, MeasurableEquiv.piFinSuccAbove_symm_apply, LLFPB5_aux_E1P3_insert_eq]
    rfl
  have h1 : (∫ x, F x ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
      ∫ q, F (e.symm q) ∂((volume : Measure ℝ).prod
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) := by
    rw [← hmp.integral_comp' (fun q => F (e.symm q))]
    simp
  have hint : Integrable (fun q => F (e.symm q)) ((volume : Measure ℝ).prod
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have hc : (fun q => F (e.symm q)) ∘ e = F := by
      funext x; simp
    rw [hc]; exact hF
  rw [h1, integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show ∫ t, F (e.symm (t, y)) = _
  simp only [hsymm]

theorem LLFPB5_aux_E1P3_sort_set_meas {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurableSet {x : Fin N → ℝ | Tuple.sort x = σ} := by
  have hset : {x : Fin N → ℝ | Tuple.sort x = σ} =
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≤ j), {x : Fin N → ℝ | x (σ i) ≤ x (σ j)}) ∩
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i < j), ⋂ (_ : ¬ σ i < σ j),
        {x : Fin N → ℝ | x (σ i) ≠ x (σ j)}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    constructor
    · rintro ⟨hm, ht⟩
      exact ⟨fun i j hij => hm hij, fun i j hij hs heq => hs (ht i j hij heq)⟩
    · rintro ⟨hm, ht⟩
      refine ⟨fun i j hij => hm i j hij, fun i j hij heq => ?_⟩
      by_contra hs
      exact ht i j hij hs heq
  rw [hset]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl

theorem LLFPB5_aux_E1P3_boxGrad_eq_sum {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (p : Fin N)
    (x : Fin N → ℝ) :
    LLFPB4_B5_boxGrad h K p x = ∑ σ : Equiv.Perm (Fin N),
      if Tuple.sort x = σ then LLFPB4_B5_dChi h K (σ.symm p) (x ∘ σ) else 0 := by
  rw [Finset.sum_eq_single (Tuple.sort x)]
  · simp [LLFPB4_B5_boxGrad, LLFPB4_sort]
  · intro σ _ hσ
    rw [if_neg (fun e => hσ e.symm)]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

theorem LLFPB5_aux_E1P3_boxGrad_meas {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (p : Fin N) :
    Measurable (LLFPB4_B5_boxGrad h K p) := by
  have : LLFPB4_B5_boxGrad h K p = fun x => ∑ σ : Equiv.Perm (Fin N),
      if Tuple.sort x = σ then LLFPB4_B5_dChi h K (σ.symm p) (x ∘ σ) else 0 :=
    funext (LLFPB5_aux_E1P3_boxGrad_eq_sum h K p)
  rw [this]
  refine Finset.measurable_fun_sum _ (fun σ _ => ?_)
  exact Measurable.ite (LLFPB5_aux_E1P3_sort_set_meas σ)
    ((LLFPB5_aux_E1P3_dChi_cont h K _).measurable.comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply (σ i))) measurable_const

theorem LLFPB5_aux_E1P3_dChi_bound {N : ℕ} (h : ℂ) (k : Fin N → ℝ) (p : Fin N)
    (x : Fin N → ℝ) :
    ‖LLFPB4_B5_dChi h (fun j => (k j : ℂ)) p x‖ ≤
      ∑ σ : Equiv.Perm (Fin N), ‖Complex.I * (k (σ p) : ℂ)‖ *
        ‖LLFPB4_amp h (fun j => (k j : ℂ)) σ‖ := by
  unfold LLFPB4_B5_dChi
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  have e : Complex.I * ∑ a, (k (σ a) : ℂ) * (x a : ℂ) =
      ((∑ a, k (σ a) * x a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [norm_mul, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem LLFPB5_aux_E1P3_boxGrad_bound {N : ℕ} (h : ℂ) (k : Fin N → ℝ) (p : Fin N) :
    ∃ C : ℝ, ∀ x : Fin N → ℝ,
      ‖LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p x‖ ≤ C := by
  refine ⟨∑ q : Fin N, ∑ σ : Equiv.Perm (Fin N), ‖Complex.I * (k (σ q) : ℂ)‖ *
        ‖LLFPB4_amp h (fun j => (k j : ℂ)) σ‖, fun x => ?_⟩
  unfold LLFPB4_B5_boxGrad
  refine (LLFPB5_aux_E1P3_dChi_bound h k _ _).trans ?_
  exact Finset.single_le_sum (f := fun q : Fin N => ∑ σ : Equiv.Perm (Fin N),
      ‖Complex.I * (k (σ q) : ℂ)‖ * ‖LLFPB4_amp h (fun j => (k j : ℂ)) σ‖)
    (fun q _ => Finset.sum_nonneg fun σ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (Finset.mem_univ ((Tuple.sort x).symm p))

theorem LLFPB5_aux_E1P3_wave_line {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (x : Fin N → ℝ)
    (hx : Function.Injective x) (p : Fin N) :
    HasDerivAt (fun s : ℝ => LLFPB4_wave h K (Function.update x p s))
      (LLFPB4_B5_boxGrad h K p x) (x p) := by
  set σ := Tuple.sort x with hσ
  have hmono : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  have hev : ∀ᶠ s in nhds (x p), StrictMono ((Function.update x p s) ∘ σ) := by
    have hcont : ContinuousAt (fun s : ℝ => Function.update x p s) (x p) :=
      (LLFPB5_aux_E1P3_update_hasDerivAt x p (x p)).continuousAt
    have hc := continuousAt_pi.1 hcont
    have key : ∀ i j : Fin N, ∀ᶠ s in nhds (x p),
        i < j → Function.update x p s (σ i) < Function.update x p s (σ j) := by
      intro i j
      by_cases hij : i < j
      · have h0 : Function.update x p (x p) (σ i) < Function.update x p (x p) (σ j) := by
          simpa using hmono hij
        filter_upwards [(hc (σ i)).eventually_lt (hc (σ j)) h0] with s hs _ using hs
      · exact Filter.Eventually.of_forall fun s h => absurd h hij
    have hall := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => key i j
    filter_upwards [hall] with s hs i j hij using hs i j hij
  have hsort : ∀ᶠ s in nhds (x p), Tuple.sort (Function.update x p s) = σ := by
    filter_upwards [hev] with s hs
    exact ((Tuple.eq_sort_iff).2 ⟨hs.monotone, fun i j hij heq =>
      absurd heq (ne_of_lt (hs hij))⟩).symm
  have hfun : (fun s : ℝ => LLFPB4_wave h K (Function.update x p s)) =ᶠ[nhds (x p)]
      fun s : ℝ => LLFPB4_chi h K (Function.update (x ∘ σ) (σ.symm p) s) := by
    filter_upwards [hsort] with s hs
    unfold LLFPB4_wave LLFPB4_sort
    rw [hs, Function.update_comp_equiv]
  have hd := ((LLFPB4_B5_chamber_derivatives h K (x ∘ σ)).1 (σ.symm p)).1
  have e : (x ∘ σ) (σ.symm p) = x p := by simp
  rw [e] at hd
  exact hd.congr_of_eventuallyEq hfun



theorem LLFPB5_aux_E1P3_box_eq {N : ℕ} (L : ℝ) :
    LLFPB4_B5_box L N = Set.univ.pi fun _ : Fin N => Set.Icc (-L / 2) (L / 2) := by
  ext x
  simp only [LLFPB4_B5_box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]

theorem LLFPB5_aux_E1P3_box_meas {N : ℕ} (L : ℝ) : MeasurableSet (LLFPB4_B5_box L N) := by
  rw [LLFPB5_aux_E1P3_box_eq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem LLFPB5_aux_E1P3_insert_mem_box {n : ℕ} (L : ℝ) (p : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    LLFPB4_B5_insert p y t ∈ LLFPB4_B5_box L (n + 1) ↔
      y ∈ LLFPB4_B5_box L n ∧ t ∈ Set.Icc (-L / 2) (L / 2) := by
  constructor
  · intro hb
    refine ⟨fun i => ?_, ?_⟩
    · have := hb (p.succAbove i)
      rwa [LLFPB5_aux_E1P3_insert_eq, Fin.insertNth_apply_succAbove] at this
    · have := hb p
      rwa [LLFPB5_aux_E1P3_insert_self] at this
  · rintro ⟨hy, ht⟩ j
    by_cases hj1 : j.val < p.val
    · rw [LLFPB5_aux_E1P3_ins_lt p y t j ⟨j.val, by omega⟩ hj1 rfl]; exact hy _
    · by_cases hj2 : j.val = p.val
      · have hjp : j = p := Fin.ext hj2
        rw [hjp, LLFPB5_aux_E1P3_insert_self]; exact ht
      · rw [LLFPB5_aux_E1P3_ins_gt p y t j ⟨j.val - 1, by omega⟩ (by omega) (by simp; omega)]
        exact hy _

theorem LLFPB5_aux_E1P3_box_fubini {n : ℕ} (L : ℝ) (p : Fin (n + 1))
    (g : (Fin (n + 1) → ℝ) → ℂ)
    (hg : IntegrableOn g (LLFPB4_B5_box L (n + 1))
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) :
    (∫ x in LLFPB4_B5_box L (n + 1), g x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ∫ y in LLFPB4_B5_box L n, (∫ t in Set.Icc (-L / 2) (L / 2), g (LLFPB4_B5_insert p y t))
      ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  have hBm := LLFPB5_aux_E1P3_box_meas (N := n + 1) L
  have hBm' := LLFPB5_aux_E1P3_box_meas (N := n) L
  rw [← integral_indicator hBm,
    LLFPB5_aux_E1P3_fubini_full p _ (hg.integrable_indicator hBm), ← integral_indicator hBm']
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ LLFPB4_B5_box L n
  · rw [Set.indicator_of_mem hy, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    beta_reduce
    by_cases ht : t ∈ Set.Icc (-L / 2) (L / 2)
    · rw [Set.indicator_of_mem ht,
        Set.indicator_of_mem ((LLFPB5_aux_E1P3_insert_mem_box L p y t).2 ⟨hy, ht⟩)]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem
        (fun h => ht ((LLFPB5_aux_E1P3_insert_mem_box L p y t).1 h).2)]
  · rw [Set.indicator_of_notMem hy]
    have : ∀ t : ℝ, (LLFPB4_B5_box L (n + 1)).indicator g (LLFPB4_B5_insert p y t) = 0 := by
      intro t
      exact Set.indicator_of_notMem
        (fun h => hy ((LLFPB5_aux_E1P3_insert_mem_box L p y t).1 h).1) _
    simp [this]

theorem LLFPB5_aux_E1P3_ibp_slice {n : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin (n + 1) → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (p : Fin (n + 1)) (φ : (Fin (n + 1) → ℝ) → ℂ)
    (Dφ : (Fin (n + 1) → ℝ) → ((Fin (n + 1) → ℝ) →L[ℝ] ℂ))
    (hφ : Continuous φ) (hDφ : Continuous Dφ)
    (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (hperiod : ∀ (a : Fin (n + 1)) (x : Fin (n + 1) → ℝ), x ∈ LLFPB4_B5_box L (n + 1) →
      φ (Function.update x a (-L / 2)) = φ (Function.update x a (L / 2)))
    (y : Fin n → ℝ) (hinj : Function.Injective y) (hint : ∀ j, -L / 2 < y j ∧ y j < L / 2) :
    ∫ t in Set.Icc (-L / 2) (L / 2),
      (conj (Dφ (LLFPB4_B5_insert p y t) (Pi.single p 1)) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_insert p y t) +
        conj (φ (LLFPB4_B5_insert p y t)) *
          LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p
            (LLFPB4_B5_insert p y t)) = 0 := by
  have hle : -L / 2 ≤ L / 2 := by linarith
  have hins_cont : Continuous (fun t : ℝ => LLFPB4_B5_insert p y t) :=
    continuous_iff_continuousAt.2 fun t => (LLFPB5_aux_E1P3_insert_hasDerivAt p y t).continuousAt
  have hwave_cont : Continuous (LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))) :=
    (LLFPB4_wave_continuous_symmetric _ _).1
  have hu_cont : Continuous (fun t : ℝ => conj (φ (LLFPB4_B5_insert p y t)) *
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_insert p y t)) :=
    (Complex.continuous_conj.comp (hφ.comp hins_cont)).mul (hwave_cont.comp hins_cont)
  have hA_cont : Continuous (fun t : ℝ =>
      conj (Dφ (LLFPB4_B5_insert p y t) (Pi.single p 1)) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_insert p y t)) :=
    (Complex.continuous_conj.comp ((hDφ.comp hins_cont).clm_apply continuous_const)).mul
      (hwave_cont.comp hins_cont)
  obtain ⟨C, hC⟩ := LLFPB5_aux_E1P3_boxGrad_bound (Complex.I * (ε : ℂ)) k p
  have hbg_meas : Measurable (fun t : ℝ => LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ))
      (fun j => (k j : ℂ)) p (LLFPB4_B5_insert p y t)) :=
    (LLFPB5_aux_E1P3_boxGrad_meas _ _ p).comp hins_cont.measurable
  have hB_int : IntervalIntegrable (fun t : ℝ => conj (φ (LLFPB4_B5_insert p y t)) *
      LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p (LLFPB4_B5_insert p y t))
      volume (-L / 2) (L / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact Integrable.mul_bdd (c := C)
      ((Complex.continuous_conj.comp (hφ.comp hins_cont)).integrableOn_Ioc)
      hbg_meas.aestronglyMeasurable (ae_of_all _ fun t => hC _)
  have hi := (hA_cont.intervalIntegrable (-L / 2) (L / 2)).add hB_int
  have hHd : ∀ t ∈ Set.Ioo (-L / 2) (L / 2) \ Set.range y,
      HasDerivAt (fun s : ℝ => conj (φ (LLFPB4_B5_insert p y s)) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_insert p y s))
      (conj (Dφ (LLFPB4_B5_insert p y t) (Pi.single p 1)) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_insert p y t) +
        conj (φ (LLFPB4_B5_insert p y t)) *
          LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p
            (LLFPB4_B5_insert p y t)) t := by
    intro t ht
    have hxinj : Function.Injective (LLFPB4_B5_insert p y t) := by
      intro i j hij
      by_cases hi : i = p <;> by_cases hj : j = p
      · rw [hi, hj]
      · exfalso
        obtain ⟨m, hm⟩ := LLFPB5_aux_E1P3_insert_mem p y t j hj
        rw [hi, LLFPB5_aux_E1P3_insert_self, hm] at hij
        exact ht.2 ⟨m, hij.symm⟩
      · exfalso
        obtain ⟨m, hm⟩ := LLFPB5_aux_E1P3_insert_mem p y t i hi
        rw [hj, LLFPB5_aux_E1P3_insert_self, hm] at hij
        exact ht.2 ⟨m, hij⟩
      · exact LLFPB5_aux_E1P3_insert_inj p y t hinj i j hi hj hij
    have hφd : HasDerivAt (fun s : ℝ => φ (LLFPB4_B5_insert p y s))
        (Dφ (LLFPB4_B5_insert p y t) (Pi.single p 1)) t :=
      (hdφ _).comp_hasDerivAt t (LLFPB5_aux_E1P3_insert_hasDerivAt p y t)
    have hφ' : HasDerivAt (fun s : ℝ => conj (φ (LLFPB4_B5_insert p y s)))
        (conj (Dφ (LLFPB4_B5_insert p y t) (Pi.single p 1))) t := hφd.star
    have hwd : HasDerivAt (fun s : ℝ => LLFPB4_wave (Complex.I * (ε : ℂ))
        (fun j => (k j : ℂ)) (LLFPB4_B5_insert p y s))
        (LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p
          (LLFPB4_B5_insert p y t)) t := by
      have h1 := LLFPB5_aux_E1P3_wave_line (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
        (LLFPB4_B5_insert p y t) hxinj p
      simp only [LLFPB5_aux_E1P3_insert_update_same, LLFPB5_aux_E1P3_insert_self] at h1
      exact h1
    exact hφ'.mul hwd
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    (fun t : ℝ => conj (φ (LLFPB4_B5_insert p y t)) *
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_insert p y t))
    (fun t : ℝ => conj (Dφ (LLFPB4_B5_insert p y t) (Pi.single p 1)) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_insert p y t) +
        conj (φ (LLFPB4_B5_insert p y t)) *
          LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p
            (LLFPB4_B5_insert p y t))
    hle (Set.finite_range y).countable hu_cont.continuousOn hHd hi
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle, hftc]
  have hx0 : LLFPB4_B5_insert p y 0 ∈ LLFPB4_B5_box L (n + 1) :=
    (LLFPB5_aux_E1P3_insert_mem_box L p y 0).2
      ⟨fun j => ⟨(hint j).1.le, (hint j).2.le⟩, ⟨by linarith, by linarith⟩⟩
  have hφ0 := hperiod p _ hx0
  have hw0 := LLFPB4_B5_sorted_box_face_values n L ε hL hε k hB p _ hx0
  rw [LLFPB5_aux_E1P3_insert_update p y (L / 2), LLFPB5_aux_E1P3_insert_update p y (-L / 2),
    ← hφ0, ← hw0, sub_self]



theorem LLFPB5_aux_E1P3_ibp {n : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin (n + 1) → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (p : Fin (n + 1)) (φ : (Fin (n + 1) → ℝ) → ℂ)
    (Dφ : (Fin (n + 1) → ℝ) → ((Fin (n + 1) → ℝ) →L[ℝ] ℂ))
    (hφ : Continuous φ) (hDφ : Continuous Dφ)
    (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (hperiod : ∀ (a : Fin (n + 1)) (x : Fin (n + 1) → ℝ), x ∈ LLFPB4_B5_box L (n + 1) →
      φ (Function.update x a (-L / 2)) = φ (Function.update x a (L / 2))) :
    (∫ x in LLFPB4_B5_box L (n + 1),
      conj (Dφ x (Pi.single p 1)) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    -(∫ x in LLFPB4_B5_box L (n + 1),
      conj (φ x) * LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ))
        (fun j => (k j : ℂ)) p x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) := by
  have hbox_c := LLFPB5_aux_E1P2_box_compact (N := n + 1) L
  obtain ⟨C, hC⟩ := LLFPB5_aux_E1P3_boxGrad_bound (Complex.I * (ε : ℂ)) k p
  have hg1c : Continuous (fun x : Fin (n + 1) → ℝ => conj (Dφ x (Pi.single p 1)) *
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x) :=
    (Complex.continuous_conj.comp (hDφ.clm_apply continuous_const)).mul
      (LLFPB4_wave_continuous_symmetric _ _).1
  have hg1 : IntegrableOn (fun x : Fin (n + 1) → ℝ => conj (Dφ x (Pi.single p 1)) *
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x) (LLFPB4_B5_box L (n + 1))
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) :=
    hg1c.continuousOn.integrableOn_compact hbox_c
  have hφc : IntegrableOn (fun x : Fin (n + 1) → ℝ => conj (φ x)) (LLFPB4_B5_box L (n + 1))
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) :=
    (Complex.continuous_conj.comp hφ).continuousOn.integrableOn_compact hbox_c
  have hg2 : IntegrableOn (fun x : Fin (n + 1) → ℝ => conj (φ x) *
      LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p x)
      (LLFPB4_B5_box L (n + 1))
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) :=
    Integrable.mul_bdd (c := C) hφc
      (LLFPB5_aux_E1P3_boxGrad_meas _ _ p).aestronglyMeasurable (ae_of_all _ fun x => hC x)
  have h2 := LLFPB5_aux_E1P3_box_fubini L p _ (hg1.add hg2)
  have hzero : (∫ y in LLFPB4_B5_box L n,
      (∫ t in Set.Icc (-L / 2) (L / 2),
        ((fun x : Fin (n + 1) → ℝ => conj (Dφ x (Pi.single p 1)) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x) +
         (fun x : Fin (n + 1) → ℝ => conj (φ x) *
          LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p x))
          (LLFPB4_B5_insert p y t))
      ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hrestrict : transferCoordinateMeasure L n =
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict (LLFPB4_B5_box L n) := by
      unfold transferCoordinateMeasure transferIntervalMeasure
      rw [LLFPB5_aux_E1P3_box_eq, Measure.restrict_pi_pi]
    rw [← hrestrict]
    filter_upwards [LLFPB4_B5_generic_retained_outer_face n L hL] with y hy
    exact LLFPB5_aux_E1P3_ibp_slice L ε hL hε k hB p φ Dφ hφ hDφ hdφ hperiod y hy.1 hy.2
  have key : (∫ x in LLFPB4_B5_box L (n + 1),
      conj (Dφ x (Pi.single p 1)) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) +
    (∫ x in LLFPB4_B5_box L (n + 1),
      conj (φ x) * LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ))
        (fun j => (k j : ℂ)) p x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) = 0 := by
    rw [← integral_add hg1 hg2]
    exact h2.trans hzero
  linear_combination key
-- AUX-END LLFPB4_B5_box_first_derivative_ibp
-- B4-0012-348
-- NEW: duplicated diagonal in the real physical box; b is the redundant integration slot.
def LLFPB4_B5_realDiag {N : ℕ} (p : HamN.PairIdx N)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  Function.update x p.1.2 (x p.1.1)
-- AUX-BEGIN LLFPB4_B5_internal_face_integral_partition
def LLFPB5_aux_E1P3_nu {n : ℕ} (p : Fin (n + 1)) (m : Fin (n + 2)) : Fin (n + 1) :=
  if h : m.val ≤ p.val then ⟨m.val, by omega⟩ else ⟨m.val - 1, by omega⟩

theorem LLFPB5_aux_E1P3_nu_val {n : ℕ} (p : Fin (n + 1)) (m : Fin (n + 2)) :
    (LLFPB5_aux_E1P3_nu p m).val = if m.val ≤ p.val then m.val else m.val - 1 := by
  unfold LLFPB5_aux_E1P3_nu
  split_ifs <;> rfl

theorem LLFPB5_aux_E1P3_nu_cases {n : ℕ} (p : Fin (n + 1)) (m m' : Fin (n + 2))
    (h : LLFPB5_aux_E1P3_nu p m = LLFPB5_aux_E1P3_nu p m') :
    m.val = m'.val ∨ (m.val = p.val ∧ m'.val = p.val + 1) ∨
      (m.val = p.val + 1 ∧ m'.val = p.val) := by
  have h1 := congrArg Fin.val h
  rw [LLFPB5_aux_E1P3_nu_val, LLFPB5_aux_E1P3_nu_val] at h1
  split_ifs at h1 <;> omega

theorem LLFPB5_aux_E1P3_nu_castSucc {n : ℕ} (p : Fin (n + 1)) :
    (LLFPB5_aux_E1P3_nu p p.castSucc).val = p.val := by
  rw [LLFPB5_aux_E1P3_nu_val]; simp

theorem LLFPB5_aux_E1P3_nu_succ {n : ℕ} (p : Fin (n + 1)) :
    (LLFPB5_aux_E1P3_nu p p.succ).val = p.val := by
  rw [LLFPB5_aux_E1P3_nu_val]; simp

theorem LLFPB5_aux_E1P3_nu_swap {n : ℕ} (p : Fin (n + 1)) (m : Fin (n + 2)) :
    LLFPB5_aux_E1P3_nu p (Equiv.swap p.castSucc p.succ m) = LLFPB5_aux_E1P3_nu p m := by
  by_cases h1 : m = p.castSucc
  · rw [h1, Equiv.swap_apply_left]
    exact Fin.ext (by rw [LLFPB5_aux_E1P3_nu_succ, LLFPB5_aux_E1P3_nu_castSucc])
  · by_cases h2 : m = p.succ
    · rw [h2, Equiv.swap_apply_right]
      exact Fin.ext (by rw [LLFPB5_aux_E1P3_nu_succ, LLFPB5_aux_E1P3_nu_castSucc])
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem LLFPB5_aux_E1P3_phys_eq (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 1))
    (y : Fin (n + 1) → ℝ) :
    LLFPB4_B5_physicalFace n σ p y = fun j => y (LLFPB5_aux_E1P3_nu p (σ.symm j)) := by
  funext j
  simp only [LLFPB4_B5_physicalFace, LLFPB4_B5_dupFace, LLFPB4_B5_insert, LLFPB5_aux_E1P3_nu,
    Fin.val_castSucc]
  generalize σ.symm j = m
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; apply Fin.ext; simp only; omega)

theorem LLFPB5_aux_E1P3_pair_card (N : ℕ) :
    2 * Fintype.card (HamN.PairIdx N) = N * (N - 1) := by
  have e : HamN.PairIdx N ≃ Σ b : Fin N, Fin b.val :=
    { toFun := fun q => ⟨q.1.2, ⟨q.1.1.val, q.2⟩⟩
      invFun := fun s => ⟨(⟨s.2.val, lt_trans s.2.isLt s.1.isLt⟩, s.1), s.2.isLt⟩
      left_inv := fun q => rfl
      right_inv := fun s => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) N, mul_comm, Finset.sum_range_id_mul_two]

-- the index of the smaller entry of a pair inside the complement of the larger one
def LLFPB5_aux_E1P3_aidx {N : ℕ} (q : HamN.PairIdx (N + 1)) : Fin N :=
  Classical.choose (Fin.exists_succAbove_eq (ne_of_lt q.2))

theorem LLFPB5_aux_E1P3_aidx_spec {N : ℕ} (q : HamN.PairIdx (N + 1)) :
    q.1.2.succAbove (LLFPB5_aux_E1P3_aidx q) = q.1.1 :=
  Classical.choose_spec (Fin.exists_succAbove_eq (ne_of_lt q.2))

def LLFPB5_aux_E1P3_g {n : ℕ} (q : HamN.PairIdx (n + 2)) : Fin (n + 2) → Fin (n + 1) :=
  Fin.insertNth (α := fun _ => Fin (n + 1)) q.1.2 (LLFPB5_aux_E1P3_aidx q) (fun i => i)

theorem LLFPB5_aux_E1P3_g_same {n : ℕ} (q : HamN.PairIdx (n + 2)) :
    LLFPB5_aux_E1P3_g q q.1.2 = LLFPB5_aux_E1P3_aidx q := by
  unfold LLFPB5_aux_E1P3_g
  exact Fin.insertNth_apply_same (α := fun _ => Fin (n + 1)) _ _ _

theorem LLFPB5_aux_E1P3_g_succAbove {n : ℕ} (q : HamN.PairIdx (n + 2)) (i : Fin (n + 1)) :
    LLFPB5_aux_E1P3_g q (q.1.2.succAbove i) = i := by
  unfold LLFPB5_aux_E1P3_g
  exact Fin.insertNth_apply_succAbove (α := fun _ => Fin (n + 1)) _ _ _ _



theorem LLFPB5_aux_E1P3_tau_bij {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 1)) :
    Function.Bijective (fun i : Fin (n + 1) =>
      LLFPB5_aux_E1P3_nu p (σ.symm ((σ p.succ).succAbove i))) := by
  refine Finite.injective_iff_bijective.1 ?_
  intro i j hij
  have hc := LLFPB5_aux_E1P3_nu_cases p _ _ hij
  have hui : σ (σ.symm ((σ p.succ).succAbove i)) = (σ p.succ).succAbove i := by simp
  have hvj : σ (σ.symm ((σ p.succ).succAbove j)) = (σ p.succ).succAbove j := by simp
  have hne_u : σ.symm ((σ p.succ).succAbove i) ≠ p.succ := by
    intro h
    rw [h] at hui
    exact Fin.succAbove_ne _ _ hui.symm
  have hne_v : σ.symm ((σ p.succ).succAbove j) ≠ p.succ := by
    intro h
    rw [h] at hvj
    exact Fin.succAbove_ne _ _ hvj.symm
  rcases hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu : σ.symm ((σ p.succ).succAbove i) = σ.symm ((σ p.succ).succAbove j) := Fin.ext h
    exact Fin.succAbove_right_injective (σ.symm.injective hu)
  · exact absurd (Fin.ext (by simpa using h2) : σ.symm ((σ p.succ).succAbove j) = p.succ) hne_v
  · exact absurd (Fin.ext (by simpa using h1) : σ.symm ((σ p.succ).succAbove i) = p.succ) hne_u

def LLFPB5_aux_E1P3_theta {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 1))
    (h : σ p.castSucc < σ p.succ) : HamN.PairIdx (n + 2) × Equiv.Perm (Fin (n + 1)) :=
  (⟨(σ p.castSucc, σ p.succ), h⟩,
    Equiv.ofBijective _ (LLFPB5_aux_E1P3_tau_bij σ p))

theorem LLFPB5_aux_E1P3_theta_fun {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 1))
    (h : σ p.castSucc < σ p.succ) :
    (fun j => LLFPB5_aux_E1P3_nu p (σ.symm j)) =
      fun j => (LLFPB5_aux_E1P3_theta σ p h).2
        (LLFPB5_aux_E1P3_g (LLFPB5_aux_E1P3_theta σ p h).1 j) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove (σ p.succ) j with rfl | ⟨i, rfl⟩
  · have e1 : LLFPB5_aux_E1P3_g (LLFPB5_aux_E1P3_theta σ p h).1 (σ p.succ) =
        LLFPB5_aux_E1P3_aidx (LLFPB5_aux_E1P3_theta σ p h).1 :=
      LLFPB5_aux_E1P3_g_same (LLFPB5_aux_E1P3_theta σ p h).1
    rw [e1]
    have e2 := LLFPB5_aux_E1P3_aidx_spec (LLFPB5_aux_E1P3_theta σ p h).1
    change (σ p.succ).succAbove _ = σ p.castSucc at e2
    show _ = LLFPB5_aux_E1P3_nu p (σ.symm ((σ p.succ).succAbove
      (LLFPB5_aux_E1P3_aidx (LLFPB5_aux_E1P3_theta σ p h).1)))
    rw [e2]
    simp only [Equiv.symm_apply_apply]
    exact Fin.ext (by rw [LLFPB5_aux_E1P3_nu_succ, LLFPB5_aux_E1P3_nu_castSucc])
  · have e1 := LLFPB5_aux_E1P3_g_succAbove (LLFPB5_aux_E1P3_theta σ p h).1 i
    change LLFPB5_aux_E1P3_g (LLFPB5_aux_E1P3_theta σ p h).1 ((σ p.succ).succAbove i) = i at e1
    rw [e1]
    rfl

theorem LLFPB5_aux_E1P3_theta_inj {n : ℕ} (σ σ' : Equiv.Perm (Fin (n + 2))) (p p' : Fin (n + 1))
    (h : σ p.castSucc < σ p.succ) (h' : σ' p'.castSucc < σ' p'.succ)
    (he : LLFPB5_aux_E1P3_theta σ p h = LLFPB5_aux_E1P3_theta σ' p' h') :
    σ = σ' ∧ p = p' := by
  have hq := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  have ha : σ p.castSucc = σ' p'.castSucc := by
    have := congrArg (fun q : HamN.PairIdx (n + 2) => q.1.1) hq
    exact this
  have hb : σ p.succ = σ' p'.succ := by
    have := congrArg (fun q : HamN.PairIdx (n + 2) => q.1.2) hq
    exact this
  have htau : ∀ i : Fin (n + 1), LLFPB5_aux_E1P3_nu p (σ.symm ((σ p.succ).succAbove i)) =
      LLFPB5_aux_E1P3_nu p' (σ'.symm ((σ' p'.succ).succAbove i)) := by
    intro i
    have := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ i) ht
    exact this
  have hpp : p = p' := by
    obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq (x := σ p.castSucc) (y := σ p.succ)
      (ne_of_lt h)
    have h1 := htau a'
    rw [ha', Equiv.symm_apply_apply] at h1
    have h2 : (σ p.succ).succAbove a' = σ' p'.castSucc := by rw [ha', ha]
    rw [← hb, h2, Equiv.symm_apply_apply] at h1
    apply Fin.ext
    have := congrArg Fin.val h1
    rwa [LLFPB5_aux_E1P3_nu_castSucc, LLFPB5_aux_E1P3_nu_castSucc] at this
  subst hpp
  refine ⟨?_, rfl⟩
  have hs : ∀ c, σ.symm c = σ'.symm c := by
    intro c
    by_cases hcb : c = σ p.succ
    · rw [hcb, Equiv.symm_apply_apply, hb, Equiv.symm_apply_apply]
    · by_cases hca : c = σ p.castSucc
      · rw [hca, Equiv.symm_apply_apply, ha, Equiv.symm_apply_apply]
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hcb
        have h1 := htau i
        rw [hi, ← hb, hi] at h1
        have hu1 : σ.symm c ≠ p.castSucc := fun e => hca (by rw [← e, Equiv.apply_symm_apply])
        have hu2 : σ.symm c ≠ p.succ := fun e => hcb (by rw [← e, Equiv.apply_symm_apply])
        have hv1 : σ'.symm c ≠ p.castSucc := fun e => hca (by
          rw [ha, ← e, Equiv.apply_symm_apply])
        have hv2 : σ'.symm c ≠ p.succ := fun e => hcb (by
          rw [hb, ← e, Equiv.apply_symm_apply])
        have hc := LLFPB5_aux_E1P3_nu_cases p _ _ h1
        apply Fin.ext
        rcases hc with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact h
        · exact absurd (Fin.ext (by simpa using h1')) hu1
        · exact absurd (Fin.ext (by simpa using h1')) hu2
  have : σ.symm = σ'.symm := Equiv.ext hs
  rw [← Equiv.symm_symm σ, this, Equiv.symm_symm]



theorem LLFPB5_aux_E1P3_face_count (n : ℕ) (H : (Fin (n + 2) → Fin (n + 1)) → ℂ) :
    (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
      H (fun j => LLFPB5_aux_E1P3_nu p (σ.symm j))) =
    2 * ∑ q : HamN.PairIdx (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
      H (fun j => τ (LLFPB5_aux_E1P3_g q j)) := by
  set f : Equiv.Perm (Fin (n + 2)) × Fin (n + 1) → ℂ :=
    fun x => H (fun j => LLFPB5_aux_E1P3_nu x.2 (x.1.symm j)) with hf
  set Tp : Finset (Equiv.Perm (Fin (n + 2)) × Fin (n + 1)) :=
    Finset.univ.filter (fun x => x.1 x.2.castSucc < x.1 x.2.succ) with hTp
  set Tm : Finset (Equiv.Perm (Fin (n + 2)) × Fin (n + 1)) :=
    Finset.univ.filter (fun x => ¬ (x.1 x.2.castSucc < x.1 x.2.succ)) with hTm
  have hLHS : (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
      H (fun j => LLFPB5_aux_E1P3_nu p (σ.symm j))) = ∑ x, f x := by
    rw [Fintype.sum_prod_type]
  have hsplit : ∑ x, f x = ∑ x ∈ Tp, f x + ∑ x ∈ Tm, f x :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
  have hcardsplit : Tp.card + Tm.card = Fintype.card (Equiv.Perm (Fin (n + 2))) * (n + 1) := by
    rw [hTp, hTm, Finset.card_filter_add_card_filter_not]
    simp [Fintype.card_prod]
  -- the swap involution
  have hswap_mem : ∀ x : Equiv.Perm (Fin (n + 2)) × Fin (n + 1),
      ¬ (x.1 x.2.castSucc < x.1 x.2.succ) →
      (x.1 * Equiv.swap x.2.castSucc x.2.succ) x.2.castSucc <
        (x.1 * Equiv.swap x.2.castSucc x.2.succ) x.2.succ := by
    intro x hx
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    refine lt_of_le_of_ne (not_lt.1 hx) ?_
    intro h
    have := x.1.injective h
    exact absurd this Fin.castSucc_lt_succ.ne'
  have hswap_mem' : ∀ x : Equiv.Perm (Fin (n + 2)) × Fin (n + 1),
      (x.1 x.2.castSucc < x.1 x.2.succ) →
      ¬ ((x.1 * Equiv.swap x.2.castSucc x.2.succ) x.2.castSucc <
        (x.1 * Equiv.swap x.2.castSucc x.2.succ) x.2.succ) := by
    intro x hx
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact not_lt.2 hx.le
  have hswap_inv : ∀ x : Equiv.Perm (Fin (n + 2)) × Fin (n + 1),
      (x.1 * Equiv.swap x.2.castSucc x.2.succ * Equiv.swap x.2.castSucc x.2.succ, x.2) = x := by
    intro x
    ext1
    · simp [mul_assoc]
    · rfl
  have hswap_val : ∀ x : Equiv.Perm (Fin (n + 2)) × Fin (n + 1),
      f (x.1 * Equiv.swap x.2.castSucc x.2.succ, x.2) = f x := by
    intro x
    simp only [hf]
    congr 1
    funext j
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap, LLFPB5_aux_E1P3_nu_swap]
  have hTm_Tp : ∑ x ∈ Tm, f x = ∑ x ∈ Tp, f x := by
    refine Finset.sum_bij' (fun x _ => (x.1 * Equiv.swap x.2.castSucc x.2.succ, x.2))
      (fun x _ => (x.1 * Equiv.swap x.2.castSucc x.2.succ, x.2)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hTm, hTp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hswap_mem x hx
    · intro x hx
      simp only [hTm, hTp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hswap_mem' x hx
    · intro x _
      exact hswap_inv x
    · intro x _
      exact hswap_inv x
    · intro x _
      exact (hswap_val x).symm
  have hcard_eq : Tm.card = Tp.card := by
    refine Finset.card_bij' (fun x _ => (x.1 * Equiv.swap x.2.castSucc x.2.succ, x.2))
      (fun x _ => (x.1 * Equiv.swap x.2.castSucc x.2.succ, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [hTm, hTp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hswap_mem x hx
    · intro x hx
      simp only [hTm, hTp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hswap_mem' x hx
    · intro x _
      exact hswap_inv x
    · intro x _
      exact hswap_inv x
  -- the chart map from the positive faces
  have hTp_P : ∑ x ∈ Tp, f x = ∑ q : HamN.PairIdx (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
      H (fun j => τ (LLFPB5_aux_E1P3_g q j)) := by
    have hprod : (∑ q : HamN.PairIdx (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
        H (fun j => τ (LLFPB5_aux_E1P3_g q j))) =
        ∑ z : HamN.PairIdx (n + 2) × Equiv.Perm (Fin (n + 1)),
          H (fun j => z.2 (LLFPB5_aux_E1P3_g z.1 j)) :=
      (Fintype.sum_prod_type (fun z : HamN.PairIdx (n + 2) × Equiv.Perm (Fin (n + 1)) =>
        H (fun j => z.2 (LLFPB5_aux_E1P3_g z.1 j)))).symm
    rw [hprod]
    have hcardP : Fintype.card (HamN.PairIdx (n + 2) × Equiv.Perm (Fin (n + 1))) ≤ Tp.card := by
      have h1 := LLFPB5_aux_E1P3_pair_card (n + 2)
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
      have h2 : Fintype.card (Equiv.Perm (Fin (n + 2))) = (n + 2) * (n + 1).factorial := by
        rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
      rw [h2] at hcardsplit
      have h3 : 2 * Tp.card = (n + 2) * (n + 1).factorial * (n + 1) := by omega
      have h4 : 2 * (Fintype.card (HamN.PairIdx (n + 2)) * (n + 1).factorial) =
          (n + 2) * (n + 1).factorial * (n + 1) := by
        have : 2 * Fintype.card (HamN.PairIdx (n + 2)) = (n + 2) * (n + 1) := by
          simpa using h1
        calc 2 * (Fintype.card (HamN.PairIdx (n + 2)) * (n + 1).factorial)
            = (2 * Fintype.card (HamN.PairIdx (n + 2))) * (n + 1).factorial := by ring
          _ = (n + 2) * (n + 1) * (n + 1).factorial := by rw [this]
          _ = (n + 2) * (n + 1).factorial * (n + 1) := by ring
      omega
    have hmem : ∀ x ∈ Tp, x.1 x.2.castSucc < x.1 x.2.succ := by
      intro x hx
      simpa [hTp] using hx
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Tp)
      (t := (Finset.univ : Finset (HamN.PairIdx (n + 2) × Equiv.Perm (Fin (n + 1)))))
      (fun x hx => LLFPB5_aux_E1P3_theta x.1 x.2 (hmem x hx))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ a₂ ha₁ ha₂ he => by
        have := LLFPB5_aux_E1P3_theta_inj _ _ _ _ _ _ he
        exact Prod.ext this.1 this.2)
      (by simpa using hcardP)
    refine Finset.sum_bij (fun x hx => LLFPB5_aux_E1P3_theta x.1 x.2 (hmem x hx))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ ha₁ a₂ ha₂ he => by
        have := LLFPB5_aux_E1P3_theta_inj _ _ _ _ _ _ he
        exact Prod.ext this.1 this.2)
      (fun b hb => by
        obtain ⟨a, ha, hab⟩ := hsurj b hb
        exact ⟨a, ha, hab.symm⟩)
      (fun x hx => ?_)
    simp only [hf]
    congr 1
    exact LLFPB5_aux_E1P3_theta_fun x.1 x.2 (hmem x hx)
  rw [hLHS, hsplit, hTm_Tp, hTp_P]
  ring



theorem LLFPB5_aux_E1P3_trans_eq (L : ℝ) (N : ℕ) :
    transferCoordinateMeasure L N =
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict (LLFPB4_B5_box L N) := by
  unfold transferCoordinateMeasure transferIntervalMeasure
  rw [LLFPB5_aux_E1P3_box_eq, Measure.restrict_pi_pi]

theorem LLFPB5_aux_E1P3_simplex_subset_box {N : ℕ} (L : ℝ) :
    LLFPB4_B5_simplex (-L / 2) (L / 2) N ⊆ LLFPB4_B5_box L N :=
  fun x hx j => ⟨(hx.2 j).1.le, (hx.2 j).2.le⟩

theorem LLFPB5_aux_E1P3_cell_integral {N : ℕ} (L : ℝ) (F : (Fin N → ℝ) → ℂ)
    (σ : Equiv.Perm (Fin N)) :
    (∫ x in LLFPB4_B5_chamberCell L σ, F x ∂transferCoordinateMeasure L N) =
      ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N, F (y ∘ σ.symm)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (α := fun _ : Fin N => ℝ) (fun _ : Fin N => transferIntervalMeasure L) σ
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ with he
  have he_apply : ∀ (x' : Fin N → ℝ) (j : Fin N), e x' j = x' (σ.symm j) := by
    intro x' j
    have := MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ : Fin N => ℝ) x' (σ.symm j)
    simpa using this
  have hcell_meas : MeasurableSet (LLFPB4_B5_chamberCell L σ) :=
    (LLFPB5_aux_E1P3_simplex_meas _ _ _).preimage
      (Measurable.of_eval fun j => measurable_pi_apply (σ j))
  rw [← integral_indicator hcell_meas]
  have h1 := hmp.integral_comp' ((LLFPB4_B5_chamberCell L σ).indicator F)
  have h2 : ∀ x' : Fin N → ℝ, (LLFPB4_B5_chamberCell L σ).indicator F (e x') =
      (LLFPB4_B5_simplex (-L / 2) (L / 2) N).indicator (fun y => F (y ∘ σ.symm)) x' := by
    intro x'
    have hfun : e x' = x' ∘ σ.symm := funext (he_apply x')
    by_cases hx : x' ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N
    · have : e x' ∈ LLFPB4_B5_chamberCell L σ := by
        show (e x') ∘ σ ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N
        rw [hfun]
        have : (x' ∘ σ.symm) ∘ σ = x' := by funext i; simp
        rw [this]; exact hx
      rw [Set.indicator_of_mem this, Set.indicator_of_mem hx, hfun]
    · have : e x' ∉ LLFPB4_B5_chamberCell L σ := by
        intro h
        apply hx
        have h' : (e x') ∘ σ ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N := h
        rw [hfun] at h'
        have : (x' ∘ σ.symm) ∘ σ = x' := by funext i; simp
        rwa [this] at h'
      rw [Set.indicator_of_notMem this, Set.indicator_of_notMem hx]
  simp only [h2] at h1
  rw [← h1, integral_indicator (LLFPB5_aux_E1P3_simplex_meas _ _ _)]
  change (∫ x in LLFPB4_B5_simplex (-L / 2) (L / 2) N, F (x ∘ σ.symm)
    ∂transferCoordinateMeasure L N) = _
  rw [LLFPB5_aux_E1P3_trans_eq, Measure.restrict_restrict (LLFPB5_aux_E1P3_simplex_meas _ _ _),
    Set.inter_eq_left.2 (LLFPB5_aux_E1P3_simplex_subset_box L)]

theorem LLFPB5_aux_E1P3_partition_integral {N : ℕ} (L : ℝ) (hL : 0 < L)
    (F : (Fin N → ℝ) → ℂ) (hF : Continuous F) :
    (∫ x, F x ∂transferCoordinateMeasure L N) =
      ∑ τ : Equiv.Perm (Fin N), ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N, F (y ∘ τ)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  obtain ⟨hdisj, hmeas, hae⟩ := LLFPB4_B5_chamber_partition (N := N) L hL
  have hint : Integrable F (transferCoordinateMeasure L N) := by
    rw [LLFPB5_aux_E1P3_trans_eq]
    exact hF.continuousOn.integrableOn_compact (LLFPB5_aux_E1P2_box_compact L)
  have hunion : ∀ᵐ x ∂transferCoordinateMeasure L N, x ∈ ⋃ σ, LLFPB4_B5_chamberCell L σ := by
    filter_upwards [hae] with x hx
    obtain ⟨σ, hσ, _⟩ := hx
    exact Set.mem_iUnion.2 ⟨σ, hσ⟩
  have h1 : (∫ x, F x ∂transferCoordinateMeasure L N) =
      ∫ x in ⋃ σ, LLFPB4_B5_chamberCell L σ, F x ∂transferCoordinateMeasure L N := by
    rw [Measure.restrict_eq_self_of_ae_mem hunion]
  rw [h1, integral_iUnion hmeas (fun σ τ hστ => hdisj σ τ hστ) hint.integrableOn, tsum_fintype]
  simp only [LLFPB5_aux_E1P3_cell_integral]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun σ => rfl)

theorem LLFPB5_aux_E1P3_realDiag_eq {n : ℕ} (q : HamN.PairIdx (n + 2)) (t : ℝ)
    (w : Fin (n + 1) → ℝ) :
    LLFPB4_B5_realDiag q (Fin.insertNth q.1.2 t w) = fun j => w (LLFPB5_aux_E1P3_g q j) := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove q.1.2 j with rfl | ⟨i, rfl⟩
  · unfold LLFPB4_B5_realDiag
    rw [Function.update_self, LLFPB5_aux_E1P3_g_same, ← LLFPB5_aux_E1P3_aidx_spec q,
      Fin.insertNth_apply_succAbove]
  · unfold LLFPB4_B5_realDiag
    rw [Function.update_of_ne (Fin.succAbove_ne _ _), Fin.insertNth_apply_succAbove,
      LLFPB5_aux_E1P3_g_succAbove]

theorem LLFPB5_aux_E1P3_diag_integral (n : ℕ) (L : ℝ) (hL : 0 < L)
    (G : (Fin (n + 2) → ℝ) → ℂ) (q : HamN.PairIdx (n + 2)) :
    (∫ x, G (LLFPB4_B5_realDiag q x) ∂transferCoordinateMeasure L (n + 2)) =
      (L : ℂ) * ∫ w, G (fun j => w (LLFPB5_aux_E1P3_g q j))
        ∂transferCoordinateMeasure L (n + 1) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) q.1.2 with he
  have hmp : MeasurePreserving e (transferCoordinateMeasure L (n + 2))
      ((transferIntervalMeasure L).prod (transferCoordinateMeasure L (n + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => transferIntervalMeasure L) q.1.2
  have hsymm : ∀ r : ℝ × (Fin (n + 1) → ℝ), e.symm r = Fin.insertNth q.1.2 r.1 r.2 := by
    intro r
    rw [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  have h1 : (∫ x, G (LLFPB4_B5_realDiag q x) ∂transferCoordinateMeasure L (n + 2)) =
      ∫ r, G (LLFPB4_B5_realDiag q (e.symm r)) ∂((transferIntervalMeasure L).prod
        (transferCoordinateMeasure L (n + 1))) := by
    rw [← hmp.integral_comp' (fun r => G (LLFPB4_B5_realDiag q (e.symm r)))]
    simp only [MeasurableEquiv.symm_apply_apply]
  rw [h1]
  have h2 : ∀ r : ℝ × (Fin (n + 1) → ℝ), G (LLFPB4_B5_realDiag q (e.symm r)) =
      (fun _ : ℝ => (1 : ℂ)) r.1 * (fun w => G (fun j => w (LLFPB5_aux_E1P3_g q j))) r.2 := by
    intro r
    rw [hsymm, LLFPB5_aux_E1P3_realDiag_eq]
    simp
  simp_rw [h2]
  have key := integral_prod_mul (μ := transferIntervalMeasure L)
    (ν := transferCoordinateMeasure L (n + 1)) (fun _ : ℝ => (1 : ℂ))
    (fun w => G (fun j => w (LLFPB5_aux_E1P3_g q j)))
  beta_reduce at key
  rw [key]
  congr 1
  simp only [integral_const, smul_eq_mul, mul_one]
  have : (transferIntervalMeasure L).real Set.univ = L := by
    unfold transferIntervalMeasure
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith)]
    ring
  simp [this]



theorem LLFPB5_aux_E1P3_face_main
    (n : ℕ) (L : ℝ) (hL : 0 < L)
    (G : (Fin (n + 2) → ℝ) → ℂ) (hG : Continuous G) :
    (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
      ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
        G (LLFPB4_B5_physicalFace n σ p y)
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ((2 / L : ℝ) : ℂ) *
      ∑ q : HamN.PairIdx (n + 2),
        ∫ x, G (LLFPB4_B5_realDiag q x) ∂transferCoordinateMeasure L (n + 2) := by
  have hcont_phys : ∀ (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 1)),
      Continuous (fun y : Fin (n + 1) → ℝ => G (LLFPB4_B5_physicalFace n σ p y)) := by
    intro σ p
    have : (fun y : Fin (n + 1) → ℝ => G (LLFPB4_B5_physicalFace n σ p y)) =
        fun y => G (fun j => y (LLFPB5_aux_E1P3_nu p (σ.symm j))) := by
      funext y; rw [LLFPB5_aux_E1P3_phys_eq]
    rw [this]
    exact hG.comp (continuous_pi fun j => continuous_apply _)
  have hcont_Fq : ∀ (q : HamN.PairIdx (n + 2)),
      Continuous (fun w : Fin (n + 1) → ℝ => G (fun j => w (LLFPB5_aux_E1P3_g q j))) :=
    fun q => hG.comp (continuous_pi fun j => continuous_apply _)
  have hcont_Fqt : ∀ (q : HamN.PairIdx (n + 2)) (τ : Equiv.Perm (Fin (n + 1))),
      Continuous (fun y : Fin (n + 1) → ℝ =>
        G (fun j => y (τ (LLFPB5_aux_E1P3_g q j)))) :=
    fun q τ => hG.comp (continuous_pi fun j => continuous_apply _)
  have hS : MeasurableSet (LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1)) :=
    LLFPB5_aux_E1P3_simplex_meas _ _ _
  -- the integrand identity
  have hpt : ∀ y : Fin (n + 1) → ℝ,
      (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
        G (LLFPB4_B5_physicalFace n σ p y)) =
      2 * ∑ q : HamN.PairIdx (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
        G (fun j => y (τ (LLFPB5_aux_E1P3_g q j))) := by
    intro y
    have := LLFPB5_aux_E1P3_face_count n (fun f => G (fun j => y (f j)))
    simp only [LLFPB5_aux_E1P3_phys_eq]
    exact this
  have hL1 : (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
      ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
        G (LLFPB4_B5_physicalFace n σ p y)
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
      ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
        (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
          G (LLFPB4_B5_physicalFace n σ p y))
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) := by
    rw [integral_finset_sum _ (fun σ _ => LLFPB5_aux_E1P3_integrableOn_simplex _ _ _
      (continuous_finset_sum _ fun p _ => hcont_phys σ p))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [integral_finset_sum _ (fun p _ => LLFPB5_aux_E1P3_integrableOn_simplex _ _ _
      (hcont_phys σ p))]
  have hL2 : (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
        (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
          G (LLFPB4_B5_physicalFace n σ p y))
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
      2 * ∑ q : HamN.PairIdx (n + 2), ∑ τ : Equiv.Perm (Fin (n + 1)),
        ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
          G (fun j => y (τ (LLFPB5_aux_E1P3_g q j)))
          ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) := by
    simp_rw [hpt]
    rw [integral_const_mul]
    congr 1
    rw [integral_finset_sum _ (fun q _ => LLFPB5_aux_E1P3_integrableOn_simplex _ _ _
      (continuous_finset_sum _ fun τ _ => hcont_Fqt q τ))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_finset_sum _ (fun τ _ => LLFPB5_aux_E1P3_integrableOn_simplex _ _ _
      (hcont_Fqt q τ))]
  have hq : ∀ q : HamN.PairIdx (n + 2),
      (∑ τ : Equiv.Perm (Fin (n + 1)),
        ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
          G (fun j => y (τ (LLFPB5_aux_E1P3_g q j)))
          ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
      ∫ w, G (fun j => w (LLFPB5_aux_E1P3_g q j)) ∂transferCoordinateMeasure L (n + 1) := by
    intro q
    exact (LLFPB5_aux_E1P3_partition_integral L hL _ (hcont_Fq q)).symm
  rw [hL1, hL2]
  simp_rw [hq, LLFPB5_aux_E1P3_diag_integral n L hL G]
  rw [← Finset.mul_sum]
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
  push_cast
  field_simp
-- AUX-END LLFPB4_B5_internal_face_integral_partition
theorem LLFPB4_B5_internal_face_integral_partition
    (n : ℕ) (L : ℝ) (hL : 0 < L)
    (G : (Fin (n + 2) → ℝ) → ℂ) (hG : Continuous G) :
    (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
      ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
        G (LLFPB4_B5_physicalFace n σ p y)
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ((2 / L : ℝ) : ℂ) *
      ∑ q : HamN.PairIdx (n + 2),
        ∫ x, G (LLFPB4_B5_realDiag q x) ∂transferCoordinateMeasure L (n + 2) := by
  exact LLFPB5_aux_E1P3_face_main n L hL G hG

-- B4-0012-325
theorem LLFPB4_B5_box_first_derivative_ibp
    {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (p : Fin N) (φ : (Fin N → ℝ) → ℂ)
    (Dφ : (Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] ℂ))
    (hφ : Continuous φ) (hDφ : Continuous Dφ)
    (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (hperiod : ∀ (a : Fin N) (x : Fin N → ℝ), x ∈ LLFPB4_B5_box L N →
      φ (Function.update x a (-L / 2)) = φ (Function.update x a (L / 2))) :
    (∫ x in LLFPB4_B5_box L N,
      conj (Dφ x (Pi.single p 1)) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
    -(∫ x in LLFPB4_B5_box L N,
      conj (φ x) * LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ))
        (fun j => (k j : ℂ)) p x
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) := by
  cases N with
  | zero => exact p.elim0
  | succ n => exact LLFPB5_aux_E1P3_ibp L ε hL hε k hB p φ Dφ hφ hDφ hdφ hperiod

-- B4-0012-332
-- NEW: flat-coordinate boundary flux, no Euclidean surface measure.
def LLFPB4_B5_simplexFlux (n : ℕ) (α β : ℝ)
    (φ : (Fin (n + 1) → ℝ) → ℂ)
    (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ) : ℂ :=
  ∑ p : Fin (n + 1), ∫ y in LLFPB4_B5_simplex α β n,
    (conj (φ (LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y))) *
        V p (LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y)) -
     conj (φ (LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y))) *
        V p (LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y)))
    ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))
theorem LLFPB4_B5_chamber_second_ibp
    (n : ℕ) (α β : ℝ) (hαβ : α < β) (h : ℂ) (K : Fin (n + 1) → ℂ)
    (φ : (Fin (n + 1) → ℝ) → ℂ)
    (Dφ : (Fin (n + 1) → ℝ) → ((Fin (n + 1) → ℝ) →L[ℝ] ℂ))
    (hφ : Continuous φ) (hDφ : Continuous Dφ)
    (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x) :
    (∑ p : Fin (n + 1), ∫ x in LLFPB4_B5_simplex α β (n + 1),
      conj (Dφ x (Pi.single p 1)) * LLFPB4_B5_dChi h K p x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    (∑ a, K a ^ 2) *
      (∫ x in LLFPB4_B5_simplex α β (n + 1), conj (φ x) * LLFPB4_chi h K x
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) +
    LLFPB4_B5_simplexFlux n α β φ (LLFPB4_B5_dChi h K) := by
  have hS := LLFPB5_aux_E1P3_simplex_meas α β (n + 1)
  have hI2 : ∀ p : Fin (n + 1), IntegrableOn (fun x : Fin (n + 1) → ℝ =>
      conj (φ x) * LLFPB4_B5_ddChi h K p x) (LLFPB4_B5_simplex α β (n + 1))
      (Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) := fun p =>
    LLFPB5_aux_E1P3_integrableOn_simplex α β _
      ((Complex.continuous_conj.comp hφ).mul (LLFPB5_aux_E1P3_ddChi_cont h K p))
  have hB : (∑ p : Fin (n + 1), ∫ x in LLFPB4_B5_simplex α β (n + 1),
        conj (φ x) * LLFPB4_B5_ddChi h K p x
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
      -((∑ a, K a ^ 2) *
        (∫ x in LLFPB4_B5_simplex α β (n + 1), conj (φ x) * LLFPB4_chi h K x
          ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)))) := by
    rw [← integral_finset_sum _ (fun p _ => hI2 p), ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun hS (fun x _ => ?_)
    have h311 := (LLFPB4_B5_chamber_derivatives h K x).2
    rw [← Finset.mul_sum]
    linear_combination (-(conj (φ x))) * h311
  have hA : ∀ p : Fin (n + 1), (∫ x in LLFPB4_B5_simplex α β (n + 1),
        conj (Dφ x (Pi.single p 1)) * LLFPB4_B5_dChi h K p x
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
      (∫ y in LLFPB4_B5_simplex α β n,
        (conj (φ (LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y))) *
            LLFPB4_B5_dChi h K p (LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y)) -
         conj (φ (LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y))) *
            LLFPB4_B5_dChi h K p (LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y)))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) -
      (∫ x in LLFPB4_B5_simplex α β (n + 1), conj (φ x) * LLFPB4_B5_ddChi h K p x
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) := fun p => by
    rw [← LLFPB5_aux_E1P3_second_p α β hαβ h K φ Dφ hφ hDφ hdφ p]
    ring
  rw [Finset.sum_congr rfl (fun p _ => hA p), Finset.sum_sub_distrib, hB]
  unfold LLFPB4_B5_simplexFlux
  ring

-- B4-0012-333
theorem LLFPB4_B5_two_side_collision_flux
    (n : ℕ) (L ε : ℝ) (hL : 0 < L)
    (K : Fin (n + 2) → ℂ) (p : Fin (n + 2)) (hp : p.val + 1 < n + 2)
    (φ : (Fin (n + 2) → ℝ) → ℂ) (hφ : Continuous φ) :
    (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
      2 * conj (φ (LLFPB4_B5_dupFace n p hp y)) *
        (LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) K p (LLFPB4_B5_dupFace n p hp y) -
         LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) K ⟨p.val + 1, hp⟩
           (LLFPB4_B5_dupFace n p hp y))
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    (-2 * (ε : ℂ)) *
      (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
        conj (φ (LLFPB4_B5_dupFace n p hp y)) *
          LLFPB4_chi (Complex.I * (ε : ℂ)) K (LLFPB4_B5_dupFace n p hp y)
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) := by
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hx : LLFPB4_B5_dupFace n p hp y p = LLFPB4_B5_dupFace n p hp y ⟨p.val + 1, hp⟩ := by
    simp [LLFPB4_B5_dupFace, LLFPB4_B5_insert]
  have h312 := LLFPB4_B5_contact_face ε K p hp (LLFPB4_B5_dupFace n p hp y) hx
  simp only
  linear_combination (-2 * conj (φ (LLFPB4_B5_dupFace n p hp y))) * h312

-- B4-0012-334
theorem LLFPB4_B5_outer_face_flux_cancel
    (n : ℕ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin (n + 1) → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (a : Fin (n + 1)) (φ : (Fin (n + 1) → ℝ) → ℂ)
    (hφ : Continuous φ)
    (hperiod : ∀ x ∈ LLFPB4_B5_box L (n + 1),
      φ (Function.update x a (-L / 2)) = φ (Function.update x a (L / 2))) :
    (∫ y, conj (φ (LLFPB4_B5_insert a y (L / 2))) *
      LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) a
        (LLFPB4_B5_insert a y (L / 2)) ∂transferCoordinateMeasure L n) -
    (∫ y, conj (φ (LLFPB4_B5_insert a y (-L / 2))) *
      LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) a
        (LLFPB4_B5_insert a y (-L / 2)) ∂transferCoordinateMeasure L n) = 0 := by
  rw [sub_eq_zero]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [LLFPB4_B5_generic_retained_outer_face n L hL] with y hy
  obtain ⟨hinj, hint⟩ := hy
  have e : ∀ t, LLFPB4_B5_insert a y t = Function.update (LLFPB4_B5_insert a y 0) a t :=
    fun t => LLFPB5_aux_E1P3_insert_update a y t
  have hx : ∀ j, j ≠ a → -L / 2 < LLFPB4_B5_insert a y 0 j ∧ LLFPB4_B5_insert a y 0 j < L / 2 := by
    intro j hj
    obtain ⟨i, hi⟩ := LLFPB5_aux_E1P3_insert_mem a y 0 j hj
    rw [hi]
    exact hint i
  have hd : ∀ i j, i ≠ a → j ≠ a → LLFPB4_B5_insert a y 0 i = LLFPB4_B5_insert a y 0 j → i = j :=
    fun i j hi hj h => LLFPB5_aux_E1P3_insert_inj a y 0 hinj i j hi hj h
  have hbox : LLFPB4_B5_insert a y 0 ∈ LLFPB4_B5_box L (n + 1) := by
    intro j
    by_cases hj : j = a
    · rw [hj, LLFPB5_aux_E1P3_insert_self]
      constructor <;> linarith
    · exact ⟨(hx j hj).1.le, (hx j hj).2.le⟩
  have h316 := LLFPB4_B5_sorted_box_face_gradients n L ε hL hε k hB a a (LLFPB4_B5_insert a y 0) hx hd
  have hφ := hperiod (LLFPB4_B5_insert a y 0) hbox
  rw [e (L / 2), e (-L / 2), ← hφ, ← h316]

end LiebLiniger.FixedPeriod.Quantum
