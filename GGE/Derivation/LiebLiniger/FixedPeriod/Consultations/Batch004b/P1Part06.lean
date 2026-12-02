/-
Batch004b P1 statement skeleton, Part 06 of 09 (support-only, not rooted, no node credit).
Pieces: 52, 53, 54, 55, 56, 57, 115, 58, 61, 59, 119, 60, 62, 117, 118, 63
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part01
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part02
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part03
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part04

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/- B4-0014-52: Collision-free occupancy mass and output vacancy count -/
-- NEW (proposed)
def LLFPB4_emptyOutputs {n : ℕ} (c : LLFPB4_ARaw n) : Finset (Fin n) :=
  Finset.univ.filter (fun p => (LLFPB4_occupants c (p.val+1)).card = 0)

-- NEW (proposed)
theorem LLFPB4_aux_dest_le {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c) (i : Fin n) :
    LLFPB4_dest c i ≤ i.val + 1 := by
  unfold LLFPB4_dest
  by_cases hi : i ∈ c.selected
  · have := (hc.1 i hi).2
    simp only [hi, if_true]
    split_ifs <;> omega
  · simp [hi]

theorem LLFPB4_aux_dest_sel {n : ℕ} (c : LLFPB4_ARaw n) (i : Fin n) (hi : i ∈ c.selected) :
    LLFPB4_dest c i = (c.gap i).val + (if c.upper i = true then 1 else 0) := by
  simp [LLFPB4_dest, hi]

theorem LLFPB4_aux_dest_unsel {n : ℕ} (c : LLFPB4_ARaw n) (i : Fin n) (hi : i ∉ c.selected) :
    LLFPB4_dest c i = i.val + 1 := by
  simp [LLFPB4_dest, hi]

theorem LLFPB4_aux_mem_occupants {n : ℕ} (c : LLFPB4_ARaw n) (v : ℕ) (i : Fin n) :
    i ∈ LLFPB4_occupants c v ↔ LLFPB4_dest c i = v := by
  simp [LLFPB4_occupants]

theorem LLFPB4_aux_dest_ge_pred {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c) (i : Fin n)
    (hi : i ∈ c.selected) : LLFPB4_predNode c.selected i ≤ LLFPB4_dest c i := by
  have := (hc.1 i hi).1
  rw [LLFPB4_aux_dest_sel c i hi]
  split_ifs <;> omega

theorem LLFPB4_aux_dest_inj {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c)
    (hf : LLFPB4_Free c) (i j : Fin n) (h : LLFPB4_dest c i = LLFPB4_dest c j) : i = j := by
  by_contra hne
  have hle := LLFPB4_aux_dest_le c hc i
  have hin := i.isLt
  rcases Nat.eq_zero_or_pos (LLFPB4_dest c i) with h0 | hpos
  · have hcard := (LLFPB4_boundary_occupancy n c hc).1
    have hi : i ∈ LLFPB4_occupants c 0 := (LLFPB4_aux_mem_occupants c 0 i).mpr h0
    have hj : j ∈ LLFPB4_occupants c 0 := (LLFPB4_aux_mem_occupants c 0 j).mpr (h ▸ h0)
    exact hne (Finset.card_le_one.mp hcard i hi j hj)
  · have hq : LLFPB4_dest c i - 1 < n := by omega
    have hi : i ∈ LLFPB4_occupants c ((⟨LLFPB4_dest c i - 1, hq⟩ : Fin n).val + 1) :=
      (LLFPB4_aux_mem_occupants c _ i).mpr (by simp only []; omega)
    have hj : j ∈ LLFPB4_occupants c ((⟨LLFPB4_dest c i - 1, hq⟩ : Fin n).val + 1) :=
      (LLFPB4_aux_mem_occupants c _ j).mpr (by simp only []; omega)
    exact hne (Finset.card_le_one.mp (hf ⟨LLFPB4_dest c i - 1, hq⟩) i hi j hj)

theorem LLFPB4_free_vacancy_count (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c) :
    (LLFPB4_emptyOutputs c).card = (LLFPB4_occupants c 0).card ∧
    LLFPB4_emptyOutputs c ⊆ c.selected
  := by
  constructor
  · have hmass := LLFPB4_occupancy_mass n c hc
    rw [Fin.sum_univ_succ] at hmass
    simp only [Fin.val_zero, Fin.val_succ] at hmass
    have h1 : ∀ p : Fin n, (LLFPB4_occupants c (p.val+1)).card +
        (if (LLFPB4_occupants c (p.val+1)).card = 0 then 1 else 0) = 1 := by
      intro p
      have := hf p
      split_ifs with h0 <;> omega
    have h2 := Finset.sum_congr rfl (fun p (_ : p ∈ (Finset.univ : Finset (Fin n))) => h1 p)
    rw [Finset.sum_add_distrib] at h2
    have h3 : (LLFPB4_emptyOutputs c).card =
        ∑ p : Fin n, (if (LLFPB4_occupants c (p.val+1)).card = 0 then 1 else 0) := by
      unfold LLFPB4_emptyOutputs
      rw [Finset.card_filter]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    omega
  · intro p hp
    by_contra hps
    unfold LLFPB4_emptyOutputs at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hmem : p ∈ LLFPB4_occupants c (p.val+1) :=
      (LLFPB4_aux_mem_occupants c _ p).mpr (LLFPB4_aux_dest_unsel c p hps)
    rw [Finset.card_eq_zero] at hp
    rw [hp] at hmem
    exact absurd hmem (Finset.notMem_empty _)



/- B4-0014-53: No boundary occupant forces every selected endpoint upper -/
-- RECONCILE Consultations/Batch003/EndpointConfigStatements (statement-only, open): noBoundary_A.
-- NEW (proposed)
theorem LLFPB4_aux_noboundary_dest {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c)
    (hf : LLFPB4_Free c) (hb : LLFPB4_occupants c 0 = ∅) :
    ∀ m : ℕ, ∀ i : Fin n, i.val = m → LLFPB4_dest c i = m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hle := LLFPB4_aux_dest_le c hc i
    have hne0 : LLFPB4_dest c i ≠ 0 := by
      intro h0
      have : i ∈ LLFPB4_occupants c 0 := (LLFPB4_aux_mem_occupants c 0 i).mpr h0
      rw [hb] at this
      exact absurd this (Finset.notMem_empty _)
    by_contra hneq
    have hjm : LLFPB4_dest c i - 1 < m := by omega
    have hjn : LLFPB4_dest c i - 1 < n := by omega
    have hih := ih (LLFPB4_dest c i - 1) hjm ⟨LLFPB4_dest c i - 1, hjn⟩ rfl
    have hij := LLFPB4_aux_dest_inj c hc hf i ⟨LLFPB4_dest c i - 1, hjn⟩ (by omega)
    have := congrArg Fin.val hij
    simp only [] at this
    omega

theorem LLFPB4_no_boundary_all_upper (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c)
    (hb : LLFPB4_occupants c 0 = ∅) :
    ∀ i ∈ c.selected, (c.gap i).val = i.val ∧ c.upper i = true
  := by
  intro i hi
  have hd := LLFPB4_aux_noboundary_dest c hc hf hb i.val i rfl
  have hg := (hc.1 i hi).2
  rw [LLFPB4_aux_dest_sel c i hi] at hd
  cases hu : c.upper i
  · simp only [hu] at hd
    simp at hd
    omega
  · simp only [hu] at hd
    simp at hd
    exact ⟨by omega, rfl⟩



/- B4-0014-54: No-boundary configurations are subsets times output permutations -/
-- NEW (proposed): pair-to-config map; its image is exactly valid free/no-boundary data.
def LLFPB4_mainRaw {n : ℕ} (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) : LLFPB4_ARaw n :=
  { selected := I
    gap := fun i => if i ∈ I then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else 0
    upper := fun i => decide (i ∈ I)
    label := σ }

def LLFPB4_mainDecode {n : ℕ} (c : LLFPB4_ARaw n) :
    Finset (Fin n) × Equiv.Perm (Fin n) := (c.selected,c.label)

-- NEW (proposed)
theorem LLFPB4_aux_main_dest {n : ℕ} (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    LLFPB4_dest (LLFPB4_mainRaw I σ) j = j.val + 1 := by
  unfold LLFPB4_dest LLFPB4_mainRaw
  by_cases hj : j ∈ I <;> simp [hj]

theorem LLFPB4_main_construct (n : ℕ) (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    LLFPB4_AValid (LLFPB4_mainRaw I σ) ∧
    LLFPB4_Free (LLFPB4_mainRaw I σ) ∧
    LLFPB4_occupants (LLFPB4_mainRaw I σ) 0 = ∅ ∧
    LLFPB4_mainDecode (LLFPB4_mainRaw I σ) = (I,σ)

-- NEW (proposed)
  := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · constructor
    · intro i hi
      have hiI : i ∈ I := hi
      simp only [LLFPB4_mainRaw, hiI, if_true]
      exact ⟨LLFPB4_predNode_le n I i, le_refl _⟩
    · intro i hi
      have hi' : i ∉ I := hi
      simp [LLFPB4_mainRaw, hi']
  · intro p
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [LLFPB4_aux_mem_occupants, LLFPB4_aux_main_dest] at ha hb
    exact Fin.ext (by omega)
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [LLFPB4_aux_mem_occupants, LLFPB4_aux_main_dest] at ha
    omega


theorem LLFPB4_main_recover (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c)
    (hb : LLFPB4_occupants c 0 = ∅) :
    LLFPB4_mainRaw (LLFPB4_mainDecode c).1 (LLFPB4_mainDecode c).2 = c
  := by
  have h53 := LLFPB4_no_boundary_all_upper n c hc hf hb
  obtain ⟨sel, gp, up, lab⟩ := c
  simp only [LLFPB4_mainDecode, LLFPB4_mainRaw, LLFPB4_ARaw.mk.injEq, true_and]
  refine ⟨funext fun i => ?_, funext fun i => ?_, trivial⟩
  · by_cases hi : i ∈ sel
    · simp only [hi, if_true]
      exact Fin.ext (h53 i hi).1.symm
    · simp only [hi, if_false]
      exact (hc.2 i hi).1.symm
  · by_cases hi : i ∈ sel
    · simp only [hi, decide_true]
      exact (h53 i hi).2.symm
    · simp only [hi, decide_false]
      exact (hc.2 i hi).2.symm



/- B4-0014-55: Main-term subset sum is the product of shifted factors -/
-- NEW (proposed)
theorem LLFPB4_aux_main_slotKey_lt {n : ℕ} (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    LLFPB4_slotKey (LLFPB4_mainRaw I σ).selected (LLFPB4_mainRaw I σ).gap i <
      LLFPB4_slotKey (LLFPB4_mainRaw I σ).selected (LLFPB4_mainRaw I σ).gap j ↔ i < j := by
  unfold LLFPB4_slotKey LLFPB4_mainRaw
  rw [Fin.lt_def]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp only [hi, hj, if_true, if_false, Fin.val_mk] <;> omega

theorem LLFPB4_aux_main_rankNat {n : ℕ} (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    LLFPB4_rankNat (LLFPB4_mainRaw I σ).selected (LLFPB4_mainRaw I σ).gap i = i.val := by
  unfold LLFPB4_rankNat
  have : Finset.univ.filter (fun j => LLFPB4_slotKey (LLFPB4_mainRaw I σ).selected
      (LLFPB4_mainRaw I σ).gap j < LLFPB4_slotKey (LLFPB4_mainRaw I σ).selected
      (LLFPB4_mainRaw I σ).gap i) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
      LLFPB4_aux_main_slotKey_lt]
  rw [this]
  simp

theorem LLFPB4_aux_main_rankEquiv {n : ℕ} (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (hc : LLFPB4_AValid (LLFPB4_mainRaw I σ)) :
    LLFPB4_rankEquiv (LLFPB4_mainRaw I σ) hc = Equiv.refl _ := by
  ext i
  simp [LLFPB4_rankEquiv, LLFPB4_aux_main_rankNat]

theorem LLFPB4_aux_main_weight {n : ℕ} (h z : ℂ) (K : Fin n → ℂ) (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    LLFPB4_weight h z K (LLFPB4_mainRaw I σ) =
      LLFPB4_amp h K σ * (h ^ I.card *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), (z - K (σ i))) := by
  have hv := (LLFPB4_main_construct n I σ).1
  have hf0 : ((LLFPB4_mainRaw I σ).selected.filter
      (fun i => (LLFPB4_mainRaw I σ).upper i = false)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp [LLFPB4_mainRaw] at hi
  unfold LLFPB4_weight
  rw [hf0, LLFPB4_slotAmp_eq_amp n _ hv h K, LLFPB4_aux_main_rankEquiv]
  simp only [LLFPB4_mainRaw, Equiv.refl_symm, Equiv.refl_trans, pow_zero, mul_one]
  exact mul_assoc _ _ _

theorem LLFPB4_main_subset_sum (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) :
    ∑ I : Finset (Fin n), LLFPB4_weight h z K (LLFPB4_mainRaw I σ) =
      LLFPB4_amp h K σ * ∏ a : Fin n, (z-K a+h)
  := by
  simp_rw [LLFPB4_aux_main_weight]
  rw [← Finset.mul_sum]
  congr 1
  rw [← Equiv.prod_comp σ (fun a => z - K a + h)]
  have := Finset.prod_add (fun _ : Fin n => h) (fun a => z - K (σ a)) Finset.univ
  rw [Finset.prod_congr rfl (fun a _ => add_comm (z - K (σ a)) h), this]
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.prod_const, Finset.sdiff_eq_filter]



/- B4-0014-56: A boundary occupant determines one root and one empty output -/
-- NEW (proposed)
theorem LLFPB4_boundary_unique_data (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c)
    (hb : (LLFPB4_occupants c 0).Nonempty) :
    (∃! j : Fin n, LLFPB4_rootsAt c 0 = {j}) ∧
    (∃! p : Fin n, LLFPB4_emptyOutputs c = {p} ∧ p ∈ c.selected)
  := by
  obtain ⟨b, hbmem⟩ := hb
  have hcard1 : (LLFPB4_occupants c 0).card ≤ 1 := (LLFPB4_boundary_occupancy n c hc).1
  have hocc : LLFPB4_occupants c 0 = {b} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨hbmem, fun x hx => Finset.card_le_one.mp hcard1 x hx b hbmem⟩
  have hroot : LLFPB4_rootsAt c 0 = {c.label b} := by
    unfold LLFPB4_rootsAt
    rw [hocc, Finset.image_singleton]
  refine ⟨⟨c.label b, hroot, fun j hj => ?_⟩, ?_⟩
  · rw [hroot] at hj
    exact (Finset.singleton_inj.mp hj).symm
  · obtain ⟨hv1, hsub⟩ := LLFPB4_free_vacancy_count n c hc hf
    have hc1 : (LLFPB4_emptyOutputs c).card = 1 := by rw [hv1, hocc]; simp
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    refine ⟨p, ⟨hp, hsub (by rw [hp]; simp)⟩, fun q hq => ?_⟩
    rw [hp] at hq
    exact (Finset.singleton_inj.mp hq.1).symm



/- B4-0014-57: Boundary configurations force lower-before and upper-after threshold -/
-- RECONCILE Consultations/Batch003/EndpointConfigStatements (statement-only, open): boundary_A.
-- NEW (proposed)
theorem LLFPB4_aux_predNode_zero_iff {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    LLFPB4_predNode I i = 0 ↔ ∀ j ∈ I, ¬ j < i := by
  unfold LLFPB4_predNode
  constructor
  · intro h j hj hji
    have : j.val + 1 ≤ (I.filter (fun j => j < i)).sup (fun j => j.val + 1) :=
      Finset.le_sup (f := fun j : Fin n => j.val + 1) (Finset.mem_filter.mpr ⟨hj, hji⟩)
    omega
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro j hj
    have := Finset.mem_filter.mp hj
    exact absurd this.2 (h j this.1)

theorem LLFPB4_aux_predNode_ge {n : ℕ} (I : Finset (Fin n)) (i j : Fin n) (hj : j ∈ I)
    (hji : j < i) : j.val + 1 ≤ LLFPB4_predNode I i :=
  Finset.le_sup (f := fun j : Fin n => j.val + 1) (Finset.mem_filter.mpr ⟨hj, hji⟩)

theorem LLFPB4_aux_predNode_eq {n : ℕ} (I : Finset (Fin n)) (i j : Fin n) (hj : j ∈ I)
    (hji : j < i) (hmax : ∀ k ∈ I, k < i → k ≤ j) : LLFPB4_predNode I i = j.val + 1 := by
  apply le_antisymm
  · unfold LLFPB4_predNode
    apply Finset.sup_le
    intro k hk
    have := Finset.mem_filter.mp hk
    have := hmax k this.1 this.2
    rw [Fin.le_def] at this
    omega
  · exact LLFPB4_aux_predNode_ge I i j hj hji

theorem LLFPB4_aux_predNode_max {n : ℕ} (I : Finset (Fin n)) (i : Fin n)
    (h0 : LLFPB4_predNode I i ≠ 0) :
    ∃ j ∈ I, j < i ∧ LLFPB4_predNode I i = j.val + 1 ∧ ∀ k ∈ I, k < i → k ≤ j := by
  have hne : (I.filter (fun j => j < i)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    apply h0
    unfold LLFPB4_predNode
    simp [he]
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup _ hne (fun j : Fin n => j.val + 1)
  have hjm := Finset.mem_filter.mp hj
  refine ⟨j, hjm.1, hjm.2, hjs, fun k hk hki => ?_⟩
  have := LLFPB4_aux_predNode_ge I i k hk hki
  have h2 : LLFPB4_predNode I i = j.val + 1 := hjs
  rw [h2] at this
  rw [Fin.le_def]
  omega

theorem LLFPB4_boundary_threshold (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c)
    (hb : (LLFPB4_occupants c 0).Nonempty) (p : Fin n)
    (hp : LLFPB4_emptyOutputs c = {p}) :
    ∀ i ∈ c.selected,
      if i ≤ p then
        (c.gap i).val = LLFPB4_predNode c.selected i ∧ c.upper i = false
      else (c.gap i).val = i.val ∧ c.upper i = true
  := by
  obtain ⟨b, hbmem⟩ := hb
  have hbo := LLFPB4_boundary_occupancy n c hc
  have hb0 : LLFPB4_dest c b = 0 := (LLFPB4_aux_mem_occupants c 0 b).mp hbmem
  have hbsel : b ∈ c.selected := (hbo.2 b hbmem).1
  have hbmin : ∀ j ∈ c.selected, b ≤ j := (hbo.2 b hbmem).2.2.2
  have hsurj : ∀ q : Fin n, q ≠ p → ∃ j, LLFPB4_dest c j = q.val + 1 := by
    intro q hq
    by_contra hno
    have hno' : ∀ j, LLFPB4_dest c j ≠ q.val + 1 := fun j hj => hno ⟨j, hj⟩
    apply hq
    have hqmem : q ∈ LLFPB4_emptyOutputs c := by
      unfold LLFPB4_emptyOutputs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      exact hno' j ((LLFPB4_aux_mem_occupants c _ j).mp hj)
    rw [hp] at hqmem
    exact Finset.mem_singleton.mp hqmem
  -- Part A: above the threshold every output is the own upper endpoint
  have hA : ∀ k : ℕ, ∀ i : Fin n, n - i.val = k → p < i → LLFPB4_dest c i = i.val + 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hik hpi
      obtain ⟨j, hj⟩ := hsurj i hpi.ne'
      have hjle := LLFPB4_aux_dest_le c hc j
      have hij : i ≤ j := by
        rw [Fin.le_def]; omega
      rcases hij.lt_or_eq with hlt | heq
      · exfalso
        have hlt' := Fin.lt_def.mp hlt
        have hjn := j.isLt
        have := ih (n - j.val) (by omega) j rfl (lt_trans hpi hlt)
        omega
      · rw [← heq] at hj; exact hj
  -- Part B: at or below the threshold every selected endpoint is lower at the predecessor node
  have hB : ∀ m : ℕ, ∀ i : Fin n, i.val = m → i ∈ c.selected → i ≤ p →
      LLFPB4_dest c i = LLFPB4_predNode c.selected i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i him hisel hip
      by_cases h0 : LLFPB4_predNode c.selected i = 0
      · rw [h0]
        have hnone := (LLFPB4_aux_predNode_zero_iff c.selected i).mp h0
        have hbi : b = i := by
          rcases (hbmin i hisel).lt_or_eq with hlt | heq
          · exact absurd hlt (hnone b hbsel)
          · exact heq
        rw [← hbi]; exact hb0
      · obtain ⟨j, hjsel, hji, hpred, hjmax⟩ := LLFPB4_aux_predNode_max c.selected i h0
        have hjp : j ≠ p := (lt_of_lt_of_le hji hip).ne
        obtain ⟨k, hk⟩ := hsurj j hjp
        rw [hpred]
        have hkle := LLFPB4_aux_dest_le c hc k
        have hjk : j.val ≤ k.val := by omega
        by_cases hksel : k ∈ c.selected
        · have hkge := LLFPB4_aux_dest_ge_pred c hc k hksel
          rcases (Fin.le_def.mpr hjk).lt_or_eq with hjlt | hjeq
          · rcases lt_trichotomy k i with hki | hki | hki
            · exact absurd (hjmax k hksel hki) (not_le.mpr hjlt)
            · rw [← hki]; exact hk
            · exfalso
              have := LLFPB4_aux_predNode_ge c.selected k i hisel hki
              have := Fin.lt_def.mp hji
              have := Fin.lt_def.mp hki
              omega
          · exfalso
            rw [← hjeq] at hk
            have hjm : j.val < m := by have := Fin.lt_def.mp hji; omega
            have := ih j.val hjm j rfl hjsel (le_trans hji.le hip)
            have := LLFPB4_predNode_le n c.selected j
            omega
        · exfalso
          have := LLFPB4_aux_dest_unsel c k hksel
          have hkj : k = j := Fin.ext (by omega)
          exact hksel (hkj ▸ hjsel)
  intro i hi
  have hu0 := LLFPB4_aux_dest_sel c i hi
  by_cases hip : i ≤ p
  · rw [if_pos hip]
    have hd := hB i.val i rfl hi hip
    have hge := (hc.1 i hi).1
    rw [hu0] at hd
    cases hu : c.upper i
    · simp only [hu] at hd
      simp at hd
      exact ⟨hd, rfl⟩
    · simp only [hu] at hd
      simp at hd
      exfalso; omega
  · rw [if_neg hip]
    have hd := hA (n - i.val) i rfl (not_le.mp hip)
    have hle := (hc.1 i hi).2
    rw [hu0] at hd
    cases hu : c.upper i
    · simp only [hu] at hd
      simp at hd
      exfalso; omega
    · simp only [hu] at hd
      simp at hd
      exact ⟨by omega, rfl⟩



/- B4-0014-115: Explicit selected-prefix rotation and its slot values -/
-- NEW (proposed): right rotation of selected addresses at/below p.
def LLFPB4_prefixShift {n : ℕ} (I : Finset (Fin n)) (p : Fin n) : Equiv.Perm (Fin n) :=
  ((List.finRange n).filter (fun i => decide (i ∈ I ∧ i < p))).foldl
    (fun e i => (Equiv.swap i p).trans e) (Equiv.refl (Fin n))

-- NEW (proposed)
def LLFPB4_aux_S {n : ℕ} (p : Fin n) : List (Fin n) → Fin n → Fin n
  | [], x => x
  | a :: l, x => Equiv.swap a p (LLFPB4_aux_S p l x)

def LLFPB4_aux_L {n : ℕ} (I : Finset (Fin n)) (p : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∈ I ∧ i < p))

theorem LLFPB4_aux_L_mem {n : ℕ} (I : Finset (Fin n)) (p a : Fin n) :
    a ∈ LLFPB4_aux_L I p ↔ a ∈ I ∧ a < p := by
  simp [LLFPB4_aux_L]

theorem LLFPB4_aux_L_sorted {n : ℕ} (I : Finset (Fin n)) (p : Fin n) :
    (LLFPB4_aux_L I p).Pairwise (· < ·) := by
  unfold LLFPB4_aux_L
  exact (List.pairwise_lt_finRange n).filter _

theorem LLFPB4_aux_L_length {n : ℕ} (I : Finset (Fin n)) (p : Fin n) :
    (LLFPB4_aux_L I p).length = (I.filter (fun i => i < p)).card := by
  have hnd : (LLFPB4_aux_L I p).Nodup := (LLFPB4_aux_L_sorted I p).imp (fun h => h.ne)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp [LLFPB4_aux_L_mem]

theorem LLFPB4_aux_ps_eq_foldl {n : ℕ} (I : Finset (Fin n)) (p : Fin n) :
    LLFPB4_prefixShift I p =
      (LLFPB4_aux_L I p).foldl (fun e i => (Equiv.swap i p).trans e) (Equiv.refl _) := rfl

theorem LLFPB4_aux_foldl_apply {n : ℕ} (p : Fin n) (l : List (Fin n))
    (e : Equiv.Perm (Fin n)) (x : Fin n) :
    (l.foldl (fun e i => (Equiv.swap i p).trans e) e) x = e (LLFPB4_aux_S p l x) := by
  induction l generalizing e with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp [LLFPB4_aux_S]

theorem LLFPB4_aux_ps_apply {n : ℕ} (I : Finset (Fin n)) (p i : Fin n) :
    LLFPB4_prefixShift I p i = LLFPB4_aux_S p (LLFPB4_aux_L I p) i := by
  rw [LLFPB4_aux_ps_eq_foldl, LLFPB4_aux_foldl_apply]
  rfl

theorem LLFPB4_aux_S_fix {n : ℕ} (p : Fin n) (l : List (Fin n)) (x : Fin n)
    (hxl : x ∉ l) (hxp : x ≠ p) : LLFPB4_aux_S p l x = x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hxa : x ≠ a := fun h => hxl (by simp [h])
    have hxl' : x ∉ l := fun h => hxl (by simp [h])
    simp only [LLFPB4_aux_S]
    rw [ih hxl']
    exact Equiv.swap_apply_of_ne_of_ne hxa hxp

theorem LLFPB4_aux_S_spec {n : ℕ} (p : Fin n) (l : List (Fin n))
    (hsort : l.Pairwise (· < ·)) (hlt : ∀ a ∈ l, a < p) (x : Fin n) (hx : x ∈ l ∨ x = p) :
    (LLFPB4_aux_S p l x = p ∧ ∀ y ∈ l, ¬ y < x) ∨
    (∃ y ∈ l, y < x ∧ LLFPB4_aux_S p l x = y ∧ ∀ y' ∈ l, y' < x → y' ≤ y) := by
  induction l with
  | nil =>
    left
    rcases hx with hx | hx
    · simp at hx
    · rw [hx]; simp [LLFPB4_aux_S]
  | cons a l ih =>
    rw [List.pairwise_cons] at hsort
    obtain ⟨hal, hsort'⟩ := hsort
    have hap : a < p := hlt a (by simp)
    have hlt' : ∀ b ∈ l, b < p := fun b hb => hlt b (by simp [hb])
    have hanl : a ∉ l := fun h => lt_irrefl a (hal a h)
    by_cases hxa : x = a
    · rw [hxa]
      left
      have hfix : LLFPB4_aux_S p l a = a := LLFPB4_aux_S_fix p l a hanl hap.ne
      refine ⟨?_, ?_⟩
      · simp only [LLFPB4_aux_S, hfix]; exact Equiv.swap_apply_left _ _
      · intro y hy
        rcases List.mem_cons.mp hy with h | h
        · rw [h]; exact lt_irrefl _
        · exact not_lt.mpr (hal y h).le
    · have hx' : x ∈ l ∨ x = p := by
        rcases hx with hx | hx
        · rcases List.mem_cons.mp hx with h | h
          · exact absurd h hxa
          · exact Or.inl h
        · exact Or.inr hx
      have hxa_lt : a < x := by
        rcases hx' with h | h
        · exact hal x h
        · rw [h]; exact hap
      rcases ih hsort' hlt' hx' with ⟨hS, hno⟩ | ⟨y, hy, hyx, hS, hmax⟩
      · right
        refine ⟨a, by simp, hxa_lt, ?_, ?_⟩
        · simp only [LLFPB4_aux_S, hS]; exact Equiv.swap_apply_right _ _
        · intro y' hy' hy'x
          rcases List.mem_cons.mp hy' with h | h
          · rw [h]
          · exact absurd hy'x (hno y' h)
      · right
        have hya : a < y := hal y hy
        refine ⟨y, by simp [hy], hyx, ?_, ?_⟩
        · simp only [LLFPB4_aux_S, hS]
          exact Equiv.swap_apply_of_ne_of_ne hya.ne' (hlt' y hy).ne
        · intro y' hy' hy'x
          rcases List.mem_cons.mp hy' with h | h
          · rw [h]; exact hya.le
          · exact hmax y' h hy'x

theorem LLFPB4_prefixShift_values (n : ℕ) (I : Finset (Fin n))
    (p : Fin n) (hp : p ∈ I) (i : Fin n) :
    (if i ∈ I ∧ i ≤ p then
      if LLFPB4_predNode I i = 0 then LLFPB4_prefixShift I p i = p
      else (LLFPB4_prefixShift I p i).val+1 = LLFPB4_predNode I i
     else LLFPB4_prefixShift I p i = i)
  := by
  rw [LLFPB4_aux_ps_apply]
  have hmem := LLFPB4_aux_L_mem I p
  have hsort := LLFPB4_aux_L_sorted I p
  have hlt : ∀ a ∈ LLFPB4_aux_L I p, a < p := fun a ha => ((hmem a).mp ha).2
  by_cases hcase : i ∈ I ∧ i ≤ p
  · rw [if_pos hcase]
    have hx : i ∈ LLFPB4_aux_L I p ∨ i = p := by
      rcases hcase.2.lt_or_eq with h | h
      · exact Or.inl ((hmem i).mpr ⟨hcase.1, h⟩)
      · exact Or.inr h
    rcases LLFPB4_aux_S_spec p _ hsort hlt i hx with ⟨hS, hno⟩ | ⟨y, hy, hyi, hS, hmax⟩
    · have h0 : LLFPB4_predNode I i = 0 := by
        rw [LLFPB4_aux_predNode_zero_iff]
        intro k hk hki
        exact hno k ((hmem k).mpr ⟨hk, lt_of_lt_of_le hki hcase.2⟩) hki
      rw [if_pos h0]; exact hS
    · have hyI := ((hmem y).mp hy).1
      have hpred : LLFPB4_predNode I i = y.val + 1 := by
        apply LLFPB4_aux_predNode_eq I i y hyI hyi
        intro k hk hki
        exact hmax k ((hmem k).mpr ⟨hk, lt_of_lt_of_le hki hcase.2⟩) hki
      have hne : LLFPB4_predNode I i ≠ 0 := by omega
      rw [if_neg hne, hS, hpred]
  · rw [if_neg hcase]
    have hip : i ≠ p := fun h => hcase ⟨by rw [h]; exact hp, h.le⟩
    apply LLFPB4_aux_S_fix p _ i _ hip
    intro hi
    exact hcase ⟨((hmem i).mp hi).1, ((hmem i).mp hi).2.le⟩



/- B4-0014-58: Explicit inverse construction of threshold configurations -/
-- NEW (proposed): arbitrary selected subset containing the unique empty output.
def LLFPB4_thresholdRaw {n : ℕ} (I : Finset (Fin n))
    (p : Fin n) (σ : Equiv.Perm (Fin n)) : LLFPB4_ARaw n :=
  { selected := I
    gap := fun i => if i ∈ I then
      if i ≤ p then ⟨LLFPB4_predNode I i,
        lt_of_le_of_lt (LLFPB4_predNode_le n I i) (Nat.lt_succ_of_lt i.isLt)⟩
      else ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      else 0
    upper := fun i => decide (i ∈ I ∧ p < i)
    label := (LLFPB4_prefixShift I p).trans σ }

-- NEW (proposed)
theorem LLFPB4_aux_thr_dest {n : ℕ} (I : Finset (Fin n)) (p : Fin n) (σ : Equiv.Perm (Fin n))
    (hp : p ∈ I) (j : Fin n) :
    LLFPB4_dest (LLFPB4_thresholdRaw I p σ) j =
      if (j ∈ I ∧ j ≤ p ∧ LLFPB4_predNode I j = 0) then 0
      else (LLFPB4_prefixShift I p j).val + 1 := by
  have h115 := LLFPB4_prefixShift_values n I p hp j
  by_cases hI : j ∈ I
  · by_cases hjp : j ≤ p
    · have hd : LLFPB4_dest (LLFPB4_thresholdRaw I p σ) j = LLFPB4_predNode I j := by
        unfold LLFPB4_dest LLFPB4_thresholdRaw
        have : ¬ p < j := not_lt.mpr hjp
        simp [hI, hjp, this]
      rw [hd]
      rw [if_pos ⟨hI, hjp⟩] at h115
      by_cases h0 : LLFPB4_predNode I j = 0
      · rw [if_pos ⟨hI, hjp, h0⟩, h0]
      · rw [if_neg (fun h => h0 h.2.2)]
        rw [if_neg h0] at h115
        omega
    · have hd : LLFPB4_dest (LLFPB4_thresholdRaw I p σ) j = j.val + 1 := by
        unfold LLFPB4_dest LLFPB4_thresholdRaw
        have : p < j := not_le.mp hjp
        simp [hI, hjp, this]
      rw [if_neg (fun h => hjp h.2.1)]
      rw [if_neg (fun h => hjp h.2)] at h115
      rw [hd, h115]
  · have hd : LLFPB4_dest (LLFPB4_thresholdRaw I p σ) j = j.val + 1 := by
      unfold LLFPB4_dest LLFPB4_thresholdRaw
      simp [hI]
    rw [if_neg (fun h => hI h.1)]
    rw [if_neg (fun h => hI h.1)] at h115
    rw [hd, h115]

theorem LLFPB4_aux_thr_cond_iff {n : ℕ} (I : Finset (Fin n)) (p : Fin n) (hp : p ∈ I)
    (j : Fin n) :
    (j ∈ I ∧ j ≤ p ∧ LLFPB4_predNode I j = 0) ↔ j = (LLFPB4_prefixShift I p).symm p := by
  have hne : I.Nonempty := ⟨p, hp⟩
  have hmin : I.min' hne ∈ I ∧ I.min' hne ≤ p ∧ LLFPB4_predNode I (I.min' hne) = 0 := by
    refine ⟨Finset.min'_mem I hne, Finset.min'_le I p hp, ?_⟩
    rw [LLFPB4_aux_predNode_zero_iff]
    intro k hk
    exact not_lt.mpr (Finset.min'_le I k hk)
  have hps : ∀ j, (j ∈ I ∧ j ≤ p ∧ LLFPB4_predNode I j = 0) → LLFPB4_prefixShift I p j = p := by
    intro j hj
    have h115 := LLFPB4_prefixShift_values n I p hp j
    rw [if_pos ⟨hj.1, hj.2.1⟩, if_pos hj.2.2] at h115
    exact h115
  constructor
  · intro hj
    rw [Equiv.eq_symm_apply]
    exact hps j hj
  · intro hj
    have hm := hps _ hmin
    have : (LLFPB4_prefixShift I p).symm p = I.min' hne := by
      rw [Equiv.symm_apply_eq]; exact hm.symm
    rw [hj, this]
    exact hmin

theorem LLFPB4_aux_thr_occ_zero {n : ℕ} (I : Finset (Fin n)) (p : Fin n)
    (σ : Equiv.Perm (Fin n)) (hp : p ∈ I) :
    LLFPB4_occupants (LLFPB4_thresholdRaw I p σ) 0 = {(LLFPB4_prefixShift I p).symm p} := by
  ext j
  rw [LLFPB4_aux_mem_occupants, LLFPB4_aux_thr_dest I p σ hp j, Finset.mem_singleton,
    ← LLFPB4_aux_thr_cond_iff I p hp j]
  by_cases hc : (j ∈ I ∧ j ≤ p ∧ LLFPB4_predNode I j = 0)
  · simp [hc]
  · rw [if_neg hc]
    simp [hc]

theorem LLFPB4_aux_thr_occ_succ {n : ℕ} (I : Finset (Fin n)) (p : Fin n)
    (σ : Equiv.Perm (Fin n)) (hp : p ∈ I) (q : Fin n) :
    LLFPB4_occupants (LLFPB4_thresholdRaw I p σ) (q.val + 1) =
      if q = p then ∅ else {(LLFPB4_prefixShift I p).symm q} := by
  ext j
  rw [LLFPB4_aux_mem_occupants, LLFPB4_aux_thr_dest I p σ hp j]
  have hcond := LLFPB4_aux_thr_cond_iff I p hp j
  by_cases hc : (j ∈ I ∧ j ≤ p ∧ LLFPB4_predNode I j = 0)
  · rw [if_pos hc]
    have hjb := hcond.mp hc
    constructor
    · intro h; omega
    · intro h
      by_cases hqp : q = p
      · rw [if_pos hqp] at h; exact absurd h (Finset.notMem_empty _)
      · rw [if_neg hqp, Finset.mem_singleton] at h
        exfalso
        apply hqp
        rw [hjb] at h
        have := (Equiv.symm_apply_eq _).mp h.symm
        simpa using this
  · rw [if_neg hc]
    have hjb : j ≠ (LLFPB4_prefixShift I p).symm p := fun h => hc (hcond.mpr h)
    by_cases hqp : q = p
    · rw [if_pos hqp]
      constructor
      · intro h
        exfalso
        apply hjb
        have h2 : LLFPB4_prefixShift I p j = q := by omega
        rw [hqp] at h2
        exact (Equiv.eq_symm_apply _).mpr h2
      · intro h; exact absurd h (Finset.notMem_empty _)
    · rw [if_neg hqp, Finset.mem_singleton]
      constructor
      · intro h
        have h2 : LLFPB4_prefixShift I p j = q := by omega
        exact (Equiv.eq_symm_apply _).mpr h2
      · intro h
        have : LLFPB4_prefixShift I p j = q := (Equiv.eq_symm_apply _).mp h
        omega

theorem LLFPB4_threshold_construct (n : ℕ) (I : Finset (Fin n))
    (p : Fin n) (σ : Equiv.Perm (Fin n)) (hp : p ∈ I) :
    LLFPB4_AValid (LLFPB4_thresholdRaw I p σ) ∧
    LLFPB4_Free (LLFPB4_thresholdRaw I p σ) ∧
    LLFPB4_rootsAt (LLFPB4_thresholdRaw I p σ) 0 = {σ p} ∧
    LLFPB4_emptyOutputs (LLFPB4_thresholdRaw I p σ) = {p} ∧
    ∀ i : Fin n, LLFPB4_rootsAt (LLFPB4_thresholdRaw I p σ) (i.val+1) =
      if i = p then ∅ else {σ i}
  := by
  have hocc0 := LLFPB4_aux_thr_occ_zero I p σ hp
  have hoccs := LLFPB4_aux_thr_occ_succ I p σ hp
  have hlab : ∀ x, (LLFPB4_thresholdRaw I p σ).label x = σ (LLFPB4_prefixShift I p x) := fun x => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i hi
      have hiI : i ∈ I := hi
      unfold LLFPB4_thresholdRaw
      have hle := LLFPB4_predNode_le n I i
      by_cases hip : i ≤ p
      · simp [hiI, hip, hle]
      · simp [hiI, hip]
        exact hle
    · intro i hi
      have hiI : i ∉ I := hi
      simp [LLFPB4_thresholdRaw, hiI]
  · intro q
    rw [hoccs q]
    split_ifs <;> simp
  · unfold LLFPB4_rootsAt
    rw [hocc0, Finset.image_singleton, hlab]
    simp
  · ext q
    simp only [LLFPB4_emptyOutputs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rw [hoccs q]
    by_cases hqp : q = p
    · simp [hqp]
    · simp [hqp]
  · intro i
    unfold LLFPB4_rootsAt
    rw [hoccs i]
    by_cases hip : i = p
    · simp [hip]
    · simp [hip, hlab]



/- B4-0014-61: Explicit move-first-to-position permutation and its sign -/
-- NEW (proposed): input rank0 moves to output p; ranks1,…,p move left once.
def LLFPB4_moveFirst {n : ℕ} (p : Fin n) : Equiv.Perm (Fin n) :=
  LLFPB4_prefixShift Finset.univ p

-- NEW (proposed)
theorem LLFPB4_aux_foldl_sign {n : ℕ} (p : Fin n) (l : List (Fin n))
    (e : Equiv.Perm (Fin n)) (hl : ∀ a ∈ l, a ≠ p) :
    Equiv.Perm.sign (l.foldl (fun e i => (Equiv.swap i p).trans e) e) =
      Equiv.Perm.sign e * (-1) ^ l.length := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih _ (fun b hb => hl b (by simp [hb]))]
    rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_swap (hl a (by simp))]
    simp only [List.length_cons, pow_succ]
    ac_rfl

theorem LLFPB4_moveFirst_sign (n : ℕ) (p : Fin n) :
    ((Equiv.Perm.sign (LLFPB4_moveFirst p) : ℤ) : ℂ) = (-1 : ℂ)^p.val
  := by
  have hs : Equiv.Perm.sign (LLFPB4_moveFirst p) = (-1) ^ p.val := by
    unfold LLFPB4_moveFirst
    rw [LLFPB4_aux_ps_eq_foldl, LLFPB4_aux_foldl_sign p _ _
      (fun a ha => ((LLFPB4_aux_L_mem Finset.univ p a).mp ha).2.ne), LLFPB4_aux_L_length]
    rw [Equiv.Perm.sign_refl, one_mul]
    have : Finset.univ.filter (fun i : Fin n => i < p) = Finset.Iio p := by ext; simp
    rw [this, Fin.card_Iio]
  rw [hs]
  simp



/- B4-0014-59: Threshold input labels are boundary root followed by other outputs -/
-- NEW (proposed)
theorem LLFPB4_aux_predNode_univ {n : ℕ} (r : Fin n) : LLFPB4_predNode Finset.univ r = r.val := by
  by_cases h0 : r.val = 0
  · have : LLFPB4_predNode Finset.univ r = 0 := by
      rw [LLFPB4_aux_predNode_zero_iff]
      intro j _ hj
      have := Fin.lt_def.mp hj
      omega
    rw [this, h0]
  · have hr : r.val - 1 < n := by have := r.isLt; omega
    have := LLFPB4_aux_predNode_eq Finset.univ r ⟨r.val - 1, hr⟩ (Finset.mem_univ _)
      (Fin.lt_def.mpr (by show r.val - 1 < r.val; omega))
      (fun k _ hk => Fin.le_def.mpr (by
        have := Fin.lt_def.mp hk
        show k.val ≤ r.val - 1
        omega))
    rw [this]
    show r.val - 1 + 1 = r.val
    omega

theorem LLFPB4_aux_ps_vals {n : ℕ} (I : Finset (Fin n)) (p : Fin n) (hp : p ∈ I) (i : Fin n) :
    ((i ∈ I ∧ i.val ≤ p.val) →
      ((LLFPB4_predNode I i = 0 → (LLFPB4_prefixShift I p i).val = p.val) ∧
       (LLFPB4_predNode I i ≠ 0 →
         (LLFPB4_prefixShift I p i).val + 1 = LLFPB4_predNode I i))) ∧
    (¬ (i ∈ I ∧ i.val ≤ p.val) → (LLFPB4_prefixShift I p i).val = i.val) := by
  have h := LLFPB4_prefixShift_values n I p hp i
  constructor
  · intro hc
    have hc' : i ∈ I ∧ i ≤ p := ⟨hc.1, Fin.le_def.mpr hc.2⟩
    rw [if_pos hc'] at h
    constructor
    · intro h0
      rw [if_pos h0] at h
      rw [h]
    · intro h0
      rw [if_neg h0] at h
      exact h
  · intro hc
    have hc' : ¬ (i ∈ I ∧ i ≤ p) := fun h' => hc ⟨h'.1, Fin.le_def.mp h'.2⟩
    rw [if_neg hc'] at h
    rw [h]

def LLFPB4_aux_P06_Phi {n : ℕ} (I : Finset (Fin n)) (p : Fin n) : Equiv.Perm (Fin n) :=
  (LLFPB4_prefixShift I p).trans (LLFPB4_prefixShift Finset.univ p).symm

theorem LLFPB4_aux_thr_key {n : ℕ} (I : Finset (Fin n)) (p : Fin n) (σ : Equiv.Perm (Fin n))
    (i : Fin n) :
    LLFPB4_slotKey (LLFPB4_thresholdRaw I p σ).selected (LLFPB4_thresholdRaw I p σ).gap i =
      if i ∈ I then (if i.val ≤ p.val then 2 * LLFPB4_predNode I i + 1 else 2 * i.val + 1)
      else 2 * (i.val + 1) := by
  unfold LLFPB4_slotKey LLFPB4_thresholdRaw
  by_cases hI : i ∈ I
  · by_cases hip : i.val ≤ p.val
    · have hip' : i ≤ p := Fin.le_def.mpr hip
      simp [hI, hip, hip']
    · have hip' : ¬ i ≤ p := fun h => hip (Fin.le_def.mp h)
      simp [hI, hip, hip']
  · simp [hI]

theorem LLFPB4_aux_thr_P {n : ℕ} (I : Finset (Fin n)) (p : Fin n) (σ : Equiv.Perm (Fin n))
    (hp : p ∈ I) (i : Fin n) :
    (2 * (LLFPB4_aux_P06_Phi I p i).val + 1 =
        LLFPB4_slotKey (LLFPB4_thresholdRaw I p σ).selected (LLFPB4_thresholdRaw I p σ).gap i ∧
      (LLFPB4_aux_P06_Phi I p i).val ≤ p.val) ∨
    (2 * (LLFPB4_aux_P06_Phi I p i).val + 1 =
        LLFPB4_slotKey (LLFPB4_thresholdRaw I p σ).selected (LLFPB4_thresholdRaw I p σ).gap i ∧
      p.val < (LLFPB4_aux_P06_Phi I p i).val) ∨
    (2 * (LLFPB4_aux_P06_Phi I p i).val =
        LLFPB4_slotKey (LLFPB4_thresholdRaw I p σ).selected (LLFPB4_thresholdRaw I p σ).gap i ∧
      (LLFPB4_aux_P06_Phi I p i).val ≤ p.val) ∨
    (2 * (LLFPB4_aux_P06_Phi I p i).val + 2 =
        LLFPB4_slotKey (LLFPB4_thresholdRaw I p σ).selected (LLFPB4_thresholdRaw I p σ).gap i ∧
      p.val < (LLFPB4_aux_P06_Phi I p i).val) := by
  rw [LLFPB4_aux_thr_key]
  have hU : LLFPB4_prefixShift Finset.univ p (LLFPB4_aux_P06_Phi I p i) = LLFPB4_prefixShift I p i := by
    simp [LLFPB4_aux_P06_Phi]
  have hI := LLFPB4_aux_ps_vals I p hp i
  have hUv := LLFPB4_aux_ps_vals Finset.univ p (Finset.mem_univ p) (LLFPB4_aux_P06_Phi I p i)
  rw [hU, LLFPB4_aux_predNode_univ] at hUv
  simp only [Finset.mem_univ, true_and] at hUv
  have hle := LLFPB4_predNode_le n I i
  by_cases hI' : i ∈ I <;> by_cases hip : i.val ≤ p.val
  · have fa := hI.1 ⟨hI', hip⟩
    simp only [hI', hip, ↓reduceIte]
    omega
  · have fb := hI.2 (fun h => hip h.2)
    simp only [hI', hip, ↓reduceIte]
    omega
  · have fb := hI.2 (fun h => hI' h.1)
    have hne : i.val ≠ p.val := fun h => hI' (by rw [Fin.ext h]; exact hp)
    simp only [hI', hip, ↓reduceIte]
    omega
  · have fb := hI.2 (fun h => hI' h.1)
    simp only [hI', hip, ↓reduceIte]
    omega

theorem LLFPB4_aux_thr_key_lt {n : ℕ} (I : Finset (Fin n)) (p : Fin n) (σ : Equiv.Perm (Fin n))
    (hp : p ∈ I) (i j : Fin n) :
    LLFPB4_slotKey (LLFPB4_thresholdRaw I p σ).selected (LLFPB4_thresholdRaw I p σ).gap i <
      LLFPB4_slotKey (LLFPB4_thresholdRaw I p σ).selected (LLFPB4_thresholdRaw I p σ).gap j ↔
    LLFPB4_aux_P06_Phi I p i < LLFPB4_aux_P06_Phi I p j := by
  by_cases hij : i = j
  · rw [hij]; simp
  · have hne : (LLFPB4_aux_P06_Phi I p i).val ≠ (LLFPB4_aux_P06_Phi I p j).val :=
      fun h => hij ((LLFPB4_aux_P06_Phi I p).injective (Fin.ext h))
    have hPi := LLFPB4_aux_thr_P I p σ hp i
    have hPj := LLFPB4_aux_thr_P I p σ hp j
    rw [Fin.lt_def]
    omega

theorem LLFPB4_aux_thr_rankNat {n : ℕ} (I : Finset (Fin n)) (p : Fin n) (σ : Equiv.Perm (Fin n))
    (hp : p ∈ I) (i : Fin n) :
    LLFPB4_rankNat (LLFPB4_thresholdRaw I p σ).selected (LLFPB4_thresholdRaw I p σ).gap i =
      (LLFPB4_aux_P06_Phi I p i).val := by
  unfold LLFPB4_rankNat
  rw [Finset.card_equiv (LLFPB4_aux_P06_Phi I p) (t := Finset.Iio (LLFPB4_aux_P06_Phi I p i))
    (fun j => by simp [LLFPB4_aux_thr_key_lt I p σ hp])]
  simp

theorem LLFPB4_aux_thr_rankEquiv {n : ℕ} (I : Finset (Fin n)) (p : Fin n)
    (σ : Equiv.Perm (Fin n)) (hp : p ∈ I) (hc : LLFPB4_AValid (LLFPB4_thresholdRaw I p σ)) :
    LLFPB4_rankEquiv (LLFPB4_thresholdRaw I p σ) hc = LLFPB4_aux_P06_Phi I p := by
  ext i
  simp [LLFPB4_rankEquiv, LLFPB4_aux_thr_rankNat I p σ hp]

theorem LLFPB4_threshold_input_perm (n : ℕ) (I : Finset (Fin n))
    (p : Fin n) (σ : Equiv.Perm (Fin n)) (hp : p ∈ I) :
    (LLFPB4_rankEquiv (LLFPB4_thresholdRaw I p σ)
      (LLFPB4_threshold_construct n I p σ hp).1).symm.trans
        (LLFPB4_thresholdRaw I p σ).label =
      (LLFPB4_moveFirst p).trans σ
  := by
  rw [LLFPB4_aux_thr_rankEquiv I p σ hp]
  ext x
  simp [LLFPB4_aux_P06_Phi, LLFPB4_thresholdRaw, LLFPB4_moveFirst]



/- B4-0014-119: Explicit split and join of a subset containing the threshold -/
-- NEW (names proposed); the two sides retain original Fin n addresses.
def LLFPB4_SubsetsAt {n : ℕ} (p : Fin n) :=
  {I : Finset (Fin n) // p ∈ I}

def LLFPB4_SubsetSides {n : ℕ} (p : Fin n) :=
  {UV : Finset (Fin n) × Finset (Fin n) //
    (∀ i ∈ UV.1, i < p) ∧ (∀ i ∈ UV.2, p < i)}

def LLFPB4_subsetSplit {n : ℕ} (p : Fin n)
    (I : LLFPB4_SubsetsAt p) : LLFPB4_SubsetSides p :=
  ⟨(I.val.filter (fun i => i < p), I.val.filter (fun i => p < i)), by
    constructor
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi
      exact (Finset.mem_filter.mp hi).2⟩

def LLFPB4_subsetJoin {n : ℕ} (p : Fin n)
    (UV : LLFPB4_SubsetSides p) : LLFPB4_SubsetsAt p :=
  ⟨insert p (UV.val.1 ∪ UV.val.2), by simp⟩

theorem LLFPB4_subsetJoin_split {n : ℕ} (p : Fin n)
    (I : LLFPB4_SubsetsAt p) :
    LLFPB4_subsetJoin p (LLFPB4_subsetSplit p I) = I
  := by
  apply Subtype.ext
  simp only [LLFPB4_subsetJoin, LLFPB4_subsetSplit]
  ext i
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
    · rw [h]; exact I.property
    · exact h
    · exact h
  · intro hi
    rcases lt_trichotomy i p with h | h | h
    · exact Or.inr (Or.inl ⟨hi, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hi, h⟩)


theorem LLFPB4_subsetSplit_join {n : ℕ} (p : Fin n)
    (UV : LLFPB4_SubsetSides p) :
    LLFPB4_subsetSplit p (LLFPB4_subsetJoin p UV) = UV
  := by
  apply Subtype.ext
  apply Prod.ext
  · ext i
    simp only [LLFPB4_subsetSplit, LLFPB4_subsetJoin, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_union]
    constructor
    · rintro ⟨h | h | h, hlt⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h
      · exact absurd (UV.property.2 i h) (not_lt.mpr hlt.le)
    · intro hi
      exact ⟨Or.inr (Or.inl hi), UV.property.1 i hi⟩
  · ext i
    simp only [LLFPB4_subsetSplit, LLFPB4_subsetJoin, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_union]
    constructor
    · rintro ⟨h | h | h, hlt⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact absurd (UV.property.1 i h) (not_lt.mpr hlt.le)
      · exact h
    · intro hi
      exact ⟨Or.inr (Or.inr hi), UV.property.2 i hi⟩


def LLFPB4_subsetSplitEquiv {n : ℕ} (p : Fin n) :
    LLFPB4_SubsetsAt p ≃ LLFPB4_SubsetSides p where
  toFun := LLFPB4_subsetSplit p
  invFun := LLFPB4_subsetJoin p
  left_inv := LLFPB4_subsetJoin_split p
  right_inv := LLFPB4_subsetSplit_join p

theorem LLFPB4_threshold_summand_split {n : ℕ} (p : Fin n)
    (I : LLFPB4_SubsetsAt p) (u v w : Fin n → ℂ) :
    let UV := (LLFPB4_subsetSplit p I).val
    (∏ i ∈ I.val.erase p, (if i < p then u i else v i)) *
        (∏ i ∈ Finset.univ.filter (fun i => i ∉ I.val), w i) =
      ((∏ i ∈ UV.1, u i) *
        (∏ i ∈ Finset.univ.filter (fun i => i < p ∧ i ∉ UV.1), w i)) *
      ((∏ i ∈ UV.2, v i) *
        (∏ i ∈ Finset.univ.filter (fun i => p < i ∧ i ∉ UV.2), w i))
  := by
  intro UV
  have hpI : p ∈ I.val := I.property
  have hU : UV.1 = I.val.filter (fun i => i < p) := rfl
  have hV : UV.2 = I.val.filter (fun i => p < i) := rfl
  -- left side, selected part
  have hdisj : Disjoint UV.1 UV.2 := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [hU, Finset.mem_filter] at hi1
    rw [hV, Finset.mem_filter] at hi2
    exact absurd hi1.2 (not_lt.mpr hi2.2.le)
  have herase : I.val.erase p = UV.1 ∪ UV.2 := by
    ext i
    rw [hU, hV]
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hi⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩
    · rintro (⟨hi, h⟩ | ⟨hi, h⟩)
      · exact ⟨h.ne, hi⟩
      · exact ⟨h.ne', hi⟩
  have hsel : ∏ i ∈ I.val.erase p, (if i < p then u i else v i) =
      (∏ i ∈ UV.1, u i) * ∏ i ∈ UV.2, v i := by
    rw [herase, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [hU] at hi
      have : i < p := (Finset.mem_filter.mp hi).2
      rw [if_pos this]
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [hV] at hi
      have : p < i := (Finset.mem_filter.mp hi).2
      rw [if_neg (not_lt.mpr this.le)]
  -- complement part
  have hdisj2 : Disjoint (Finset.univ.filter (fun i => i < p ∧ i ∉ UV.1))
      (Finset.univ.filter (fun i => p < i ∧ i ∉ UV.2)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact absurd hi1.1 (not_lt.mpr hi2.1.le)
  have hcompl : Finset.univ.filter (fun i => i ∉ I.val) =
      Finset.univ.filter (fun i => i < p ∧ i ∉ UV.1) ∪
        Finset.univ.filter (fun i => p < i ∧ i ∉ UV.2) := by
    ext i
    rw [hU, hV]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hne : i ≠ p := fun h => hi (h ▸ hpI)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, fun h' => hi h'.1⟩
      · exact Or.inr ⟨h, fun h' => hi h'.1⟩
    · rintro (⟨h1, h⟩ | ⟨h1, h⟩) hi
      · exact h ⟨hi, h1⟩
      · exact h ⟨hi, h1⟩
  rw [hsel, hcompl, Finset.prod_union hdisj2]
  ring



/- B4-0014-60: Boundary subset sum has the signed threshold product -/
-- NEW (proposed): the threshold product from (14.10), with zero-based p.
def LLFPB4_thresholdProduct {n : ℕ} (h z : ℂ) (K : Fin n → ℂ)
    (p : Fin n) (σ : Equiv.Perm (Fin n)) : ℂ :=
  (∏ i ∈ Finset.univ.filter (fun i => i < p), (z-K (σ i)-h)) *
  (∏ i ∈ Finset.univ.filter (fun i => p < i), (z-K (σ i)+h))

-- NEW (proposed)
theorem LLFPB4_aux_prod_f {n : ℕ} (p : Fin n) (h : ℂ) (J : Finset (Fin n)) :
    ∏ i ∈ J, (if i < p then -h else h) =
      (-1 : ℂ) ^ (J.filter (fun i => i < p)).card * h ^ J.card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have := Finset.card_filter_add_card_filter_not (s := J) (fun i => i < p)
  rw [← this, pow_add, neg_pow]
  ring

theorem LLFPB4_aux_thr_weight {n : ℕ} (h z : ℂ) (K : Fin n → ℂ) (p : Fin n)
    (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) (hJ : p ∉ J) :
    LLFPB4_weight h z K (LLFPB4_thresholdRaw (insert p J) p σ) =
      (-h) * LLFPB4_amp h K ((LLFPB4_moveFirst p).trans σ) *
        (∏ i ∈ J, (if i < p then -h else h)) *
        ∏ i ∈ (Finset.univ.erase p) \ J, (z - K (σ i)) := by
  have hp : p ∈ insert p J := Finset.mem_insert_self _ _
  have hv := (LLFPB4_threshold_construct n (insert p J) p σ hp).1
  have hcard : (LLFPB4_thresholdRaw (insert p J) p σ).selected.card = J.card + 1 :=
    Finset.card_insert_of_notMem hJ
  have hfilt : ((LLFPB4_thresholdRaw (insert p J) p σ).selected.filter
      (fun i => (LLFPB4_thresholdRaw (insert p J) p σ).upper i = false)).card =
      (J.filter (fun i => i < p)).card + 1 := by
    have hset : ((LLFPB4_thresholdRaw (insert p J) p σ).selected.filter
        (fun i => (LLFPB4_thresholdRaw (insert p J) p σ).upper i = false)) =
        insert p (J.filter (fun i => i < p)) := by
      ext i
      simp only [LLFPB4_thresholdRaw, Finset.mem_filter, Finset.mem_insert,
        decide_eq_false_iff_not, not_and, not_lt]
      constructor
      · rintro ⟨hi | hi, h2⟩
        · exact Or.inl hi
        · rcases (h2 (Or.inr hi)).lt_or_eq with hlt | heq
          · exact Or.inr ⟨hi, hlt⟩
          · exact Or.inl heq
      · rintro (hi | ⟨hi, hlt⟩)
        · rw [hi]; exact ⟨Or.inl rfl, fun _ => le_refl _⟩
        · exact ⟨Or.inr hi, fun _ => hlt.le⟩
    rw [hset, Finset.card_insert_of_notMem]
    intro hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
  have hprod : ∏ i ∈ Finset.univ.filter (fun i => i ∉ (LLFPB4_thresholdRaw (insert p J) p σ).selected),
      (z - K ((LLFPB4_thresholdRaw (insert p J) p σ).label i)) =
      ∏ i ∈ (Finset.univ.erase p) \ J, (z - K (σ i)) := by
    have hset : Finset.univ.filter
        (fun i => i ∉ (LLFPB4_thresholdRaw (insert p J) p σ).selected) =
        (Finset.univ.erase p) \ J := by
      ext i
      simp only [LLFPB4_thresholdRaw, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, not_or, Finset.mem_sdiff, Finset.mem_erase]
      tauto
    rw [hset]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hiI : i ∉ insert p J := by
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or] at hi ⊢
      exact ⟨hi.1.1, hi.2⟩
    have h115 := LLFPB4_prefixShift_values n (insert p J) p hp i
    rw [if_neg (fun h' => hiI h'.1)] at h115
    show z - K (σ (LLFPB4_prefixShift (insert p J) p i)) = z - K (σ i)
    rw [h115]
  unfold LLFPB4_weight
  rw [LLFPB4_slotAmp_eq_amp n _ hv h K, LLFPB4_threshold_input_perm n (insert p J) p σ hp,
    hcard, hfilt, hprod, LLFPB4_aux_prod_f]
  ring

theorem LLFPB4_aux_double_prod_split {n : ℕ} (F : Fin n → Fin n → ℂ) (q : Fin n) :
    (∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b), F a b) =
      (∏ a ∈ Finset.univ.filter (fun a : Fin n => a < q), F a q) *
      (∏ b ∈ Finset.univ.filter (fun b : Fin n => q < b), F q b) *
      ∏ a ∈ Finset.univ.filter (fun a : Fin n => a ≠ q),
        ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b ≠ q), F a b := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  have hinner : ∀ a : Fin n,
      (∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b), F a b) =
        (if a < q then F a q else 1) *
        ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b ≠ q), F a b := by
    intro a
    rw [Finset.prod_filter, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    congr 1
    rw [Finset.prod_filter,
      ← Finset.mul_prod_erase Finset.univ (fun b => if a < b ∧ b ≠ q then F a b else 1)
        (Finset.mem_univ q)]
    simp only [ne_eq, not_true_eq_false, and_false, if_false, one_mul]
    refine Finset.prod_congr rfl (fun b hb => ?_)
    have := (Finset.mem_erase.mp hb).1
    simp [this]
  have hqq : (∏ b ∈ Finset.univ.filter (fun b : Fin n => q < b), F q b) =
      ∏ b ∈ Finset.univ.filter (fun b : Fin n => q < b), F q b := rfl
  rw [Finset.prod_congr rfl (fun a _ => hinner a), Finset.prod_mul_distrib]
  have hfirst : ∏ a ∈ Finset.univ.erase q, (if a < q then F a q else 1) =
      ∏ a ∈ Finset.univ.filter (fun a : Fin n => a < q), F a q := by
    rw [Finset.prod_filter,
      ← Finset.mul_prod_erase Finset.univ (fun a => if a < q then F a q else 1)
        (Finset.mem_univ q)]
    simp
  rw [hfirst, Finset.filter_ne' Finset.univ q]
  ring

theorem LLFPB4_threshold_subset_sum (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (p : Fin n) (σ : Equiv.Perm (Fin n)) :
    ∑ I : Finset (Fin n),
      (if p ∈ I then LLFPB4_weight h z K (LLFPB4_thresholdRaw I p σ) else 0) =
    -h * LLFPB4_amp h K ((LLFPB4_moveFirst p).trans σ) *
      LLFPB4_thresholdProduct h z K p σ
  := by
  have hnot : ∀ J ∈ (Finset.univ.erase p).powerset, p ∉ J := by
    intro J hJ hpJ
    exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hJ hpJ)).1 rfl
  have hsplit : ∑ I : Finset (Fin n),
        (if p ∈ I then LLFPB4_weight h z K (LLFPB4_thresholdRaw I p σ) else 0) =
      ∑ J ∈ (Finset.univ.erase p).powerset,
        LLFPB4_weight h z K (LLFPB4_thresholdRaw (insert p J) p σ) := by
    have := Finset.sum_powerset_insert (s := Finset.univ.erase p) (a := p)
      (Finset.notMem_erase p _)
      (fun I => if p ∈ I then LLFPB4_weight h z K (LLFPB4_thresholdRaw I p σ) else 0)
    rw [Finset.insert_erase (Finset.mem_univ p), Finset.powerset_univ] at this
    rw [this]
    have h0 : ∑ J ∈ (Finset.univ.erase p).powerset,
        (if p ∈ J then LLFPB4_weight h z K (LLFPB4_thresholdRaw J p σ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun J hJ => ?_)
      rw [if_neg (hnot J hJ)]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [if_pos (Finset.mem_insert_self _ _)]
  rw [hsplit]
  rw [Finset.sum_congr rfl (fun J hJ => LLFPB4_aux_thr_weight h z K p σ J (hnot J hJ))]
  have hpa := Finset.prod_add (fun i => if i < p then -h else h) (fun i => z - K (σ i))
    (Finset.univ.erase p)
  have hTP : ∏ i ∈ Finset.univ.erase p, ((if i < p then -h else h) + (z - K (σ i))) =
      LLFPB4_thresholdProduct h z K p σ := by
    unfold LLFPB4_thresholdProduct
    have hU : Finset.univ.erase p =
        Finset.univ.filter (fun i : Fin n => i < p) ∪ Finset.univ.filter (fun i : Fin n => p < i) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      constructor
      · intro hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl hlt
        · exact Or.inr hgt
      · rintro (hlt | hgt)
        · exact hlt.ne
        · exact hgt.ne'
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => i < p))
        (Finset.univ.filter (fun i : Fin n => p < i)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      exact absurd hi1 (not_lt.mpr hi2.le)
    rw [hU, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [if_pos hi]; ring
    · refine Finset.prod_congr rfl (fun i hi => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [if_neg (not_lt.mpr hi.le)]; ring
  rw [← hTP, hpa, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun J _ => ?_)
  ring



/- B4-0014-62: Distinguished-root input and output pair products -/
-- NEW (proposed)
theorem LLFPB4_input_pair_reversal (n : ℕ) (h : ℂ) (K : Fin n → ℂ)
    (p : Fin n) (σ : Equiv.Perm (Fin n)) :
    (∏ i ∈ Finset.univ.filter (fun i => i ≠ p), (K (σ i)-K (σ p)-h)) =
      (-1 : ℂ)^(n-1) *
        ∏ a ∈ Finset.univ.filter (fun a => a ≠ σ p), (K (σ p)-K a+h)
  := by
  have hcard : (Finset.univ.filter (fun i : Fin n => i ≠ p)).card = n - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hre : ∏ a ∈ Finset.univ.filter (fun a => a ≠ σ p), (K (σ p)-K a+h) =
      ∏ i ∈ Finset.univ.filter (fun i => i ≠ p), (K (σ p) - K (σ i) + h) := by
    refine Finset.prod_nbij' σ.symm σ ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at ha ⊢
      rwa [Equiv.symm_apply_eq]
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at ha ⊢
      intro h
      exact ha (σ.injective h)
    · intro a _; simp
    · intro a _; simp
    · intro a _; simp
  rw [hre, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => by ring)



/- B4-0014-117: Output z-pair reversal sign at the vacancy -/
-- NEW (proposed)
theorem LLFPB4_output_pair_reversal (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (p : Fin n) (σ : Equiv.Perm (Fin n)) :
    (∏ i ∈ Finset.univ.filter (fun i => i < p), (z-K (σ i)-h)) *
      (∏ i ∈ Finset.univ.filter (fun i => p < i), (K (σ i)-z-h)) =
    (-1 : ℂ)^(n-1-p.val) * LLFPB4_thresholdProduct h z K p σ
  := by
  have hS : Finset.univ.filter (fun i : Fin n => p < i) = Finset.Ioi p := by
    ext i; simp
  have hcard : (Finset.univ.filter (fun i : Fin n => p < i)).card = n - 1 - p.val := by
    rw [hS, Fin.card_Ioi]
  have hB : ∏ i ∈ Finset.univ.filter (fun i => p < i), (K (σ i) - z - h) =
      (-1 : ℂ)^(n-1-p.val) * ∏ i ∈ Finset.univ.filter (fun i => p < i), (z - K (σ i) + h) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => by ring)
  unfold LLFPB4_thresholdProduct
  rw [hB]
  ring



/- B4-0014-118: Exponent parity lemma (-1)^p * (-1)^(n-1) = (-1)^(n-1-p) -/
-- CORRECTION (reviewer 81-119, "Required correction for 118"): RETITLED. Pro's title "Net move and
-- distinguished-pair sign cancellation" overstated a pure exponent-arithmetic statement (the Lean text does not
-- mention `moveFirst` or the pair products). Statement unchanged (the reviewer's alternative, a version that really
-- uses `Equiv.Perm.sign (LLFPB4_moveFirst p)` from piece 61, was NOT adopted: it is a different statement). The DAG
-- edges 118 -> 61, 62, 117 are not typing dependencies and are dropped; the sign bookkeeping uses 61, 62, 117, 118 separately.
-- NEW (proposed)
theorem LLFPB4_net_sign (n : ℕ) (p : Fin n) :
    (-1 : ℂ)^p.val * (-1 : ℂ)^(n-1) = (-1 : ℂ)^(n-1-p.val)
  := by
  have hp : p.val ≤ n - 1 := by have := p.isLt; omega
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = p.val + m := ⟨n - 1 - p.val, by omega⟩
  have h2 : n - 1 - p.val = m := by omega
  rw [h2, hm, pow_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp



/- B4-0014-63: Threshold amplitude identity with no factor cancellation -/
-- NEW (proposed): interactions between the n−1 nondistinguished outputs.
def LLFPB4_externalPairProduct {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (p : Fin n) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i => i ≠ p),
    ∏ j ∈ Finset.univ.filter (fun j => i < j ∧ j ≠ p),
      (K (σ j)-K (σ i)-h)

-- NEW (proposed)
theorem LLFPB4_aux_move_vals {n : ℕ} (p r : Fin n) :
    (r.val = 0 → (LLFPB4_moveFirst p r).val = p.val) ∧
    (r.val ≠ 0 → r.val ≤ p.val → (LLFPB4_moveFirst p r).val + 1 = r.val) ∧
    (p.val < r.val → (LLFPB4_moveFirst p r).val = r.val) := by
  have hv := LLFPB4_aux_ps_vals Finset.univ p (Finset.mem_univ p) r
  rw [LLFPB4_aux_predNode_univ] at hv
  simp only [Finset.mem_univ, true_and] at hv
  unfold LLFPB4_moveFirst
  refine ⟨fun h0 => ?_, fun h0 hle => ?_, fun hlt => ?_⟩
  · exact (hv.1 (by omega)).1 h0
  · exact (hv.1 hle).2 h0
  · exact hv.2 (by omega)

theorem LLFPB4_aux_move_zero {n : ℕ} (p : Fin n) :
    LLFPB4_moveFirst p ⟨0, p.pos⟩ = p :=
  Fin.ext ((LLFPB4_aux_move_vals p ⟨0, p.pos⟩).1 rfl)

theorem LLFPB4_aux_move_mono {n : ℕ} (p a b : Fin n) (ha : a.val ≠ 0) (hb : b.val ≠ 0) :
    a < b ↔ LLFPB4_moveFirst p a < LLFPB4_moveFirst p b := by
  have h1 := LLFPB4_aux_move_vals p a
  have h2 := LLFPB4_aux_move_vals p b
  rw [Fin.lt_def, Fin.lt_def]
  omega

theorem LLFPB4_aux_move_eq_iff {n : ℕ} (p b : Fin n) :
    LLFPB4_moveFirst p b = p ↔ b.val = 0 := by
  constructor
  · intro h
    have h2 : LLFPB4_moveFirst p b = LLFPB4_moveFirst p ⟨0, p.pos⟩ := by
      rw [h, LLFPB4_aux_move_zero]
    have := congrArg Fin.val ((LLFPB4_moveFirst p).injective h2)
    exact this
  · intro h0
    have : b = ⟨0, p.pos⟩ := Fin.ext h0
    rw [this]
    exact LLFPB4_aux_move_zero p

theorem LLFPB4_aux_amp_move {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (p : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    LLFPB4_amp h K ((LLFPB4_moveFirst p).trans σ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ p.val *
        ((∏ i ∈ Finset.univ.filter (fun i => i ≠ p), (K (σ i) - K (σ p) - h)) *
          LLFPB4_externalPairProduct h K p σ) := by
  have hsign : (((Equiv.Perm.sign ((LLFPB4_moveFirst p).trans σ) : ℤˣ) : ℤ) : ℂ) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (-1 : ℂ) ^ p.val := by
    rw [Equiv.Perm.sign_trans, Units.val_mul, Int.cast_mul, LLFPB4_moveFirst_sign]
  have hD := LLFPB4_aux_double_prod_split
    (fun a b => K (((LLFPB4_moveFirst p).trans σ) b) -
      K (((LLFPB4_moveFirst p).trans σ) a) - h) ⟨0, p.pos⟩
  beta_reduce at hD
  have hz : ∀ a : Fin n, ¬ a = (⟨0, p.pos⟩ : Fin n) ↔ ¬ a.val = 0 := fun a => by
    simp [Fin.ext_iff]
  have h1 : ∏ a ∈ Finset.univ.filter (fun a : Fin n => a < (⟨0, p.pos⟩ : Fin n)),
      (K (((LLFPB4_moveFirst p).trans σ) ⟨0, p.pos⟩) -
        K (((LLFPB4_moveFirst p).trans σ) a) - h) = 1 := by
    have : Finset.univ.filter (fun a : Fin n => a < (⟨0, p.pos⟩ : Fin n)) = ∅ := by
      ext a
      simp [Fin.lt_def]
    rw [this, Finset.prod_empty]
  have hT1 : ∏ b ∈ Finset.univ.filter (fun b : Fin n => (⟨0, p.pos⟩ : Fin n) < b),
      (K (((LLFPB4_moveFirst p).trans σ) b) -
        K (((LLFPB4_moveFirst p).trans σ) ⟨0, p.pos⟩) - h) =
      ∏ i ∈ Finset.univ.filter (fun i => i ≠ p), (K (σ i) - K (σ p) - h) := by
    refine Finset.prod_equiv (LLFPB4_moveFirst p) ?_ ?_
    · intro b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.lt_def]
      rw [LLFPB4_aux_move_eq_iff]
      show 0 < b.val ↔ ¬ b.val = 0
      omega
    · intro b _
      simp [LLFPB4_aux_move_zero]
  have hT2 : ∏ a ∈ Finset.univ.filter (fun a : Fin n => a ≠ (⟨0, p.pos⟩ : Fin n)),
      ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b ≠ (⟨0, p.pos⟩ : Fin n)),
        (K (((LLFPB4_moveFirst p).trans σ) b) - K (((LLFPB4_moveFirst p).trans σ) a) - h) =
      LLFPB4_externalPairProduct h K p σ := by
    unfold LLFPB4_externalPairProduct
    refine Finset.prod_equiv (LLFPB4_moveFirst p) ?_ ?_
    · intro a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      rw [LLFPB4_aux_move_eq_iff, hz a]
    · intro a ha
      have ha0 : a.val ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at ha
        exact (hz a).mp ha
      refine Finset.prod_equiv (LLFPB4_moveFirst p) ?_ ?_
      · intro b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        rw [LLFPB4_aux_move_eq_iff, hz b]
        constructor
        · rintro ⟨hab, hb0⟩
          exact ⟨(LLFPB4_aux_move_mono p a b ha0 hb0).mp hab, hb0⟩
        · rintro ⟨hab, hb0⟩
          exact ⟨(LLFPB4_aux_move_mono p a b ha0 hb0).mpr hab, hb0⟩
      · intro b _
        simp
  unfold LLFPB4_amp
  rw [hsign, hD, h1, hT1, hT2]
  ring

theorem LLFPB4_aux_amp_update {n : ℕ} (h z : ℂ) (K : Fin n → ℂ) (p : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    LLFPB4_amp h (Function.update K (σ p) z) σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (((∏ i ∈ Finset.univ.filter (fun i => i < p), (z - K (σ i) - h)) *
          (∏ i ∈ Finset.univ.filter (fun i => p < i), (K (σ i) - z - h))) *
          LLFPB4_externalPairProduct h K p σ) := by
  have hD := LLFPB4_aux_double_prod_split
    (fun a b => Function.update K (σ p) z (σ b) - Function.update K (σ p) z (σ a) - h) p
  beta_reduce at hD
  have hupd : ∀ a : Fin n, a ≠ p → Function.update K (σ p) z (σ a) = K (σ a) := fun a ha => by
    simp [Function.update_apply, ha]
  have hpp : Function.update K (σ p) z (σ p) = z := by simp
  have e1 : ∏ a ∈ Finset.univ.filter (fun a : Fin n => a < p),
      (Function.update K (σ p) z (σ p) - Function.update K (σ p) z (σ a) - h) =
      ∏ a ∈ Finset.univ.filter (fun a : Fin n => a < p), (z - K (σ a) - h) := by
    refine Finset.prod_congr rfl (fun a ha => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [hpp, hupd a ha.ne]
  have e2 : ∏ b ∈ Finset.univ.filter (fun b : Fin n => p < b),
      (Function.update K (σ p) z (σ b) - Function.update K (σ p) z (σ p) - h) =
      ∏ b ∈ Finset.univ.filter (fun b : Fin n => p < b), (K (σ b) - z - h) := by
    refine Finset.prod_congr rfl (fun b hb => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [hpp, hupd b hb.ne']
  have e3 : ∏ a ∈ Finset.univ.filter (fun a : Fin n => a ≠ p),
      ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b ∧ b ≠ p),
        (Function.update K (σ p) z (σ b) - Function.update K (σ p) z (σ a) - h) =
      LLFPB4_externalPairProduct h K p σ := by
    unfold LLFPB4_externalPairProduct
    refine Finset.prod_congr rfl (fun a ha => Finset.prod_congr rfl (fun b hb => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [hupd a ha, hupd b hb.2]
  unfold LLFPB4_amp
  rw [hD, e1, e2, e3]

theorem LLFPB4_threshold_amplitude_identity (n : ℕ) (h z : ℂ)
    (K : Fin n → ℂ) (p : Fin n) (σ : Equiv.Perm (Fin n)) :
    LLFPB4_amp h K ((LLFPB4_moveFirst p).trans σ) *
      LLFPB4_thresholdProduct h z K p σ =
    (∏ a ∈ Finset.univ.filter (fun a => a ≠ σ p), (K (σ p)-K a+h)) *
      LLFPB4_amp h (Function.update K (σ p) z) σ
  := by
  rw [LLFPB4_aux_amp_move, LLFPB4_aux_amp_update h z K p σ]
  have h62 := LLFPB4_input_pair_reversal n h K p σ
  have h117 := LLFPB4_output_pair_reversal n h z K p σ
  have h118 := LLFPB4_net_sign n p
  rw [h62, h117]
  linear_combination (((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (∏ a ∈ Finset.univ.filter (fun a => a ≠ σ p), (K (σ p)-K a+h)) *
    LLFPB4_externalPairProduct h K p σ * LLFPB4_thresholdProduct h z K p σ) * h118

end LiebLiniger.FixedPeriod.Quantum
