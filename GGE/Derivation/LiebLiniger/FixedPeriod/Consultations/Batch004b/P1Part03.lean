/-
Batch004b P1 statement skeleton, Part 03 of 09 (support-only, not rooted, no node credit).
Pieces: 31, 103, 19, 114, 20, 29, 32, 21, 87, 101, 102, 88, 104, 105
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateATerm
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import LiebLiniger.FixedPeriod.Quantum.VlaarWholeIdentification
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.Q1017OneBethePhysicalEigen
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part01
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part02

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/- auxiliary lemmas for pieces 104-105: order of slot keys equals order of ranks, pair reindexing -/
theorem LLFPB4_aux_rank_lt_iff {n : ℕ} (I : Finset (Fin n)) (g : Fin n → Fin (n+1))
    (i j : Fin n) :
    LLFPB4_slotKey I g i < LLFPB4_slotKey I g j ↔
      LLFPB4_rankNat I g i < LLFPB4_rankNat I g j := by
  unfold LLFPB4_rankNat
  constructor
  · intro h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [h], by simp⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
  · intro h
    by_contra hnot
    rw [not_lt] at hnot
    have hsub : Finset.univ.filter (fun k => LLFPB4_slotKey I g k < LLFPB4_slotKey I g j) ⊆
        Finset.univ.filter (fun k => LLFPB4_slotKey I g k < LLFPB4_slotKey I g i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      omega
    exact absurd (Finset.card_le_card hsub) (not_le.2 h)

theorem LLFPB4_aux_key_symm_lt_iff {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c)
    (a b : Fin n) :
    LLFPB4_slotKey c.selected c.gap ((LLFPB4_rankEquiv c hc).symm a) <
        LLFPB4_slotKey c.selected c.gap ((LLFPB4_rankEquiv c hc).symm b) ↔ a < b := by
  rw [LLFPB4_aux_rank_lt_iff]
  have h : ∀ i, (LLFPB4_rankEquiv c hc i).val = LLFPB4_rankNat c.selected c.gap i :=
    fun i => rfl
  rw [← h, ← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

theorem LLFPB4_aux_reindex {n : ℕ} {M : Type*} [CommMonoid M] (R : Equiv.Perm (Fin n))
    (F : Fin n → Fin n → M) :
    ∏ i, ∏ j, F i j = ∏ a, ∏ b, F (R.symm a) (R.symm b) := by
  rw [← Equiv.prod_comp R.symm (fun i => ∏ j, F i j)]
  exact Finset.prod_congr rfl fun a _ =>
    (Equiv.prod_comp R.symm (fun j => F (R.symm a) j)).symm

theorem LLFPB4_aux_sign_cast {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign ρ : ℤ) : ℂ) =
      ∏ a : Fin n, ∏ b : Fin n, (if a < b ∧ ρ b < ρ a then (-1 : ℂ) else 1) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp only [Units.coe_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hI : Finset.Ioi a = Finset.univ.filter (fun b => a < b) := by ext; simp
  rw [hI, Finset.prod_filter]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · by_cases h2 : ρ a < ρ b
    · have h3 : ¬ ρ b < ρ a := not_lt.2 h2.le
      simp [hab, h2, h3]
    · have h3 : ρ b < ρ a :=
        lt_of_le_of_ne (not_lt.1 h2) fun e => hab.ne (ρ.injective e).symm
      simp [hab, h2, h3]
  · simp [hab]



/- auxiliary lemmas for pieces 31 and 19: boundary nodes are monotone, slot keys and inputs by case -/
theorem LLFPB4_aux_P03_nodeX_succ {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    LLFPB4_nodeX α x (i.val + 1) = x i := by
  simp [LLFPB4_nodeX, i.isLt]

theorem LLFPB4_aux_P03_nodeX_mono {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (hx : StrictMono x)
    (hα : ∀ i, α < x i) {m m' : ℕ} (h : m ≤ m') (h' : m' ≤ n) :
    LLFPB4_nodeX α x m ≤ LLFPB4_nodeX α x m' := by
  unfold LLFPB4_nodeX
  by_cases h0 : m = 0
  · by_cases h0' : m' = 0
    · subst h0; subst h0'; simp
    · rw [if_pos h0, if_neg h0', dif_pos (by omega)]
      exact (hα _).le
  · have h0' : m' ≠ 0 := by omega
    rw [if_neg h0, if_neg h0', dif_pos (by omega), dif_pos (by omega)]
    exact hx.monotone (Fin.mk_le_mk.2 (by omega))

theorem LLFPB4_aux_slotKey_sel {n : ℕ} {I : Finset (Fin n)} (g : Fin n → Fin (n+1))
    {i : Fin n} (hi : i ∈ I) : LLFPB4_slotKey I g i = 2 * (g i).val + 1 := if_pos hi

theorem LLFPB4_aux_slotKey_unsel {n : ℕ} {I : Finset (Fin n)} (g : Fin n → Fin (n+1))
    {i : Fin n} (hi : i ∉ I) : LLFPB4_slotKey I g i = 2 * (i.val + 1) := if_neg hi




/- B4-0014-31: Input order is fixed throughout each elementary box -/
-- NEW (proposed)
def LLFPB4_inputX {n : ℕ} (c : LLFPB4_ARaw n)
    (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ c.selected then y i else x i

theorem LLFPB4_aux_inputX_sel {n : ℕ} (c : LLFPB4_ARaw n) (x y : Fin n → ℝ)
    {i : Fin n} (hi : i ∈ c.selected) : LLFPB4_inputX c x y i = y i := if_pos hi

theorem LLFPB4_aux_inputX_unsel {n : ℕ} (c : LLFPB4_ARaw n) (x y : Fin n → ℝ)
    {i : Fin n} (hi : i ∉ c.selected) : LLFPB4_inputX c x y i = x i := if_neg hi

-- NEW (proposed)
theorem LLFPB4_box_input_order (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (α : ℝ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hα : ∀ i, α < x i)
    (hy : ∀ i ∈ c.selected,
      LLFPB4_nodeX α x (c.gap i).val < y i ∧
      y i < LLFPB4_nodeX α x ((c.gap i).val+1))
    (i j : Fin n) :
    LLFPB4_inputX c x y i < LLFPB4_inputX c x y j ↔
      LLFPB4_slotKey c.selected c.gap i < LLFPB4_slotKey c.selected c.gap j
  := by
  have hinj := LLFPB4_slotKey_injective n c.selected c.gap hc.1
  have fwd : ∀ i j, LLFPB4_slotKey c.selected c.gap i < LLFPB4_slotKey c.selected c.gap j →
      LLFPB4_inputX c x y i < LLFPB4_inputX c x y j := by
    intro i j hij
    have hi' := i.isLt
    have hj' := j.isLt
    by_cases hi : i ∈ c.selected <;> by_cases hj : j ∈ c.selected
    · rw [LLFPB4_aux_slotKey_sel _ hi, LLFPB4_aux_slotKey_sel _ hj] at hij
      rw [LLFPB4_aux_inputX_sel _ _ _ hi, LLFPB4_aux_inputX_sel _ _ _ hj]
      have hgj := (hc.1 j hj).2
      calc y i < LLFPB4_nodeX α x ((c.gap i).val + 1) := (hy i hi).2
        _ ≤ LLFPB4_nodeX α x (c.gap j).val := LLFPB4_aux_P03_nodeX_mono α x hx hα (by omega) (by omega)
        _ < y j := (hy j hj).1
    · rw [LLFPB4_aux_slotKey_sel _ hi, LLFPB4_aux_slotKey_unsel _ hj] at hij
      rw [LLFPB4_aux_inputX_sel _ _ _ hi, LLFPB4_aux_inputX_unsel _ _ _ hj]
      calc y i < LLFPB4_nodeX α x ((c.gap i).val + 1) := (hy i hi).2
        _ ≤ LLFPB4_nodeX α x (j.val + 1) := LLFPB4_aux_P03_nodeX_mono α x hx hα (by omega) (by omega)
        _ = x j := LLFPB4_aux_P03_nodeX_succ α x j
    · rw [LLFPB4_aux_slotKey_unsel _ hi, LLFPB4_aux_slotKey_sel _ hj] at hij
      rw [LLFPB4_aux_inputX_unsel _ _ _ hi, LLFPB4_aux_inputX_sel _ _ _ hj]
      have hgj := (hc.1 j hj).2
      calc x i = LLFPB4_nodeX α x (i.val + 1) := (LLFPB4_aux_P03_nodeX_succ α x i).symm
        _ ≤ LLFPB4_nodeX α x (c.gap j).val := LLFPB4_aux_P03_nodeX_mono α x hx hα (by omega) (by omega)
        _ < y j := (hy j hj).1
    · rw [LLFPB4_aux_slotKey_unsel _ hi, LLFPB4_aux_slotKey_unsel _ hj] at hij
      rw [LLFPB4_aux_inputX_unsel _ _ _ hi, LLFPB4_aux_inputX_unsel _ _ _ hj]
      exact hx (Fin.lt_def.2 (by omega))
  refine ⟨fun h => ?_, fwd i j⟩
  by_contra hn
  rcases lt_trichotomy (LLFPB4_slotKey c.selected c.gap i)
      (LLFPB4_slotKey c.selected c.gap j) with hlt | heq | hgt
  · exact hn hlt
  · have := hinj heq
    subst this
    exact lt_irrefl _ h
  · exact lt_asymm h (fwd j i hgt)



/- B4-0014-103: Sorting is invariant under every coordinate permutation -/
-- NEW (name proposed).
theorem LLFPB4_sort_comp_perm {N : ℕ} (x : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    LLFPB4_sort (x ∘ σ) = LLFPB4_sort x
  := by
  unfold LLFPB4_sort
  exact Tuple.comp_perm_comp_sort_eq_comp_sort



/- B4-0014-19: Wavefunction on one elementary box has its sorted input expansion -/
-- NEW (name proposed).
theorem LLFPB4_wave_box_expansion {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c)
    (α : ℝ) (x y : Fin n → ℝ) (hx : StrictMono x)
    (hα : ∀ i, α < x i)
    (hy : ∀ i ∈ c.selected,
      LLFPB4_nodeX α x (c.gap i).val < y i ∧
      y i < LLFPB4_nodeX α x ((c.gap i).val+1)) :
  LLFPB4_wave h K (LLFPB4_inputX c x y) =
    ∑ σ : Equiv.Perm (Fin n), LLFPB4_amp h K σ *
      Complex.exp (Complex.I * ∑ i : Fin n,
        K (σ (LLFPB4_rankEquiv c hc i)) *
          (LLFPB4_inputX c x y i : ℂ))
  := by
  set R := LLFPB4_rankEquiv c hc with hR
  have hmono : Monotone (LLFPB4_inputX c x y ∘ R.symm) := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (LLFPB4_box_input_order n c hc α x y hx hα hy _ _).2
        ((LLFPB4_aux_key_symm_lt_iff c hc a b).2 hlt) |>.le
  have hsort : LLFPB4_sort (LLFPB4_inputX c x y) = LLFPB4_inputX c x y ∘ R.symm :=
    Tuple.unique_monotone (Tuple.monotone_sort _) hmono
  unfold LLFPB4_wave LLFPB4_chi
  rw [hsort]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 3
  rw [← Equiv.sum_comp R]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp



/- B4-0014-114: The product of endpoint signs is lower-endpoint parity -/
-- NEW (name proposed).
theorem LLFPB4_endpoint_sign_parity {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (upper : ι → Bool) :
  (∏ i ∈ I, (if upper i then (1 : ℂ) else -1)) =
    (-1 : ℂ)^((I.filter (fun i => upper i = false)).card)
  := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2
  ext i
  simp



/- B4-0014-20: Clearing denominators in the coefficient of one endpoint configuration -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.weight (generic ring; sortedLabel/chamberCoeff form of the same coefficient).
-- NEW (name proposed).
theorem LLFPB4_clear_endpoint_weight {n : ℕ} (h z : ℂ) (K : Fin n → ℂ)
    (c : LLFPB4_ARaw n) (hz : z ∉ Set.range K) :
  LLFPB4_denominator K z *
    (LLFPB4_slotAmp h K c *
      ∏ i ∈ c.selected,
        (h/(z-K (c.label i)) * (if c.upper i then (1 : ℂ) else -1))) =
    LLFPB4_weight h z K c
  := by
  have hne : ∀ i, z - K (c.label i) ≠ 0 := fun i =>
    sub_ne_zero.2 fun e => hz ⟨c.label i, e.symm⟩
  have hD : LLFPB4_denominator K z =
      (∏ i ∈ c.selected, (z - K (c.label i))) *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ c.selected), (z - K (c.label i)) := by
    unfold LLFPB4_denominator
    rw [← Equiv.prod_comp c.label (fun a => z - K a),
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ c.selected),
      Finset.filter_univ_mem]
  have hsel : (∏ i ∈ c.selected, (z - K (c.label i))) *
      (∏ i ∈ c.selected,
        (h/(z-K (c.label i)) * (if c.upper i then (1 : ℂ) else -1))) =
      h ^ c.selected.card * (-1 : ℂ) ^ (c.selected.filter (fun i => c.upper i = false)).card := by
    rw [← Finset.prod_mul_distrib, ← LLFPB4_endpoint_sign_parity c.selected c.upper]
    have : ∀ i ∈ c.selected, (z - K (c.label i)) *
        (h/(z-K (c.label i)) * (if c.upper i then (1 : ℂ) else -1)) =
        h * (if c.upper i then (1 : ℂ) else -1) := fun i _ => by
      field_simp [hne i]
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
  unfold LLFPB4_weight
  rw [hD]
  linear_combination
    (LLFPB4_slotAmp h K c *
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ c.selected), (z - K (c.label i))) * hsel



/- B4-0014-29: Endpoint destinations and occupant sets -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.inSlot, Cfg.occupants, Cfg.occ, ExpKey/Cfg.key, Cfg.key_z, Cfg.key_occ (key there is an ExpKey with N-valued rows; here an integer matrix with z column).
-- NEW (proposed)
def LLFPB4_dest {n : ℕ} (c : LLFPB4_ARaw n) (i : Fin n) : ℕ :=
  if i ∈ c.selected then (c.gap i).val + (if c.upper i then 1 else 0)
  else i.val+1

def LLFPB4_occupants {n : ℕ} (c : LLFPB4_ARaw n) (v : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => LLFPB4_dest c i = v)

def LLFPB4_rootsAt {n : ℕ} (c : LLFPB4_ARaw n) (v : ℕ) : Finset (Fin n) :=
  (LLFPB4_occupants c v).image c.label

def LLFPB4_Free {n : ℕ} (c : LLFPB4_ARaw n) : Prop :=
  ∀ p : Fin n, (LLFPB4_occupants c (p.val+1)).card ≤ 1

def LLFPB4_LeastCollision {n : ℕ} (c : LLFPB4_ARaw n) (p : Fin n) : Prop :=
  (LLFPB4_occupants c (p.val+1)).card = 2 ∧
    ∀ i : Fin n, i < p → (LLFPB4_occupants c (i.val+1)).card ≤ 1

-- CORRECTION (decidability convention, reviewer 41-80 correction 2): explicit instances instead of a blanket
-- `Classical.propDecidable`; these make the `if ... Free ...` / `LeastCollision` conditions of pieces 50-51, 64-67 decidable.
instance LLFPB4_Free_decidable {n : ℕ} : DecidablePred (@LLFPB4_Free n) := by
  intro c; unfold LLFPB4_Free; infer_instance

instance LLFPB4_LeastCollision_decidable {n : ℕ} (c : LLFPB4_ARaw n) :
    DecidablePred (LLFPB4_LeastCollision c) := by
  intro p; unfold LLFPB4_LeastCollision; infer_instance

def LLFPB4_key {n : ℕ} (c : LLFPB4_ARaw n)
    (v a : Fin (n+1)) : ℤ :=
  if a.val < n then
    ∑ i : Fin n, if LLFPB4_dest c i = v.val ∧ (c.label i).val = a.val then 1 else 0
  else
    (if ∃ i ∈ c.selected, i.val+1 = v.val then 1 else 0) -
      ((c.selected.filter (fun i => LLFPB4_dest c i = v.val)).card : ℤ)

-- NEW (proposed)
theorem LLFPB4_key_root (n : ℕ) (c : LLFPB4_ARaw n)
    (v : Fin (n+1)) (a : Fin n) :
    LLFPB4_key c v (Fin.castSucc a) =
      if ∃ i, c.label i = a ∧ LLFPB4_dest c i = v.val then 1 else 0

-- NEW (proposed)
  := by
  unfold LLFPB4_key
  rw [if_pos (by simp)]
  have hex : (∃ i, c.label i = a ∧ LLFPB4_dest c i = v.val) ↔
      LLFPB4_dest c (c.label.symm a) = v.val :=
    ⟨fun ⟨i, hi, hd⟩ => by rw [← hi, Equiv.symm_apply_apply]; exact hd,
      fun h => ⟨_, Equiv.apply_symm_apply _ _, h⟩⟩
  simp only [hex]
  rw [Finset.sum_eq_single (c.label.symm a)]
  · simp
  · intro i _ hi
    have : (c.label i).val ≠ (Fin.castSucc a).val := by
      intro e
      apply hi
      have : c.label i = a := Fin.ext (by simpa using e)
      rw [← this, Equiv.symm_apply_apply]
    have h2 : ¬ (LLFPB4_dest c i = v.val ∧ (c.label i).val = (Fin.castSucc a).val) :=
      fun h => this h.2
    rw [if_neg h2]
  · intro h; exact absurd (Finset.mem_univ _) h


theorem LLFPB4_key_z (n : ℕ) (c : LLFPB4_ARaw n)
    (v : Fin (n+1)) :
    LLFPB4_key c v (Fin.last n) =
      (if v.val = 0 then 0 else 1) - (LLFPB4_occupants c v.val).card
  := by
  unfold LLFPB4_key
  rw [if_neg (by simp)]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := LLFPB4_occupants c v.val) (fun i => i ∈ c.selected)
  have h1 : (LLFPB4_occupants c v.val).filter (fun i => i ∈ c.selected) =
      c.selected.filter (fun i => LLFPB4_dest c i = v.val) := by
    ext i
    simp only [LLFPB4_occupants, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [h1] at hsplit
  have hv := v.isLt
  by_cases h0 : v.val = 0
  · have hex : ¬ ∃ i ∈ c.selected, i.val + 1 = v.val := fun ⟨i, _, e⟩ => by omega
    have h2 : (LLFPB4_occupants c v.val).filter (fun i => i ∉ c.selected) = ∅ := by
      ext i
      simp only [LLFPB4_occupants, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨hd, hn⟩
      simp only [LLFPB4_dest, hn, if_false] at hd
      omega
    rw [h2, Finset.card_empty] at hsplit
    rw [if_neg hex, if_pos h0]
    omega
  · set i0 : Fin n := ⟨v.val - 1, by omega⟩ with hi0
    by_cases hs : i0 ∈ c.selected
    · have hex : ∃ i ∈ c.selected, i.val + 1 = v.val := ⟨i0, hs, by simp [hi0]; omega⟩
      have h2 : (LLFPB4_occupants c v.val).filter (fun i => i ∉ c.selected) = ∅ := by
        ext i
        simp only [LLFPB4_occupants, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨hd, hn⟩
        simp only [LLFPB4_dest, hn, if_false] at hd
        have : i = i0 := Fin.ext (by simp [hi0]; omega)
        exact hn (this ▸ hs)
      rw [h2, Finset.card_empty] at hsplit
      rw [if_pos hex, if_neg h0]
      omega
    · have hex : ¬ ∃ i ∈ c.selected, i.val + 1 = v.val := by
        rintro ⟨i, hi, e⟩
        have : i = i0 := Fin.ext (by simp [hi0]; omega)
        exact hs (this ▸ hi)
      have h2 : (LLFPB4_occupants c v.val).filter (fun i => i ∉ c.selected) = {i0} := by
        ext i
        simp only [LLFPB4_occupants, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hn⟩
          simp only [LLFPB4_dest, hn, if_false] at hd
          exact Fin.ext (by simp [hi0]; omega)
        · rintro rfl
          refine ⟨?_, hs⟩
          simp only [LLFPB4_dest, hs, if_false]
          simp [hi0]; omega
      rw [h2, Finset.card_singleton] at hsplit
      rw [if_neg hex, if_neg h0]
      omega



/- B4-0014-32: Every physical root has exactly one destination -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg.sum_occ, Cfg.occ_le_two.
-- NEW (proposed)
theorem LLFPB4_destination_bounded (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (i : Fin n) : LLFPB4_dest c i ≤ n

-- NEW (proposed)
  := by
  have hi := i.isLt
  unfold LLFPB4_dest
  split_ifs with hs hu
  · have := (hc.1 i hs).2; omega
  · have := (hc.1 i hs).2; omega
  · omega


theorem LLFPB4_occupancy_mass (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) :
    ∑ v : Fin (n+1), (LLFPB4_occupants c v.val).card = n

-- NEW (proposed)
  := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.range (n+1)) (f := LLFPB4_dest c)
    (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (LLFPB4_destination_bounded n c hc i)))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [Fin.sum_univ_eq_sum_range (fun v => (LLFPB4_occupants c v).card) (n+1)]
  exact h.symm


theorem LLFPB4_root_occupancy_card (n : ℕ) (c : LLFPB4_ARaw n) (v : ℕ) :
    (LLFPB4_rootsAt c v).card = (LLFPB4_occupants c v).card
  := by
  unfold LLFPB4_rootsAt
  exact Finset.card_image_of_injective _ c.label.injective



/- auxiliary lemmas for piece 21: sums over nodes grouped by destination -/
theorem LLFPB4_aux_sum_dest {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c)
    (H : Fin n → ℕ → ℂ) :
    ∑ v : Fin (n+1), ∑ i : Fin n, (if LLFPB4_dest c i = v.val then H i v.val else 0) =
      ∑ i : Fin n, H i (LLFPB4_dest c i) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun m => if LLFPB4_dest c i = m then H i m else 0) (n+1),
    Finset.sum_ite_eq, if_pos (Finset.mem_range.2
      (Nat.lt_succ_of_le (LLFPB4_destination_bounded n c hc i)))]

theorem LLFPB4_aux_key_root_sum {n : ℕ} (c : LLFPB4_ARaw n) (K : Fin n → ℂ) (v : Fin (n+1)) :
    ∑ a : Fin n, ((LLFPB4_key c v a.castSucc : ℤ) : ℂ) * K a =
      ∑ i : Fin n, (if LLFPB4_dest c i = v.val then K (c.label i) else 0) := by
  refine Fintype.sum_equiv c.label.symm _ _ (fun a => ?_)
  rw [LLFPB4_key_root, Equiv.apply_symm_apply]
  have hex : (∃ i, c.label i = a ∧ LLFPB4_dest c i = v.val) ↔
      LLFPB4_dest c (c.label.symm a) = v.val :=
    ⟨fun ⟨i, hi, hd⟩ => by rw [← hi, Equiv.symm_apply_apply]; exact hd,
      fun h => ⟨_, Equiv.apply_symm_apply _ _, h⟩⟩
  by_cases h : LLFPB4_dest c (c.label.symm a) = v.val
  · rw [if_pos (hex.2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h (hex.1 h')), if_neg h]; simp

theorem LLFPB4_aux_key_z_cast {n : ℕ} (c : LLFPB4_ARaw n) (v : Fin (n+1)) :
    ((LLFPB4_key c v (Fin.last n) : ℤ) : ℂ) =
      (if v.val = 0 then 0 else 1) -
        ∑ i : Fin n, (if LLFPB4_dest c i = v.val then (1 : ℂ) else 0) := by
  rw [LLFPB4_key_z]
  unfold LLFPB4_occupants
  rw [Finset.card_filter]
  push_cast
  split_ifs <;> simp



/- B4-0014-21: The formal endpoint exponent evaluates to the kernel phase -/
-- NEW (names proposed). Columns 0,...,n-1 are roots; column n is z.
noncomputable def LLFPB4_keyValue {n : ℕ} (α : ℝ) (x : Fin n → ℝ)
    (K : Fin n → ℂ) (z : ℂ) (q : Fin (n+1) → Fin (n+1) → ℤ) : ℂ :=
  ∑ v : Fin (n+1), (LLFPB4_nodeX α x v.val : ℂ) *
    ((∑ a : Fin n, (q v a.castSucc : ℂ) * K a) +
      (q v (Fin.last n) : ℂ) * z)

noncomputable def LLFPB4_keyExp {n : ℕ} (α : ℝ) (x : Fin n → ℝ)
    (K : Fin n → ℂ) (z : ℂ) (q : Fin (n+1) → Fin (n+1) → ℤ) : ℂ :=
  Complex.exp (Complex.I * LLFPB4_keyValue α x K z q)

theorem LLFPB4_endpoint_key_value {n : ℕ} (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (α : ℝ) (x : Fin n → ℝ) (K : Fin n → ℂ) (z : ℂ) :
  LLFPB4_keyValue α x K z (LLFPB4_key c) =
    (∑ i ∈ Finset.univ.filter (fun i => i ∉ c.selected),
      K (c.label i) * (x i : ℂ)) +
    (∑ i ∈ c.selected,
      (z*(x i : ℂ) + (K (c.label i)-z) *
        (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ)))
  := by
  unfold LLFPB4_keyValue
  have e1 : ∀ v : Fin (n+1),
      (LLFPB4_nodeX α x v.val : ℂ) *
        ((∑ a : Fin n, ((LLFPB4_key c v a.castSucc : ℤ) : ℂ) * K a) +
          ((LLFPB4_key c v (Fin.last n) : ℤ) : ℂ) * z) =
      (∑ i : Fin n, (if LLFPB4_dest c i = v.val
          then (LLFPB4_nodeX α x v.val : ℂ) * K (c.label i) else 0)) +
        z * ((if v.val = 0 then 0 else (LLFPB4_nodeX α x v.val : ℂ)) -
          ∑ i : Fin n, (if LLFPB4_dest c i = v.val
            then (LLFPB4_nodeX α x v.val : ℂ) else 0)) := by
    intro v
    rw [LLFPB4_aux_key_root_sum, LLFPB4_aux_key_z_cast]
    have hS1 : (∑ i : Fin n, (if LLFPB4_dest c i = v.val
          then (LLFPB4_nodeX α x v.val : ℂ) * K (c.label i) else 0)) =
        (LLFPB4_nodeX α x v.val : ℂ) *
          ∑ i : Fin n, (if LLFPB4_dest c i = v.val then K (c.label i) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    have hS2 : (∑ i : Fin n, (if LLFPB4_dest c i = v.val
          then (LLFPB4_nodeX α x v.val : ℂ) else 0)) =
        (LLFPB4_nodeX α x v.val : ℂ) *
          ∑ i : Fin n, (if LLFPB4_dest c i = v.val then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [hS1, hS2]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun v _ => e1 v), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib,
    LLFPB4_aux_sum_dest c hc (fun i m => (LLFPB4_nodeX α x m : ℂ) * K (c.label i)),
    LLFPB4_aux_sum_dest c hc (fun i m => (LLFPB4_nodeX α x m : ℂ))]
  have hq3 : ∑ v : Fin (n+1), (if v.val = 0 then (0 : ℂ) else (LLFPB4_nodeX α x v.val : ℂ)) =
      ∑ i : Fin n, (x i : ℂ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, if_true, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_neg (Nat.succ_ne_zero _), LLFPB4_aux_P03_nodeX_succ]
  rw [hq3]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i => i ∈ c.selected)
    (fun i => (z * (x i : ℂ) + (K (c.label i) - z) * (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ)))
  rw [Finset.filter_univ_mem] at hsplit
  have hunsel : ∑ i ∈ Finset.univ.filter (fun i => i ∉ c.selected),
      (z * (x i : ℂ) + (K (c.label i) - z) * (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ)) =
      ∑ i ∈ Finset.univ.filter (fun i => i ∉ c.selected), K (c.label i) * (x i : ℂ) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ∉ c.selected := (Finset.mem_filter.1 hi).2
    have : LLFPB4_dest c i = i.val + 1 := by simp [LLFPB4_dest, hi']
    rw [this, LLFPB4_aux_P03_nodeX_succ]
    ring
  have hall : ∑ i : Fin n,
      (z * (x i : ℂ) + (K (c.label i) - z) * (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ)) =
      z * (∑ i : Fin n, (x i : ℂ) - ∑ i : Fin n, (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ)) +
        ∑ i : Fin n, (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ) * K (c.label i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : Fin n, (K (c.label i) - z) * (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ) =
        ∑ i : Fin n, (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ) * K (c.label i) -
          z * ∑ i : Fin n, (LLFPB4_nodeX α x (LLFPB4_dest c i) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    ring
  rw [← hunsel]
  linear_combination (-1 : ℂ) * hsplit + (-1 : ℂ) * hall



/- B4-0014-87: Continuity of the finite chamber plane-wave sum -/
-- NEW (name proposed); LLFPB4_chi is defined in B4-0014-03.
theorem LLFPB4_chi_continuous {N : ℕ} (h : ℂ) (K : Fin N → ℂ) :
    Continuous (LLFPB4_chi h K)
  := by
  unfold LLFPB4_chi
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun a _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a))



/- auxiliary counting lemmas for the sorted tuple (pieces 101, 102) -/
theorem LLFPB4_aux_card_sort {N : ℕ} (x : Fin N → ℝ) (t : ℝ) :
    (Finset.univ.filter (fun j => x j ≤ t)).card =
      (Finset.univ.filter (fun k => LLFPB4_sort x k ≤ t)).card := by
  symm
  refine Finset.card_equiv (Tuple.sort x) fun k => ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, h.2⟩, fun h => ⟨Finset.mem_univ _, h.2⟩⟩

theorem LLFPB4_aux_sort_le_of_card {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (t : ℝ)
    (h : i.val + 1 ≤ (Finset.univ.filter (fun j => x j ≤ t)).card) :
    LLFPB4_sort x i ≤ t := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hsub : Finset.univ.filter (fun k => LLFPB4_sort x k ≤ t) ⊆ Finset.Iio i := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_Iio]
    by_contra hki
    replace hki := not_lt.1 hki
    have := Tuple.monotone_sort x hki
    exact absurd (lt_of_lt_of_le hlt this) (not_lt.2 hk)
  have := Finset.card_le_card hsub
  rw [Fin.card_Iio, ← LLFPB4_aux_card_sort] at this
  omega

theorem LLFPB4_aux_card_le_of_sort {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (t : ℝ)
    (h : LLFPB4_sort x i ≤ t) :
    i.val + 1 ≤ (Finset.univ.filter (fun j => x j ≤ t)).card := by
  have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun k => LLFPB4_sort x k ≤ t) := by
    intro k hk
    simp only [Finset.mem_Iic] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Tuple.monotone_sort x hk).trans h
  have := Finset.card_le_card hsub
  rw [Fin.card_Iic] at this
  rw [LLFPB4_aux_card_sort]
  exact this



/- B4-0014-101: Sorted coordinates equal their finite min-max order statistics -/
-- NEW (name proposed); i:Fin N guarantees N>0 whenever a coordinate is requested.
noncomputable def LLFPB4_orderStat {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset (Fin N), S.card = i.val + 1 ∧
    r = sSup (x '' (S : Set (Fin N)))}

theorem LLFPB4_sort_eq_orderStat {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    LLFPB4_sort x i = LLFPB4_orderStat x i
  := by
  unfold LLFPB4_orderStat
  symm
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨(Finset.Iic i).image (Tuple.sort x), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (Tuple.sort x).injective]
      simp
    · symm
      apply IsGreatest.csSup_eq
      constructor
      · exact ⟨Tuple.sort x i, by simp, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Iic] at hj
        obtain ⟨k, hk, rfl⟩ := hj
        exact Tuple.monotone_sort x hk
  · rintro r ⟨S, hS, rfl⟩
    apply LLFPB4_aux_sort_le_of_card
    have hsub : S ⊆ Finset.univ.filter (fun j => x j ≤ sSup (x '' (S : Set (Fin N)))) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_csSup ((S.finite_toSet.image x).bddAbove) ⟨j, hj, rfl⟩
    have := Finset.card_le_card hsub
    omega



/- B4-0014-102: Sorting is nonexpansive in the finite supremum norm -/
-- NEW (name proposed); function spaces carry their ordinary finite supremum norm.
theorem LLFPB4_sort_lipschitz (N : ℕ) :
    LipschitzWith 1 (LLFPB4_sort (n := N))
  := by
  have key : ∀ x y : Fin N → ℝ, ∀ i, LLFPB4_sort x i ≤ LLFPB4_sort y i + dist x y := by
    intro x y i
    apply LLFPB4_aux_sort_le_of_card
    have h1 := LLFPB4_aux_card_le_of_sort y i (LLFPB4_sort y i) le_rfl
    have hsub : Finset.univ.filter (fun j => y j ≤ LLFPB4_sort y i) ⊆
        Finset.univ.filter (fun j => x j ≤ LLFPB4_sort y i + dist x y) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have := dist_le_pi_dist x y j
      rw [Real.dist_eq, abs_le] at this
      linarith [this.2]
    have := Finset.card_le_card hsub
    omega
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [key y x i, dist_comm x y]
  · linarith [key x y i]



/- B4-0014-88: Sorting gives a continuous symmetric representative -/
-- NEW (name proposed); definitions LLFPB4_sort and LLFPB4_wave are in piece03.
theorem LLFPB4_wave_continuous_symmetric {N : ℕ} (h : ℂ) (K : Fin N → ℂ) :
    Continuous (LLFPB4_wave h K) ∧
      ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ),
        LLFPB4_wave h K (x ∘ σ) = LLFPB4_wave h K x
  := by
  constructor
  · unfold LLFPB4_wave
    exact (LLFPB4_chi_continuous h K).comp (LLFPB4_sort_lipschitz N).continuous
  · intro σ x
    unfold LLFPB4_wave
    rw [LLFPB4_sort_comp_perm]



/- B4-0014-104: Inversion parity of the rank-read root permutation -/
-- NEW (proposed)
theorem LLFPB4_rankRead_sign (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) :
    ((Equiv.Perm.sign ((LLFPB4_rankEquiv c hc).symm.trans c.label) : ℤ) : ℂ) =
      (-1 : ℂ)^LLFPB4_invCount c
  := by
  have hinv : (-1 : ℂ)^LLFPB4_invCount c = ∏ i : Fin n, ∏ j : Fin n,
      (if LLFPB4_slotKey c.selected c.gap i < LLFPB4_slotKey c.selected c.gap j ∧
        c.label j < c.label i then (-1 : ℂ) else 1) := by
    unfold LLFPB4_invCount
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [LLFPB4_aux_sign_cast, hinv]
  conv_rhs => rw [LLFPB4_aux_reindex (LLFPB4_rankEquiv c hc)]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  simp only [Equiv.trans_apply, LLFPB4_aux_key_symm_lt_iff c hc]
  exact if_congr Iff.rfl rfl rfl



/- B4-0014-105: Pair-product reindexing identifies slot and source amplitudes -/
-- NEW (proposed)
theorem LLFPB4_slotAmp_eq_amp (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (h : ℂ) (K : Fin n → ℂ) :
    LLFPB4_slotAmp h K c =
      LLFPB4_amp h K ((LLFPB4_rankEquiv c hc).symm.trans c.label)
  := by
  unfold LLFPB4_slotAmp LLFPB4_amp
  rw [← LLFPB4_rankRead_sign n c hc]
  congr 1
  have hp : ∀ (P : Fin n → Fin n → Prop) [∀ i, DecidablePred (P i)] (f : Fin n → Fin n → ℂ),
      ∏ i, ∏ j ∈ Finset.univ.filter (P i), f i j = ∏ i, ∏ j, if P i j then f i j else 1 :=
    fun P _ f => Finset.prod_congr rfl fun i _ => Finset.prod_filter _ _
  rw [hp (fun i j => LLFPB4_slotKey c.selected c.gap i < LLFPB4_slotKey c.selected c.gap j)
      (fun i j => K (c.label j) - K (c.label i) - h),
    hp (fun a b => a < b)
      (fun a b => K (((LLFPB4_rankEquiv c hc).symm.trans c.label) b) -
        K (((LLFPB4_rankEquiv c hc).symm.trans c.label) a) - h),
    LLFPB4_aux_reindex (LLFPB4_rankEquiv c hc)]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  simp only [Equiv.trans_apply, LLFPB4_aux_key_symm_lt_iff c hc]

end LiebLiniger.FixedPeriod.Quantum
