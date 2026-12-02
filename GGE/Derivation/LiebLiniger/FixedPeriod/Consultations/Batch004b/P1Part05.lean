/-
Batch004b P1 statement skeleton, Part 05 of 09 (support-only, not rooted, no node credit).
Pieces: 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51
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

theorem LLFPB4_aux_ARaw_ext {n : ℕ} {a b : LLFPB4_ARaw n}
    (hs : a.selected = b.selected) (hg : a.gap = b.gap) (hu : a.upper = b.upper)
    (hl : a.label = b.label) : a = b := by
  cases a; cases b; simp_all


/- B4-0014-38: Exterior retained data and external admissibility -/
-- NEW (proposed): canonical reference records encode the explicit exterior tuple.
structure LLFPB4_RetRaw (n : ℕ) where
  base : LLFPB4_ARaw n
  p : Fin n
  q : Fin n
  deriving Fintype, DecidableEq

def LLFPB4_RetValid {n : ℕ} (d : LLFPB4_RetRaw n) : Prop :=
  LLFPB4_AValid d.base ∧ d.p ∉ d.base.selected ∧
    LLFPB4_Next d.base.selected d.p d.q ∧
    (d.base.gap d.q).val = d.p.val ∧ d.base.upper d.q = true ∧
    d.base.label d.q < d.base.label d.p ∧
    ∀ i : Fin n, i < d.p →
      (LLFPB4_occupants d.base (i.val+1)).card ≤ 1

-- CORRECTION (decidability convention, reviewer 01-40 correction 2): `abbrev` + explicit `DecidablePred`
-- gives the computable `Subtype.fintype` instead of pass-1's `Finite`/`Fintype.ofFinite`.
instance LLFPB4_RetValid_decidable {n : ℕ} : DecidablePred (@LLFPB4_RetValid n) := by
  intro d; unfold LLFPB4_RetValid; infer_instance

abbrev LLFPB4_RetData (n : ℕ) := {d : LLFPB4_RetRaw n // LLFPB4_RetValid d}

theorem LLFPB4_aux_RetRaw_ext {n : ℕ} {a b : LLFPB4_RetRaw n}
    (hb : a.base = b.base) (hp : a.p = b.p) (hq : a.q = b.q) : a = b := by
  cases a; cases b; simp_all

-- NEW (proposed)
theorem LLFPB4_retained_encode_injective (n : ℕ) :
    Function.Injective (fun d : LLFPB4_RetData n =>
      (d.val.base, d.val.p, d.val.q))
  := by
  intro d e h
  simp only [Prod.mk.injEq] at h
  exact Subtype.ext (LLFPB4_aux_RetRaw_ext h.1 h.2.1 h.2.2)



/- B4-0014-39: Explicit erasure map from a least-collision configuration -/
-- NEW (proposed): no quotient and no choice of a fibre representative.
def LLFPB4_erase {n : ℕ} (c : LLFPB4_ARaw n) (p q : Fin n) : LLFPB4_RetRaw n :=
  { base :=
      { selected := c.selected.erase p
        gap := Function.update (Function.update c.gap p 0) q
          ⟨p.val, Nat.lt_succ_of_lt p.isLt⟩
        upper := Function.update (Function.update c.upper p false) q true
        label := if c.label q < c.label p then c.label
          else (Equiv.swap p q).trans c.label }
    p := p
    q := q }

-- NEW (proposed): mode0 left-spectator, mode1 right-spectator, mode2 selected;
-- the Bool records whether the adjacent sorted-root order is reversed.

def LLFPB4_rowOf {n : ℕ} (c : LLFPB4_ARaw n) (p q : Fin n) : Fin 3 × Bool :=
  if p ∈ c.selected then (2, decide (c.label q < c.label p))
  else if c.upper q then (0, decide (c.label p < c.label q))
  else (1, decide (c.label q < c.label p))

-- NEW (proposed)
theorem LLFPB4_erase_valid (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (p q : Fin n)
    (hp : LLFPB4_LeastCollision c p)
    (hq : LLFPB4_Next (c.selected.erase p) p q) :
    LLFPB4_RetValid (LLFPB4_erase c p q)
  := by
  have hpq : p ≠ q := ne_of_lt hq.2.1
  have hqp : q ≠ p := hpq.symm
  have hqI : q ∈ c.selected := Finset.mem_of_mem_erase hq.1
  refine ⟨⟨?_, ?_⟩, ?_, hq, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i ∈ c.selected.erase p := hi
    have hip : i ≠ p := Finset.ne_of_mem_erase hi'
    have hiI : i ∈ c.selected := Finset.mem_of_mem_erase hi'
    by_cases hiq : i = q
    · subst hiq
      simp only [LLFPB4_erase, Function.update_self]
      refine ⟨?_, le_of_lt hq.2.1⟩
      unfold LLFPB4_predNode
      apply Finset.sup_le
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hjp : j ≠ p := Finset.ne_of_mem_erase hj1
      have hnl : ¬ p < j := fun hlt => absurd (hq.2.2 j hj1 hlt) (not_le.mpr hj2)
      have hjl : j < p := lt_of_le_of_ne (not_lt.mp hnl) hjp
      exact Nat.succ_le_of_lt hjl
    · simp only [LLFPB4_erase, Function.update_of_ne hiq, Function.update_of_ne hip]
      obtain ⟨h1, h2⟩ := hc.1 i hiI
      refine ⟨le_trans ?_ h1, h2⟩
      unfold LLFPB4_predNode
      exact Finset.sup_mono (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
  · intro i hi
    have hi' : i ∉ c.selected.erase p := hi
    by_cases hip : i = p
    · subst hip
      simp [LLFPB4_erase, hpq]
    · have hiI : i ∉ c.selected := fun h => hi' (Finset.mem_erase.mpr ⟨hip, h⟩)
      have hiq : i ≠ q := fun h => hiI (h ▸ hqI)
      simp only [LLFPB4_erase, Function.update_of_ne hiq, Function.update_of_ne hip]
      exact hc.2 i hiI
  · simp [LLFPB4_erase]
  · simp [LLFPB4_erase]
  · simp [LLFPB4_erase]
  · show (LLFPB4_erase c p q).base.label q < (LLFPB4_erase c p q).base.label p
    simp only [LLFPB4_erase]
    split_ifs with h
    · exact h
    · have hne : c.label p ≠ c.label q := fun h' => hpq (c.label.injective h')
      have := lt_of_le_of_ne (not_lt.mp h) hne
      simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using this
  · intro i hi
    have hi : i < p := hi
    have hdp : LLFPB4_dest (LLFPB4_erase c p q).base p = p.val + 1 := by
      simp [LLFPB4_dest, LLFPB4_erase]
    have hdq : LLFPB4_dest (LLFPB4_erase c p q).base q = p.val + 1 := by
      simp [LLFPB4_dest, LLFPB4_erase, hqI, hqp]
    have hle : LLFPB4_occupants (LLFPB4_erase c p q).base (i.val+1) ⊆
        LLFPB4_occupants c (i.val+1) := by
      intro j hj
      simp only [LLFPB4_occupants, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hjp : j = p
      · rw [hjp] at hj
        omega
      by_cases hjq : j = q
      · rw [hjq] at hj
        omega
      have hjs : j ∈ c.selected ↔ j ∈ (LLFPB4_erase c p q).base.selected := by
        simp [LLFPB4_erase, hjp]
      unfold LLFPB4_dest at hj ⊢
      by_cases hjI : j ∈ c.selected
      · have hjI' := hjs.mp hjI
        simp only [hjI, hjI', ↓reduceIte] at hj ⊢
        simpa [LLFPB4_erase, Function.update_of_ne hjp, Function.update_of_ne hjq] using hj
      · have hjI' : j ∉ (LLFPB4_erase c p q).base.selected := fun h => hjI (hjs.mpr h)
        simp only [hjI, hjI', ↓reduceIte] at hj ⊢
        exact hj
    exact le_trans (Finset.card_le_card hle) (hp.2 i hi)



/- B4-0014-40: Left spectator reconstruction with either root order -/
-- NEW (proposed)
def LLFPB4_rebuildLeft {n : ℕ} (d : LLFPB4_RetRaw n) (b : Bool) : LLFPB4_ARaw n :=
  { d.base with label :=
      if b then (Equiv.swap d.p d.q).trans d.base.label else d.base.label }

-- NEW (proposed)
-- CORRECTION (reviewer 01-40, piece 40: TOO_WEAK): Pro's statement said nothing about labels or `AValid`, so the
-- title's "either root order" lived only in the proof sketch. Added the five conjuncts of the review: selected set
-- unchanged, `AValid`, and the label of `q`/`p` in both Bool modes (`b = true` swaps the two root labels).
theorem LLFPB4_left_local (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (b : Bool) :
    d.p ∉ (LLFPB4_rebuildLeft d b).selected ∧
    LLFPB4_dest (LLFPB4_rebuildLeft d b) d.p = d.p.val+1 ∧
    LLFPB4_dest (LLFPB4_rebuildLeft d b) d.q = d.p.val+1 ∧
    LLFPB4_slotKey (LLFPB4_rebuildLeft d b).selected
      (LLFPB4_rebuildLeft d b).gap d.q <
      LLFPB4_slotKey (LLFPB4_rebuildLeft d b).selected
        (LLFPB4_rebuildLeft d b).gap d.p ∧
    (LLFPB4_rebuildLeft d b).selected = d.base.selected ∧
    LLFPB4_AValid (LLFPB4_rebuildLeft d b) ∧
    (LLFPB4_rebuildLeft d b).label d.q =
      (if b then d.base.label d.p else d.base.label d.q) ∧
    (LLFPB4_rebuildLeft d b).label d.p =
      (if b then d.base.label d.q else d.base.label d.p)
  := by
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hg := hd.2.2.2.1
  have hu := hd.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, rfl, hd.1, ?_, ?_⟩
  · simpa [LLFPB4_rebuildLeft] using hpI
  · simp [LLFPB4_dest, LLFPB4_rebuildLeft, hpI]
  · simp [LLFPB4_dest, LLFPB4_rebuildLeft, hqI, hg, hu]
  · simp only [LLFPB4_slotKey, LLFPB4_rebuildLeft, hqI, hpI, ↓reduceIte]
    omega
  · cases b <;> simp [LLFPB4_rebuildLeft]
  · cases b <;> simp [LLFPB4_rebuildLeft]



/- B4-0014-41: Right spectator reconstruction with either root order -/
-- NEW (proposed)
def LLFPB4_rebuildRight {n : ℕ} (d : LLFPB4_RetRaw n) (b : Bool) : LLFPB4_ARaw n :=
  { d.base with
    gap := Function.update d.base.gap d.q
      ⟨d.p.val+1, Nat.succ_lt_succ d.p.isLt⟩
    upper := Function.update d.base.upper d.q false
    label := if b then d.base.label else (Equiv.swap d.p d.q).trans d.base.label }

-- NEW (proposed)
theorem LLFPB4_right_local (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (b : Bool) :
    d.p ∉ (LLFPB4_rebuildRight d b).selected ∧
    LLFPB4_dest (LLFPB4_rebuildRight d b) d.p = d.p.val+1 ∧
    LLFPB4_dest (LLFPB4_rebuildRight d b) d.q = d.p.val+1 ∧
    LLFPB4_slotKey (LLFPB4_rebuildRight d b).selected
      (LLFPB4_rebuildRight d b).gap d.p <
      LLFPB4_slotKey (LLFPB4_rebuildRight d b).selected
        (LLFPB4_rebuildRight d b).gap d.q
  := by
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [LLFPB4_rebuildRight] using hpI
  · simp [LLFPB4_dest, LLFPB4_rebuildRight, hpI]
  · simp [LLFPB4_dest, LLFPB4_rebuildRight, hqI]
  · simp only [LLFPB4_slotKey, LLFPB4_rebuildRight, hqI, hpI, ↓reduceIte,
      Function.update_self]
    omega



/- B4-0014-42: Selected collision reconstruction with either root order -/
-- CORRECTION NOTE (reviewer 41-80, correction 7): the `Bool` polarity is NOT uniform across the three modes
-- (`rowOf` records `decide (label q < label p)` in modes 1 and 2 but `decide (label p < label q)` in mode 0, and
-- `rebuildLeft` swaps when `b = true` while `rebuildRight`/`rebuildSelected` swap when `b = false`). The reviewer
-- verified that `rowOf (rebuild d t) = t` holds with these conventions; proof authors must not assume a uniform flag.
-- NEW (proposed)
def LLFPB4_rebuildSelected {n : ℕ} (d : LLFPB4_RetRaw n) (b : Bool) : LLFPB4_ARaw n :=
  { selected := insert d.p d.base.selected
    gap := Function.update (Function.update d.base.gap d.p
      ⟨d.p.val, Nat.lt_succ_of_lt d.p.isLt⟩) d.q
      ⟨d.p.val+1, Nat.succ_lt_succ d.p.isLt⟩
    upper := Function.update (Function.update d.base.upper d.p true) d.q false
    label := if b then d.base.label else (Equiv.swap d.p d.q).trans d.base.label }

-- NEW (proposed)
theorem LLFPB4_selected_local (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (b : Bool) :
    d.p ∈ (LLFPB4_rebuildSelected d b).selected ∧
    LLFPB4_dest (LLFPB4_rebuildSelected d b) d.p = d.p.val+1 ∧
    LLFPB4_dest (LLFPB4_rebuildSelected d b) d.q = d.p.val+1 ∧
    LLFPB4_slotKey (LLFPB4_rebuildSelected d b).selected
      (LLFPB4_rebuildSelected d b).gap d.p <
      LLFPB4_slotKey (LLFPB4_rebuildSelected d b).selected
        (LLFPB4_rebuildSelected d b).gap d.q
  := by
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [LLFPB4_rebuildSelected]
  · simp [LLFPB4_dest, LLFPB4_rebuildSelected, hpq]
  · simp [LLFPB4_dest, LLFPB4_rebuildSelected, hqI]
  · simp [LLFPB4_slotKey, LLFPB4_rebuildSelected, hqI, hpq]



/- B4-0014-43: All reconstructed rows are valid and preserve exterior occupancy -/
-- NEW (proposed): total function with the three explicit local modes.
def LLFPB4_rebuild {n : ℕ} (d : LLFPB4_RetRaw n) (t : Fin 3 × Bool) : LLFPB4_ARaw n :=
  if t.1 = 0 then LLFPB4_rebuildLeft d t.2
  else if t.1 = 1 then LLFPB4_rebuildRight d t.2
  else LLFPB4_rebuildSelected d t.2

theorem LLFPB4_aux_fin3 (m : Fin 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  fin_cases m <;> simp

theorem LLFPB4_aux_rebuild_zero {n : ℕ} (d : LLFPB4_RetRaw n) (b : Bool) :
    LLFPB4_rebuild d ((0 : Fin 3), b) = LLFPB4_rebuildLeft d b := by
  simp [LLFPB4_rebuild]

theorem LLFPB4_aux_rebuild_one {n : ℕ} (d : LLFPB4_RetRaw n) (b : Bool) :
    LLFPB4_rebuild d ((1 : Fin 3), b) = LLFPB4_rebuildRight d b := by
  simp [LLFPB4_rebuild]

theorem LLFPB4_aux_rebuild_two {n : ℕ} (d : LLFPB4_RetRaw n) (b : Bool) :
    LLFPB4_rebuild d ((2 : Fin 3), b) = LLFPB4_rebuildSelected d b := by
  simp [LLFPB4_rebuild]

theorem LLFPB4_aux_rebuild_cases {n : ℕ} (d : LLFPB4_RetRaw n)
    (P : LLFPB4_ARaw n → Prop)
    (h0 : ∀ b, P (LLFPB4_rebuildLeft d b)) (h1 : ∀ b, P (LLFPB4_rebuildRight d b))
    (h2 : ∀ b, P (LLFPB4_rebuildSelected d b)) (t : Fin 3 × Bool) :
    P (LLFPB4_rebuild d t) := by
  obtain ⟨m, b⟩ := t
  rcases LLFPB4_aux_fin3 m with rfl | rfl | rfl
  · rw [LLFPB4_aux_rebuild_zero]; exact h0 b
  · rw [LLFPB4_aux_rebuild_one]; exact h1 b
  · rw [LLFPB4_aux_rebuild_two]; exact h2 b

theorem LLFPB4_aux_valid_right {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (b : Bool) : LLFPB4_AValid (LLFPB4_rebuildRight d b) := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hg := hd.2.2.2.1
  have hlt : d.p.val < d.q.val := hd.2.2.1.2.1
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases hiq : i = d.q
    · have := (hd.1.1 d.q hqI).1
      rw [hiq]
      simp only [LLFPB4_rebuildRight, Function.update_self]
      omega
    · simp only [LLFPB4_rebuildRight, Function.update_of_ne hiq]
      exact hd.1.1 i hi
  · intro i hi
    have hiq : i ≠ d.q := fun h => hi (h ▸ hqI)
    simp only [LLFPB4_rebuildRight, Function.update_of_ne hiq]
    exact hd.1.2 i hi

theorem LLFPB4_aux_valid_selected {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (b : Bool) : LLFPB4_AValid (LLFPB4_rebuildSelected d b) := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI : d.p ∉ d.base.selected := hd.2.1
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hlt : d.p.val < d.q.val := hd.2.2.1.2.1
  have hnext := hd.2.2.1.2.2
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i ∈ insert d.p d.base.selected := hi
    by_cases hip : i = d.p
    · subst hip
      simp only [LLFPB4_rebuildSelected, Function.update_of_ne hpq, Function.update_self]
      refine ⟨?_, le_refl _⟩
      unfold LLFPB4_predNode
      apply Finset.sup_le
      intro j hj
      rw [Finset.mem_filter] at hj
      exact Nat.succ_le_of_lt hj.2
    by_cases hiq : i = d.q
    · subst hiq
      simp only [LLFPB4_rebuildSelected, Function.update_self]
      refine ⟨?_, by omega⟩
      unfold LLFPB4_predNode
      apply Finset.sup_le
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hj1, hj2⟩ := hj
      have hj1' : j = d.p ∨ j ∈ d.base.selected := Finset.mem_insert.mp hj1
      rcases hj1' with rfl | hjI
      · exact le_refl _
      · have hjp : j ≠ d.p := fun h => hpI (h ▸ hjI)
        have hnl : ¬ d.p < j := fun hlt' => absurd (hnext j hjI hlt') (not_le.mpr hj2)
        have : j < d.p := lt_of_le_of_ne (not_lt.mp hnl) hjp
        have : j.val < d.p.val := this
        show j.val + 1 ≤ d.p.val + 1
        omega
    · have hiI : i ∈ d.base.selected := by
        rcases Finset.mem_insert.mp hi' with h | h
        · exact absurd h hip
        · exact h
      simp only [LLFPB4_rebuildSelected, Function.update_of_ne hiq, Function.update_of_ne hip]
      obtain ⟨h1, h2⟩ := hd.1.1 i hiI
      refine ⟨le_trans ?_ h1, h2⟩
      unfold LLFPB4_predNode
      apply Finset.sup_le
      intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hj1, hj2⟩ := hj
      rcases Finset.mem_insert.mp hj1 with rfl | hjI
      · have hqi : d.q ≤ i := hnext i hiI hj2
        have hqi' : d.q < i := lt_of_le_of_ne hqi (Ne.symm hiq)
        have hmem : d.q ∈ d.base.selected.filter (fun j => j < i) :=
          Finset.mem_filter.mpr ⟨hqI, hqi'⟩
        have := Finset.le_sup (f := fun j : Fin n => j.val + 1) hmem
        have hlt2 : d.p.val + 1 ≤ d.q.val + 1 := by omega
        exact le_trans hlt2 this
      · exact Finset.le_sup (f := fun j : Fin n => j.val + 1)
          (Finset.mem_filter.mpr ⟨hjI, hj2⟩)
  · intro i hi
    have hip : i ≠ d.p := fun h => hi (by simp [LLFPB4_rebuildSelected, h])
    have hiI : i ∉ d.base.selected := fun h => hi (by simp [LLFPB4_rebuildSelected, h])
    have hiq : i ≠ d.q := fun h => hiI (h ▸ hqI)
    simp only [LLFPB4_rebuildSelected, Function.update_of_ne hiq, Function.update_of_ne hip]
    exact hd.1.2 i hiI

theorem LLFPB4_aux_valid_left {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (b : Bool) : LLFPB4_AValid (LLFPB4_rebuildLeft d b) :=
  (LLFPB4_left_local n d hd b).2.2.2.2.2.1

theorem LLFPB4_aux_rebuild_valid_A {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (t : Fin 3 × Bool) : LLFPB4_AValid (LLFPB4_rebuild d t) :=
  LLFPB4_aux_rebuild_cases d _ (LLFPB4_aux_valid_left d hd) (LLFPB4_aux_valid_right d hd)
    (LLFPB4_aux_valid_selected d hd) t

theorem LLFPB4_aux_rebuild_dest {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (t : Fin 3 × Bool) (j : Fin n) :
    LLFPB4_dest (LLFPB4_rebuild d t) j = LLFPB4_dest d.base j := by
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hg := hd.2.2.2.1
  have hu := hd.2.2.2.2.1
  refine LLFPB4_aux_rebuild_cases d (fun c => LLFPB4_dest c j = LLFPB4_dest d.base j)
    ?_ ?_ ?_ t
  · intro b
    rfl
  · intro b
    by_cases hjq : j = d.q
    · subst hjq
      simp [LLFPB4_dest, LLFPB4_rebuildRight, hqI, hg, hu]
    · simp [LLFPB4_dest, LLFPB4_rebuildRight, hjq]
  · intro b
    by_cases hjp : j = d.p
    · subst hjp
      simp [LLFPB4_dest, LLFPB4_rebuildSelected, hpq, hpI]
    by_cases hjq : j = d.q
    · subst hjq
      simp [LLFPB4_dest, LLFPB4_rebuildSelected, hqI, hg, hu, hpq.symm]
    · simp [LLFPB4_dest, LLFPB4_rebuildSelected, hjq, hjp]

theorem LLFPB4_aux_rebuild_occupants {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (t : Fin 3 × Bool) (v : ℕ) :
    LLFPB4_occupants (LLFPB4_rebuild d t) v = LLFPB4_occupants d.base v := by
  unfold LLFPB4_occupants
  simp only [LLFPB4_aux_rebuild_dest d hd t]

theorem LLFPB4_aux_rebuild_erase_selected {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (t : Fin 3 × Bool) :
    (LLFPB4_rebuild d t).selected.erase d.p = d.base.selected := by
  have hpI := hd.2.1
  refine LLFPB4_aux_rebuild_cases d (fun c => c.selected.erase d.p = d.base.selected)
    ?_ ?_ ?_ t
  · intro b
    exact Finset.erase_eq_of_notMem hpI
  · intro b
    exact Finset.erase_eq_of_notMem hpI
  · intro b
    exact Finset.erase_insert hpI

theorem LLFPB4_aux_occ_pair {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) :
    LLFPB4_occupants d.base (d.p.val+1) = {d.p, d.q} := by
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hg := hd.2.2.2.1
  have hu := hd.2.2.2.2.1
  have hsub : ({d.p, d.q} : Finset (Fin n)) ⊆ LLFPB4_occupants d.base (d.p.val+1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [LLFPB4_occupants, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl
    · simp [LLFPB4_dest, hpI]
    · simp [LLFPB4_dest, hqI, hg, hu]
  have hcard := (LLFPB4_spectator_occupancy n d.base hd.1 d.p hpI).2.2
  symm
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_pair hpq] at *
  exact hcard

theorem LLFPB4_aux_dest_swap {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (j : Fin n) :
    LLFPB4_dest d.base (Equiv.swap d.p d.q j) = LLFPB4_dest d.base j := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hg := hd.2.2.2.1
  have hu := hd.2.2.2.2.1
  have hbp : LLFPB4_dest d.base d.p = d.p.val+1 := by simp [LLFPB4_dest, hpI]
  have hbq : LLFPB4_dest d.base d.q = d.p.val+1 := by simp [LLFPB4_dest, hqI, hg, hu]
  by_cases hjp : j = d.p
  · subst hjp; rw [Equiv.swap_apply_left, hbp, hbq]
  by_cases hjq : j = d.q
  · subst hjq; rw [Equiv.swap_apply_right, hbp, hbq]
  · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]

theorem LLFPB4_aux_image_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : Fin n)
    (S : Finset (Fin n)) (h : ∀ j, j ∈ S → Equiv.swap p q j ∈ S) :
    S.image ((Equiv.swap p q).trans σ) = S.image σ := by
  ext x
  simp only [Finset.mem_image, Equiv.trans_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, h j hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Equiv.swap p q j, h j hj, ?_⟩
    simp

-- NEW (proposed)
theorem LLFPB4_rebuild_valid (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (t : Fin 3 × Bool) :
    LLFPB4_AValid (LLFPB4_rebuild d t) ∧
    LLFPB4_LeastCollision (LLFPB4_rebuild d t) d.p ∧
    LLFPB4_Next ((LLFPB4_rebuild d t).selected.erase d.p) d.p d.q ∧
    (∀ v : ℕ, LLFPB4_rootsAt (LLFPB4_rebuild d t) v = LLFPB4_rootsAt d.base v)
  := by
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  refine ⟨LLFPB4_aux_rebuild_valid_A d hd t, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [LLFPB4_aux_rebuild_occupants d hd t, LLFPB4_aux_occ_pair d hd, Finset.card_pair hpq]
  · intro i hi
    rw [LLFPB4_aux_rebuild_occupants d hd t]
    exact hd.2.2.2.2.2.2 i hi
  · rw [LLFPB4_aux_rebuild_erase_selected d hd t]
    exact hd.2.2.1
  · intro v
    unfold LLFPB4_rootsAt
    rw [LLFPB4_aux_rebuild_occupants d hd t]
    refine LLFPB4_aux_rebuild_cases d
      (fun c => (LLFPB4_occupants d.base v).image c.label =
        (LLFPB4_occupants d.base v).image d.base.label) ?_ ?_ ?_ t
    all_goals intro b
    all_goals first
      | (cases b
         · rfl
         · simp only [LLFPB4_rebuildLeft, LLFPB4_rebuildRight, LLFPB4_rebuildSelected]
           exact LLFPB4_aux_image_swap _ _ _ _ (fun j hj => by
             simp only [LLFPB4_occupants, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
             rw [LLFPB4_aux_dest_swap d hd, hj]))
      | (cases b
         · simp only [LLFPB4_rebuildLeft, LLFPB4_rebuildRight, LLFPB4_rebuildSelected]
           exact LLFPB4_aux_image_swap _ _ _ _ (fun j hj => by
             simp only [LLFPB4_occupants, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
             rw [LLFPB4_aux_dest_swap d hd, hj])
         · rfl)



/- B4-0014-44: Erasing each reconstructed row returns its exterior datum -/
theorem LLFPB4_aux_update2 {α β : Type*} [DecidableEq α] (f g : α → β) (p q : α) (a b : β)
    (hpq : p ≠ q) (hp : g p = a) (hq : g q = b) (hrest : ∀ i, i ≠ p → i ≠ q → f i = g i) :
    Function.update (Function.update f p a) q b = g := by
  funext i
  by_cases hiq : i = q
  · rw [hiq]; simp [hq]
  · by_cases hip : i = p
    · rw [hip]; simp [Function.update_of_ne hpq, hp]
    · rw [Function.update_of_ne hiq, Function.update_of_ne hip, hrest i hip hiq]

theorem LLFPB4_aux_label_erase {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (p q : Fin n)
    (hlt : σ q < σ p) (hτ : τ = σ ∨ τ = (Equiv.swap p q).trans σ) :
    (if τ q < τ p then τ else (Equiv.swap p q).trans τ) = σ := by
  rcases hτ with rfl | rfl
  · exact if_pos hlt
  · have hn : ¬ (((Equiv.swap p q).trans σ) q < ((Equiv.swap p q).trans σ) p) := by
      simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt.mpr hlt.le
    simp only [hn, ↓reduceIte]
    ext x
    simp

-- NEW (proposed)
theorem LLFPB4_erase_rebuild (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (t : Fin 3 × Bool) :
    LLFPB4_erase (LLFPB4_rebuild d t) d.p d.q = d ∧
    LLFPB4_rowOf (LLFPB4_rebuild d t) d.p d.q = t
  := by
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hg := hd.2.2.2.1
  have hu := hd.2.2.2.2.1
  have hlt := hd.2.2.2.2.2.1
  have hgp : d.base.gap d.p = 0 := (hd.1.2 d.p hpI).1
  have hup : d.base.upper d.p = false := (hd.1.2 d.p hpI).2
  have hnlt : ¬ d.base.label d.p < d.base.label d.q := not_lt.mpr hlt.le
  have hgq : d.base.gap d.q = ⟨d.p.val, Nat.lt_succ_of_lt d.p.isLt⟩ := Fin.ext hg
  obtain ⟨m, b⟩ := t
  rcases LLFPB4_aux_fin3 m with rfl | rfl | rfl
  · rw [LLFPB4_aux_rebuild_zero]
    refine ⟨LLFPB4_aux_RetRaw_ext ?_ rfl rfl, ?_⟩
    · refine LLFPB4_aux_ARaw_ext ?_ ?_ ?_ ?_
      · exact Finset.erase_eq_of_notMem hpI
      · refine LLFPB4_aux_update2 _ _ _ _ _ _ hpq hgp hgq (fun _ _ _ => rfl)
      · refine LLFPB4_aux_update2 _ _ _ _ _ _ hpq hup hu (fun _ _ _ => rfl)
      · simp only [LLFPB4_erase]
        refine LLFPB4_aux_label_erase _ _ _ _ hlt ?_
        cases b <;> simp [LLFPB4_rebuildLeft]
    · cases b <;> simp [LLFPB4_rowOf, LLFPB4_rebuildLeft, hpI, hu, hnlt, hlt]
  · rw [LLFPB4_aux_rebuild_one]
    refine ⟨LLFPB4_aux_RetRaw_ext ?_ rfl rfl, ?_⟩
    · refine LLFPB4_aux_ARaw_ext ?_ ?_ ?_ ?_
      · exact Finset.erase_eq_of_notMem hpI
      · refine LLFPB4_aux_update2 _ _ _ _ _ _ hpq hgp hgq ?_
        intro i hip hiq
        simp [LLFPB4_rebuildRight, Function.update_of_ne hiq]
      · refine LLFPB4_aux_update2 _ _ _ _ _ _ hpq hup hu ?_
        intro i hip hiq
        simp [LLFPB4_rebuildRight, Function.update_of_ne hiq]
      · simp only [LLFPB4_erase]
        refine LLFPB4_aux_label_erase _ _ _ _ hlt ?_
        cases b <;> simp [LLFPB4_rebuildRight]
    · cases b <;> simp [LLFPB4_rowOf, LLFPB4_rebuildRight, hpI, hnlt, hlt]
  · rw [LLFPB4_aux_rebuild_two]
    refine ⟨LLFPB4_aux_RetRaw_ext ?_ rfl rfl, ?_⟩
    · refine LLFPB4_aux_ARaw_ext ?_ ?_ ?_ ?_
      · exact Finset.erase_insert hpI
      · refine LLFPB4_aux_update2 _ _ _ _ _ _ hpq hgp hgq ?_
        intro i hip hiq
        simp [LLFPB4_rebuildSelected, Function.update_of_ne hiq, Function.update_of_ne hip]
      · refine LLFPB4_aux_update2 _ _ _ _ _ _ hpq hup hu ?_
        intro i hip hiq
        simp [LLFPB4_rebuildSelected, Function.update_of_ne hiq, Function.update_of_ne hip]
      · simp only [LLFPB4_erase]
        refine LLFPB4_aux_label_erase _ _ _ _ hlt ?_
        cases b <;> simp [LLFPB4_rebuildSelected]
    · cases b <;> simp [LLFPB4_rowOf, LLFPB4_rebuildSelected, hnlt, hlt]



/- B4-0014-45: Reconstructing an erased configuration returns the configuration -/
theorem LLFPB4_aux_next_unique {n : ℕ} {I : Finset (Fin n)} {p q q' : Fin n}
    (h : LLFPB4_Next I p q) (h' : LLFPB4_Next I p q') : q = q' :=
  le_antisymm (h.2.2 q' h'.1 h'.2.1) (h'.2.2 q h.1 h.2.1)

-- NEW (proposed)
theorem LLFPB4_rebuild_erase (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (p q : Fin n)
    (hp : LLFPB4_LeastCollision c p)
    (hq : LLFPB4_Next (c.selected.erase p) p q) :
    LLFPB4_rebuild (LLFPB4_erase c p q) (LLFPB4_rowOf c p q) = c
  := by
  have hpq : p ≠ q := ne_of_lt hq.2.1
  have hqI : q ∈ c.selected := Finset.mem_of_mem_erase hq.1
  obtain ⟨q0, ⟨hn0, -, hcase0⟩, -⟩ := LLFPB4_collision_successor n c hc p hp.1
  have hq0 : q0 = q := LLFPB4_aux_next_unique hn0 hq
  subst hq0
  have hlt2 : c.label p ≠ c.label q0 := fun h => hpq (c.label.injective h)
  by_cases hpI : p ∈ c.selected
  · simp only [hpI, ↓reduceIte] at hcase0
    obtain ⟨hgp, hup, hgq, huq⟩ := hcase0
    have hrow : LLFPB4_rowOf c p q0 = ((2 : Fin 3), decide (c.label q0 < c.label p)) := by
      simp [LLFPB4_rowOf, hpI]
    rw [hrow, LLFPB4_aux_rebuild_two]
    refine LLFPB4_aux_ARaw_ext ?_ ?_ ?_ ?_
    · exact Finset.insert_erase hpI
    · funext i
      by_cases hiq : i = q0
      · rw [hiq]; apply Fin.ext
        simp [LLFPB4_rebuildSelected, LLFPB4_erase, hgq]
      · by_cases hip : i = p
        · rw [hip]; apply Fin.ext
          simp [LLFPB4_rebuildSelected, LLFPB4_erase, hgp, hpq, hpq.symm]
        · simp [LLFPB4_rebuildSelected, LLFPB4_erase, hiq, hip]
    · funext i
      by_cases hiq : i = q0
      · rw [hiq]
        simp [LLFPB4_rebuildSelected, LLFPB4_erase, huq]
      · by_cases hip : i = p
        · rw [hip]
          simp [LLFPB4_rebuildSelected, LLFPB4_erase, hup, hpq, hpq.symm]
        · simp [LLFPB4_rebuildSelected, LLFPB4_erase, hiq, hip]
    · by_cases hl : c.label q0 < c.label p
      · simp [LLFPB4_rebuildSelected, LLFPB4_erase, hl]
      · simp only [LLFPB4_rebuildSelected, LLFPB4_erase, hl, ↓reduceIte, decide_false,
          Bool.false_eq_true]
        ext x; simp
  · simp only [hpI, ↓reduceIte] at hcase0
    have hgp : c.gap p = 0 := (hc.2 p hpI).1
    have hup : c.upper p = false := (hc.2 p hpI).2
    have hsel : c.selected.erase p = c.selected := Finset.erase_eq_of_notMem hpI
    rcases hcase0 with ⟨hgq, huq⟩ | ⟨hgq, huq⟩
    · have hrow : LLFPB4_rowOf c p q0 = ((0 : Fin 3), decide (c.label p < c.label q0)) := by
        simp [LLFPB4_rowOf, hpI, huq]
      rw [hrow, LLFPB4_aux_rebuild_zero]
      refine LLFPB4_aux_ARaw_ext ?_ ?_ ?_ ?_
      · exact hsel
      · exact LLFPB4_aux_update2 c.gap c.gap p q0 _ _ hpq hgp (Fin.ext hgq) (fun _ _ _ => rfl)
      · exact LLFPB4_aux_update2 c.upper c.upper p q0 _ _ hpq hup huq (fun _ _ _ => rfl)
      · by_cases hl : c.label p < c.label q0
        · have hl' : ¬ c.label q0 < c.label p := not_lt.mpr hl.le
          simp [LLFPB4_rebuildLeft, LLFPB4_erase, hl, hl']
          ext x; simp
        · have hl' : c.label q0 < c.label p := lt_of_le_of_ne (not_lt.mp hl) hlt2.symm
          simp [LLFPB4_rebuildLeft, LLFPB4_erase, hl, hl']
    · have hrow : LLFPB4_rowOf c p q0 = ((1 : Fin 3), decide (c.label q0 < c.label p)) := by
        simp [LLFPB4_rowOf, hpI, huq]
      rw [hrow, LLFPB4_aux_rebuild_one]
      refine LLFPB4_aux_ARaw_ext ?_ ?_ ?_ ?_
      · exact hsel
      · funext i
        by_cases hiq : i = q0
        · rw [hiq]; apply Fin.ext
          simp [LLFPB4_rebuildRight, LLFPB4_erase, hgq]
        · by_cases hip : i = p
          · rw [hip]; apply Fin.ext
            simp [LLFPB4_rebuildRight, LLFPB4_erase, hgp, hpq, hpq.symm]
          · simp [LLFPB4_rebuildRight, LLFPB4_erase, hiq, hip]
      · funext i
        by_cases hiq : i = q0
        · rw [hiq]
          simp [LLFPB4_rebuildRight, LLFPB4_erase, huq]
        · by_cases hip : i = p
          · rw [hip]
            simp [LLFPB4_rebuildRight, LLFPB4_erase, hup, hpq, hpq.symm]
          · simp [LLFPB4_rebuildRight, LLFPB4_erase, hiq, hip]
      · by_cases hl : c.label q0 < c.label p
        · simp [LLFPB4_rebuildRight, LLFPB4_erase, hl]
        · simp only [LLFPB4_rebuildRight, LLFPB4_erase, hl, ↓reduceIte, decide_false,
            Bool.false_eq_true]
          ext x; simp



/- B4-0014-46: Explicit six-element fibre equivalence -/
-- NEW (proposed)
abbrev LLFPB4_Fibre {n : ℕ} (d : LLFPB4_RetRaw n) :=
  {c : LLFPB4_ARaw n // LLFPB4_AValid c ∧
    LLFPB4_LeastCollision c d.p ∧
    LLFPB4_Next (c.selected.erase d.p) d.p d.q ∧
    LLFPB4_erase c d.p d.q = d}

-- CORRECTION (decidability convention): `abbrev` above is not possible without the `DecidablePred` below,
-- so the computable `Subtype.fintype` is obtained from this explicit instance.
instance LLFPB4_Fibre_decidable {n : ℕ} (d : LLFPB4_RetRaw n) :
    DecidablePred (fun c : LLFPB4_ARaw n => LLFPB4_AValid c ∧
      LLFPB4_LeastCollision c d.p ∧
      LLFPB4_Next (c.selected.erase d.p) d.p d.q ∧
      LLFPB4_erase c d.p d.q = d) := by
  intro c; infer_instance

noncomputable def LLFPB4_fibreEquiv {n : ℕ} (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) : LLFPB4_Fibre d ≃ (Fin 3 × Bool) :=
  { toFun := fun c => LLFPB4_rowOf c.val d.p d.q
    invFun := fun t => ⟨LLFPB4_rebuild d t,
      ⟨(LLFPB4_rebuild_valid n d hd t).1,
       (LLFPB4_rebuild_valid n d hd t).2.1,
       (LLFPB4_rebuild_valid n d hd t).2.2.1,
       (LLFPB4_erase_rebuild n d hd t).1⟩⟩
    left_inv := by
      intro c
      apply Subtype.ext
      have h := LLFPB4_rebuild_erase n c.val c.property.1 d.p d.q
        c.property.2.1 c.property.2.2.1
      rw [c.property.2.2.2] at h
      exact h
    right_inv := fun t => (LLFPB4_erase_rebuild n d hd t).2 }

-- NEW (proposed)
theorem LLFPB4_fibre_card (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) : Fintype.card (LLFPB4_Fibre d) = 6
  := by
  rw [Fintype.card_congr (LLFPB4_fibreEquiv d hd)]
  simp



/- B4-0014-47: Six reconstructed rows have identical formal exponent keys -/
theorem LLFPB4_aux_rebuild_label {n : ℕ} (d : LLFPB4_RetRaw n) (t : Fin 3 × Bool) :
    (LLFPB4_rebuild d t).label = d.base.label ∨
      (LLFPB4_rebuild d t).label = (Equiv.swap d.p d.q).trans d.base.label := by
  refine LLFPB4_aux_rebuild_cases d (fun c => c.label = d.base.label ∨
      c.label = (Equiv.swap d.p d.q).trans d.base.label) ?_ ?_ ?_ t
  · intro b; cases b <;> simp [LLFPB4_rebuildLeft]
  · intro b; cases b <;> simp [LLFPB4_rebuildRight]
  · intro b; cases b <;> simp [LLFPB4_rebuildSelected]

theorem LLFPB4_aux_rebuild_selected {n : ℕ} (d : LLFPB4_RetRaw n) (t : Fin 3 × Bool) :
    (LLFPB4_rebuild d t).selected = d.base.selected ∨
      (LLFPB4_rebuild d t).selected = insert d.p d.base.selected := by
  refine LLFPB4_aux_rebuild_cases d (fun c => c.selected = d.base.selected ∨
      c.selected = insert d.p d.base.selected) ?_ ?_ ?_ t
  · intro b; left; rfl
  · intro b; left; rfl
  · intro b; right; rfl

-- NEW (proposed)
theorem LLFPB4_rebuild_key (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (t : Fin 3 × Bool) :
    LLFPB4_key (LLFPB4_rebuild d t) = LLFPB4_key d.base
  := by
  have hpI := hd.2.1
  have hdest := LLFPB4_aux_rebuild_dest d hd t
  have hlab := LLFPB4_aux_rebuild_label d t
  have hsel := LLFPB4_aux_rebuild_selected d t
  have hbp : LLFPB4_dest d.base d.p = d.p.val+1 := by simp [LLFPB4_dest, hpI]
  funext v a
  by_cases ha : a.val < n
  · simp only [LLFPB4_key, ha, ↓reduceIte, hdest]
    rcases hlab with h | h
    · rw [h]
    · rw [h]
      calc (∑ i : Fin n, if LLFPB4_dest d.base i = v.val ∧
              (((Equiv.swap d.p d.q).trans d.base.label) i).val = a.val then (1 : ℤ) else 0)
          = ∑ i : Fin n, if LLFPB4_dest d.base (Equiv.swap d.p d.q i) = v.val ∧
              (d.base.label (Equiv.swap d.p d.q i)).val = a.val then (1 : ℤ) else 0 := by
            exact Finset.sum_congr rfl fun i _ => by
              rw [Equiv.trans_apply, LLFPB4_aux_dest_swap d hd i]
        _ = ∑ j : Fin n, if LLFPB4_dest d.base j = v.val ∧
              (d.base.label j).val = a.val then (1 : ℤ) else 0 :=
            Equiv.sum_comp (Equiv.swap d.p d.q)
              (fun j => if LLFPB4_dest d.base j = v.val ∧
                (d.base.label j).val = a.val then (1 : ℤ) else 0)
  · simp only [LLFPB4_key, ha, ↓reduceIte, hdest]
    rcases hsel with h | h
    · rw [h]
    · rw [h]
      by_cases hv : v.val = d.p.val + 1
      · have h1 : (∃ i ∈ insert d.p d.base.selected, i.val + 1 = v.val) := ⟨d.p, by simp, hv.symm⟩
        have h2 : ¬ (∃ i ∈ d.base.selected, i.val + 1 = v.val) := by
          rintro ⟨i, hi, hiv⟩
          have : i = d.p := Fin.ext (by omega)
          exact hpI (this ▸ hi)
        have hpf : d.p ∉ d.base.selected.filter (fun i => LLFPB4_dest d.base i = v.val) := by
          simp [hpI]
        have hfd : LLFPB4_dest d.base d.p = v.val := by rw [hbp, hv]
        rw [Finset.filter_insert, if_pos hfd, Finset.card_insert_of_notMem hpf]
        rw [if_pos h1, if_neg h2]
        push_cast
        ring
      · have h1 : (∃ i ∈ insert d.p d.base.selected, i.val + 1 = v.val) ↔
            (∃ i ∈ d.base.selected, i.val + 1 = v.val) := by
          constructor
          · rintro ⟨i, hi, hiv⟩
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact absurd hiv.symm hv
            · exact ⟨i, hi, hiv⟩
          · rintro ⟨i, hi, hiv⟩
            exact ⟨i, Finset.mem_insert_of_mem hi, hiv⟩
        have hfd : ¬ LLFPB4_dest d.base d.p = v.val := by rw [hbp]; omega
        rw [Finset.filter_insert, if_neg hfd]
        simp only [h1]



/- B4-0014-48: Common external pair and spectator factors in a collision class -/
-- NEW (proposed): the sole local pair is deleted, never divided out.
def LLFPB4_collisionH {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (d : LLFPB4_RetRaw n) : ℂ :=
  (-1 : ℂ)^LLFPB4_invCount d.base * ∏ i : Fin n,
    ∏ j ∈ Finset.univ.filter (fun j =>
      LLFPB4_slotKey d.base.selected d.base.gap i <
        LLFPB4_slotKey d.base.selected d.base.gap j ∧
      ¬(i = d.q ∧ j = d.p)),
      (K (d.base.label j)-K (d.base.label i)-h)

def LLFPB4_aux_pairs {n : ℕ} (s : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun x => s x.1 < s x.2)

def LLFPB4_aux_inv {n : ℕ} (s : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  (LLFPB4_aux_pairs s).filter (fun x => σ x.2 < σ x.1)

def LLFPB4_aux_amp {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (s : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) : ℂ :=
  (-1 : ℂ)^(LLFPB4_aux_inv s σ).card *
    ∏ x ∈ LLFPB4_aux_pairs s, (K (σ x.2) - K (σ x.1) - h)

def LLFPB4_aux_H {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (s : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (p q : Fin n) : ℂ :=
  (-1 : ℂ)^(LLFPB4_aux_inv s σ).card *
    ∏ x ∈ (LLFPB4_aux_pairs s).erase (q, p), (K (σ x.2) - K (σ x.1) - h)

theorem LLFPB4_aux_invCount_eq {n : ℕ} (c : LLFPB4_ARaw n) :
    LLFPB4_invCount c =
      (LLFPB4_aux_inv (LLFPB4_slotKey c.selected c.gap) c.label).card := by
  unfold LLFPB4_invCount LLFPB4_aux_inv LLFPB4_aux_pairs
  simp only [Finset.filter_filter, Finset.card_filter, Fintype.sum_prod_type]

theorem LLFPB4_aux_prod_eq {n : ℕ} {M : Type*} [CommMonoid M] (P : Fin n → Fin n → Prop)
    [∀ i j, Decidable (P i j)] (g : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => P i j), g i j) =
      ∏ x ∈ Finset.univ.filter (fun x : Fin n × Fin n => P x.1 x.2), g x.1 x.2 := by
  simp only [Finset.prod_filter, Fintype.prod_prod_type]

theorem LLFPB4_aux_slotAmp_eq {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (c : LLFPB4_ARaw n) :
    LLFPB4_slotAmp h K c =
      LLFPB4_aux_amp h K (LLFPB4_slotKey c.selected c.gap) c.label := by
  unfold LLFPB4_slotAmp LLFPB4_aux_amp
  rw [LLFPB4_aux_invCount_eq,
    LLFPB4_aux_prod_eq (fun i j => LLFPB4_slotKey c.selected c.gap i <
      LLFPB4_slotKey c.selected c.gap j) (fun i j => K (c.label j) - K (c.label i) - h)]
  rfl

theorem LLFPB4_aux_collisionH_eq {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (d : LLFPB4_RetRaw n) :
    LLFPB4_collisionH h K d =
      LLFPB4_aux_H h K (LLFPB4_slotKey d.base.selected d.base.gap) d.base.label d.p d.q := by
  unfold LLFPB4_collisionH LLFPB4_aux_H
  rw [LLFPB4_aux_invCount_eq,
    LLFPB4_aux_prod_eq (fun i j => LLFPB4_slotKey d.base.selected d.base.gap i <
      LLFPB4_slotKey d.base.selected d.base.gap j ∧ ¬(i = d.q ∧ j = d.p))
      (fun i j => K (d.base.label j) - K (d.base.label i) - h)]
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    LLFPB4_aux_pairs, ne_eq, Prod.ext_iff]
  tauto

theorem LLFPB4_aux_amp_swap {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (s : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (p q : Fin n) :
    LLFPB4_aux_amp h K s ((Equiv.swap p q).trans σ) =
      LLFPB4_aux_amp h K (fun i => s (Equiv.swap p q i)) σ := by
  let e : (Fin n × Fin n) ≃ (Fin n × Fin n) :=
    Equiv.prodCongr (Equiv.swap p q) (Equiv.swap p q)
  have hcard : (LLFPB4_aux_inv s ((Equiv.swap p q).trans σ)).card =
      (LLFPB4_aux_inv (fun i => s (Equiv.swap p q i)) σ).card := by
    apply Finset.card_equiv e
    intro x
    simp only [LLFPB4_aux_inv, LLFPB4_aux_pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    simp [e]
  have hprod : ∏ x ∈ LLFPB4_aux_pairs s,
      (K (((Equiv.swap p q).trans σ) x.2) - K (((Equiv.swap p q).trans σ) x.1) - h) =
      ∏ x ∈ LLFPB4_aux_pairs (fun i => s (Equiv.swap p q i)),
        (K (σ x.2) - K (σ x.1) - h) := by
    apply Finset.prod_equiv e
    · intro x
      simp [LLFPB4_aux_pairs, e]
    · intro x _
      simp [e]
  unfold LLFPB4_aux_amp
  rw [hcard, hprod]

theorem LLFPB4_aux_amp_core {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (p q : Fin n) (hpq : p ≠ q) (hlt : σ q < σ p) (s0 s2 : Fin n → ℕ)
    (h0p : s0 p = 2 * p.val + 2) (h0q : s0 q = 2 * p.val + 1)
    (h0r : ∀ r, r ≠ p → r ≠ q → s0 r ≠ 2 * p.val + 1 ∧ s0 r ≠ 2 * p.val + 2)
    (hE : ∀ r, r ≠ p → r ≠ q → s2 r = s0 r)
    (hvp : 2 * p.val + 1 ≤ s2 p ∧ s2 p ≤ 2 * p.val + 3)
    (hvq : 2 * p.val + 1 ≤ s2 q ∧ s2 q ≤ 2 * p.val + 3)
    (hinj : ∀ r, r ≠ p → r ≠ q → s2 r ≠ s2 p ∧ s2 r ≠ s2 q) :
    (s2 q < s2 p → LLFPB4_aux_amp h K s2 σ =
      (K (σ p) - K (σ q) - h) * LLFPB4_aux_H h K s0 σ p q) ∧
    (s2 p < s2 q → LLFPB4_aux_amp h K s2 σ =
      (K (σ p) - K (σ q) + h) * LLFPB4_aux_H h K s0 σ p q) := by
  have hcls : ∀ r : Fin n, r = p ∨ r = q ∨ (r ≠ p ∧ r ≠ q) := by
    intro r
    by_cases h1 : r = p
    · exact Or.inl h1
    · by_cases h2 : r = q
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hO : ∀ r, r ≠ p → r ≠ q →
      (s0 r < 2 * p.val + 1 ∧ s2 r < s2 p ∧ s2 r < s2 q) ∨
      (2 * p.val + 2 < s0 r ∧ s2 p < s2 r ∧ s2 q < s2 r) := by
    intro r h1 h2
    have e1 := h0r r h1 h2
    have e2 := hE r h1 h2
    have e3 := hinj r h1 h2
    omega
  have hqp1 : (q, p) ∈ LLFPB4_aux_pairs s0 := by
    simp only [LLFPB4_aux_pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hpq1 : (p, q) ∉ LLFPB4_aux_pairs s0 := by
    simp only [LLFPB4_aux_pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hnp : ¬ σ p < σ q := not_lt.mpr hlt.le
  constructor
  · intro hqp
    have hP : LLFPB4_aux_pairs s2 = LLFPB4_aux_pairs s0 := by
      ext ⟨i, j⟩
      simp only [LLFPB4_aux_pairs, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hcls i with hi | hi | ⟨hi1, hi2⟩ <;> rcases hcls j with hj | hj | ⟨hj1, hj2⟩
      · rw [hi, hj]; omega
      · rw [hi, hj]; omega
      · rw [hi]; rcases hO j hj1 hj2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · rw [hi, hj]; omega
      · rw [hi, hj]; omega
      · rw [hi]; rcases hO j hj1 hj2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · rw [hj]; rcases hO i hi1 hi2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · rw [hj]; rcases hO i hi1 hi2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · have := hE i hi1 hi2
        have := hE j hj1 hj2
        omega
    unfold LLFPB4_aux_amp LLFPB4_aux_inv
    rw [hP, ← Finset.mul_prod_erase _ _ hqp1]
    unfold LLFPB4_aux_H LLFPB4_aux_inv
    ring
  · intro hpq'
    have hP : LLFPB4_aux_pairs s2 = insert (p, q) ((LLFPB4_aux_pairs s0).erase (q, p)) := by
      ext ⟨i, j⟩
      simp only [LLFPB4_aux_pairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase, ne_eq, Prod.mk.injEq]
      rcases hcls i with hi | hi | ⟨hi1, hi2⟩ <;> rcases hcls j with hj | hj | ⟨hj1, hj2⟩
      · rw [hi, hj]; simp [hpq]
      · rw [hi, hj]; simp [hpq]; omega
      · rw [hi]; simp [hj1, hj2.symm]
        rcases hO j hj1 hj2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · rw [hi, hj]; simp [hpq.symm]; omega
      · rw [hi, hj]; simp [hpq.symm]
      · rw [hi]; simp [hj1, hj2]
        rcases hO j hj1 hj2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · rw [hj]; simp [hi1, hi2]
        rcases hO i hi1 hi2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · rw [hj]; simp [hi1, hi2]
        rcases hO i hi1 hi2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      · simp [hi1, hi2, hj1, hj2]
        have := hE i hi1 hi2
        have := hE j hj1 hj2
        omega
    have hnm : (p, q) ∉ (LLFPB4_aux_pairs s0).erase (q, p) := fun hm => hpq1 (Finset.mem_of_mem_erase hm)
    have hinv : (LLFPB4_aux_inv s2 σ).card = (LLFPB4_aux_inv s0 σ).card + 1 := by
      unfold LLFPB4_aux_inv
      rw [hP, Finset.filter_insert, if_pos hlt, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp [hnp]), Finset.card_insert_of_notMem]
      simp [hpq1]
    unfold LLFPB4_aux_amp
    rw [hinv, hP, Finset.prod_insert hnm]
    unfold LLFPB4_aux_H
    rw [pow_succ]
    ring

theorem LLFPB4_aux_amp_gen {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c)
    (hE : ∀ r, r ≠ d.p → r ≠ d.q →
      LLFPB4_slotKey c.selected c.gap r = LLFPB4_slotKey d.base.selected d.base.gap r)
    (hvp : 2 * d.p.val + 1 ≤ LLFPB4_slotKey c.selected c.gap d.p ∧
      LLFPB4_slotKey c.selected c.gap d.p ≤ 2 * d.p.val + 3)
    (hvq : 2 * d.p.val + 1 ≤ LLFPB4_slotKey c.selected c.gap d.q ∧
      LLFPB4_slotKey c.selected c.gap d.q ≤ 2 * d.p.val + 3) :
    (c.label = d.base.label →
      LLFPB4_slotKey c.selected c.gap d.q < LLFPB4_slotKey c.selected c.gap d.p →
      LLFPB4_slotAmp h K c = (K (d.base.label d.p) - K (d.base.label d.q) - h) *
        LLFPB4_collisionH h K d) ∧
    (c.label = d.base.label →
      LLFPB4_slotKey c.selected c.gap d.p < LLFPB4_slotKey c.selected c.gap d.q →
      LLFPB4_slotAmp h K c = (K (d.base.label d.p) - K (d.base.label d.q) + h) *
        LLFPB4_collisionH h K d) ∧
    (c.label = (Equiv.swap d.p d.q).trans d.base.label →
      LLFPB4_slotKey c.selected c.gap d.p < LLFPB4_slotKey c.selected c.gap d.q →
      LLFPB4_slotAmp h K c = (K (d.base.label d.p) - K (d.base.label d.q) - h) *
        LLFPB4_collisionH h K d) ∧
    (c.label = (Equiv.swap d.p d.q).trans d.base.label →
      LLFPB4_slotKey c.selected c.gap d.q < LLFPB4_slotKey c.selected c.gap d.p →
      LLFPB4_slotAmp h K c = (K (d.base.label d.p) - K (d.base.label d.q) + h) *
        LLFPB4_collisionH h K d) := by
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hg := hd.2.2.2.1
  have hlt := hd.2.2.2.2.2.1
  have hinjb := LLFPB4_slotKey_injective n d.base.selected d.base.gap hd.1.1
  have hinjc := LLFPB4_slotKey_injective n c.selected c.gap hc.1
  have h0p : LLFPB4_slotKey d.base.selected d.base.gap d.p = 2 * d.p.val + 2 := by
    simp [LLFPB4_slotKey, hpI]; ring
  have h0q : LLFPB4_slotKey d.base.selected d.base.gap d.q = 2 * d.p.val + 1 := by
    simp [LLFPB4_slotKey, hqI, hg]
  have h0r : ∀ r, r ≠ d.p → r ≠ d.q →
      LLFPB4_slotKey d.base.selected d.base.gap r ≠ 2 * d.p.val + 1 ∧
      LLFPB4_slotKey d.base.selected d.base.gap r ≠ 2 * d.p.val + 2 := by
    intro r h1 h2
    exact ⟨fun h' => h2 (hinjb (h'.trans h0q.symm)), fun h' => h1 (hinjb (h'.trans h0p.symm))⟩
  have hcore1 := LLFPB4_aux_amp_core h K d.base.label d.p d.q hpq hlt
    (LLFPB4_slotKey d.base.selected d.base.gap) (LLFPB4_slotKey c.selected c.gap)
    h0p h0q h0r hE hvp hvq (fun r h1 h2 => ⟨fun h' => h1 (hinjc h'), fun h' => h2 (hinjc h')⟩)
  have hcore2 := LLFPB4_aux_amp_core h K d.base.label d.p d.q hpq hlt
    (LLFPB4_slotKey d.base.selected d.base.gap)
    (fun i => LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q i)) h0p h0q h0r
    (fun r h1 h2 => by
      show LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q r) = _
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hE r h1 h2)
    (by
      show 2 * d.p.val + 1 ≤ LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.p) ∧
        LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.p) ≤ 2 * d.p.val + 3
      rw [Equiv.swap_apply_left]; exact hvq)
    (by
      show 2 * d.p.val + 1 ≤ LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.q) ∧
        LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.q) ≤ 2 * d.p.val + 3
      rw [Equiv.swap_apply_right]; exact hvp)
    (fun r h1 h2 => by
      show LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q r) ≠
          LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.p) ∧
        LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q r) ≠
          LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.q)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨fun h' => h2 (hinjc h'), fun h' => h1 (hinjc h')⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hl ho
    rw [LLFPB4_aux_slotAmp_eq, hl, LLFPB4_aux_collisionH_eq]
    rw [hl] at *
    exact hcore1.1 ho
  · intro hl ho
    rw [LLFPB4_aux_slotAmp_eq, hl, LLFPB4_aux_collisionH_eq]
    exact hcore1.2 ho
  · intro hl ho
    rw [LLFPB4_aux_slotAmp_eq, hl, LLFPB4_aux_amp_swap, LLFPB4_aux_collisionH_eq]
    refine hcore2.1 ?_
    show LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.q) <
      LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.p)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact ho
  · intro hl ho
    rw [LLFPB4_aux_slotAmp_eq, hl, LLFPB4_aux_amp_swap, LLFPB4_aux_collisionH_eq]
    refine hcore2.2 ?_
    show LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.p) <
      LLFPB4_slotKey c.selected c.gap (Equiv.swap d.p d.q d.q)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact ho

theorem LLFPB4_aux_amp_left {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) :
    LLFPB4_slotAmp h K (LLFPB4_rebuildLeft d false) =
      (K (d.base.label d.p) - K (d.base.label d.q) - h) * LLFPB4_collisionH h K d ∧
    LLFPB4_slotAmp h K (LLFPB4_rebuildLeft d true) =
      (K (d.base.label d.p) - K (d.base.label d.q) + h) * LLFPB4_collisionH h K d := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hg := hd.2.2.2.1
  have hv : ∀ b, 2 * d.p.val + 1 ≤ LLFPB4_slotKey (LLFPB4_rebuildLeft d b).selected
        (LLFPB4_rebuildLeft d b).gap d.p ∧
      LLFPB4_slotKey (LLFPB4_rebuildLeft d b).selected (LLFPB4_rebuildLeft d b).gap d.p
        ≤ 2 * d.p.val + 3 ∧
      2 * d.p.val + 1 ≤ LLFPB4_slotKey (LLFPB4_rebuildLeft d b).selected
        (LLFPB4_rebuildLeft d b).gap d.q ∧
      LLFPB4_slotKey (LLFPB4_rebuildLeft d b).selected (LLFPB4_rebuildLeft d b).gap d.q
        ≤ 2 * d.p.val + 3 := by
    intro b
    simp only [LLFPB4_slotKey, LLFPB4_rebuildLeft, hpI, hqI, ↓reduceIte]
    omega
  have hg1 := fun b => LLFPB4_aux_amp_gen h K d hd (LLFPB4_rebuildLeft d b)
    (LLFPB4_aux_valid_left d hd b) (fun r _ _ => rfl) ⟨(hv b).1, (hv b).2.1⟩
    ⟨(hv b).2.2.1, (hv b).2.2.2⟩
  constructor
  · exact (hg1 false).1 (by simp [LLFPB4_rebuildLeft])
      (LLFPB4_left_local n d hd false).2.2.2.1
  · exact (hg1 true).2.2.2 (by simp [LLFPB4_rebuildLeft])
      (LLFPB4_left_local n d hd true).2.2.2.1

theorem LLFPB4_aux_amp_right {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) :
    LLFPB4_slotAmp h K (LLFPB4_rebuildRight d false) =
      (K (d.base.label d.p) - K (d.base.label d.q) - h) * LLFPB4_collisionH h K d ∧
    LLFPB4_slotAmp h K (LLFPB4_rebuildRight d true) =
      (K (d.base.label d.p) - K (d.base.label d.q) + h) * LLFPB4_collisionH h K d := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hv : ∀ b, 2 * d.p.val + 1 ≤ LLFPB4_slotKey (LLFPB4_rebuildRight d b).selected
        (LLFPB4_rebuildRight d b).gap d.p ∧
      LLFPB4_slotKey (LLFPB4_rebuildRight d b).selected (LLFPB4_rebuildRight d b).gap d.p
        ≤ 2 * d.p.val + 3 ∧
      2 * d.p.val + 1 ≤ LLFPB4_slotKey (LLFPB4_rebuildRight d b).selected
        (LLFPB4_rebuildRight d b).gap d.q ∧
      LLFPB4_slotKey (LLFPB4_rebuildRight d b).selected (LLFPB4_rebuildRight d b).gap d.q
        ≤ 2 * d.p.val + 3 := by
    intro b
    simp only [LLFPB4_slotKey, LLFPB4_rebuildRight, hpI, hqI, ↓reduceIte, Function.update_self]
    omega
  have hg1 := fun b => LLFPB4_aux_amp_gen h K d hd (LLFPB4_rebuildRight d b)
    (LLFPB4_aux_valid_right d hd b)
    (fun r _ h2 => by
      simp only [LLFPB4_slotKey, LLFPB4_rebuildRight, Function.update_of_ne h2])
    ⟨(hv b).1, (hv b).2.1⟩ ⟨(hv b).2.2.1, (hv b).2.2.2⟩
  constructor
  · exact (hg1 false).2.2.1 (by simp [LLFPB4_rebuildRight])
      (LLFPB4_right_local n d hd false).2.2.2
  · exact (hg1 true).2.1 (by simp [LLFPB4_rebuildRight])
      (LLFPB4_right_local n d hd true).2.2.2

theorem LLFPB4_aux_amp_selected {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) :
    LLFPB4_slotAmp h K (LLFPB4_rebuildSelected d false) =
      (K (d.base.label d.p) - K (d.base.label d.q) - h) * LLFPB4_collisionH h K d ∧
    LLFPB4_slotAmp h K (LLFPB4_rebuildSelected d true) =
      (K (d.base.label d.p) - K (d.base.label d.q) + h) * LLFPB4_collisionH h K d := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  have hv : ∀ b, 2 * d.p.val + 1 ≤ LLFPB4_slotKey (LLFPB4_rebuildSelected d b).selected
        (LLFPB4_rebuildSelected d b).gap d.p ∧
      LLFPB4_slotKey (LLFPB4_rebuildSelected d b).selected (LLFPB4_rebuildSelected d b).gap d.p
        ≤ 2 * d.p.val + 3 ∧
      2 * d.p.val + 1 ≤ LLFPB4_slotKey (LLFPB4_rebuildSelected d b).selected
        (LLFPB4_rebuildSelected d b).gap d.q ∧
      LLFPB4_slotKey (LLFPB4_rebuildSelected d b).selected (LLFPB4_rebuildSelected d b).gap d.q
        ≤ 2 * d.p.val + 3 := by
    intro b
    simp [LLFPB4_slotKey, LLFPB4_rebuildSelected, hqI, hpq] <;> omega
  have hg1 := fun b => LLFPB4_aux_amp_gen h K d hd (LLFPB4_rebuildSelected d b)
    (LLFPB4_aux_valid_selected d hd b)
    (fun r h1 h2 => by
      simp [LLFPB4_slotKey, LLFPB4_rebuildSelected, h1, h2])
    ⟨(hv b).1, (hv b).2.1⟩ ⟨(hv b).2.2.1, (hv b).2.2.2⟩
  constructor
  · exact (hg1 false).2.2.1 (by simp [LLFPB4_rebuildSelected])
      (LLFPB4_selected_local n d hd false).2.2.2
  · exact (hg1 true).2.1 (by simp [LLFPB4_rebuildSelected])
      (LLFPB4_selected_local n d hd true).2.2.2

-- NEW (proposed)
theorem LLFPB4_rebuild_amplitudes (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (h : ℂ) (K : Fin n → ℂ) (m : Fin 3) :
    LLFPB4_slotAmp h K (LLFPB4_rebuild d (m,false)) =
      (K (d.base.label d.p)-K (d.base.label d.q)-h)*LLFPB4_collisionH h K d ∧
    LLFPB4_slotAmp h K (LLFPB4_rebuild d (m,true)) =
      (K (d.base.label d.p)-K (d.base.label d.q)+h)*LLFPB4_collisionH h K d
  := by
  rcases LLFPB4_aux_fin3 m with rfl | rfl | rfl
  · rw [LLFPB4_aux_rebuild_zero, LLFPB4_aux_rebuild_zero]
    exact LLFPB4_aux_amp_left h K d hd
  · rw [LLFPB4_aux_rebuild_one, LLFPB4_aux_rebuild_one]
    exact LLFPB4_aux_amp_right h K d hd
  · rw [LLFPB4_aux_rebuild_two, LLFPB4_aux_rebuild_two]
    exact LLFPB4_aux_amp_selected h K d hd



/- B4-0014-49: The six local weight formulas including endpoint signs -/
-- NEW (proposed)
def LLFPB4_collisionExternal {n : ℕ} (h z : ℂ) (K : Fin n → ℂ)
    (d : LLFPB4_RetRaw n) : ℂ :=
  LLFPB4_collisionH h K d * h^(d.base.selected.card-1) *
    (-1 : ℂ)^((d.base.selected.erase d.q).filter
      (fun i => d.base.upper i = false)).card *
    ∏ i ∈ Finset.univ.filter (fun i => i ∉ d.base.selected ∧ i ≠ d.p),
      (z-K (d.base.label i))

def LLFPB4_localWeight (h z a b : ℂ) (t : Fin 3 × Bool) : ℂ :=
  let left := if t.2 then b else a
  let right := if t.2 then a else b
  let amp := if t.2 then b-a+h else b-a-h
  (if t.1 = 0 then h*(z-right)
   else if t.1 = 1 then -h*(z-left) else -h^2)*amp

theorem LLFPB4_aux_prod_insert_p {n : ℕ} (S : Finset (Fin n)) (p : Fin n) (hp : p ∉ S)
    (g : Fin n → ℂ) :
    ∏ i ∈ Finset.univ.filter (fun i => i ∉ S), g i =
      g p * ∏ i ∈ Finset.univ.filter (fun i => i ∉ S ∧ i ≠ p), g i := by
  have : Finset.univ.filter (fun i => i ∉ S) =
      insert p (Finset.univ.filter (fun i => i ∉ S ∧ i ≠ p)) := by
    ext i
    by_cases hi : i = p
    · simp [hi, hp]
    · simp [hi]
  rw [this, Finset.prod_insert (by simp)]

theorem LLFPB4_aux_prod_insert_sel {n : ℕ} (S : Finset (Fin n)) (p : Fin n)
    (g : Fin n → ℂ) :
    ∏ i ∈ Finset.univ.filter (fun i => i ∉ insert p S), g i =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ S ∧ i ≠ p), g i := by
  congr 1
  ext i
  simp [not_or, and_comm]

theorem LLFPB4_aux_prod_label {n : ℕ} (d : LLFPB4_RetRaw n) (hd : LLFPB4_RetValid d)
    (τ : Equiv.Perm (Fin n))
    (hτ : τ = d.base.label ∨ τ = (Equiv.swap d.p d.q).trans d.base.label) (z : ℂ)
    (K : Fin n → ℂ) :
    ∏ i ∈ Finset.univ.filter (fun i => i ∉ d.base.selected ∧ i ≠ d.p), (z - K (τ i)) =
      ∏ i ∈ Finset.univ.filter (fun i => i ∉ d.base.selected ∧ i ≠ d.p),
        (z - K (d.base.label i)) := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hiq : i ≠ d.q := fun e => hi.1 (e ▸ hqI)
  rcases hτ with rfl | rfl
  · rfl
  · simp [Equiv.swap_apply_of_ne_of_ne hi.2 hiq]

theorem LLFPB4_aux_weight_left {n : ℕ} (d : LLFPB4_RetRaw n) (hd : LLFPB4_RetValid d)
    (h z : ℂ) (K : Fin n → ℂ) (b : Bool) :
    LLFPB4_weight h z K (LLFPB4_rebuildLeft d b) =
      LLFPB4_collisionExternal h z K d *
        LLFPB4_localWeight h z (K (d.base.label d.q)) (K (d.base.label d.p)) ((0 : Fin 3), b) := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hu := hd.2.2.2.2.1
  obtain ⟨k, hk⟩ : ∃ k, d.base.selected.card = k + 1 :=
    ⟨d.base.selected.card - 1, by have := Finset.card_pos.mpr ⟨_, hqI⟩; omega⟩
  have hU : d.base.selected.filter (fun i => d.base.upper i = false) =
      (d.base.selected.erase d.q).filter (fun i => d.base.upper i = false) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h1⟩, h2⟩
      rintro rfl
      rw [hu] at h2
      exact absurd h2 (by simp)
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, h2⟩
  have hlab : (LLFPB4_rebuildLeft d b).label = d.base.label ∨
      (LLFPB4_rebuildLeft d b).label = (Equiv.swap d.p d.q).trans d.base.label := by
    cases b <;> simp [LLFPB4_rebuildLeft]
  have hPr : ∏ i ∈ Finset.univ.filter (fun i => i ∉ d.base.selected),
      (z - K ((LLFPB4_rebuildLeft d b).label i)) =
      (z - K ((LLFPB4_rebuildLeft d b).label d.p)) *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ d.base.selected ∧ i ≠ d.p),
          (z - K (d.base.label i)) := by
    rw [LLFPB4_aux_prod_insert_p _ _ hpI, LLFPB4_aux_prod_label d hd _ hlab z K]
  unfold LLFPB4_weight LLFPB4_collisionExternal
  rw [show (LLFPB4_rebuildLeft d b).selected = d.base.selected from rfl,
    show (LLFPB4_rebuildLeft d b).upper = d.base.upper from rfl]
  rw [hPr, ← hU, hk]
  cases b
  · rw [(LLFPB4_aux_amp_left h K d hd).1]
    simp [LLFPB4_localWeight, LLFPB4_rebuildLeft]
    ring
  · rw [(LLFPB4_aux_amp_left h K d hd).2]
    simp [LLFPB4_localWeight, LLFPB4_rebuildLeft]
    ring

theorem LLFPB4_aux_weight_right {n : ℕ} (d : LLFPB4_RetRaw n) (hd : LLFPB4_RetValid d)
    (h z : ℂ) (K : Fin n → ℂ) (b : Bool) :
    LLFPB4_weight h z K (LLFPB4_rebuildRight d b) =
      LLFPB4_collisionExternal h z K d *
        LLFPB4_localWeight h z (K (d.base.label d.q)) (K (d.base.label d.p)) ((1 : Fin 3), b) := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  obtain ⟨k, hk⟩ : ∃ k, d.base.selected.card = k + 1 :=
    ⟨d.base.selected.card - 1, by have := Finset.card_pos.mpr ⟨_, hqI⟩; omega⟩
  have hU : d.base.selected.filter (fun i => Function.update d.base.upper d.q false i = false) =
      insert d.q ((d.base.selected.erase d.q).filter (fun i => d.base.upper i = false)) := by
    ext i
    by_cases hi : i = d.q
    · subst hi; simp [hqI]
    · simp [hi, Function.update_of_ne hi]
  have hUc : (d.base.selected.filter
      (fun i => Function.update d.base.upper d.q false i = false)).card =
      ((d.base.selected.erase d.q).filter (fun i => d.base.upper i = false)).card + 1 := by
    rw [hU, Finset.card_insert_of_notMem]
    simp
  have hlab : (LLFPB4_rebuildRight d b).label = d.base.label ∨
      (LLFPB4_rebuildRight d b).label = (Equiv.swap d.p d.q).trans d.base.label := by
    cases b <;> simp [LLFPB4_rebuildRight]
  have hPr : ∏ i ∈ Finset.univ.filter (fun i => i ∉ d.base.selected),
      (z - K ((LLFPB4_rebuildRight d b).label i)) =
      (z - K ((LLFPB4_rebuildRight d b).label d.p)) *
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ d.base.selected ∧ i ≠ d.p),
          (z - K (d.base.label i)) := by
    rw [LLFPB4_aux_prod_insert_p _ _ hpI, LLFPB4_aux_prod_label d hd _ hlab z K]
  unfold LLFPB4_weight LLFPB4_collisionExternal
  rw [show (LLFPB4_rebuildRight d b).selected = d.base.selected from rfl,
    show (LLFPB4_rebuildRight d b).upper = Function.update d.base.upper d.q false from rfl]
  rw [hPr, hUc, hk]
  cases b
  · rw [(LLFPB4_aux_amp_right h K d hd).1]
    simp [LLFPB4_localWeight, LLFPB4_rebuildRight]
    ring
  · rw [(LLFPB4_aux_amp_right h K d hd).2]
    simp [LLFPB4_localWeight, LLFPB4_rebuildRight]
    ring

theorem LLFPB4_aux_weight_selected {n : ℕ} (d : LLFPB4_RetRaw n) (hd : LLFPB4_RetValid d)
    (h z : ℂ) (K : Fin n → ℂ) (b : Bool) :
    LLFPB4_weight h z K (LLFPB4_rebuildSelected d b) =
      LLFPB4_collisionExternal h z K d *
        LLFPB4_localWeight h z (K (d.base.label d.q)) (K (d.base.label d.p)) ((2 : Fin 3), b) := by
  have hqI : d.q ∈ d.base.selected := hd.2.2.1.1
  have hpI := hd.2.1
  have hpq : d.p ≠ d.q := ne_of_lt hd.2.2.1.2.1
  obtain ⟨k, hk⟩ : ∃ k, d.base.selected.card = k + 1 :=
    ⟨d.base.selected.card - 1, by have := Finset.card_pos.mpr ⟨_, hqI⟩; omega⟩
  have hU : (insert d.p d.base.selected).filter
      (fun i => Function.update (Function.update d.base.upper d.p true) d.q false i = false) =
      insert d.q ((d.base.selected.erase d.q).filter (fun i => d.base.upper i = false)) := by
    ext i
    by_cases hi : i = d.q
    · subst hi; simp [hqI]
    · by_cases hip : i = d.p
      · subst hip; simp [hpI, hpq]
      · simp [hi, hip, Function.update_of_ne hi, Function.update_of_ne hip]
  have hUc : ((insert d.p d.base.selected).filter
      (fun i => Function.update (Function.update d.base.upper d.p true) d.q false i =
        false)).card =
      ((d.base.selected.erase d.q).filter (fun i => d.base.upper i = false)).card + 1 := by
    rw [hU, Finset.card_insert_of_notMem]
    simp
  have hlab : (LLFPB4_rebuildSelected d b).label = d.base.label ∨
      (LLFPB4_rebuildSelected d b).label = (Equiv.swap d.p d.q).trans d.base.label := by
    cases b <;> simp [LLFPB4_rebuildSelected]
  have hPr : ∏ i ∈ Finset.univ.filter (fun i => i ∉ insert d.p d.base.selected),
      (z - K ((LLFPB4_rebuildSelected d b).label i)) =
        ∏ i ∈ Finset.univ.filter (fun i => i ∉ d.base.selected ∧ i ≠ d.p),
          (z - K (d.base.label i)) := by
    rw [LLFPB4_aux_prod_insert_sel, LLFPB4_aux_prod_label d hd _ hlab z K]
  unfold LLFPB4_weight LLFPB4_collisionExternal
  rw [show (LLFPB4_rebuildSelected d b).selected = insert d.p d.base.selected from rfl,
    show (LLFPB4_rebuildSelected d b).upper =
      Function.update (Function.update d.base.upper d.p true) d.q false from rfl]
  rw [hPr, hUc, Finset.card_insert_of_notMem hpI, hk]
  cases b
  · rw [(LLFPB4_aux_amp_selected h K d hd).1]
    simp [LLFPB4_localWeight, LLFPB4_rebuildSelected]
    ring
  · rw [(LLFPB4_aux_amp_selected h K d hd).2]
    simp [LLFPB4_localWeight, LLFPB4_rebuildSelected]
    ring

-- NEW (proposed)
theorem LLFPB4_six_weight_table (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (h z : ℂ) (K : Fin n → ℂ)
    (t : Fin 3 × Bool) :
    LLFPB4_weight h z K (LLFPB4_rebuild d t) =
      LLFPB4_collisionExternal h z K d *
        LLFPB4_localWeight h z (K (d.base.label d.q)) (K (d.base.label d.p)) t
  := by
  obtain ⟨m, b⟩ := t
  rcases LLFPB4_aux_fin3 m with rfl | rfl | rfl
  · rw [LLFPB4_aux_rebuild_zero]; exact LLFPB4_aux_weight_left d hd h z K b
  · rw [LLFPB4_aux_rebuild_one]; exact LLFPB4_aux_weight_right d hd h z K b
  · rw [LLFPB4_aux_rebuild_two]; exact LLFPB4_aux_weight_selected d hd h z K b



/- B4-0014-50: Each six-element collision fibre sums to zero -/
-- RECONCILE Consultations/Batch003/EndpointConfigStatements (statement-only, open): exists_collision_partition (that statement leaves the retained-data map open; 38-47 here fix it explicitly).
-- NEW (proposed)
theorem LLFPB4_collision_fibre_sum (n : ℕ) (d : LLFPB4_RetRaw n)
    (hd : LLFPB4_RetValid d) (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) :
    ∑ t : Fin 3 × Bool,
      (if LLFPB4_key (LLFPB4_rebuild d t) = ω
       then LLFPB4_weight h z K (LLFPB4_rebuild d t) else 0) = 0
  := by
  simp only [LLFPB4_rebuild_key n d hd]
  by_cases hω : LLFPB4_key d.base = ω
  · simp only [hω, ite_true]
    simp only [LLFPB4_six_weight_table n d hd h z K, ← Finset.mul_sum]
    have : ∑ t : Fin 3 × Bool,
        LLFPB4_localWeight h z (K (d.base.label d.q)) (K (d.base.label d.p)) t = 0 := by
      rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, Fintype.sum_bool, LLFPB4_localWeight]
      ring
    rw [this, mul_zero]
  · simp [hω]



/- B4-0014-51: The finite sum of all colliding configurations vanishes -/
-- RECONCILE Consultations/Batch003/EndpointConfigStatements (statement-only, open): collision_key_cancel (generic ring, per ExpKey).
-- NEW (proposed): lexicographic finite search, not quotient by a weight identity.
noncomputable def LLFPB4_collisionPair {n : ℕ} (c : LLFPB4_ARaw n) : Option (Fin n × Fin n) := by
  exact ((List.finRange n).flatMap (fun p =>
    (List.finRange n).filterMap (fun q =>
      if LLFPB4_LeastCollision c p ∧ LLFPB4_Next (c.selected.erase p) p q
      then some (p,q) else none))).head?

noncomputable def LLFPB4_retainedMap {n : ℕ} (c : LLFPB4_ARaw n) : Option (LLFPB4_RetRaw n) :=
  (LLFPB4_collisionPair c).map (fun pq => LLFPB4_erase c pq.1 pq.2)

theorem LLFPB4_aux_least_unique {n : ℕ} {c : LLFPB4_ARaw n} {p p' : Fin n}
    (h : LLFPB4_LeastCollision c p) (h' : LLFPB4_LeastCollision c p') : p = p' := by
  rcases lt_trichotomy p p' with hl | he | hg
  · have h1 := h'.2 p hl
    have h2 := h.1
    omega
  · exact he
  · have h1 := h.2 p' hg
    have h2 := h'.1
    omega

def LLFPB4_aux_Phi {n : ℕ} (x : LLFPB4_RetData n × (Fin 3 × Bool)) : LLFPB4_ACfg n :=
  ⟨LLFPB4_rebuild x.1.val x.2, LLFPB4_aux_rebuild_valid_A x.1.val x.1.property x.2⟩

theorem LLFPB4_aux_Phi_inj {n : ℕ} : Function.Injective (@LLFPB4_aux_Phi n) := by
  rintro ⟨dx, tx⟩ ⟨dy, ty⟩ hxy
  have hxy' : LLFPB4_rebuild dx.val tx = LLFPB4_rebuild dy.val ty := congrArg Subtype.val hxy
  have hLx := (LLFPB4_rebuild_valid n dx.val dx.property tx).2.1
  have hLy := (LLFPB4_rebuild_valid n dy.val dy.property ty).2.1
  have hNx := (LLFPB4_rebuild_valid n dx.val dx.property tx).2.2.1
  have hNy := (LLFPB4_rebuild_valid n dy.val dy.property ty).2.2.1
  rw [hxy'] at hLx hNx
  have hp : dx.val.p = dy.val.p := LLFPB4_aux_least_unique hLx hLy
  rw [hp] at hNx
  have hq : dx.val.q = dy.val.q := LLFPB4_aux_next_unique hNx hNy
  have e1 := LLFPB4_erase_rebuild n dx.val dx.property tx
  have e2 := LLFPB4_erase_rebuild n dy.val dy.property ty
  rw [hxy', hp, hq] at e1
  have hd : dx.val = dy.val := e1.1.symm.trans e2.1
  have ht : tx = ty := e1.2.symm.trans e2.2
  have : dx = dy := Subtype.ext hd
  rw [this, ht]

theorem LLFPB4_aux_Phi_image {n : ℕ} :
    (Finset.univ : Finset (LLFPB4_RetData n × (Fin 3 × Bool))).image LLFPB4_aux_Phi =
      Finset.univ.filter (fun c : LLFPB4_ACfg n => ¬ LLFPB4_Free c.val) := by
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩ hfree
    have hv := LLFPB4_rebuild_valid n x.1.val x.1.property x.2
    have h1 : (LLFPB4_occupants (LLFPB4_rebuild x.1.val x.2) (x.1.val.p.val + 1)).card ≤ 1 :=
      hfree x.1.val.p
    have h2 := hv.2.1.1
    omega
  · intro hnf
    have hex : ∃ p : Fin n, 1 < (LLFPB4_occupants c.val (p.val + 1)).card := by
      by_contra hcon
      apply hnf
      intro p
      by_contra hp
      exact hcon ⟨p, not_le.mp hp⟩
    set S := Finset.univ.filter
      (fun p : Fin n => 1 < (LLFPB4_occupants c.val (p.val + 1)).card) with hS
    have hne : S.Nonempty := by
      obtain ⟨p, hp⟩ := hex
      exact ⟨p, by simp [hS, hp]⟩
    set p0 := S.min' hne with hp0
    have hp0mem : 1 < (LLFPB4_occupants c.val (p0.val + 1)).card := by
      have := Finset.min'_mem S hne
      simpa [hS] using this
    have hle2 : (LLFPB4_occupants c.val (p0.val + 1)).card ≤ 2 := by
      by_cases hsel : p0 ∈ c.val.selected
      · exact (LLFPB4_selected_occupancy n c.val c.property p0 hsel).2
      · exact (LLFPB4_spectator_occupancy n c.val c.property p0 hsel).2.2
    have hleast : LLFPB4_LeastCollision c.val p0 := by
      refine ⟨by omega, fun i hi => ?_⟩
      by_contra hcon
      have hmem : i ∈ S := by simp [hS]; omega
      have := Finset.min'_le S i hmem
      exact absurd hi (not_lt.mpr this)
    obtain ⟨q, ⟨hnext, _⟩, _⟩ :=
      LLFPB4_collision_successor n c.val c.property p0 hleast.1
    refine ⟨(⟨LLFPB4_erase c.val p0 q,
      LLFPB4_erase_valid n c.val c.property p0 q hleast hnext⟩, LLFPB4_rowOf c.val p0 q), ?_⟩
    exact Subtype.ext (LLFPB4_rebuild_erase n c.val c.property p0 q hleast hnext)

-- NEW (proposed)
theorem LLFPB4_colliding_sum_zero (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) :
    ∑ c : LLFPB4_ACfg n,
      (if ¬ LLFPB4_Free c.val ∧ LLFPB4_key c.val = ω
       then LLFPB4_weight h z K c.val else 0) = 0
  := by
  have hsum : ∑ c : LLFPB4_ACfg n, (if ¬ LLFPB4_Free c.val ∧ LLFPB4_key c.val = ω
        then LLFPB4_weight h z K c.val else 0) =
      ∑ c ∈ Finset.univ.filter (fun c : LLFPB4_ACfg n => ¬ LLFPB4_Free c.val),
        (if LLFPB4_key c.val = ω then LLFPB4_weight h z K c.val else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases h1 : LLFPB4_Free c.val <;> by_cases h2 : LLFPB4_key c.val = ω <;> simp [h1, h2]
  rw [hsum, ← LLFPB4_aux_Phi_image,
    Finset.sum_image (fun x _ y _ hxy => LLFPB4_aux_Phi_inj hxy), Fintype.sum_prod_type]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  exact LLFPB4_collision_fibre_sum n d.val d.property h z K ω

end LiebLiniger.FixedPeriod.Quantum
