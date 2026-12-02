/-
Batch004b P1 statement skeleton, Part 07 of 09 (support-only, not rooted, no node credit).
Pieces: 116, 64, 65, 68, 69, 70, 71, 72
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
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part03
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part05
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part06

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/- B4-0014-116: Boundary output decoding and exact threshold reconstruction inverse -/
-- NEW (proposed): finite search by root-label profiles, independent of K,z,h.
noncomputable def LLFPB4_boundaryDecode {n : ℕ} (c : LLFPB4_ARaw n) :
    Option (Fin n × Equiv.Perm (Fin n)) := by
  exact ((List.finRange n).flatMap (fun p =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).toList.map (fun σ => (p,σ)))).find?
    (fun d => decide (LLFPB4_emptyOutputs c = {d.1} ∧
      LLFPB4_rootsAt c 0 = {d.2 d.1} ∧
      ∀ i : Fin n, i ≠ d.1 →
        LLFPB4_rootsAt c (i.val+1) = {d.2 i}))

/-- Auxiliary (piece 116): the predicate tested by the decoder. -/
abbrev LLFPB4_aux_P07_DecPred {n : ℕ} (c : LLFPB4_ARaw n) (d : Fin n × Equiv.Perm (Fin n)) : Prop :=
  LLFPB4_emptyOutputs c = {d.1} ∧
    LLFPB4_rootsAt c 0 = {d.2 d.1} ∧
    ∀ i : Fin n, i ≠ d.1 → LLFPB4_rootsAt c (i.val+1) = {d.2 i}

theorem LLFPB4_aux_P07_cand_mem {n : ℕ} (d : Fin n × Equiv.Perm (Fin n)) :
    d ∈ ((List.finRange n).flatMap (fun p =>
      (Finset.univ : Finset (Equiv.Perm (Fin n))).toList.map (fun σ => (p,σ)))) := by
  obtain ⟨p, σ⟩ := d
  simp

theorem LLFPB4_aux_P07_decode_spec {n : ℕ} {c : LLFPB4_ARaw n} {d : Fin n × Equiv.Perm (Fin n)}
    (h : LLFPB4_boundaryDecode c = some d) : LLFPB4_aux_P07_DecPred c d := by
  unfold LLFPB4_boundaryDecode at h
  have h' := List.find?_some h
  simp only [decide_eq_true_eq] at h'
  exact h'

theorem LLFPB4_aux_P07_decode_exists {n : ℕ} {c : LLFPB4_ARaw n} {d : Fin n × Equiv.Perm (Fin n)}
    (hd : LLFPB4_aux_P07_DecPred c d) : ∃ d', LLFPB4_boundaryDecode c = some d' := by
  have h : (LLFPB4_boundaryDecode c).isSome = true := by
    unfold LLFPB4_boundaryDecode
    rw [List.find?_isSome]
    exact ⟨d, LLFPB4_aux_P07_cand_mem d, decide_eq_true hd⟩
  exact Option.isSome_iff_exists.mp h

theorem LLFPB4_aux_P07_DecPred_unique {n : ℕ} {c : LLFPB4_ARaw n}
    {d d' : Fin n × Equiv.Perm (Fin n)}
    (h : LLFPB4_aux_P07_DecPred c d) (h' : LLFPB4_aux_P07_DecPred c d') : d = d' := by
  obtain ⟨p, σ⟩ := d
  obtain ⟨p', σ'⟩ := d'
  obtain ⟨e1, r1, r2⟩ := h
  obtain ⟨e1', r1', r2'⟩ := h'
  simp only at e1 r1 r2 e1' r1' r2'
  have hp : p = p' := Finset.singleton_inj.mp (e1.symm.trans e1')
  subst hp
  have hσ : σ = σ' := by
    refine Equiv.ext (fun i => ?_)
    by_cases hi : i = p
    · subst hi
      exact Finset.singleton_inj.mp (r1.symm.trans r1')
    · exact Finset.singleton_inj.mp ((r2 i hi).symm.trans (r2' i hi))
  rw [hσ]

-- NEW (proposed)
theorem LLFPB4_boundaryDecode_construct (n : ℕ) (I : Finset (Fin n))
    (p : Fin n) (σ : Equiv.Perm (Fin n)) (hp : p ∈ I) :
    LLFPB4_boundaryDecode (LLFPB4_thresholdRaw I p σ) = some (p,σ)
  := by
  obtain ⟨_, _, hr0, he, hrr⟩ := LLFPB4_threshold_construct n I p σ hp
  have hP : LLFPB4_aux_P07_DecPred (LLFPB4_thresholdRaw I p σ) (p,σ) := by
    refine ⟨he, hr0, fun i hi => ?_⟩
    rw [hrr i, if_neg hi]
  obtain ⟨d', hd'⟩ := LLFPB4_aux_P07_decode_exists hP
  rw [hd', LLFPB4_aux_P07_DecPred_unique hP (LLFPB4_aux_P07_decode_spec hd')]

theorem LLFPB4_aux_P07_decpred_exists {n : ℕ} (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c)
    (hb : (LLFPB4_occupants c 0).Nonempty) :
    ∃ p : Fin n, ∃ σ : Equiv.Perm (Fin n), LLFPB4_aux_P07_DecPred c (p,σ) ∧ p ∈ c.selected := by
  obtain ⟨_, hp⟩ := LLFPB4_boundary_unique_data n c hc hf hb
  obtain ⟨p0, ⟨hp0, hp0sel⟩, _⟩ := hp
  have hcard0 : (LLFPB4_occupants c 0).card ≤ 1 := (LLFPB4_boundary_occupancy n c hc).1
  let node : Fin n → ℕ := fun i => if i = p0 then 0 else i.val + 1
  have hex : ∀ i, ∃ a, LLFPB4_occupants c (node i) = {a} := by
    intro i
    by_cases hi : i = p0
    · have : node i = 0 := by simp [node, hi]
      rw [this]
      exact Finset.card_eq_one.mp (le_antisymm hcard0 (Finset.card_pos.mpr hb))
    · have : node i = i.val + 1 := by simp [node, hi]
      rw [this]
      apply Finset.card_eq_one.mp
      have h1 := hf i
      have h2 : (LLFPB4_occupants c (i.val+1)).card ≠ 0 := by
        intro h0
        have : i ∈ LLFPB4_emptyOutputs c := by
          unfold LLFPB4_emptyOutputs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        rw [hp0] at this
        exact hi (Finset.mem_singleton.mp this)
      omega
  choose g hg using hex
  have hnode_inj : Function.Injective node := by
    intro i j h
    by_cases hi : i = p0 <;> by_cases hj : j = p0
    · rw [hi, hj]
    · simp [node, hi, hj] at h
    · simp [node, hi, hj] at h
    · simp only [node, hi, hj, if_false] at h
      exact Fin.ext (by omega)
  have hg_dest : ∀ i, LLFPB4_dest c (g i) = node i := fun i =>
    (LLFPB4_aux_mem_occupants c _ _).mp (by rw [hg i]; simp)
  have hginj : Function.Injective g := fun i j h =>
    hnode_inj (by rw [← hg_dest i, ← hg_dest j, h])
  let σ0 : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i => c.label (g i))
    (Finite.injective_iff_bijective.mp (c.label.injective.comp hginj))
  refine ⟨p0, σ0, ⟨hp0, ?_, ?_⟩, hp0sel⟩
  · have : node p0 = 0 := by simp [node]
    unfold LLFPB4_rootsAt
    rw [← this, hg p0, Finset.image_singleton]
    rfl
  · intro i hi
    have : node i = i.val + 1 := by simp [node, hi]
    unfold LLFPB4_rootsAt
    rw [← this, hg i, Finset.image_singleton]
    rfl

-- NEW (proposed)
theorem LLFPB4_boundaryDecode_complete (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c)
    (hb : (LLFPB4_occupants c 0).Nonempty) :
    ∃ p : Fin n, ∃ σ : Equiv.Perm (Fin n),
      LLFPB4_boundaryDecode c = some (p,σ) ∧ p ∈ c.selected
  := by
  obtain ⟨p, σ, hP, hpsel⟩ := LLFPB4_aux_P07_decpred_exists c hc hf hb
  obtain ⟨d', hd'⟩ := LLFPB4_aux_P07_decode_exists hP
  have := LLFPB4_aux_P07_DecPred_unique hP (LLFPB4_aux_P07_decode_spec hd')
  refine ⟨p, σ, ?_, hpsel⟩
  rw [hd', ← this]

theorem LLFPB4_aux_P07_label_eq {n : ℕ} (c t : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c) (ht : LLFPB4_AValid t) (htf : LLFPB4_Free t)
    (hdest : ∀ i, LLFPB4_dest c i = LLFPB4_dest t i)
    (hroots : ∀ v, v ≤ n → LLFPB4_rootsAt c v = LLFPB4_rootsAt t v) :
    c.label = t.label := by
  refine Equiv.ext (fun i => ?_)
  have hv : LLFPB4_dest c i ≤ n := by
    have := LLFPB4_aux_dest_le c hc i
    have := i.isLt
    omega
  have h1 : LLFPB4_occupants c (LLFPB4_dest c i) = {i} := by
    ext j
    rw [LLFPB4_aux_mem_occupants, Finset.mem_singleton]
    exact ⟨fun h => LLFPB4_aux_dest_inj c hc hf j i h, fun h => by rw [h]⟩
  have h2 : LLFPB4_occupants t (LLFPB4_dest c i) = {i} := by
    ext j
    rw [LLFPB4_aux_mem_occupants, Finset.mem_singleton]
    exact ⟨fun h => LLFPB4_aux_dest_inj t ht htf j i (h.trans (hdest i)), fun h => by rw [h, hdest]⟩
  have h3 := hroots _ hv
  unfold LLFPB4_rootsAt at h3
  rw [h1, h2, Finset.image_singleton, Finset.image_singleton] at h3
  exact Finset.singleton_inj.mp h3

-- NEW (proposed)
theorem LLFPB4_threshold_recover (n : ℕ) (c : LLFPB4_ARaw n)
    (hc : LLFPB4_AValid c) (hf : LLFPB4_Free c)
    (hb : (LLFPB4_occupants c 0).Nonempty)
    (p : Fin n) (σ : Equiv.Perm (Fin n))
    (hd : LLFPB4_boundaryDecode c = some (p,σ)) :
    LLFPB4_thresholdRaw c.selected p σ = c
  := by
  obtain ⟨he, hr0, hrr⟩ := LLFPB4_aux_P07_decode_spec hd
  simp only at he hr0 hrr
  have hpsel : p ∈ c.selected := by
    obtain ⟨_, hsub⟩ := LLFPB4_free_vacancy_count n c hc hf
    exact hsub (by rw [he]; simp)
  obtain ⟨htv, htf, htr0, hte, htrr⟩ := LLFPB4_threshold_construct n c.selected p σ hpsel
  have hbt := LLFPB4_boundary_threshold n c hc hf hb p he
  have hgap : (LLFPB4_thresholdRaw c.selected p σ).gap = c.gap := by
    funext i
    by_cases hi : i ∈ c.selected
    · have := hbt i hi
      by_cases hip : i ≤ p
      · rw [if_pos hip] at this
        apply Fin.ext
        simp [LLFPB4_thresholdRaw, hi, hip, this.1]
      · rw [if_neg hip] at this
        apply Fin.ext
        simp [LLFPB4_thresholdRaw, hi, hip, this.1]
    · simp [LLFPB4_thresholdRaw, hi, (hc.2 i hi).1]
  have hup : (LLFPB4_thresholdRaw c.selected p σ).upper = c.upper := by
    funext i
    by_cases hi : i ∈ c.selected
    · have := hbt i hi
      by_cases hip : i ≤ p
      · rw [if_pos hip] at this
        simp [LLFPB4_thresholdRaw, hi, hip, this.2]
      · rw [if_neg hip] at this
        have hlt := not_le.mp hip
        simp [LLFPB4_thresholdRaw, hi, hip, hlt, this.2]
    · simp [LLFPB4_thresholdRaw, hi, (hc.2 i hi).2]
  have hsel : (LLFPB4_thresholdRaw c.selected p σ).selected = c.selected := rfl
  have hdest : ∀ i, LLFPB4_dest c i = LLFPB4_dest (LLFPB4_thresholdRaw c.selected p σ) i := by
    intro i
    unfold LLFPB4_dest
    rw [hsel, hgap, hup]
  have hlab : c.label = (LLFPB4_thresholdRaw c.selected p σ).label := by
    refine LLFPB4_aux_P07_label_eq c _ hc hf htv htf hdest (fun v hv => ?_)
    cases v with
    | zero => rw [hr0, htr0]
    | succ q =>
      have hq : q < n := by omega
      by_cases hqp : (⟨q, hq⟩ : Fin n) = p
      · have h0 : (LLFPB4_occupants c (q + 1)).card = 0 := by
          have : (⟨q, hq⟩ : Fin n) ∈ LLFPB4_emptyOutputs c := by rw [he, hqp]; simp
          simpa [LLFPB4_emptyOutputs] using this
        have := htrr ⟨q, hq⟩
        rw [if_pos hqp] at this
        rw [this]
        unfold LLFPB4_rootsAt
        rw [Finset.card_eq_zero.mp h0]
        simp
      · have := htrr ⟨q, hq⟩
        rw [if_neg hqp] at this
        rw [this]
        exact hrr ⟨q, hq⟩ hqp
  exact LLFPB4_aux_ARaw_ext hsel hgap hup hlab.symm



/- B4-0014-64: The collision-free endpoint sum equals main plus unwanted sums -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): mainKey, unwKey; Consultations/Batch003/EndpointConfigStatements (statement-only, open): collisionFree_classification, sum_main_key, sum_unwanted_key.
-- NEW (proposed): root columns0,…,n−1; final columnn is z.
def LLFPB4_mainKey {n : ℕ} (σ : Equiv.Perm (Fin n))
    (v a : Fin (n+1)) : ℤ :=
  ∑ i : Fin n, if v.val = i.val+1 ∧ a.val = (σ i).val then 1 else 0

def LLFPB4_boundaryKey {n : ℕ} (j : Fin n) (σ : Equiv.Perm (Fin n))
    (v a : Fin (n+1)) : ℤ :=
  if v.val = 0 then
    (if a.val = j.val then 1 else if a.val = n then -1 else 0)
  else ∑ i : Fin n, if v.val = i.val+1 then
    (if σ i = j then (if a.val = n then 1 else 0)
     else (if a.val = (σ i).val then 1 else 0)) else 0

noncomputable def LLFPB4_boundaryIndexEquiv (n : ℕ) :
    (Fin n × Equiv.Perm (Fin n)) ≃ (Fin n × Equiv.Perm (Fin n)) :=
  { toFun := fun d => (d.2 d.1,d.2)
    invFun := fun d => (d.2.symm d.1,d.2)
    left_inv := by intro d; simp
    right_inv := by intro d; simp }

noncomputable def LLFPB4_endpointRHS {n : ℕ} (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) : ℂ := by
  exact (∑ σ : Equiv.Perm (Fin n),
    if LLFPB4_mainKey σ = ω then
      LLFPB4_amp h K σ * ∏ a : Fin n, (z-K a+h) else 0) +
    ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
      if LLFPB4_boundaryKey j σ = ω then
        -h * (∏ a ∈ Finset.univ.filter (fun a => a ≠ j), (K j-K a+h)) *
          LLFPB4_amp h (Function.update K j z) σ else 0

/-- Auxiliary (piece 64): the key on a root column, in terms of the root sets. -/
theorem LLFPB4_aux_P07_key_roots {n : ℕ} (c : LLFPB4_ARaw n) (v : Fin (n+1)) (a : Fin n) :
    LLFPB4_key c v (Fin.castSucc a) = if a ∈ LLFPB4_rootsAt c v.val then 1 else 0 := by
  rw [LLFPB4_key_root]
  refine if_congr ?_ rfl rfl
  simp only [LLFPB4_rootsAt, Finset.mem_image, LLFPB4_aux_mem_occupants]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩
  · rintro ⟨i, h1, h2⟩; exact ⟨i, h2, h1⟩

/-- Auxiliary (piece 64): the key on the `z` column, in terms of the root sets. -/
theorem LLFPB4_aux_P07_key_last {n : ℕ} (c : LLFPB4_ARaw n) (v : Fin (n+1)) :
    LLFPB4_key c v (Fin.last n) =
      (if v.val = 0 then 0 else 1) - ((LLFPB4_rootsAt c v.val).card : ℤ) := by
  rw [LLFPB4_key_z]
  unfold LLFPB4_rootsAt
  rw [Finset.card_image_of_injective _ c.label.injective]

theorem LLFPB4_aux_P07_main_roots_zero {n : ℕ} (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    LLFPB4_rootsAt (LLFPB4_mainRaw I σ) 0 = ∅ := by
  have := (LLFPB4_main_construct n I σ).2.2.1
  unfold LLFPB4_rootsAt
  rw [this]
  rfl

theorem LLFPB4_aux_P07_main_roots_succ {n : ℕ} (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (q : Fin n) : LLFPB4_rootsAt (LLFPB4_mainRaw I σ) (q.val+1) = {σ q} := by
  have : LLFPB4_occupants (LLFPB4_mainRaw I σ) (q.val+1) = {q} := by
    ext j
    rw [LLFPB4_aux_mem_occupants, LLFPB4_aux_main_dest, Finset.mem_singleton]
    constructor
    · intro h; exact Fin.ext (by omega)
    · intro h; rw [h]
  unfold LLFPB4_rootsAt
  rw [this, Finset.image_singleton]
  rfl

theorem LLFPB4_aux_P07_vsplit {n : ℕ} (v : Fin (n+1)) :
    v.val = 0 ∨ ∃ q : Fin n, v.val = q.val + 1 := by
  rcases Nat.eq_zero_or_pos v.val with h | h
  · exact Or.inl h
  · refine Or.inr ⟨⟨v.val - 1, by have := v.isLt; omega⟩, ?_⟩
    simp only []; omega

theorem LLFPB4_aux_P07_asplit {n : ℕ} (a : Fin (n+1)) :
    (∃ a' : Fin n, a = Fin.castSucc a') ∨ a = Fin.last n := by
  by_cases ha : a.val < n
  · exact Or.inl ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega))

-- NEW (proposed)
theorem LLFPB4_mainRaw_key (n : ℕ) (I : Finset (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    LLFPB4_key (LLFPB4_mainRaw I σ) = LLFPB4_mainKey σ
  := by
  funext v a
  unfold LLFPB4_mainKey
  rcases LLFPB4_aux_P07_vsplit v with hv | ⟨q, hq⟩
  · rcases LLFPB4_aux_P07_asplit a with ⟨a', rfl⟩ | rfl
    · rw [LLFPB4_aux_P07_key_roots, hv, LLFPB4_aux_P07_main_roots_zero]
      rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (by omega)])]
      simp
    · rw [LLFPB4_aux_P07_key_last, hv, LLFPB4_aux_P07_main_roots_zero]
      rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (by omega)])]
      simp
  · rcases LLFPB4_aux_P07_asplit a with ⟨a', rfl⟩ | rfl
    · rw [LLFPB4_aux_P07_key_roots, hq, LLFPB4_aux_P07_main_roots_succ]
      rw [Finset.sum_eq_single q]
      · by_cases h : a' = σ q
        · simp [h, hq]
        · have : ¬ a'.val = (σ q).val := fun h' => h (Fin.ext h')
          simp [h, this]
      · intro i _ hi
        rw [if_neg]
        intro h; exact hi (Fin.ext (by omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [LLFPB4_aux_P07_key_last, hq, LLFPB4_aux_P07_main_roots_succ]
      rw [Finset.sum_eq_zero (fun i _ => by
        rw [if_neg]
        intro h
        have := (σ i).isLt
        simp only [Fin.val_last] at h
        omega)]
      simp


theorem LLFPB4_thresholdRaw_key (n : ℕ) (I : Finset (Fin n))
    (p : Fin n) (σ : Equiv.Perm (Fin n)) (hp : p ∈ I) :
    LLFPB4_key (LLFPB4_thresholdRaw I p σ) = LLFPB4_boundaryKey (σ p) σ
  := by
  obtain ⟨_, _, hr0, _, hrr⟩ := LLFPB4_threshold_construct n I p σ hp
  funext v a
  unfold LLFPB4_boundaryKey
  rcases LLFPB4_aux_P07_vsplit v with hv | ⟨q, hq⟩
  · rw [if_pos hv]
    rcases LLFPB4_aux_P07_asplit a with ⟨a', rfl⟩ | rfl
    · rw [LLFPB4_aux_P07_key_roots, hv, hr0]
      simp only [Fin.val_castSucc, Fin.val_inj, Finset.mem_singleton]
      have hn : ¬ a'.val = n := by have := a'.isLt; omega
      by_cases h : a' = σ p
      · simp [h]
      · have h2 : ¬ a'.val = (σ p).val := fun h' => h (Fin.ext h')
        simp [h, h2, hn]
    · rw [LLFPB4_aux_P07_key_last, hv, hr0]
      have h2 : ¬ n = (σ p).val := by have := (σ p).isLt; omega
      simp [h2]
  · have hv0 : v.val ≠ 0 := by omega
    rw [if_neg hv0]
    rw [Finset.sum_eq_single q]
    · rcases LLFPB4_aux_P07_asplit a with ⟨a', rfl⟩ | rfl
      · rw [LLFPB4_aux_P07_key_roots, hq, hrr q]
        simp only [Fin.val_castSucc, hq, if_true]
        have hn : ¬ a'.val = n := by have := a'.isLt; omega
        by_cases hqp : q = p
        · subst hqp
          simp [hn]
        · have hσ : σ q ≠ σ p := fun h => hqp (σ.injective h)
          simp only [hqp, if_false, hσ, hn, Finset.mem_singleton, Fin.val_inj]
      · rw [LLFPB4_aux_P07_key_last, hq, hrr q]
        simp only [Fin.val_last, hq, if_true]
        by_cases hqp : q = p
        · subst hqp
          simp
        · have hσ : σ q ≠ σ p := fun h => hqp (σ.injective h)
          have h2 : ¬ n = (σ q).val := by have := (σ q).isLt; omega
          simp [hqp, hσ, h2]
    · intro i _ hi
      rw [if_neg]
      intro h; exact hi (Fin.ext (by omega))
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Auxiliary (piece 64): the free configurations split into no-boundary and boundary ones. -/
theorem LLFPB4_aux_P07_free_split (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) :
    ∑ c : LLFPB4_ACfg n,
      (if LLFPB4_Free c.val ∧ LLFPB4_key c.val = ω
       then LLFPB4_weight h z K c.val else 0) =
    (∑ c ∈ Finset.univ.filter (fun c : LLFPB4_ARaw n =>
        LLFPB4_AValid c ∧ LLFPB4_Free c ∧ LLFPB4_occupants c 0 = ∅),
      (if LLFPB4_key c = ω then LLFPB4_weight h z K c else 0)) +
    ∑ c ∈ Finset.univ.filter (fun c : LLFPB4_ARaw n =>
        LLFPB4_AValid c ∧ LLFPB4_Free c ∧ (LLFPB4_occupants c 0).Nonempty),
      (if LLFPB4_key c = ω then LLFPB4_weight h z K c else 0) := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : LLFPB4_ARaw n => LLFPB4_AValid c))
    (by simp) (fun c => if LLFPB4_Free c ∧ LLFPB4_key c = ω then LLFPB4_weight h z K c else 0)]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hv : LLFPB4_AValid c <;> by_cases hf : LLFPB4_Free c <;>
    by_cases ho : LLFPB4_occupants c 0 = ∅ <;> by_cases hk : LLFPB4_key c = ω <;>
    simp [hv, hf, ho, hk, Finset.nonempty_iff_ne_empty]

theorem LLFPB4_aux_P07_main_sum (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) :
    ∑ c ∈ Finset.univ.filter (fun c : LLFPB4_ARaw n =>
        LLFPB4_AValid c ∧ LLFPB4_Free c ∧ LLFPB4_occupants c 0 = ∅),
      (if LLFPB4_key c = ω then LLFPB4_weight h z K c else 0) =
    ∑ σ : Equiv.Perm (Fin n),
      if LLFPB4_mainKey σ = ω then
        LLFPB4_amp h K σ * ∏ a : Fin n, (z-K a+h) else 0 := by
  calc _ = ∑ d : Finset (Fin n) × Equiv.Perm (Fin n),
        (if LLFPB4_key (LLFPB4_mainRaw d.1 d.2) = ω then
          LLFPB4_weight h z K (LLFPB4_mainRaw d.1 d.2) else 0) := by
        refine Finset.sum_nbij' LLFPB4_mainDecode (fun d => LLFPB4_mainRaw d.1 d.2)
          ?_ ?_ ?_ ?_ ?_
        · intro c _; exact Finset.mem_univ _
        · intro d _
          obtain ⟨h1, h2, h3, _⟩ := LLFPB4_main_construct n d.1 d.2
          simp [h1, h2, h3]
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact LLFPB4_main_recover n c hc.1 hc.2.1 hc.2.2
        · intro d _
          exact (LLFPB4_main_construct n d.1 d.2).2.2.2
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rw [LLFPB4_main_recover n c hc.1 hc.2.1 hc.2.2]
    _ = _ := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        by_cases hω : LLFPB4_mainKey σ = ω
        · simp only [LLFPB4_mainRaw_key, hω, if_true]
          exact LLFPB4_main_subset_sum n h z K σ
        · simp [LLFPB4_mainRaw_key, hω]

/-- Auxiliary (piece 64): the boundary summand of `LLFPB4_endpointRHS`. -/
def LLFPB4_aux_P07_bterm {n : ℕ} (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) (j : Fin n) (σ : Equiv.Perm (Fin n)) : ℂ :=
  if LLFPB4_boundaryKey j σ = ω then
    -h * (∏ a ∈ Finset.univ.filter (fun a => a ≠ j), (K j-K a+h)) *
      LLFPB4_amp h (Function.update K j z) σ else 0

theorem LLFPB4_aux_P07_thr_inner (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) (p : Fin n) (σ : Equiv.Perm (Fin n)) :
    ∑ I : Finset (Fin n),
      (if p ∈ I then (if LLFPB4_key (LLFPB4_thresholdRaw I p σ) = ω then
        LLFPB4_weight h z K (LLFPB4_thresholdRaw I p σ) else 0) else 0) =
    LLFPB4_aux_P07_bterm h z K ω (σ p) σ := by
  by_cases hω : LLFPB4_boundaryKey (σ p) σ = ω
  · have hI : ∀ I : Finset (Fin n),
        (if p ∈ I then (if LLFPB4_key (LLFPB4_thresholdRaw I p σ) = ω then
          LLFPB4_weight h z K (LLFPB4_thresholdRaw I p σ) else 0) else 0) =
        (if p ∈ I then LLFPB4_weight h z K (LLFPB4_thresholdRaw I p σ) else 0) := by
      intro I
      by_cases hp : p ∈ I
      · simp [hp, LLFPB4_thresholdRaw_key n I p σ hp, hω]
      · simp [hp]
    rw [Finset.sum_congr rfl (fun I _ => hI I), LLFPB4_threshold_subset_sum]
    unfold LLFPB4_aux_P07_bterm
    rw [if_pos hω]
    have := LLFPB4_threshold_amplitude_identity n h z K p σ
    linear_combination (-h) * this
  · unfold LLFPB4_aux_P07_bterm
    rw [if_neg hω]
    refine Finset.sum_eq_zero (fun I _ => ?_)
    by_cases hp : p ∈ I
    · rw [if_pos hp, LLFPB4_thresholdRaw_key n I p σ hp, if_neg hω]
    · rw [if_neg hp]

theorem LLFPB4_aux_P07_thr_sum (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) :
    ∑ c ∈ Finset.univ.filter (fun c : LLFPB4_ARaw n =>
        LLFPB4_AValid c ∧ LLFPB4_Free c ∧ (LLFPB4_occupants c 0).Nonempty),
      (if LLFPB4_key c = ω then LLFPB4_weight h z K c else 0) =
    ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), LLFPB4_aux_P07_bterm h z K ω j σ := by
  have himg : Finset.univ.filter (fun c : LLFPB4_ARaw n =>
        LLFPB4_AValid c ∧ LLFPB4_Free c ∧ (LLFPB4_occupants c 0).Nonempty) =
      (Finset.univ.filter
        (fun x : Fin n × Equiv.Perm (Fin n) × Finset (Fin n) => x.1 ∈ x.2.2)).image
        (fun x => LLFPB4_thresholdRaw x.2.2 x.1 x.2.1) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hc, hf, hb⟩
      obtain ⟨p, σ, hd, hp⟩ := LLFPB4_boundaryDecode_complete n c hc hf hb
      exact ⟨(p, σ, c.selected), hp, LLFPB4_threshold_recover n c hc hf hb p σ hd⟩
    · rintro ⟨⟨p, σ, I⟩, hp, rfl⟩
      obtain ⟨h1, h2, h3, _, _⟩ := LLFPB4_threshold_construct n I p σ hp
      refine ⟨h1, h2, ?_⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : LLFPB4_rootsAt (LLFPB4_thresholdRaw I p σ) 0 = ∅ := by
        unfold LLFPB4_rootsAt; rw [hne]; rfl
      rw [h3] at this
      exact Finset.singleton_ne_empty _ this
  have hinj : Set.InjOn
      (fun x : Fin n × Equiv.Perm (Fin n) × Finset (Fin n) =>
        LLFPB4_thresholdRaw x.2.2 x.1 x.2.1)
      ↑(Finset.univ.filter
        (fun x : Fin n × Equiv.Perm (Fin n) × Finset (Fin n) => x.1 ∈ x.2.2)) := by
    rintro ⟨p, σ, I⟩ hx ⟨p', σ', I'⟩ hx' heq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hx hx'
    have h1 := LLFPB4_boundaryDecode_construct n I p σ hx
    have h2 := LLFPB4_boundaryDecode_construct n I' p' σ' hx'
    simp only at heq
    rw [heq] at h1
    rw [h1] at h2
    have h3 := Option.some.inj h2
    have hsel : I = I' := congrArg LLFPB4_ARaw.selected heq
    obtain ⟨hp, hσ⟩ := Prod.mk.inj h3
    rw [hp, hσ, hsel]
  rw [himg, Finset.sum_image hinj, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  have hH : ∀ p : Fin n,
      ∑ y : Equiv.Perm (Fin n) × Finset (Fin n),
        (if p ∈ y.2 then (if LLFPB4_key (LLFPB4_thresholdRaw y.2 p y.1) = ω then
          LLFPB4_weight h z K (LLFPB4_thresholdRaw y.2 p y.1) else 0) else 0) =
      ∑ σ : Equiv.Perm (Fin n), LLFPB4_aux_P07_bterm h z K ω (σ p) σ := by
    intro p
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun σ _ => LLFPB4_aux_P07_thr_inner n h z K ω p σ)
  rw [Finset.sum_congr rfl (fun p _ => hH p)]
  have := Equiv.sum_comp (LLFPB4_boundaryIndexEquiv n)
    (fun d : Fin n × Equiv.Perm (Fin n) => LLFPB4_aux_P07_bterm h z K ω d.1 d.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at this
  exact this

theorem LLFPB4_free_coefficients (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) :
    ∑ c : LLFPB4_ACfg n,
      (if LLFPB4_Free c.val ∧ LLFPB4_key c.val = ω
       then LLFPB4_weight h z K c.val else 0) =
    LLFPB4_endpointRHS h z K ω
  := by
  rw [LLFPB4_aux_P07_free_split, LLFPB4_aux_P07_main_sum, LLFPB4_aux_P07_thr_sum]
  rfl



/- B4-0014-65: The complete A endpoint sum equals the cleared off-shell expression -/
-- NEW (proposed)
theorem LLFPB4_endpoint_coefficients (n : ℕ) (h z : ℂ) (K : Fin n → ℂ)
    (ω : Fin (n+1) → Fin (n+1) → ℤ) :
    ∑ c : LLFPB4_ACfg n,
      (if LLFPB4_key c.val = ω then LLFPB4_weight h z K c.val else 0) =
    LLFPB4_endpointRHS h z K ω
  := by
  have h1 : ∑ c : LLFPB4_ACfg n,
      (if LLFPB4_key c.val = ω then LLFPB4_weight h z K c.val else 0) =
      ∑ c : LLFPB4_ACfg n,
        (if LLFPB4_Free c.val ∧ LLFPB4_key c.val = ω
         then LLFPB4_weight h z K c.val else 0) +
      ∑ c : LLFPB4_ACfg n,
        (if ¬ LLFPB4_Free c.val ∧ LLFPB4_key c.val = ω
         then LLFPB4_weight h z K c.val else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hf : LLFPB4_Free c.val <;> by_cases hk : LLFPB4_key c.val = ω <;> simp [hf, hk]
  rw [h1, LLFPB4_colliding_sum_zero, add_zero]
  exact LLFPB4_free_coefficients n h z K ω




/- B4-0014-68: Sign of the explicit reversal permutation -/
-- NEW (name proposed); reverses INPUT POSITIONS without relabelling K.
-- CORRECTION (reviewer 41-80, correction 3, piece 68): Pro's custom `LLFPB4_revPerm` is replaced by Mathlib's
-- `Fin.revPerm` (Mathlib/Data/Fin/Rev.lean in the pinned Mathlib d13f23b7: `Fin.rev` as an `Equiv.Perm`,
-- `@[simps! apply]`). The sign formula `(-1)^(n(n-1)/2)` is unchanged (reviewer verified it).
theorem LLFPB4_revPerm_sign (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) =
      (-1 : ℤ) ^ (n * (n - 1) / 2)
  := by
  have h1 : ∀ j : Fin n, ∏ i ∈ Finset.Iio j,
      (if (Fin.revPerm : Equiv.Perm (Fin n)) i < Fin.revPerm j then (1 : ℤˣ) else -1) =
        (-1) ^ (j : ℕ) := by
    intro j
    rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤˣ)) ?_]
    · simp
    · intro i hi
      have hij : i < j := Finset.mem_Iio.mp hi
      rw [if_neg]
      simp only [Fin.revPerm_apply, not_lt]
      exact Fin.rev_le_rev.mpr hij.le
  have h2 : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1) ^ (n * (n - 1) / 2) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_congr rfl (fun j _ => h1 j),
      Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]
  rw [h2]
  simp



/- B4-0014-69: Reflection of the polynomial wavefunction with its exact sign -/
/-- Auxiliary (piece 69): reindexing the pair product under input reversal. -/
theorem LLFPB4_aux_P07_pair_reflect {n : ℕ} (F : Fin n → Fin n → ℂ) :
    ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b), F (Fin.rev b) (Fin.rev a) =
      ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b), F a b := by
  simp only [Finset.prod_filter]
  rw [Finset.prod_comm]
  rw [← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin n))
    (fun a => ∏ b : Fin n, if a < b then F a b else 1)]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  rw [← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin n))
    (fun a => if (Fin.revPerm : Equiv.Perm (Fin n)) b < a then F (Fin.revPerm b) a else 1)]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev]

theorem LLFPB4_aux_P07_amp_reflect {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    LLFPB4_amp h (fun a => -K a) (σ * (Fin.revPerm : Equiv.Perm (Fin n))) =
      ((-1 : ℂ) ^ (n * (n - 1) / 2)) * LLFPB4_amp h K σ := by
  have hs : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤˣ) : ℤ) : ℂ) =
      (-1 : ℂ) ^ (n * (n - 1) / 2) := by
    rw [LLFPB4_revPerm_sign]; push_cast; rfl
  have hP : ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
      (-K ((σ * (Fin.revPerm : Equiv.Perm (Fin n))) b) -
        -K ((σ * (Fin.revPerm : Equiv.Perm (Fin n))) a) - h) =
      ∏ a : Fin n, ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
        (K (σ b) - K (σ a) - h) := by
    rw [← LLFPB4_aux_P07_pair_reflect (fun x y => K (σ y) - K (σ x) - h)]
    refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun b _ => ?_))
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    ring
  unfold LLFPB4_amp
  rw [hP, Equiv.Perm.sign_mul]
  push_cast
  rw [hs]
  ring

theorem LLFPB4_aux_P07_chi_reflect {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (x : Fin n → ℝ) :
    LLFPB4_chi h K (fun i => -x i.rev) =
      ((-1 : ℂ) ^ (n * (n - 1) / 2)) * LLFPB4_chi h (fun a => -K a) x := by
  have hss : ((-1 : ℂ) ^ (n * (n - 1) / 2)) * ((-1 : ℂ) ^ (n * (n - 1) / 2)) = 1 := by
    rw [← mul_pow]; simp
  unfold LLFPB4_chi
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n))) _ _ (fun σ => ?_)
  have hamp := LLFPB4_aux_P07_amp_reflect h K σ
  have hphase : ∑ a : Fin n, K (σ a) * (((-x a.rev : ℝ)) : ℂ) =
      ∑ a : Fin n, (-K) ((Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n)) σ) a) * (x a : ℂ) := by
    rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Fin.revPerm_apply, Fin.rev_rev, Equiv.coe_mulRight, Equiv.Perm.mul_apply, Pi.neg_apply]
    push_cast
    ring
  rw [hphase]
  simp only [Equiv.coe_mulRight] at hamp ⊢
  rw [hamp]
  linear_combination (-(LLFPB4_amp h K σ * Complex.exp (Complex.I * ∑ a : Fin n,
    (-K) ((σ * (Fin.revPerm : Equiv.Perm (Fin n))) a) * (x a : ℂ)))) * hss

theorem LLFPB4_aux_P07_sort_reflect {n : ℕ} (x : Fin n → ℝ) :
    LLFPB4_sort (fun i => -x i.rev) = fun i => -(LLFPB4_sort x) i.rev := by
  set g : Fin n → ℝ := fun i => -x i.rev with hg
  set π : Equiv.Perm (Fin n) :=
    (Fin.revPerm : Equiv.Perm (Fin n)).trans ((Tuple.sort x).trans Fin.revPerm) with hπ
  have hgπ : g ∘ π = fun i => -(LLFPB4_sort x) i.rev := by
    funext i
    simp [hg, hπ, LLFPB4_sort]
  have hmono : Monotone (g ∘ π) := by
    rw [hgπ]
    intro i j hij
    have := Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)
    simp only [Function.comp_apply, LLFPB4_sort] at this ⊢
    linarith
  have := (Tuple.comp_sort_eq_comp_iff_monotone (f := g) (σ := π)).2 hmono
  rw [← hgπ, this]
  rfl

theorem LLFPB4_wave_reflection {n : ℕ} (h : ℂ) (K : Fin n → ℂ)
    (x : Fin n → ℝ) :
    LLFPB4_wave h K (fun i => -x i.rev) =
      ((-1 : ℂ) ^ (n * (n - 1) / 2)) *
        LLFPB4_wave h (fun a => -K a) x
  := by
  unfold LLFPB4_wave
  rw [LLFPB4_aux_P07_sort_reflect]
  exact LLFPB4_aux_P07_chi_reflect h K (LLFPB4_sort x)



/- B4-0014-70: Reflection bijection of selections, boxes and endpoint bits -/
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): Cfg Side.D n, GapOK .D.
-- NEW (names proposed). Reuse ARaw's selected/gap/upper/label fields.
def LLFPB4_DValid {n : ℕ} (c : LLFPB4_ARaw n) : Prop :=
  (∀ i ∈ c.selected, i.val + 1 ≤ (c.gap i).val ∧
    ∀ j ∈ c.selected, i < j → (c.gap i).val ≤ j.val) ∧
  ∀ i, i ∉ c.selected → c.gap i = 0 ∧ c.upper i = false

def LLFPB4_DCfg (n : ℕ) := {c : LLFPB4_ARaw n // LLFPB4_DValid c}

def LLFPB4_reflectRaw {n : ℕ} (c : LLFPB4_ARaw n) : LLFPB4_ARaw n where
  selected := c.selected.image (fun i => i.rev)
  gap i := if i.rev ∈ c.selected then (c.gap i.rev).rev else 0
  upper i := if i.rev ∈ c.selected then !(c.upper i.rev) else false
  label := (Fin.revPerm : Equiv.Perm (Fin n)).trans c.label

/-- Auxiliary (piece 70). -/
theorem LLFPB4_aux_P07_mem_reflect {n : ℕ} (I : Finset (Fin n)) (i : Fin n) :
    i ∈ I.image (fun k : Fin n => k.rev) ↔ i.rev ∈ I := by
  constructor
  · rintro hi
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    simpa using ha
  · intro hi
    exact Finset.mem_image.mpr ⟨i.rev, hi, by simp⟩

theorem LLFPB4_aux_P07_reflect_AD {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_AValid c) :
    LLFPB4_DValid (LLFPB4_reflectRaw c) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i.rev ∈ c.selected := (LLFPB4_aux_P07_mem_reflect _ _).mp hi
    have hg : (LLFPB4_reflectRaw c).gap i = (c.gap i.rev).rev := by
      simp [LLFPB4_reflectRaw, hi']
    have hA := (hc.1 i.rev hi')
    have h1 := LLFPB4_predNode_le n c.selected i.rev
    refine ⟨?_, ?_⟩
    · rw [hg]
      have h3 := hA.2
      simp only [Fin.val_rev] at h3 ⊢
      have := i.isLt
      omega
    · intro j hj hij
      have hj' : j.rev ∈ c.selected := (LLFPB4_aux_P07_mem_reflect _ _).mp hj
      rw [hg]
      have hlt : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have h2 : j.rev.val + 1 ≤ LLFPB4_predNode c.selected i.rev := by
        unfold LLFPB4_predNode
        exact Finset.le_sup (f := fun k : Fin n => k.val + 1)
          (Finset.mem_filter.mpr ⟨hj', hlt⟩)
      simp only [Fin.val_rev] at h2 ⊢
      have := hA.1
      omega
  · intro i hi
    have hi' : i.rev ∉ c.selected := fun h => hi ((LLFPB4_aux_P07_mem_reflect _ _).mpr h)
    simp [LLFPB4_reflectRaw, hi']

theorem LLFPB4_aux_P07_reflect_DA {n : ℕ} (c : LLFPB4_ARaw n) (hc : LLFPB4_DValid c) :
    LLFPB4_AValid (LLFPB4_reflectRaw c) := by
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i.rev ∈ c.selected := (LLFPB4_aux_P07_mem_reflect _ _).mp hi
    have hg : (LLFPB4_reflectRaw c).gap i = (c.gap i.rev).rev := by
      simp [LLFPB4_reflectRaw, hi']
    have hD := (hc.1 i.rev hi')
    refine ⟨?_, ?_⟩
    · rw [hg]
      show LLFPB4_predNode (c.selected.image (fun k : Fin n => k.rev)) i ≤ _
      unfold LLFPB4_predNode
      refine Finset.sup_le (fun j hj => ?_)
      obtain ⟨hjI, hji⟩ := Finset.mem_filter.mp hj
      have hj' : j.rev ∈ c.selected := (LLFPB4_aux_P07_mem_reflect _ _).mp hjI
      have hlt : i.rev < j.rev := Fin.rev_lt_rev.mpr hji
      have := hD.2 j.rev hj' hlt
      simp only [Fin.val_rev] at this ⊢
      have := j.isLt
      omega
    · rw [hg]
      have h1 := hD.1
      simp only [Fin.val_rev] at h1 ⊢
      have := i.isLt
      omega
  · intro i hi
    have hi' : i.rev ∉ c.selected := fun h => hi ((LLFPB4_aux_P07_mem_reflect _ _).mpr h)
    simp [LLFPB4_reflectRaw, hi']

theorem LLFPB4_aux_P07_reflect_invol {n : ℕ} (c : LLFPB4_ARaw n)
    (hc : ∀ i, i ∉ c.selected → c.gap i = 0 ∧ c.upper i = false) :
    LLFPB4_reflectRaw (LLFPB4_reflectRaw c) = c := by
  have hs : (LLFPB4_reflectRaw (LLFPB4_reflectRaw c)).selected = c.selected := by
    ext i
    rw [show (LLFPB4_reflectRaw (LLFPB4_reflectRaw c)).selected =
      (c.selected.image (fun k : Fin n => k.rev)).image (fun k : Fin n => k.rev) from rfl]
    rw [LLFPB4_aux_P07_mem_reflect, LLFPB4_aux_P07_mem_reflect]
    simp
  have hsel : ∀ i, i ∈ (LLFPB4_reflectRaw c).selected ↔ i.rev ∈ c.selected :=
    fun i => LLFPB4_aux_P07_mem_reflect _ _
  obtain ⟨sel, gp, up, lab⟩ := c
  simp only [LLFPB4_reflectRaw, LLFPB4_ARaw.mk.injEq] at hc ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    rw [LLFPB4_aux_P07_mem_reflect, LLFPB4_aux_P07_mem_reflect]
    simp
  · funext i
    by_cases hi : i ∈ sel
    · have h1 : i.rev ∈ sel.image (fun k : Fin n => k.rev) := (LLFPB4_aux_P07_mem_reflect _ _).mpr (by simpa using hi)
      simp [hi, h1]
    · have h1 : ¬ i.rev ∈ sel.image (fun k : Fin n => k.rev) := fun h => hi (by simpa using (LLFPB4_aux_P07_mem_reflect _ _).mp h)
      simp [h1, (hc i hi).1]
  · funext i
    by_cases hi : i ∈ sel
    · have h1 : i.rev ∈ sel.image (fun k : Fin n => k.rev) := (LLFPB4_aux_P07_mem_reflect _ _).mpr (by simpa using hi)
      simp [hi, h1]
    · have h1 : ¬ i.rev ∈ sel.image (fun k : Fin n => k.rev) := fun h => hi (by simpa using (LLFPB4_aux_P07_mem_reflect _ _).mp h)
      simp [h1, (hc i hi).2]
  · ext i
    simp

theorem LLFPB4_reflectRaw_properties {n : ℕ} (c : LLFPB4_ARaw n) :
    (LLFPB4_AValid c → LLFPB4_DValid (LLFPB4_reflectRaw c)) ∧
    (LLFPB4_DValid c → LLFPB4_AValid (LLFPB4_reflectRaw c)) ∧
    ((LLFPB4_AValid c ∨ LLFPB4_DValid c) →
      LLFPB4_reflectRaw (LLFPB4_reflectRaw c) = c)

-- NEW (name proposed); the inverse uses the identical raw map.
  := by
  refine ⟨LLFPB4_aux_P07_reflect_AD c, LLFPB4_aux_P07_reflect_DA c, ?_⟩
  rintro (hc | hc)
  · exact LLFPB4_aux_P07_reflect_invol c hc.2
  · exact LLFPB4_aux_P07_reflect_invol c hc.2


noncomputable def LLFPB4_endpointReflection (n : ℕ) :
    LLFPB4_ACfg n ≃ LLFPB4_DCfg n where
  toFun c := ⟨LLFPB4_reflectRaw c.val,
    (LLFPB4_reflectRaw_properties c.val).1 c.property⟩
  invFun c := ⟨LLFPB4_reflectRaw c.val,
    (LLFPB4_reflectRaw_properties c.val).2.1 c.property⟩
  left_inv := by
    intro c
    apply Subtype.ext
    exact (LLFPB4_reflectRaw_properties c.val).2.2 (Or.inl c.property)
  right_inv := by
    intro c
    apply Subtype.ext
    exact (LLFPB4_reflectRaw_properties c.val).2.2 (Or.inr c.property)


/- B4-0014-71: Reflection of one successive integral with positive Jacobian -/
/-- Auxiliary (piece 71): the reflected box integral without the (unused) box and continuity hypotheses. -/
theorem LLFPB4_aux_P07_reflected_box_integral
    {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (lo hi : ι → ℝ) (F : (ι → ℝ) → ℂ) :
    (∫ y : ι → ℝ, F y
      ∂(MeasureTheory.Measure.pi fun i : ι =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (lo i) (hi i)))) =
    ∫ v : κ → ℝ, F (fun i => -v (e i))
      ∂(MeasureTheory.Measure.pi fun j : κ =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (-hi (e.symm j)) (-lo (e.symm j)))) := by
  let Φ : (κ → ℝ) ≃ᵐ (ι → ℝ) :=
    (MeasurableEquiv.piCongrRight (fun _ : κ => MeasurableEquiv.neg ℝ)).trans
      (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm)
  have hneg : ∀ j : κ, MeasurePreserving (fun t : ℝ => -t)
      ((volume : Measure ℝ).restrict (Set.Icc (-hi (e.symm j)) (-lo (e.symm j))))
      ((volume : Measure ℝ).restrict (Set.Icc (lo (e.symm j)) (hi (e.symm j)))) := by
    intro j
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (Set.Icc (lo (e.symm j)) (hi (e.symm j)))
    have h0 : (fun t : ℝ => -t) ⁻¹' Set.Icc (lo (e.symm j)) (hi (e.symm j)) =
        Set.Icc (-hi (e.symm j)) (-lo (e.symm j)) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simpa only [h0] using h1
  have h2 : MeasurePreserving (fun (v : κ → ℝ) (j : κ) => -v j)
      (Measure.pi fun j : κ => (volume : Measure ℝ).restrict
        (Set.Icc (-hi (e.symm j)) (-lo (e.symm j))))
      (Measure.pi fun j : κ => (volume : Measure ℝ).restrict
        (Set.Icc (lo (e.symm j)) (hi (e.symm j)))) :=
    measurePreserving_pi _ _ hneg
  have h3 := measurePreserving_piCongrLeft
    (fun i : ι => (volume : Measure ℝ).restrict (Set.Icc (lo i) (hi i))) e.symm
  have hΦ : MeasurePreserving Φ
      (Measure.pi fun j : κ => (volume : Measure ℝ).restrict
        (Set.Icc (-hi (e.symm j)) (-lo (e.symm j))))
      (Measure.pi fun i : ι => (volume : Measure ℝ).restrict (Set.Icc (lo i) (hi i))) :=
    h3.comp h2
  have hΦapp : ∀ (v : κ → ℝ), Φ v = fun i => -v (e i) := by
    intro v
    funext i
    have := MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ : ι => ℝ) (fun j => -v j) (e i)
    have key : (MeasurableEquiv.piCongrRight (fun _ : κ => MeasurableEquiv.neg ℝ)) v =
        fun j => -v j := rfl
    show (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm
      ((MeasurableEquiv.piCongrRight (fun _ : κ => MeasurableEquiv.neg ℝ)) v)) i = _
    rw [key]
    rw [Equiv.symm_apply_apply] at this
    exact this
  rw [← hΦ.integral_comp' (f := Φ)]
  simp only [hΦapp]

theorem LLFPB4_reflected_box_integral
    {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (lo hi : ι → ℝ) (F : (ι → ℝ) → ℂ)
    (hbox : ∀ i, lo i ≤ hi i) (hF : Continuous F) :
    (∫ y : ι → ℝ, F y
      ∂(MeasureTheory.Measure.pi fun i : ι =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (lo i) (hi i)))) =
    ∫ v : κ → ℝ, F (fun i => -v (e i))
      ∂(MeasureTheory.Measure.pi fun j : κ =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (-hi (e.symm j)) (-lo (e.symm j))))
  := LLFPB4_aux_P07_reflected_box_integral e lo hi F



/- B4-0014-72: Our D kernel is the reflected A kernel with the full gauge -/
-- NEW (names proposed); explicit subset and selected-index bijections.
noncomputable def LLFPB4_selectionReflection (n : ℕ) :
    Finset (Fin n) ≃ Finset (Fin n) where
  toFun I := I.image (fun i => i.rev)
  invFun I := I.image (fun i => i.rev)
  left_inv := by
    intro I
    ext i
    simp
  right_inv := by
    intro I
    ext i
    simp

noncomputable def LLFPB4_selectedReflection {n : ℕ}
    (I : Finset (Fin n)) :
    {i : Fin n // i ∈ I} ≃
      {j : Fin n // j ∈ LLFPB4_selectionReflection n I} where
  toFun i := ⟨i.val.rev, by simp [LLFPB4_selectionReflection, i.property]⟩
  invFun j := ⟨j.val.rev, by
    obtain ⟨a, ha, haj⟩ := Finset.mem_image.mp j.property
    rw [← haj, Fin.rev_rev]
    exact ha⟩
  left_inv := by
    intro i
    apply Subtype.ext
    simp
  right_inv := by
    intro j
    apply Subtype.ext
    simp

/-- Auxiliary (piece 72): coordinate reflection, integral reflection, termwise identity. -/
theorem LLFPB4_aux_P07_coord_reflect {n : ℕ} (L : ℝ) (x : Fin n → ℝ) (I : Finset (Fin n))
    (i : Fin n) :
    -LLFPB4_coordinate L (fun k => -x k.rev)
        (LLFPB4_predNode (I.image (fun k : Fin n => k.rev)) i.rev) =
      LLFPB4_coordinate L x (LLFPB4_nextNode I i) := by
  unfold LLFPB4_nextNode
  by_cases hne : (I.filter (fun j => i < j)).Nonempty
  · rw [dif_pos hne]
    have hmI : (I.filter (fun j => i < j)).min' hne ∈ I.filter (fun j => i < j) :=
      Finset.min'_mem _ hne
    obtain ⟨hmI', him⟩ := Finset.mem_filter.mp hmI
    generalize hm : (I.filter (fun j => i < j)).min' hne = m at hmI' him
    have hmmin : ∀ j ∈ I, i < j → m ≤ j := by
      intro j hj hij
      rw [← hm]
      exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj, hij⟩)
    have hmn : m.val < n := m.isLt
    have hpred : LLFPB4_predNode (I.image (fun k : Fin n => k.rev)) i.rev = n - m.val := by
      unfold LLFPB4_predNode
      apply le_antisymm
      · refine Finset.sup_le (fun j hj => ?_)
        obtain ⟨hjI, hji⟩ := Finset.mem_filter.mp hj
        have hj' : j.rev ∈ I := (LLFPB4_aux_P07_mem_reflect _ _).mp hjI
        have hij : i < j.rev := by
          have := Fin.rev_lt_rev.mpr hji
          simpa using this
        have h1 := hmmin _ hj' hij
        have h2 : j.rev.val + j.val + 1 = n := by
          simp only [Fin.val_rev]; have := j.isLt; omega
        have h3 : m.val ≤ j.rev.val := h1
        omega
      · have hmem : m.rev ∈ (I.image (fun k : Fin n => k.rev)).filter (fun j => j < i.rev) :=
          Finset.mem_filter.mpr ⟨(LLFPB4_aux_P07_mem_reflect _ _).mpr (by simpa using hmI'),
            Fin.rev_lt_rev.mpr him⟩
        have := Finset.le_sup (f := fun j : Fin n => j.val + 1) hmem
        simp only [Fin.val_rev] at this ⊢
        omega
    have e1 : LLFPB4_coordinate L x (m.val + 1) = x m := by
      unfold LLFPB4_coordinate
      rw [if_neg (by omega)]
      exact LLFPB4_aux_nodeX_succ n (-L/2) x m
    have e2 : LLFPB4_coordinate L (fun k => -x k.rev) (n - m.val) = -x m := by
      unfold LLFPB4_coordinate
      rw [if_neg (by omega)]
      have h0 : n - m.val - 1 < n := by omega
      have h5 := LLFPB4_aux_nodeX_succ n (-L/2) (fun k : Fin n => -x k.rev) ⟨n - m.val - 1, h0⟩
      calc LLFPB4_nodeX (-L/2) (fun k : Fin n => -x k.rev) (n - m.val)
          = LLFPB4_nodeX (-L/2) (fun k : Fin n => -x k.rev) ((⟨n - m.val - 1, h0⟩ : Fin n).val + 1) := by
            congr 1; simp only []; omega
        _ = -x (Fin.rev ⟨n - m.val - 1, h0⟩) := h5
        _ = -x m := by
            congr 2
            apply Fin.ext
            simp only [Fin.val_rev]
            omega
    rw [hpred, e2, e1]
    ring
  · rw [dif_neg hne]
    have hempty : (I.image (fun k : Fin n => k.rev)).filter (fun j => j < i.rev) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjI, hji⟩ := Finset.mem_filter.mp hj
      have hj' : j.rev ∈ I := (LLFPB4_aux_P07_mem_reflect _ _).mp hjI
      have hij : i < j.rev := by
        have := Fin.rev_lt_rev.mpr hji
        simpa using this
      exact hne ⟨j.rev, Finset.mem_filter.mpr ⟨hj', hij⟩⟩
    have hpred : LLFPB4_predNode (I.image (fun k : Fin n => k.rev)) i.rev = 0 := by
      unfold LLFPB4_predNode
      rw [hempty, Finset.sup_empty]
      exact bot_eq_zero
    rw [hpred]
    unfold LLFPB4_coordinate LLFPB4_nodeX
    simp
    ring

theorem LLFPB4_aux_P07_Dint {n : ℕ} (L : ℝ) (z : ℂ) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ)
    (I : Finset (Fin n)) :
    (∫ y : {i : Fin n // i ∈ I} → ℝ,
      Complex.exp (Complex.I*z*∑ i : {i : Fin n // i ∈ I}, ((x i.val-y i : ℝ) : ℂ)) *
        φ (LLFPB4_replaceSelected I x y)
      ∂(MeasureTheory.Measure.pi fun i : {i : Fin n // i ∈ I} =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (x i.val) (LLFPB4_coordinate L x (LLFPB4_nextNode I i.val))))) =
    ∫ y : {i : Fin n // i ∈ LLFPB4_selectionReflection n I} → ℝ,
      Complex.exp (Complex.I*(-z)*∑ i : {i : Fin n // i ∈ LLFPB4_selectionReflection n I},
        (((fun k : Fin n => -x k.rev) i.val-y i : ℝ) : ℂ)) *
        φ (fun k => -(LLFPB4_replaceSelected (LLFPB4_selectionReflection n I)
          (fun k : Fin n => -x k.rev) y) k.rev)
      ∂(MeasureTheory.Measure.pi fun i : {i : Fin n // i ∈ LLFPB4_selectionReflection n I} =>
        (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
          (Set.Icc (LLFPB4_coordinate L (fun k : Fin n => -x k.rev)
            (LLFPB4_predNode (LLFPB4_selectionReflection n I) i.val))
            ((fun k : Fin n => -x k.rev) i.val))) := by
  set e : {j : Fin n // j ∈ LLFPB4_selectionReflection n I} ≃ {i : Fin n // i ∈ I} :=
    (LLFPB4_selectedReflection I).symm with he
  have key := LLFPB4_aux_P07_reflected_box_integral e
    (fun j : {i : Fin n // i ∈ LLFPB4_selectionReflection n I} =>
      LLFPB4_coordinate L (fun k : Fin n => -x k.rev)
        (LLFPB4_predNode (LLFPB4_selectionReflection n I) j.val))
    (fun j : {i : Fin n // i ∈ LLFPB4_selectionReflection n I} => (fun k : Fin n => -x k.rev) j.val)
    (fun y => Complex.exp (Complex.I*(-z)*∑ i : {i : Fin n // i ∈ LLFPB4_selectionReflection n I},
        (((fun k : Fin n => -x k.rev) i.val-y i : ℝ) : ℂ)) *
        φ (fun k => -(LLFPB4_replaceSelected (LLFPB4_selectionReflection n I)
          (fun k : Fin n => -x k.rev) y) k.rev))
  refine Eq.trans ?_ key.symm
  have hev : ∀ j : {i : Fin n // i ∈ LLFPB4_selectionReflection n I}, (e j).val = j.val.rev :=
    fun _ => rfl
  have hesv : ∀ i : {i : Fin n // i ∈ I}, (e.symm i).val = i.val.rev := fun _ => rfl
  congr 1
  · congr 1
    funext i
    have hx : -((fun k : Fin n => -x k.rev) (e.symm i).val) = x i.val := by
      simp only [hesv, Fin.rev_rev, neg_neg]
    have hl : -LLFPB4_coordinate L (fun k : Fin n => -x k.rev)
        (LLFPB4_predNode (LLFPB4_selectionReflection n I) (e.symm i).val) =
        LLFPB4_coordinate L x (LLFPB4_nextNode I i.val) := by
      rw [hesv]
      exact LLFPB4_aux_P07_coord_reflect L x I i.val
    show _ = (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict
      (Set.Icc (-((fun k : Fin n => -x k.rev) (e.symm i).val)) (-LLFPB4_coordinate L
        (fun k : Fin n => -x k.rev)
        (LLFPB4_predNode (LLFPB4_selectionReflection n I) (e.symm i).val)))
    rw [hx, hl]
  · funext v
    have hsum : ∑ j : {k : Fin n // k ∈ LLFPB4_selectionReflection n I},
        ((((fun k : Fin n => -x k.rev) j.val - (-v (e j)) : ℝ)) : ℂ) =
        ∑ i : {i : Fin n // i ∈ I}, -(((x i.val - v i : ℝ)) : ℂ) := by
      rw [← Equiv.sum_comp e (fun i : {i : Fin n // i ∈ I} => -(((x i.val - v i : ℝ)) : ℂ))]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hev]
      push_cast
      ring
    have hφ : (fun k : Fin n => -(LLFPB4_replaceSelected (LLFPB4_selectionReflection n I)
          (fun k : Fin n => -x k.rev) (fun j => -v (e j))) k.rev) =
        LLFPB4_replaceSelected I x v := by
      funext k
      by_cases hk : k ∈ I
      · have hk' : k.rev ∈ LLFPB4_selectionReflection n I := by
          show k.rev ∈ I.image (fun k : Fin n => k.rev)
          rw [LLFPB4_aux_P07_mem_reflect]; simpa using hk
        have hev' : e ⟨k.rev, hk'⟩ = ⟨k, hk⟩ := by
          apply Subtype.ext
          rw [hev]; simp
        simp only [LLFPB4_replaceSelected, hk, hk', dif_pos, hev']
        ring
      · have hk' : k.rev ∉ LLFPB4_selectionReflection n I := by
          show k.rev ∉ I.image (fun k : Fin n => k.rev)
          rw [LLFPB4_aux_P07_mem_reflect]; simpa using hk
        simp only [LLFPB4_replaceSelected, hk, hk', dif_neg, not_false_eq_true, Fin.rev_rev, neg_neg]
    show Complex.exp (Complex.I*z*∑ i : {i : Fin n // i ∈ I}, ((x i.val-v i : ℝ) : ℂ)) *
        φ (LLFPB4_replaceSelected I x v) =
      Complex.exp (Complex.I*(-z)*∑ i : {i : Fin n // i ∈ LLFPB4_selectionReflection n I},
        (((fun k : Fin n => -x k.rev) i.val - (-v (e i)) : ℝ) : ℂ)) *
        φ (fun k => -(LLFPB4_replaceSelected (LLFPB4_selectionReflection n I)
          (fun k : Fin n => -x k.rev) (fun j => -v (e j))) k.rev)
    rw [hφ, hsum, Finset.sum_neg_distrib]
    congr 2
    ring

theorem LLFPB4_aux_P07_Dterm {n : ℕ} (L ε : ℝ) (z : ℂ) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ)
    (I : Finset (Fin n)) :
    LLFPB4_DSelectionTerm L ε z φ x I =
      LLFPB4_ASelectionTerm L ε (-z) (fun y => φ (fun i => -y i.rev))
        (fun i => -x i.rev) (LLFPB4_selectionReflection n I) := by
  have hcard : (LLFPB4_selectionReflection n I).card = I.card :=
    Finset.card_image_of_injective _ Fin.rev_injective
  unfold LLFPB4_DSelectionTerm LLFPB4_ASelectionTerm
  rw [hcard, LLFPB4_aux_P07_Dint L z φ x I]
  have hexp : Complex.exp (-Complex.I * -z * (L : ℂ) / 2) = Complex.exp (Complex.I * z * (L : ℂ) / 2) := by
    congr 1; ring
  rw [hexp]

theorem LLFPB4_DKernel_reflected_AKernel {n : ℕ} (L ε : ℝ)
    (hL : 0 < L) (z : ℂ) (φ : (Fin n → ℝ) → ℂ)
    (hφ : Continuous φ)
    (hφsym : ∀ (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ),
      φ (fun i => y (σ i)) = φ y)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    LLFPB4_DKernel L ε z φ x =
      LLFPB4_AKernel L ε (-z)
        (fun y => φ (fun i => -y i.rev))
        (fun i => -x i.rev)
  := by
  unfold LLFPB4_DKernel LLFPB4_AKernel
  exact Fintype.sum_equiv (LLFPB4_selectionReflection n) _ _
    (fun I => LLFPB4_aux_P07_Dterm L ε z φ x I)

end LiebLiniger.FixedPeriod.Quantum
