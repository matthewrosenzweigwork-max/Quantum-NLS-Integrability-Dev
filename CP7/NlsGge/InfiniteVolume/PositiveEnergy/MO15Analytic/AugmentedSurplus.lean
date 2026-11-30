import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.Concavity

set_option autoImplicit false

/-!
# MO-15, block W3b: the augmented-surplus inequality (C07-augmented-surplus)


input norms": for a balanced tuple select a largest positive and a largest negative magnitude; adding
the remaining terms of each sign group successively with `(x+y)^ρ − x^ρ ≤ (2^ρ−1)y^ρ` shows that the
sum of all `ρ`-powers minus `2H^ρ` is at least `(2−2^ρ)` times the sum of the unselected `ρ`-powers.
Applied to the augmented tuple `(q, r_0, …, r_{n-1})` this gives two distinct field slots `a ≠ b` with
`2H^ρ − ∑_i |r_i|^ρ ≤ |q|^ρ − (2−2^ρ) ∑_{i≠a,b} |r_i|^ρ`.
-/

noncomputable section

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

open Finset

/-- One sign group, added successively to its largest member `m`. -/
theorem group_rpow_le {ι : Type*} {ρ m : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m)
    (x : ι → ℝ) (t : Finset ι) (hx : ∀ i ∈ t, 0 ≤ x i ∧ x i ≤ m) :
    (m + ∑ i ∈ t, x i) ^ ρ ≤ m ^ ρ + (2 ^ ρ - 1) * ∑ i ∈ t, x i ^ ρ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have ih' := ih (fun j hj => hx j (mem_insert_of_mem hj))
    obtain ⟨hxi0, hxim⟩ := hx i (mem_insert_self i t)
    have hsum0 : 0 ≤ ∑ j ∈ t, x j := sum_nonneg fun j hj => (hx j (mem_insert_of_mem hj)).1
    rw [sum_insert hi, sum_insert hi]
    have key := rpow_add_sub_le hρ0 hρ1 hxi0 (show x i ≤ m + ∑ j ∈ t, x j by linarith)
    have e : m + (x i + ∑ j ∈ t, x j) = (m + ∑ j ∈ t, x j) + x i := by ring
    rw [e]
    nlinarith

/-- `|t|^ρ = (t⁺)^ρ + (t⁻)^ρ`. -/
theorem abs_rpow_eq_pos_add_neg {ρ : ℝ} (hρ0 : 0 < ρ) (t : ℝ) :
    |t| ^ ρ = (max t 0) ^ ρ + (max (-t) 0) ^ ρ := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), Real.zero_rpow hρ0.ne', add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith), Real.zero_rpow hρ0.ne', zero_add]

/-- The balanced-tuple surplus over an arbitrary finite index type with at least two elements:
some `a ≠ b` satisfy `2H^ρ ≤ |t_a|^ρ + |t_b|^ρ + (2^ρ−1)(∑_i |t_i|^ρ − |t_a|^ρ − |t_b|^ρ)`,
where `2H = ∑_i |t_i|`. -/
theorem balanced_surplus {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (t : ι → ℝ) (hbal : ∑ i, t i = 0) (htwo : 1 < Fintype.card ι) :
    ∃ a b : ι, a ≠ b ∧
      2 * ((∑ i, |t i|) / 2) ^ ρ ≤ |t a| ^ ρ + |t b| ^ ρ +
        (2 ^ ρ - 1) * (∑ i, |t i| ^ ρ - |t a| ^ ρ - |t b| ^ ρ) := by
  have hne : (univ : Finset ι).Nonempty := by
    rw [univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
  set P : ι → ℝ := fun i => max (t i) 0 with hP
  set N : ι → ℝ := fun i => max (-t i) 0 with hN
  have hP0 : ∀ i, 0 ≤ P i := fun i => le_max_right _ _
  have hN0 : ∀ i, 0 ≤ N i := fun i => le_max_right _ _
  have hPN : ∀ i, P i - N i = t i := by
    intro i; simp only [hP, hN]
    rcases le_total 0 (t i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hPNa : ∀ i, P i + N i = |t i| := by
    intro i; simp only [hP, hN]
    rcases le_total 0 (t i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have hsumP : ∑ i, P i = (∑ i, |t i|) / 2 := by
    have h1 : ∑ i, P i - ∑ i, N i = 0 := by rw [← sum_sub_distrib]; simp_rw [hPN]; exact hbal
    have h2 : ∑ i, P i + ∑ i, N i = ∑ i, |t i| := by rw [← sum_add_distrib]; simp_rw [hPNa]
    linarith
  have hsumN : ∑ i, N i = (∑ i, |t i|) / 2 := by
    have h1 : ∑ i, P i - ∑ i, N i = 0 := by rw [← sum_sub_distrib]; simp_rw [hPN]; exact hbal
    linarith
  obtain ⟨a, -, ha⟩ := exists_max_image univ P hne
  obtain ⟨b, -, hb⟩ := exists_max_image univ N hne
  set c : ℝ := 2 ^ ρ - 1 with hc
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ 2 ^ ρ := Real.one_le_rpow (by norm_num) hρ0.le
    linarith
  have hc1 : c ≤ 1 := by
    have : (2 : ℝ) ^ ρ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1
    rw [Real.rpow_one] at this; linarith
  -- each sign group
  have gP : ((∑ i, |t i|) / 2) ^ ρ ≤ P a ^ ρ + c * ∑ i ∈ univ.erase a, P i ^ ρ := by
    rw [← hsumP, ← add_sum_erase _ _ (mem_univ a)]
    exact group_rpow_le hρ0 hρ1 (hP0 a) P _ (fun i _ => ⟨hP0 i, ha i (mem_univ i)⟩)
  have gN : ((∑ i, |t i|) / 2) ^ ρ ≤ N b ^ ρ + c * ∑ i ∈ univ.erase b, N i ^ ρ := by
    rw [← hsumN, ← add_sum_erase _ _ (mem_univ b)]
    exact group_rpow_le hρ0 hρ1 (hN0 b) N _ (fun i _ => ⟨hN0 i, hb i (mem_univ i)⟩)
  have habs : ∀ i, |t i| ^ ρ = P i ^ ρ + N i ^ ρ := fun i => abs_rpow_eq_pos_add_neg hρ0 (t i)
  have hPr0 : ∀ i, 0 ≤ P i ^ ρ := fun i => Real.rpow_nonneg (hP0 i) _
  have hNr0 : ∀ i, 0 ≤ N i ^ ρ := fun i => Real.rpow_nonneg (hN0 i) _
  have hsplit : ∑ i, |t i| ^ ρ = ∑ i, P i ^ ρ + ∑ i, N i ^ ρ := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => habs i
  have eP := add_sum_erase univ (fun i => P i ^ ρ) (mem_univ a)
  have eN := add_sum_erase univ (fun i => N i ^ ρ) (mem_univ b)
  by_cases hab : a = b
  · subst hab
    obtain ⟨b', hb'⟩ : ∃ b', b' ≠ a := by
      by_contra hcon
      push_neg at hcon
      have : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by rw [hcon x, hcon y]
      omega
    refine ⟨a, b', hb'.symm, ?_⟩
    have hb'abs : 0 ≤ |t b'| ^ ρ := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith [habs a, habs b']
  · refine ⟨a, b, hab, ?_⟩
    have eP2 := add_sum_erase (univ.erase a) (fun i => P i ^ ρ) (mem_erase.mpr ⟨Ne.symm hab, mem_univ b⟩)
    have eN2 := add_sum_erase (univ.erase b) (fun i => N i ^ ρ) (mem_erase.mpr ⟨hab, mem_univ a⟩)
    have hEq : (univ.erase a).erase b = (univ.erase b).erase a := by
      ext i; simp [and_comm]
    rw [hEq] at eP2
    set U : Finset ι := (univ.erase b).erase a
    have hU : ∑ i ∈ U, P i ^ ρ + ∑ i ∈ U, N i ^ ρ = ∑ i, |t i| ^ ρ - |t a| ^ ρ - |t b| ^ ρ := by
      rw [hsplit, habs a, habs b]; try simp only at eP eN eP2 eN2
      linarith
    have hUP : 0 ≤ ∑ i ∈ U, P i ^ ρ := sum_nonneg fun i _ => hPr0 i
    have hUN : 0 ≤ ∑ i ∈ U, N i ^ ρ := sum_nonneg fun i _ => hNr0 i
    try simp only at eP2 eN2
    rw [habs a, habs b]
    nlinarith [hPr0 a, hPr0 b, hNr0 a, hNr0 b]

/-- **Augmented surplus (C07-augmented-surplus).**  For a balanced augmented tuple
`q + ∑_i r_i = 0` with `n ≥ 2` field slots and `H = (|q| + ∑_i |r_i|)/2`, there are two distinct field
slots `a ≠ b` with `2H^ρ − ∑_i |r_i|^ρ ≤ |q|^ρ − (2 − 2^ρ) ∑_{i ≠ a, b} |r_i|^ρ`. -/
theorem augmented_surplus {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (q : ℝ)
    (r : Fin n → ℝ) (hmom : q + ∑ i, r i = 0) :
    ∃ a b : Fin n, a ≠ b ∧
      2 * ((|q| + ∑ i, |r i|) / 2) ^ ρ - ∑ i, |r i| ^ ρ ≤
        |q| ^ ρ - (2 - 2 ^ ρ) * ∑ i ∈ (univ.erase a).erase b, |r i| ^ ρ := by
  set t : Option (Fin n) → ℝ := fun o => o.elim q r with ht
  have hbal : ∑ o, t o = 0 := by rw [Fintype.sum_option]; exact hmom
  have hcard : 1 < Fintype.card (Option (Fin n)) := by simp; omega
  obtain ⟨a, b, hab, hS⟩ := balanced_surplus hρ0 hρ1 t hbal hcard
  have hsabs : ∑ o, |t o| = |q| + ∑ i, |r i| := by rw [Fintype.sum_option]; rfl
  have hsrho : ∑ o, |t o| ^ ρ = |q| ^ ρ + ∑ i, |r i| ^ ρ := by rw [Fintype.sum_option]; rfl
  rw [hsabs, hsrho] at hS
  set c : ℝ := 2 ^ ρ - 1 with hc
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ 2 ^ ρ := Real.one_le_rpow (by norm_num) hρ0.le
    linarith
  have hc1 : c ≤ 1 := by
    have : (2 : ℝ) ^ ρ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ1
    rw [Real.rpow_one] at this; linarith
  have hq0 : 0 ≤ |q| ^ ρ := Real.rpow_nonneg (abs_nonneg _) _
  have hr0 : ∀ i, 0 ≤ |r i| ^ ρ := fun i => Real.rpow_nonneg (abs_nonneg _) _
  -- the field-pair form, for two distinct field slots `a' ≠ b'`
  have pair : ∀ a' b' : Fin n, a' ≠ b' →
      ∑ i ∈ (univ.erase a').erase b', |r i| ^ ρ = ∑ i, |r i| ^ ρ - |r a'| ^ ρ - |r b'| ^ ρ := by
    intro a' b' hne
    have e1 := add_sum_erase univ (fun i => |r i| ^ ρ) (mem_univ a')
    have e2 := add_sum_erase (univ.erase a') (fun i => |r i| ^ ρ)
      (mem_erase.mpr ⟨Ne.symm hne, mem_univ b'⟩)
    try simp only at e1 e2
    linarith
  have other : ∀ b' : Fin n, ∃ c' : Fin n, c' ≠ b' := by
    intro b'
    by_cases h0 : b' = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
  set R : ℝ := ∑ i, |r i| ^ ρ
  rcases a with _ | a' <;> rcases b with _ | b'
  · exact absurd rfl hab
  · obtain ⟨c', hc'⟩ := other b'
    refine ⟨b', c', hc'.symm, ?_⟩
    rw [pair b' c' hc'.symm]
    simp only [ht, Option.elim] at hS
    nlinarith [hr0 c']
  · obtain ⟨c', hc'⟩ := other a'
    refine ⟨a', c', hc'.symm, ?_⟩
    rw [pair a' c' hc'.symm]
    simp only [ht, Option.elim] at hS
    nlinarith [hr0 c']
  · have hne : a' ≠ b' := fun h => hab (by rw [h])
    refine ⟨a', b', hne, ?_⟩
    rw [pair a' b' hne]
    simp only [ht, Option.elim] at hS
    nlinarith [hr0 a', hr0 b']

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
