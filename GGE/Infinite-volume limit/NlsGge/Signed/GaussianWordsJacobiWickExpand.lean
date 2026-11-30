import NlsGge.Signed.GaussianWordsJacobiWickWords
import NlsGge.Signed.GaussianWordsJacobiWickPaths

/-!
# Multilinear label expansion, non-return vanishing, and return paths (FP-17 (ii), J3 part)

* `bAction_expand`: if every slot function is a finite combination `∑ a, c t a * φ t a`
  of smooth functions, the application-order word action is the sum over ALL label
  assignments `λ : Fin (j+1) → α` of `∏ c t (λ t)` times the action with the single
  functions `φ t (λ t)`. Proved from a `MultilinearMap` (each slot occurs exactly once
  in a placement `v ∈ wordsJ m j`); all derivatives act on proved-smooth fields.
* `bAction_eq_zero_of_not_mem_paths`: a direction vector that is not a return path
  gives grade-zero output `0`, for arbitrary slot functions.
* `bAction_planeWave_eq`: on return paths and plane-wave slots the action is the
  certified `DerivativePlacement.multiplier` times the suffix plane wave.
-/

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate ContDiff

namespace NlsGge.Signed.Periodic
namespace JacobiWick

open NlsGge.Hierarchy.Positive
open DerivativePlacement

/-- Every grade is smooth. -/
def SmoothField (h : GradedField) : Prop := ∀ g, ContDiff ℝ ∞ (h g)

theorem smooth_seedField {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) : SmoothField (seedField f) := by
  intro g
  show ContDiff ℝ ∞ (fun x => if g = 0 then f x else 0)
  by_cases hg : g = 0
  · simpa [hg] using hf
  · simpa [hg] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)))

theorem smooth_bLetter {j : ℕ} (p : Fin j → Bool) {F : ℕ → ℝ → ℂ}
    (hF : ∀ s, ContDiff ℝ ∞ (F s)) (a : Option (Fin j)) {h : GradedField}
    (hh : SmoothField h) : SmoothField (bLetter p F a h) := by
  intro g
  cases a with
  | none => exact contDiff_const.mul (contDiff_deriv_of_contDiff (hh g))
  | some r =>
      simp only [bLetter]
      split_ifs
      · exact (hF _).mul (contDiff_lowerGrade hh g)
      · exact (hF _).mul (hh (g + 1))

theorem smooth_foldl {j : ℕ} (p : Fin j → Bool) {F : ℕ → ℝ → ℂ}
    (hF : ∀ s, ContDiff ℝ ∞ (F s)) (l : List (Option (Fin j))) {h : GradedField}
    (hh : SmoothField h) : SmoothField (l.foldl (fun h a => bLetter p F a h) h) := by
  induction l generalizing h with
  | nil => exact hh
  | cons a l ih => exact ih (smooth_bLetter p hF a hh)

theorem bLetter_lin {j : ℕ} (p : Fin j → Bool) (F : ℕ → ℝ → ℂ) (a : Option (Fin j))
    {h₁ h₂ : GradedField} (h1 : SmoothField h₁) (h2 : SmoothField h₂) (α β : ℂ) :
    bLetter p F a (α • h₁ + β • h₂) = α • bLetter p F a h₁ + β • bLetter p F a h₂ := by
  funext g x
  cases a with
  | none =>
      have he : (α • h₁ g + β • h₂ g : ℝ → ℂ) = fun y => α * h₁ g y + β * h₂ g y := by
        funext y
        simp
      have hd1 : DifferentiableAt ℝ (fun y => α * h₁ g y) x :=
        ((h1 g).differentiable (by simp) x).const_mul α
      have hd2 : DifferentiableAt ℝ (fun y => β * h₂ g y) x :=
        ((h2 g).differentiable (by simp) x).const_mul β
      simp only [bLetter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [he, deriv_fun_add hd1 hd2, deriv_const_mul_field, deriv_const_mul_field]
      ring
  | some r =>
      simp only [bLetter]
      split_ifs
      · cases g with
        | zero => simp [lowerGrade]
        | succ g => simp [lowerGrade]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring

theorem foldl_lin {j : ℕ} (p : Fin j → Bool) {F : ℕ → ℝ → ℂ}
    (hF : ∀ s, ContDiff ℝ ∞ (F s)) (l : List (Option (Fin j))) {h₁ h₂ : GradedField}
    (h1 : SmoothField h₁) (h2 : SmoothField h₂) (α β : ℂ) :
    l.foldl (fun h a => bLetter p F a h) (α • h₁ + β • h₂) =
      α • l.foldl (fun h a => bLetter p F a h) h₁ +
        β • l.foldl (fun h a => bLetter p F a h) h₂ := by
  induction l generalizing h₁ h₂ with
  | nil => rfl
  | cons a l ih =>
      simp only [List.foldl_cons]
      rw [bLetter_lin p F a h1 h2]
      exact ih (smooth_bLetter p hF a h1) (smooth_bLetter p hF a h2)

theorem foldl_congr_slots {j : ℕ} (p : Fin j → Bool) (F F' : ℕ → ℝ → ℂ)
    (l : List (Option (Fin j)))
    (hFF : ∀ r ∈ l.filterMap id, F (r.val + 1) = F' (r.val + 1)) (h : GradedField) :
    l.foldl (fun h a => bLetter p F a h) h = l.foldl (fun h a => bLetter p F' a h) h := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
      simp only [List.foldl_cons]
      cases a with
      | none => exact ih (fun r hr => hFF r (by simpa using hr)) _
      | some r =>
          have hr : F (r.val + 1) = F' (r.val + 1) := hFF r (by simp)
          have hb : bLetter p F (some r) h = bLetter p F' (some r) h := by
            simp only [bLetter, hr]
          rw [hb]
          exact ih (fun r' hr' => hFF r' (by
            have h3 := hr'
            simp only [List.mem_filterMap, id_eq] at h3 ⊢
            obtain ⟨a, ha, hb⟩ := h3
            exact ⟨a, List.mem_cons_of_mem _ ha, hb⟩)) _

/-- Only slots `0, ..., j` are read. -/
theorem bAction_congr {m j : ℕ} (p : Fin j → Bool) (F F' : ℕ → ℝ → ℂ)
    (hFF : ∀ s ≤ j, F s = F' s) (v : Fin m → Option (Fin j)) :
    bAction p F v = bAction p F' v := by
  unfold bAction
  rw [hFF 0 (Nat.zero_le _)]
  exact foldl_congr_slots p F F' _ (fun r _ => hFF _ r.isLt) _

theorem split_of_mem_wordsJ {m j : ℕ} {v : Fin m → Option (Fin j)} (hv : v ∈ wordsJ m j)
    (r₀ : Fin j) :
    ∃ l₁ l₂ : List (Option (Fin j)), List.ofFn v = l₁ ++ some r₀ :: l₂ ∧
      r₀ ∉ l₁.filterMap id ∧ r₀ ∉ l₂.filterMap id := by
  have hv' : (List.ofFn v).filterMap id = List.finRange j := (Finset.mem_filter.mp hv).2
  have hmem : some r₀ ∈ List.ofFn v := by
    have h0 : r₀ ∈ (List.ofFn v).filterMap id := by
      rw [hv']
      exact List.mem_finRange r₀
    obtain ⟨a, ha, hab⟩ := List.mem_filterMap.mp h0
    simp only [id_eq] at hab
    rwa [hab] at ha
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  have hnd : ((List.ofFn v).filterMap id).Nodup := by
    rw [hv']
    exact List.nodup_finRange j
  rw [hl, List.filterMap_append] at hnd
  simp only [List.filterMap_cons, id_eq] at hnd
  rw [List.nodup_middle, List.nodup_cons, List.mem_append] at hnd
  exact ⟨l₁, l₂, hl, fun h => hnd.1 (Or.inl h), fun h => hnd.1 (Or.inr h)⟩

/-- Linearity in one slot, for a placement in which every label occurs exactly once. -/
theorem bAction_slot_lin {m j : ℕ} (p : Fin j → Bool) (v : Fin m → Option (Fin j))
    (hv : v ∈ wordsJ m j) (t : ℕ) (ht : t ≤ j) (F F₁ F₂ : ℕ → ℝ → ℂ)
    (hF : ∀ s, ContDiff ℝ ∞ (F s)) (hF₁ : ∀ s, ContDiff ℝ ∞ (F₁ s))
    (hF₂ : ∀ s, ContDiff ℝ ∞ (F₂ s)) (α β : ℂ)
    (hoff₁ : ∀ s, s ≠ t → F₁ s = F s) (hoff₂ : ∀ s, s ≠ t → F₂ s = F s)
    (hon : F t = α • F₁ t + β • F₂ t) :
    bAction p F v = α • bAction p F₁ v + β • bAction p F₂ v := by
  cases t with
  | zero =>
      unfold bAction
      have hseed : seedField (F 0) = α • seedField (F₁ 0) + β • seedField (F₂ 0) := by
        funext g x
        by_cases hg : g = 0
        · simp [seedField, hg, hon]
        · simp [seedField, hg]
      rw [hseed, foldl_lin p hF _ (smooth_seedField (hF₁ 0)) (smooth_seedField (hF₂ 0))]
      rw [foldl_congr_slots p F F₁ _ (fun r _ => (hoff₁ _ (Nat.succ_ne_zero _)).symm),
        foldl_congr_slots p F F₂ _ (fun r _ => (hoff₂ _ (Nat.succ_ne_zero _)).symm)]
  | succ r' =>
      obtain ⟨l₁, l₂, hl, h1, h2⟩ := split_of_mem_wordsJ hv ⟨r', ht⟩
      have hne (l : List (Option (Fin j))) (hl : (⟨r', ht⟩ : Fin j) ∉ l.filterMap id)
          (G : ℕ → ℝ → ℂ) (hG : ∀ s, s ≠ r' + 1 → G s = F s) :
          ∀ r ∈ l.filterMap id, F (r.val + 1) = G (r.val + 1) := by
        intro r hr
        refine (hG _ fun h => hl ?_).symm
        have : r = ⟨r', ht⟩ := Fin.ext (by simpa using h)
        rwa [← this]
      unfold bAction
      rw [hl, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_cons,
        List.foldl_cons, List.foldl_cons]
      have hs1 : F₁ 0 = F 0 := hoff₁ 0 (Nat.succ_ne_zero _).symm
      have hs2 : F₂ 0 = F 0 := hoff₂ 0 (Nat.succ_ne_zero _).symm
      rw [hs1, hs2, ← foldl_congr_slots p F F₁ l₁ (hne l₁ h1 F₁ hoff₁),
        ← foldl_congr_slots p F F₂ l₁ (hne l₁ h1 F₂ hoff₂)]
      set H := l₁.foldl (fun h a => bLetter p F a h) (seedField (F 0))
      have hH : SmoothField H := smooth_foldl p hF l₁ (smooth_seedField (hF 0))
      have hlet : bLetter p F (some ⟨r', ht⟩) H =
          α • bLetter p F₁ (some ⟨r', ht⟩) H + β • bLetter p F₂ (some ⟨r', ht⟩) H := by
        funext g x
        have hx := congrFun hon x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
        simp only [bLetter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · dsimp only
          rw [hx]; ring
        · dsimp only
          rw [hx]; ring
      rw [hlet, foldl_lin p hF _ (smooth_bLetter p hF₁ _ hH) (smooth_bLetter p hF₂ _ hH),
        foldl_congr_slots p F F₁ l₂ (hne l₂ h2 F₁ hoff₁),
        foldl_congr_slots p F F₂ l₂ (hne l₂ h2 F₂ hoff₂)]

/-! ### Multilinear expansion over labels -/

/-- Extend slot functions on `Fin (j+1)` by zero. -/
def extSlot {j : ℕ} (G : Fin (j + 1) → ℝ → ℂ) : ℕ → ℝ → ℂ :=
  fun s x => if h : s < j + 1 then G ⟨s, h⟩ x else 0

/-- Slot functions given by coefficient vectors over a fixed smooth family. -/
def slotMap {j : ℕ} {α : Type*} [Fintype α] (φ : Fin (j + 1) → α → ℝ → ℂ)
    (c : Fin (j + 1) → α → ℂ) : ℕ → ℝ → ℂ :=
  extSlot (fun t x => ∑ a, c t a * φ t a x)

theorem contDiff_extSlot {j : ℕ} {G : Fin (j + 1) → ℝ → ℂ}
    (hG : ∀ t, ContDiff ℝ ∞ (G t)) (s : ℕ) : ContDiff ℝ ∞ (extSlot G s) := by
  unfold extSlot
  by_cases h : s < j + 1
  · simpa [h] using hG ⟨s, h⟩
  · simpa [h] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (0 : ℂ)))

theorem contDiff_slotMap {j : ℕ} {α : Type*} [Fintype α] {φ : Fin (j + 1) → α → ℝ → ℂ}
    (hφ : ∀ t a, ContDiff ℝ ∞ (φ t a)) (c : Fin (j + 1) → α → ℂ) (s : ℕ) :
    ContDiff ℝ ∞ (slotMap φ c s) :=
  contDiff_extSlot (fun t => ContDiff.sum fun a _ => contDiff_const.mul (hφ t a)) s

theorem slotMap_update_off {j : ℕ} {α : Type*} [Fintype α] [DecidableEq (Fin (j + 1))]
    (φ : Fin (j + 1) → α → ℝ → ℂ) (c : Fin (j + 1) → α → ℂ) (i : Fin (j + 1))
    (x y : α → ℂ) (s : ℕ) (hs : s ≠ i.val) :
    slotMap φ (Function.update c i x) s = slotMap φ (Function.update c i y) s := by
  funext z
  unfold slotMap extSlot
  by_cases h : s < j + 1
  · have hne : (⟨s, h⟩ : Fin (j + 1)) ≠ i := fun he => hs (by rw [← he])
    simp only [h, dite_true, Function.update_of_ne hne]
  · simp only [h, dite_false]

theorem slotMap_update_on {j : ℕ} {α : Type*} [Fintype α] [DecidableEq (Fin (j + 1))]
    (φ : Fin (j + 1) → α → ℝ → ℂ) (c : Fin (j + 1) → α → ℂ) (i : Fin (j + 1))
    (x : α → ℂ) :
    slotMap φ (Function.update c i x) i.val = fun z => ∑ a, x a * φ i a z := by
  funext z
  simp [slotMap, extSlot, i.isLt]

/-- The word action is multilinear in the coefficient vectors of its `j+1` slots. -/
def wordMultilinear {m j : ℕ} {α : Type*} [Fintype α] (p : Fin j → Bool)
    (v : Fin m → Option (Fin j)) (hv : v ∈ wordsJ m j) (φ : Fin (j + 1) → α → ℝ → ℂ)
    (hφ : ∀ t a, ContDiff ℝ ∞ (φ t a)) :
    MultilinearMap ℂ (fun _ : Fin (j + 1) => α → ℂ) GradedField where
  toFun c := bAction p (slotMap φ c) v
  map_update_add' c i x y := by
    have h := bAction_slot_lin p v hv i.val (Nat.lt_succ_iff.mp i.isLt)
      (slotMap φ (Function.update c i (x + y))) (slotMap φ (Function.update c i x))
      (slotMap φ (Function.update c i y))
      (contDiff_slotMap hφ _) (contDiff_slotMap hφ _) (contDiff_slotMap hφ _) 1 1
      (fun s hs => slotMap_update_off φ c i _ _ s hs)
      (fun s hs => slotMap_update_off φ c i _ _ s hs) (by
        rw [slotMap_update_on, slotMap_update_on, slotMap_update_on]
        funext z
        simp [add_mul, Finset.sum_add_distrib])
    simpa using h
  map_update_smul' c i a x := by
    have h := bAction_slot_lin p v hv i.val (Nat.lt_succ_iff.mp i.isLt)
      (slotMap φ (Function.update c i (a • x))) (slotMap φ (Function.update c i x))
      (slotMap φ (Function.update c i x))
      (contDiff_slotMap hφ _) (contDiff_slotMap hφ _) (contDiff_slotMap hφ _) a 0
      (fun s hs => slotMap_update_off φ c i _ _ s hs)
      (fun s hs => slotMap_update_off φ c i _ _ s hs) (by
        rw [slotMap_update_on, slotMap_update_on]
        funext z
        simp [Finset.mul_sum, mul_assoc])
    simpa using h

/-- J3 (label expansion): the action with slot functions `∑ a, c t a * φ t a` is the
sum over all label assignments of the coefficient product times the single-label action. -/
theorem bAction_expand {m j : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (p : Fin j → Bool) (v : Fin m → Option (Fin j)) (hv : v ∈ wordsJ m j)
    (φ : Fin (j + 1) → α → ℝ → ℂ) (hφ : ∀ t a, ContDiff ℝ ∞ (φ t a))
    (c : Fin (j + 1) → α → ℂ) :
    bAction p (slotMap φ c) v =
      ∑ lam : Fin (j + 1) → α, (∏ t, c t (lam t)) •
        bAction p (extSlot (fun t => φ t (lam t))) v := by
  classical
  let Φ := wordMultilinear p v hv φ hφ
  have hc : c = fun t => ∑ a, c t a • (Pi.single a (1 : ℂ) : α → ℂ) := by
    funext t b
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : bAction p (slotMap φ c) v = Φ c := rfl
  have h2 := Φ.map_sum (fun t a => c t a • (Pi.single a (1 : ℂ) : α → ℂ))
  rw [h1]
  conv_lhs => rw [hc]
  rw [h2]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Φ.map_smul_univ (fun t => c t (lam t)) (fun t => (Pi.single (lam t) (1 : ℂ) : α → ℂ))]
  congr 1
  change bAction p (slotMap φ fun t => (Pi.single (lam t) (1 : ℂ) : α → ℂ)) v = _
  apply bAction_congr
  intro s _
  funext z
  unfold slotMap extSlot
  by_cases h : s < j + 1
  · simp [h, Pi.single_apply]
  · simp [h]

/-! ### Heights of direction vectors and vanishing off return paths -/

/-- Number of up steps among the first `s`. -/
def upCount {j : ℕ} (p : Fin j → Bool) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin j => i.val < s ∧ p i = true).card

/-- Number of down steps among the first `s`. -/
def downCount {j : ℕ} (p : Fin j → Bool) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin j => i.val < s ∧ p i = false).card

/-- No prefix of length at most `s` goes below grade zero. -/
def Valid {j : ℕ} (p : Fin j → Bool) (s : ℕ) : Prop :=
  ∀ s' ≤ s, downCount p s' ≤ upCount p s'

theorem card_filter_lt_succ {j : ℕ} (Q : Fin j → Prop) [DecidablePred Q] (r : Fin j) :
    (Finset.univ.filter fun i : Fin j => i.val < r.val + 1 ∧ Q i).card =
      (Finset.univ.filter fun i : Fin j => i.val < r.val ∧ Q i).card +
        if Q r then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter]
  have hr : (if Q r then 1 else 0) =
      ∑ i : Fin j, if i = r then (if Q i then 1 else 0) else 0 := by
    simp
  rw [hr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hir : i = r
  · subst hir
    by_cases hq : Q i <;> simp [hq]
  · have hv : i.val ≠ r.val := fun h => hir (Fin.ext h)
    by_cases hlt : i.val < r.val
    · have h2 : i.val < r.val + 1 := by omega
      simp [hlt, hir, h2]
    · have h2 : ¬ i.val < r.val + 1 := by omega
      simp [hlt, hir, h2]

theorem upCount_succ {j : ℕ} (p : Fin j → Bool) (r : Fin j) :
    upCount p (r.val + 1) = upCount p r.val + if p r = true then 1 else 0 :=
  card_filter_lt_succ (fun i => p i = true) r

theorem downCount_succ {j : ℕ} (p : Fin j → Bool) (r : Fin j) :
    downCount p (r.val + 1) = downCount p r.val + if p r = false then 1 else 0 :=
  card_filter_lt_succ (fun i => p i = false) r

theorem upCount_zero {j : ℕ} (p : Fin j → Bool) : upCount p 0 = 0 := by
  simp [upCount]

theorem downCount_zero {j : ℕ} (p : Fin j → Bool) : downCount p 0 = 0 := by
  simp [downCount]

theorem valid_succ {j : ℕ} (p : Fin j → Bool) (s : ℕ) :
    Valid p (s + 1) ↔ Valid p s ∧ downCount p (s + 1) ≤ upCount p (s + 1) := by
  constructor
  · intro h
    exact ⟨fun s' hs' => h s' (by omega), h (s + 1) le_rfl⟩
  · rintro ⟨h, h'⟩ s' hs'
    rcases Nat.lt_or_ge s' (s + 1) with hlt | hge
    · exact h s' (by omega)
    · have : s' = s + 1 := by omega
      subst this
      exact h'

/-- Support invariant: on a valid prefix only grade `up - down` is nonzero; after an
invalid prefix the field vanishes. -/
def Inv {j : ℕ} (p : Fin j → Bool) (s : ℕ) (h : GradedField) : Prop :=
  (Valid p s → ∀ g : ℕ, (g : ℤ) ≠ (upCount p s : ℤ) - downCount p s → h g = 0) ∧
    (¬ Valid p s → h = 0)

theorem inv_none {j : ℕ} (p : Fin j → Bool) (F : ℕ → ℝ → ℂ) (s : ℕ) {h : GradedField}
    (hh : Inv p s h) : Inv p s (bLetter p F none h) := by
  constructor
  · intro hV g hg
    have h0 := hh.1 hV g hg
    funext x
    simp [bLetter, h0]
  · intro hV
    have h0 := hh.2 hV
    subst h0
    funext g x
    simp [bLetter]

theorem inv_some {j : ℕ} (p : Fin j → Bool) (F : ℕ → ℝ → ℂ) (r : Fin j) {h : GradedField}
    (hh : Inv p r.val h) : Inv p (r.val + 1) (bLetter p F (some r) h) := by
  have hu := upCount_succ p r
  have hd := downCount_succ p r
  unfold Inv
  rw [valid_succ]
  cases hp : p r with
  | true =>
      simp only [hp, ite_true, Bool.true_eq_false, ite_false, Nat.add_zero] at hu hd
      constructor
      · rintro ⟨hV, _⟩ g hg
        funext x
        simp only [bLetter, hp, ite_true]
        cases g with
        | zero => simp [lowerGrade]
        | succ g =>
            have h0 := hh.1 hV g (by push_cast at hg ⊢; omega)
            simp [lowerGrade, h0]
      · intro hV
        have hV' : ¬ Valid p r.val := by
          intro hv
          exact hV ⟨hv, by rw [hu, hd]; have := hv r.val le_rfl; omega⟩
        have h0 := hh.2 hV'
        subst h0
        funext g x
        cases g <;> simp [bLetter, hp, lowerGrade]
  | false =>
      simp only [hp, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at hu hd
      constructor
      · rintro ⟨hV, _⟩ g hg
        funext x
        have h0 := hh.1 hV (g + 1) (by push_cast at hg ⊢; omega)
        simp [bLetter, hp, h0]
      · intro hV
        funext g x
        by_cases hv : Valid p r.val
        · have hlt : downCount p (r.val + 1) > upCount p (r.val + 1) := by
            by_contra hc
            exact hV ⟨hv, by omega⟩
          have h0 := hh.1 hv (g + 1) (by push_cast; omega)
          simp [bLetter, hp, h0]
        · have h0 := hh.2 hv
          subst h0
          simp [bLetter, hp]

theorem inv_foldl {j : ℕ} (p : Fin j → Bool) (F : ℕ → ℝ → ℂ)
    (l : List (Option (Fin j))) (s t : ℕ)
    (horder : (l.filterMap id).map Fin.val = List.range' s t) {h : GradedField}
    (hh : Inv p s h) : Inv p (s + t) (l.foldl (fun h a => bLetter p F a h) h) := by
  induction l generalizing s t h with
  | nil =>
      have ht : t = 0 := by simpa using (congrArg List.length horder).symm
      subst t
      exact hh
  | cons a l ih =>
      cases a with
      | none => exact ih s t horder (inv_none p F s hh)
      | some r =>
          cases t with
          | zero => simp at horder
          | succ t =>
              have ho : r.val = s ∧ (l.filterMap id).map Fin.val = List.range' (s + 1) t := by
                simpa only [List.filterMap_cons, id_eq, List.map_cons,
                  List.range'_succ, List.cons.injEq] using horder
              have hr := ho.1
              subst hr
              have h2 := ih (r.val + 1) t ho.2 (inv_some p F r hh)
              simpa only [List.foldl_cons, Nat.add_assoc, Nat.add_comm 1 t] using h2

theorem order_of_mem_wordsJ {m j : ℕ} {v : Fin m → Option (Fin j)} (hv : v ∈ wordsJ m j) :
    ((List.ofFn v).filterMap id).map Fin.val = List.range' 0 j := by
  rw [(Finset.mem_filter.mp hv).2]
  apply List.ext_getElem <;> simp

theorem upCount_full {k : ℕ} (p : Fin (2 * k) → Bool) :
    upCount p (2 * k) = (Finset.univ.filter fun i => p i = true).card := by
  unfold upCount
  congr 1
  exact Finset.filter_congr fun i _ => by simp [i.isLt]

theorem downCount_full {k : ℕ} (p : Fin (2 * k) → Bool) :
    downCount p (2 * k) + (Finset.univ.filter fun i => p i = true).card = 2 * k := by
  unfold downCount
  have h1 : (Finset.univ.filter fun i : Fin (2 * k) => i.val < 2 * k ∧ p i = false) =
      Finset.univ.filter fun i => ¬ p i = true :=
    Finset.filter_congr fun i _ => by simp [i.isLt]
  rw [h1, add_comm, Finset.card_filter_add_card_filter_not (fun i => p i = true)]
  simp

theorem mem_paths_iff {k : ℕ} (p : Fin (2 * k) → Bool) :
    p ∈ paths k ↔ upCount p (2 * k) = k ∧ Valid p (2 * k) := by
  rw [upCount_full]
  simp only [paths, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s' hs' => h2 ⟨s', by omega⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s => h2 s.val (by omega)⟩

/-- J2/J3: a direction vector that is not a return path contributes nothing in grade
zero, whatever the slot functions are. -/
theorem bAction_eq_zero_of_not_mem_paths {n k : ℕ} (p : Fin (2 * k) → Bool)
    (hp : p ∉ paths k) (F : ℕ → ℝ → ℂ) (v : Fin (2 * n) → Option (Fin (2 * k)))
    (hv : v ∈ wordsJ (2 * n) (2 * k)) : bAction p F v 0 = 0 := by
  have h0 : Inv p 0 (seedField (F 0)) := by
    constructor
    · intro _ g hg
      have : g ≠ 0 := by
        intro h
        subst h
        simp [upCount_zero, downCount_zero] at hg
      funext x
      simp [seedField, this]
    · intro hV
      exact absurd (fun s' hs' => by
        have : s' = 0 := by omega
        subst this
        simp [upCount_zero, downCount_zero]) hV
  have hI := inv_foldl p F (List.ofFn v) 0 (2 * k) (order_of_mem_wordsJ hv) h0
  rw [Nat.zero_add] at hI
  change (List.ofFn v).foldl (fun h a => bLetter p F a h) (seedField (F 0)) 0 = 0
  by_cases hV : Valid p (2 * k)
  · apply hI.1 hV 0
    intro he
    apply hp
    rw [mem_paths_iff]
    have hd := downCount_full p
    rw [← upCount_full] at hd
    refine ⟨?_, hV⟩
    push_cast at he
    omega
  · rw [hI.2 hV]
    rfl

/-! ### Return paths: agreement with the certified derivative-placement action -/

theorem grade_eq {k : ℕ} (p : Fin (2 * k) → Bool) (s : ℕ) :
    grade p s = upCount p s - downCount p s := rfl

theorem grade_succ_iff {k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k)
    (r : Fin (2 * k)) :
    (grade p (r.val + 1) = grade p r.val + 1 ↔ p r = true) ∧
      (grade p (r.val + 1) = grade p r.val + 1 ∨
        grade p r.val = grade p (r.val + 1) + 1) := by
  have hV := ((mem_paths_iff p).mp hp).2
  have h1 := hV r.val (by omega)
  have h2 := hV (r.val + 1) (by omega)
  have hu := upCount_succ p r
  have hd := downCount_succ p r
  rw [grade_eq, grade_eq]
  cases hpr : p r with
  | true =>
      simp only [hpr, ite_true, Bool.true_eq_false, ite_false, Nat.add_zero] at hu hd
      constructor
      · simp only [iff_true]; omega
      · left; omega
  | false =>
      simp only [hpr, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at hu hd
      constructor
      · simp only [Bool.false_eq_true, iff_false]; omega
      · right; omega

theorem grade_start {k : ℕ} (p : Fin (2 * k) → Bool) : grade p 0 = 0 := by
  rw [grade_eq, upCount_zero, downCount_zero]

theorem grade_end {k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k) :
    grade p (2 * k) = 0 := by
  have h1 := ((mem_paths_iff p).mp hp).1
  have hd := downCount_full p
  rw [← upCount_full] at hd
  rw [grade_eq]
  omega

theorem grade_step {k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k) :
    ∀ r : ℕ, r < 2 * k →
      grade p (r + 1) = grade p r + 1 ∨ grade p r = grade p (r + 1) + 1 :=
  fun r hr => (grade_succ_iff hp ⟨r, hr⟩).2

/-- On a return path with plane-wave slots, the application-order action is the
certified `wordAction`, hence `multiplier · planeWave (total of slots 0..2k)`. -/
theorem bAction_planeWave_eq {n k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k)
    (xi : ℕ → ℝ) (v : Fin (2 * n) → Option (Fin (2 * k)))
    (hv : v ∈ DerivativePlacement.words n k) (x : ℝ) :
    bAction p (fun t => planeWave (xi t)) v 0 x =
      (multiplier (grade p) xi v : ℂ) * planeWave (suffixFrequency xi (2 * k)) x := by
  rw [← wordAction_eq_multiplier n k (grade p) xi (grade_start p) (grade_end hp)
    (grade_step hp) v hv x]
  have he : bAction p (fun t => planeWave (xi t)) v = wordAction (grade p) xi v := by
    unfold bAction wordAction
    congr 1
    funext h a
    cases a with
    | none => rfl
    | some r =>
        simp only [bLetter, letterAction, (grade_succ_iff hp r).1]
  rw [he]

end JacobiWick
end NlsGge.Signed.Periodic
