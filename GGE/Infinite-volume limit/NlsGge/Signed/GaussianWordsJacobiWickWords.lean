import NlsGge.Signed.GaussianWordsSectors
import NlsGge.Hierarchy.Positive.DerivativePlacements

/-!
# Jacobi words versus (direction, placement) pairs (FP-17 (ii), step J2)

`GaussianWordExpansion.action` reads an operator word with its FIRST letter outermost.
`DerivativePlacement.wordAction` folds a placement with its FIRST letter innermost
(application order from the seed), and its `some r` labels are the off-diagonal
letters numbered in application order. Here a word with `j` off-diagonal letters
is identified with a direction vector `p : Fin j → Bool` (`true` = up, multiplication
by `u`; `false` = down, multiplication by `conj u`) and a placement
`v ∈ wordsJ m j`, through `toWord p v i = enc p (v i.rev)` (explicit order reversal).
For `m = 2n`, `j = 2k`, `wordsJ` is literally `DerivativePlacement.words n k`.
No Gaussian-sector or contribution definition is used.
-/

set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate ContDiff

namespace NlsGge.Signed.Periodic
namespace JacobiWick

open NlsGge.Hierarchy.Positive
open GaussianWordExpansion

/-- Raw placements with `j` labelled off-diagonal letters, labels in application order. -/
def wordsJ (m j : ℕ) : Finset (Fin m → Option (Fin j)) :=
  Finset.univ.filter fun v => (List.ofFn v).filterMap id = List.finRange j

theorem wordsJ_eq (n k : ℕ) : wordsJ (2 * n) (2 * k) = DerivativePlacement.words n k := rfl

/-- Letter code of a labelled placement letter: `0` diagonal, `1` up, `2` down. -/
def enc {j : ℕ} (p : Fin j → Bool) : Option (Fin j) → Fin 3
  | none => 0
  | some r => if p r then 1 else 2

/-- The Jacobi word (first letter outermost) of a direction vector and placement
(first letter innermost). This is the explicit order reversal. -/
def toWord {m j : ℕ} (p : Fin j → Bool) (v : Fin m → Option (Fin j)) : Fin m → Fin 3 :=
  fun i => enc p (v i.rev)

/-- One application-order letter with slot functions `F`: slot `0` is the seed and slot
`r + 1` is the `r`-th off-diagonal letter; the direction is read from `p`. -/
def bLetter {j : ℕ} (p : Fin j → Bool) (F : ℕ → ℝ → ℂ) (a : Option (Fin j))
    (h : GradedField) : GradedField :=
  match a with
  | none => fun g x => Complex.I / ((g : ℂ) + 1) * deriv (h g) x
  | some r =>
      if p r then fun g x => F (r.val + 1) x * lowerGrade h g x
      else fun g x => F (r.val + 1) x * h (g + 1) x

/-- A field placed in grade zero. -/
def seedField (f : ℝ → ℂ) : GradedField := fun g x => if g = 0 then f x else 0

/-- Application-order word action with arbitrary slot functions. -/
def bAction {m j : ℕ} (p : Fin j → Bool) (F : ℕ → ℝ → ℂ)
    (v : Fin m → Option (Fin j)) : GradedField :=
  (List.ofFn v).foldl (fun h a => bLetter p F a h) (seedField (F 0))

/-- The physical slot functions: `u` at the seed and at up letters, `conj u` at down letters. -/
def slotField {j : ℕ} (p : Fin j → Bool) (u : ℝ → ℂ) (t : ℕ) (x : ℝ) : ℂ :=
  if h : 0 < t ∧ t - 1 < j then (if p ⟨t - 1, h.2⟩ then u x else conj (u x)) else u x

theorem ofFn_rev {α : Type*} {m : ℕ} (f : Fin m → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  simp only [List.length_ofFn] at h1
  omega

/-- `action` is a right fold (first letter outermost). -/
theorem action_eq_foldr (u : ℝ → ℂ) (m : ℕ) (w : Fin m → Fin 3) (h : GradedField) :
    action u m w h = (List.ofFn w).foldr (fun a h => letter u a h) h := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.ofFn_succ, List.foldr_cons]
      exact congrArg (letter u (w 0)) (ih _)

theorem letter_enc {j : ℕ} (p : Fin j → Bool) (u : ℝ → ℂ) (a : Option (Fin j))
    (h : GradedField) : letter u (enc p a) h = bLetter p (slotField p u) a h := by
  cases a with
  | none => simp [letter, enc, bLetter]
  | some r =>
      have hr : 0 < r.val + 1 ∧ r.val + 1 - 1 < j := ⟨Nat.succ_pos _, by simp⟩
      cases hp : p r
      · funext g x
        simp [letter, enc, bLetter, hp, slotField, hr]
      · funext g x
        simp [letter, enc, bLetter, hp, slotField, hr]

/-- J2a: the literal Jacobi word of `(p, v)` acting on the actual seed is the
application-order action with the physical slot functions. -/
theorem action_toWord {m j : ℕ} (u : ℝ → ℂ) (p : Fin j → Bool)
    (v : Fin m → Option (Fin j)) :
    action u m (toWord p v) (zeroBasedSeed u) = bAction p (slotField p u) v := by
  have hrev : (List.ofFn (toWord p v)).reverse = (List.ofFn v).map (enc p) := by
    have h1 := ofFn_rev (toWord p v)
    have h2 : (fun i : Fin m => toWord p v i.rev) = fun i => enc p (v i) := by
      funext i
      simp [toWord]
    rw [h2] at h1
    rw [← h1, List.map_ofFn]
    rfl
  have hseed : zeroBasedSeed u = seedField (slotField p u 0) := by
    funext g x
    simp [zeroBasedSeed, seedField, slotField]
  rw [action_eq_foldr, List.foldr_eq_foldl_reverse, hrev, List.foldl_map, bAction, hseed]
  congr 1
  funext h a
  exact letter_enc p u a h

/-! ### The off-diagonal count and the bijection -/

theorem offDiagonalCount_eq_countP (m : ℕ) (w : Fin m → Fin 3) :
    offDiagonalCount m w = (List.ofFn w).countP (fun a => a ≠ 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [offDiagonalCount, ih, List.ofFn_succ, List.countP_cons]
      by_cases h : w 0 = 0 <;> simp [h, Nat.add_comm]

theorem countP_map_enc {j : ℕ} (p : Fin j → Bool) (L : List (Option (Fin j))) :
    (L.map (enc p)).countP (fun a => a ≠ 0) = (L.filterMap id).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      cases a with
      | none =>
          rw [List.map_cons, List.countP_cons, ih]
          simp [enc]
      | some r =>
          rw [List.map_cons, List.countP_cons, ih]
          cases hp : p r <;> simp [enc, hp]

theorem map_enc_inj {j : ℕ} (p p' : Fin j → Bool) :
    ∀ (L L' : List (Option (Fin j))), L.map (enc p) = L'.map (enc p') →
      L.filterMap id = L'.filterMap id → L = L' ∧ ∀ r ∈ L.filterMap id, p r = p' r
  | [], [], _, _ => ⟨rfl, by simp⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: L, b :: L', h, h2 => by
      simp only [List.map_cons, List.cons.injEq] at h
      cases a with
      | none =>
          cases b with
          | none =>
              have ih := map_enc_inj p p' L L' h.2 (by simpa using h2)
              exact ⟨by rw [ih.1], by simpa using ih.2⟩
          | some r' =>
              exfalso
              have h0 := h.1
              cases hp : p' r' <;> simp [enc, hp] at h0
      | some r =>
          cases b with
          | none =>
              exfalso
              have h0 := h.1
              cases hp : p r <;> simp [enc, hp] at h0
          | some r' =>
              simp only [List.filterMap_cons, id_eq, List.cons.injEq] at h2
              obtain ⟨hr, h2⟩ := h2
              subst hr
              have ih := map_enc_inj p p' L L' h.2 h2
              refine ⟨by rw [ih.1], ?_⟩
              intro s hs
              simp only [List.filterMap_cons, id_eq, List.mem_cons] at hs
              rcases hs with hs | hs
              · subst hs
                have h0 := h.1
                cases hp : p s <;> cases hp' : p' s <;> simp [enc, hp, hp'] at h0 ⊢
              · exact ih.2 s hs

theorem exists_map_enc :
    ∀ (A : List (Fin 3)) (j : ℕ), A.countP (fun a => a ≠ 0) = j →
      ∃ p : Fin j → Bool, ∃ L : List (Option (Fin j)),
        L.filterMap id = List.finRange j ∧ L.map (enc p) = A
  | [], j, h => by
      subst h
      exact ⟨fun r => r.elim0, [], by simp, rfl⟩
  | a :: A, j, h => by
      rw [List.countP_cons] at h
      by_cases ha : a = 0
      · simp only [ha, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false, Nat.add_zero] at h
        obtain ⟨p, L, hL, hA⟩ := exists_map_enc A j h
        exact ⟨p, none :: L, by simpa using hL, by simp [enc, hA, ha]⟩
      · simp only [ha, ne_eq, not_false_eq_true, decide_true, ite_true] at h
        obtain ⟨p, L, hL, hA⟩ := exists_map_enc A (A.countP fun a => a ≠ 0) rfl
        generalize A.countP (fun a => a ≠ 0) = j' at p L hL hA h
        subst h
        subst hA
        refine ⟨Fin.cons (decide (a = 1)) p, some 0 :: L.map (Option.map Fin.succ), ?_, ?_⟩
        · rw [List.finRange_succ, ← hL]
          simp [List.filterMap_map, List.map_filterMap]
        · rw [List.map_cons, List.map_map]
          congr 1
          · fin_cases a
            · exact absurd rfl ha
            · simp [enc]
            · simp [enc]
          · apply List.map_congr_left
            intro b _
            cases b <;> simp [enc]

theorem ofFn_toWord_reverse {m j : ℕ} (p : Fin j → Bool) (v : Fin m → Option (Fin j)) :
    (List.ofFn (toWord p v)).reverse = (List.ofFn v).map (enc p) := by
  have h1 := ofFn_rev (toWord p v)
  have h2 : (fun i : Fin m => toWord p v i.rev) = fun i => enc p (v i) := by
    funext i
    simp [toWord]
  rw [h2] at h1
  rw [← h1, List.map_ofFn]
  rfl

/-- Every Jacobi word is `toWord p v` for a direction vector and a placement whose
label count is its off-diagonal count. -/
theorem exists_toWord {m : ℕ} (w : Fin m → Fin 3) :
    ∃ (p : Fin (offDiagonalCount m w) → Bool)
      (v : Fin m → Option (Fin (offDiagonalCount m w))),
      v ∈ wordsJ m (offDiagonalCount m w) ∧ toWord p v = w := by
  have hc : ((List.ofFn w).reverse).countP (fun a => a ≠ 0) = offDiagonalCount m w := by
    rw [offDiagonalCount_eq_countP, List.countP_reverse]
  obtain ⟨p, L, hL, hA⟩ := exists_map_enc _ _ hc
  have hlen : L.length = m := by
    have := congrArg List.length hA
    simpa using this
  refine ⟨p, DerivativePlacement.vectorOfList L hlen, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [DerivativePlacement.ofFn_vectorOfList, hL]⟩
  · apply List.ofFn_injective
    apply List.reverse_injective
    rw [ofFn_toWord_reverse, DerivativePlacement.ofFn_vectorOfList, hA]

/-- J2b: every Jacobi word with exactly `j` off-diagonal letters occurs exactly once as
`toWord p v`, `p` an arbitrary direction vector and `v ∈ wordsJ m j`. -/
theorem sum_offDiagonal_eq {β : Type*} [AddCommMonoid β] (m j : ℕ)
    (G : (Fin m → Fin 3) → β) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin m → Fin 3 => offDiagonalCount m w = j), G w) =
      ∑ p : Fin j → Bool, ∑ v ∈ wordsJ m j, G (toWord p v) := by
  classical
  have hrev (p : Fin j → Bool) (v : Fin m → Option (Fin j)) :
      (List.ofFn (toWord p v)).reverse = (List.ofFn v).map (enc p) := by
    have h1 := ofFn_rev (toWord p v)
    have h2 : (fun i : Fin m => toWord p v i.rev) = fun i => enc p (v i) := by
      funext i
      simp [toWord]
    rw [h2] at h1
    rw [← h1, List.map_ofFn]
    rfl
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun pv _ => toWord pv.1 pv.2) ?_ ?_ ?_ ?_
  · intro pv hpv
    have hv := (Finset.mem_filter.mp (Finset.mem_product.mp hpv).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [offDiagonalCount_eq_countP, ← List.countP_reverse, hrev, countP_map_enc, hv,
      List.length_finRange]
  · intro pv hpv qv hqv hpq
    have hv := (Finset.mem_filter.mp (Finset.mem_product.mp hpv).2).2
    have hw := (Finset.mem_filter.mp (Finset.mem_product.mp hqv).2).2
    have hl : (List.ofFn pv.2).map (enc pv.1) = (List.ofFn qv.2).map (enc qv.1) := by
      rw [← hrev, ← hrev]
      exact congrArg (fun w => (List.ofFn w).reverse) hpq
    have hi := map_enc_inj pv.1 qv.1 _ _ hl (hv.trans hw.symm)
    apply Prod.ext
    · funext r
      exact hi.2 r (by rw [hv]; exact List.mem_finRange r)
    · exact List.ofFn_injective hi.1
  · intro w hw
    have hc := (Finset.mem_filter.mp hw).2
    rw [offDiagonalCount_eq_countP, ← List.countP_reverse] at hc
    obtain ⟨p, L, hL, hA⟩ := exists_map_enc _ j hc
    have hlen : L.length = m := by
      have := congrArg List.length hA
      simpa using this
    let v : Fin m → Option (Fin j) := DerivativePlacement.vectorOfList L hlen
    have hv : List.ofFn v = L := DerivativePlacement.ofFn_vectorOfList L hlen
    refine ⟨(p, v), Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv, hL]⟩⟩, ?_⟩
    apply List.ofFn_injective
    apply List.reverse_injective
    rw [hrev, hv, hA]
  · intro pv _
    rfl

end JacobiWick
end NlsGge.Signed.Periodic
