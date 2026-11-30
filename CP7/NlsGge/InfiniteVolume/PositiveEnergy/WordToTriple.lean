import NlsGge.InfiniteVolume.PositiveEnergy.DyckInvariant

/-!
# MO-15 adapters (A2, E1): from a word with Dyck signs to a certified (path, placement, labels) triple
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

/-- the Dyck word of a sign list -/
def stepOf (b : Bool) : DyckStep := if b then DyckStep.U else DyckStep.D

theorem count_map_stepOf_U (s : List Bool) : (s.map stepOf).count DyckStep.U = s.count true := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [stepOf, ih]

theorem count_map_stepOf_D (s : List Bool) : (s.map stepOf).count DyckStep.D = s.count false := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [stepOf, ih]

def dyckOfSigns (s : List Bool) (h1 : s.count true = s.count false)
    (h2 : ∀ m, (s.take m).count false ≤ (s.take m).count true) : DyckWord where
  toList := s.map stepOf
  count_U_eq_count_D := by rw [count_map_stepOf_U, count_map_stepOf_D, h1]
  count_D_le_count_U i := by
    rw [← List.map_take, count_map_stepOf_U, count_map_stepOf_D]; exact h2 i

theorem toList_dyckOfSigns (s : List Bool) (h1 h2) : (dyckOfSigns s h1 h2).toList = s.map stepOf := rfl

theorem length_dyckOfSigns (s : List Bool) (h1 h2) : (dyckOfSigns s h1 h2).toList.length = s.length := by
  simp [toList_dyckOfSigns]

/-- the up/down bookkeeping of the path read off the signs agrees with the signs -/
theorem upAt_dyckOfSigns (s : List Bool) (h1 h2) (r : ℕ) (hr : r < s.length) :
    upAt (k := (dyckOfSigns s h1 h2).semilength) ⟨dyckOfSigns s h1 h2, rfl⟩ r = s[r] := by
  have hn := h2 (r + 1)
  have hp := h2 r
  unfold upAt WordSymbol.grade
  simp only [toList_dyckOfSigns, ← List.map_take, count_map_stepOf_U, count_map_stepOf_D]
  rw [List.take_succ_eq_append_getElem hr] at hn ⊢
  cases hs : s[r] <;> simp [hs] at hn ⊢ <;> omega


variable {ι : Type*}

theorem mem_rankFrom_lt (l : List (Letter ι)) (s : ℕ) (h : some s ∈ rankFrom 0 l) :
    s < (offs l).length := by
  have : s ∈ (rankFrom 0 l).filterMap id := List.mem_filterMap.mpr ⟨some s, h, rfl⟩
  rw [filterMap_rankFrom] at this
  simpa using this

/-- the placement word of the off-diagonal ranks, as a function on `Fin n` -/
def rankFun (l : List (Letter ι)) (n N : ℕ) : Fin n → Option (Fin N) := fun i =>
  match (rankFrom 0 l)[i.1]? with
  | some (some s) => if h : s < N then some ⟨s, h⟩ else none
  | _ => none

theorem map_ofFn_rankFun (l : List (Letter ι)) (n N : ℕ) (hn : l.length = n)
    (hN : (offs l).length = N) :
    (List.ofFn (rankFun l n N)).map (Option.map Fin.val) = rankFrom 0 l := by
  subst hn
  apply List.ext_getElem
  · simp [length_rankFrom]
  · intro i h1 h2
    have hi : i < (rankFrom 0 l).length := h2
    simp only [List.getElem_map, List.getElem_ofFn, rankFun, List.getElem?_eq_getElem hi]
    generalize hrf : (rankFrom 0 l)[i] = o
    rcases o with _ | s
    · rfl
    · have hs : s < N := by
        rw [← hN]
        exact mem_rankFrom_lt l s (by rw [← hrf]; exact List.getElem_mem hi)
      simp [hs]

theorem filterMap_map_optionMap {α β : Type*} (f : α → β) (l : List (Option α)) :
    (l.map (Option.map f)).filterMap id = (l.filterMap id).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases a with
      | none => simpa using ih
      | some x =>
          rw [List.map_cons, Option.map_some, List.filterMap_cons_some (by rfl),
            List.filterMap_cons_some (by rfl), ih, List.map_cons]

theorem rankFun_mem_words (l : List (Letter ι)) (j k : ℕ) (hn : l.length = 2 * j)
    (hN : (offs l).length = 2 * k) : rankFun l (2 * j) (2 * k) ∈ words j k := by
  unfold words
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  apply List.map_injective_iff.mpr Fin.val_injective
  have h1 := map_ofFn_rankFun l (2 * j) (2 * k) hn hN
  have h2 : ((List.ofFn (rankFun l (2 * j) (2 * k))).filterMap id).map Fin.val =
      List.range' 0 (offs l).length := by
    rw [← filterMap_map_optionMap, h1, filterMap_rankFrom]
  rw [h2, hN, List.map_coe_finRange_eq_range, List.range_eq_range']

/-- recovering the word from a path, labels and the rank function -/
theorem map_toLetter_rankFun {k : ℕ} (l : List (Letter ι)) (n : ℕ) (hn : l.length = n)
    (hN : (offs l).length = 2 * k) (p : Paths k) (lab : Fin (2 * k) → ι)
    (hlab : ∀ r : Fin (2 * k), lab r = ((offs l)[r.1]'(by rw [hN]; exact r.2)).1)
    (hup : ∀ r : Fin (2 * k), upAt p r.1 = ((offs l)[r.1]'(by rw [hN]; exact r.2)).2) :
    (List.ofFn (rankFun l n (2 * k))).map (toLetter p lab) = l := by
  have hf := fill_rankFrom l []
  simp only [List.length_nil, List.nil_append] at hf
  conv_rhs => rw [← hf]
  rw [← map_ofFn_rankFun l n (2 * k) hn hN, fill, List.map_map]
  apply List.map_congr_left
  intro o _
  rcases o with _ | r
  · rfl
  · simp only [Function.comp, toLetter, Option.map_some, Option.map_some, Option.bind_some]
    rw [List.getElem?_eq_getElem (by rw [hN]; exact r.2)]
    simp only [Option.some.injEq]
    exact Prod.ext (hlab r) (hup r)


/-- A word whose final state has grade zero comes from a certified triple. -/
theorem exists_triple {κ : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) (b : κ)
    (n0 : ι) (j : ℕ) (l1 l2 : List (Letter ι)) (hl1 : l1.length = j) (hl2 : l2.length = j)
    (a : ℂ) (q : ℝ)
    (h : evalL c ξ l2 (mulState d qφ b (evalL c ξ l1 (some (0, c n0, ξ n0)))) = some (0, a, q)) :
    ∃ (k : ℕ) (p : Paths k) (lab : Fin (2 * k) → ι) (v : Fin (2 * j) → Option (Fin (2 * k))),
      v ∈ words j k ∧ ((List.ofFn v).take j).map (toLetter p lab) = l1 ∧
        ((List.ofFn v).drop j).map (toLetter p lab) = l2 ∧ (offs (l1 ++ l2)).length = 2 * k := by
  obtain ⟨h1, h2⟩ := dyck_of_mid c ξ d qφ b n0 l1 l2 a q 0 h rfl
  set P := dyckOfSigns (signs (l1 ++ l2)) h1 h2 with hP
  have hlen : (l1 ++ l2).length = 2 * j := by simp [hl1, hl2]; omega
  have hN : (offs (l1 ++ l2)).length = 2 * P.semilength := by
    rw [← length_signs, ← length_dyckOfSigns _ h1 h2, P.two_mul_semilength_eq_length]
  have hsl : ∀ r : Fin (2 * P.semilength),
      upAt (k := P.semilength) ⟨P, rfl⟩ r.1 =
        ((offs (l1 ++ l2))[r.1]'(by rw [hN]; exact r.2)).2 := by
    intro r
    have hr : r.1 < (signs (l1 ++ l2)).length := by rw [length_signs, hN]; exact r.2
    have := upAt_dyckOfSigns (signs (l1 ++ l2)) h1 h2 r.1 hr
    exact this.trans (by simp [signs])
  let lab : Fin (2 * P.semilength) → ι := fun r => ((offs (l1 ++ l2))[r.1]'(by rw [hN]; exact r.2)).1
  have hrec := map_toLetter_rankFun (k := P.semilength) (l1 ++ l2) (2 * j) hlen hN ⟨P, rfl⟩ lab
    (fun r => rfl) hsl
  refine ⟨P.semilength, ⟨P, rfl⟩, lab, rankFun (l1 ++ l2) (2 * j) (2 * P.semilength),
    rankFun_mem_words _ j _ hlen hN, ?_, ?_, hN⟩
  · rw [List.map_take, hrec, List.take_left' hl1]
  · rw [List.map_drop, hrec, List.drop_left' hl1]


/-- `exists_triple` with the semilength prescribed by the number of off-diagonal letters. -/
theorem exists_triple_k {κ : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) (b : κ)
    (n0 : ι) (j : ℕ) (l1 l2 : List (Letter ι)) (hl1 : l1.length = j) (hl2 : l2.length = j)
    (a : ℂ) (q : ℝ)
    (h : evalL c ξ l2 (mulState d qφ b (evalL c ξ l1 (some (0, c n0, ξ n0)))) = some (0, a, q))
    (k : ℕ) (hk : (offs (l1 ++ l2)).length = 2 * k) :
    ∃ (p : Paths k) (lab : Fin (2 * k) → ι) (v : Fin (2 * j) → Option (Fin (2 * k))),
      v ∈ words j k ∧ ((List.ofFn v).take j).map (toLetter p lab) = l1 ∧
        ((List.ofFn v).drop j).map (toLetter p lab) = l2 := by
  obtain ⟨k', p, lab, v, hv, e1, e2, hk'⟩ := exists_triple c ξ d qφ b n0 j l1 l2 hl1 hl2 a q h
  have : k' = k := by omega
  subst this
  exact ⟨p, lab, v, hv, e1, e2⟩

theorem planeWave_freq_unique {q Q : ℝ} (h : ∀ x, planeWave q x = planeWave Q x) : q = Q := by
  have h1 := hasDerivAt_planeWave q 0
  have h2 := hasDerivAt_planeWave Q 0
  have h3 : planeWave q = planeWave Q := funext h
  rw [h3] at h1
  have := h1.unique h2
  simp only [planeWave, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at this
  have h4 : (q : ℂ) = (Q : ℂ) := by
    have := mul_left_cancel₀ Complex.I_ne_zero this
    simpa using this
  exact_mod_cast h4

/-- the pairing of a state whose grade-zero component is `A e^{iQx}` -/
theorem statePair_of_wave {ι : Type*} [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ)
    (st : Option WState) (A : ℂ) (Q : ℝ) (h0 : ∀ x, stWave st 0 x = A * planeWave Q x) :
    statePair L c ξ st = (L : ℂ) * A * ∑ n, (if Q = ξ n then conj (c n) else 0) := by
  cases st with
  | none =>
      have : A = 0 := by simpa [stWave, planeWave] using (h0 0).symm
      simp [statePair, this]
  | some s =>
      obtain ⟨g, a, q⟩ := s
      by_cases hg : g = 0
      · subst hg
        simp only [stWave, cpw, if_true] at h0
        have hA : a = A := by simpa [planeWave] using h0 0
        by_cases ha : a = 0
        · simp [statePair, ha, ← hA]
        · have hq : q = Q := by
            apply planeWave_freq_unique
            intro x
            have := h0 x
            rw [hA] at this
            by_cases hA0 : A = 0
            · exact absurd (hA ▸ hA0) ha
            · exact mul_left_cancel₀ hA0 this
          simp [statePair, hq, hA]
      · have : A = 0 := by
          simpa [stWave, cpw, Ne.symm hg, planeWave] using (h0 0).symm
        simp [statePair, hg, this]

/-- The value of the term of a certified triple. -/
theorem term_eq_triple {ι κ : Type*} [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (b : κ) (n0 : ι) {j k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (v : Fin (2 * j) → Option (Fin (2 * k))) (hv : v ∈ words j k) :
    statePair L c ξ (evalL c ξ (((List.ofFn v).drop j).map (toLetter p lab))
        (mulState d qφ b (evalL c ξ (((List.ofFn v).take j).map (toLetter p lab))
          (some (0, c n0, ξ n0))))) =
      (L : ℂ) * (c n0 * d b * ((List.ofFn v).map (coefOf c p lab)).prod) *
        (midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v : ℝ) *
        ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then conj (c n) else 0) := by
  have h := triple_word_field c ξ d qφ b n0 p lab v
  rw [statePair_of_wave L c ξ _ ((c n0 * d b * ((List.ofFn v).map (coefOf c p lab)).prod) *
    (midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v : ℝ)) (suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b)]
  · ring
  · intro x
    rw [h]
    simp only []
    rw [midWordAction_raw (qφ b) (xiOf ξ n0 p lab) p v hv x]
    ring

end

end FourierWords
end NlsGge.Hierarchy.Positive
