import NlsGge.Hierarchy.Positive.WordMajorant

/-!
# MO-15 helper: word majorant with the localizing multiplier inserted at the midpoint

Proof-internal helper of `thm:MO-15` (not a spec node).  It is the certified `polarized_word_majorant`
(IN-WORD-SYMBOL) / `derivative_placement_identity` (IN-DERIVATIVE-PLACEMENTS) with one extra
grade-neutral plane-wave letter `e^{iqx}` (a Fourier mode of the multiplier) after the first `j` of the
`2j` letters, as in "The finite word count with the fixed insertion" of

is a subset sum of the balanced augmented tuple `(q, r_0, …, r_{2k+1})` hence has modulus `≤ H`.
Admitted files are imported, not edited.
-/

set_option autoImplicit false

namespace NlsGge.Hierarchy.Positive
namespace WordSymbol

open DerivativePlacement

/-- The actual operator word with the multiplier mode `e^{iqx}` inserted after the first `j` letters. -/
noncomputable def midWordAction {j k : ℕ} (q : ℝ) (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (v : Fin (2 * j) → Option (Fin (2 * k))) : GradedField :=
  ((List.ofFn v).drop j).foldl (fun h letter => letterAction grade xi letter h)
    (fun m x => planeWave q x *
      ((List.ofFn v).take j).foldl (fun h letter => letterAction grade xi letter h)
        (fun m' x' => if m' = 0 then planeWave (xi 0) x' else 0) m x)

/-- Numerical multiplier: letters after the midpoint see the suffix frequency shifted by `q`. -/
noncomputable def midStep {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ) (shift : ℝ)
    (state : ℕ × ℝ) (letter : Option (Fin (2 * k))) : ℕ × ℝ :=
  match letter with
  | none => (state.1,
      -((suffixFrequency xi state.1 + shift) / ((grade state.1 : ℝ) + 1)) * state.2)
  | some _ => (state.1 + 1, state.2)

noncomputable def midMultiplier {j k : ℕ} (q : ℝ) (grade : ℕ → ℕ) (xi : ℕ → ℝ)
    (v : Fin (2 * j) → Option (Fin (2 * k))) : ℝ :=
  (((List.ofFn v).drop j).foldl (midStep grade xi q)
    (((List.ofFn v).take j).foldl (midStep grade xi 0) (0, (1 : ℝ)))).2

/-- Absolute symbols with the midpoint insertion. -/
noncomputable def midAbsoluteSymbols (j k : ℕ) (q : ℝ) (r : Fin (2 * k + 2) → ℝ) : ℝ :=
  ∑ p : Paths k, ∑ v ∈ words j k, |midMultiplier q (grade p) (innerFrequencies r) v|

/-! ### Plane-wave evaluation with a frequency shift -/

theorem letterAction_none_pureWave' {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ) (g : ℕ) (c F : ℝ) :
    letterAction (k := k) grade xi none (pureWave g c F) =
      pureWave g (-(F / ((g : ℝ) + 1)) * c) F := by
  funext m x
  by_cases hm : m = g
  · subst m
    simp only [letterAction]
    have hp : pureWave g c F g = (fun y => (c : ℂ) * planeWave F y) := by
      funext y
      simp [pureWave]
    rw [hp]
    simp only [pureWave, ite_true, eq_self]
    change Complex.I / ((g : ℂ) + 1) * deriv (fun y => (c : ℂ) * planeWave F y) x =
      ((-(F / ((g : ℝ) + 1)) * c : ℝ) : ℂ) * planeWave F x
    rw [((hasDerivAt_planeWave _ x).const_mul (c : ℂ)).deriv]
    push_cast
    have hn : (g : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show (g : ℝ) + 1 ≠ 0 by positivity)
    field_simp
    linear_combination (c : ℂ) * (F : ℂ) * planeWave F x * Complex.I_sq
  · have he : pureWave g c F m = 0 := by
      funext y
      exact ite_eq_right_iff.mpr (fun h => (hm h).elim)
    change Complex.I / ((m : ℂ) + 1) * deriv (pureWave g c F m) x = pureWave g _ F m x
    rw [he]
    simp [pureWave, hm]

theorem letterAction_some_pureWave' {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ) (r : Fin (2 * k))
    (c F : ℝ)
    (hstep : grade (r.val + 1) = grade r.val + 1 ∨ grade r.val = grade (r.val + 1) + 1) :
    letterAction grade xi (some r) (pureWave (grade r.val) c F) =
      pureWave (grade (r.val + 1)) c (F + xi (r.val + 1)) := by
  funext m x
  have hw := planeWave_add F (xi (r.val + 1)) x
  rcases hstep with hu | hd
  · simp only [letterAction, if_pos hu, pureWave]
    cases m with
    | zero => simp only [lowerGrade, pureWave, hu, Nat.succ_ne_zero, Ne.symm (Nat.succ_ne_zero _),
        if_false, mul_zero]
    | succ m =>
      simp only [lowerGrade, pureWave, hu, Nat.add_right_cancel_iff, hw]
      split_ifs <;> ring
  · have hnu : ¬grade (r.val + 1) = grade r.val + 1 := by omega
    simp only [letterAction, if_neg hnu, pureWave, hw]
    have he : m + 1 = grade r.val ↔ m = grade (r.val + 1) := by omega
    simp only [he]
    split_ifs <;> ring

theorem foldl_action_pureWave_shift {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ) (Q : ℝ)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade (r + 1) = grade r + 1 ∨ grade r = grade (r + 1) + 1)
    (l : List (Option (Fin (2 * k)))) (s t : ℕ) (c : ℝ)
    (horder : (l.filterMap id).map Fin.val = List.range' s t) :
    ∃ c' : ℝ,
      l.foldl (midStep grade xi Q) (s, c) = (s + t, c') ∧
      l.foldl (fun h letter => letterAction grade xi letter h)
          (pureWave (grade s) c (suffixFrequency xi s + Q)) =
        pureWave (grade (s + t)) c' (suffixFrequency xi (s + t) + Q) := by
  induction l generalizing s t c with
  | nil =>
      have ht : t = 0 := by simpa using (congrArg List.length horder).symm
      subst t
      exact ⟨c, rfl, rfl⟩
  | cons letter l ih =>
      cases letter with
      | none =>
          have ho : (l.filterMap id).map Fin.val = List.range' s t := horder
          obtain ⟨c', hc', ha⟩ := ih s t
            (-((suffixFrequency xi s + Q) / ((grade s : ℝ) + 1)) * c) ho
          refine ⟨c', ?_, ?_⟩
          · exact hc'
          · simpa only [List.foldl_cons, letterAction_none_pureWave'] using ha
      | some r =>
          cases t with
          | zero => simp at horder
          | succ t =>
              have ho : r.val = s ∧ (l.filterMap id).map Fin.val =
                  List.range' (s + 1) t := by
                simpa only [List.filterMap_cons, id_eq, List.map_cons,
                  List.range'_succ, List.cons.injEq] using horder
              obtain ⟨c', hc', ha⟩ := ih (s + 1) t c ho.2
              refine ⟨c', ?_, ?_⟩
              · simpa only [List.foldl_cons, midStep, Nat.add_assoc,
                  Nat.add_left_comm, Nat.add_comm] using hc'
              · rw [List.foldl_cons]
                have hs := letterAction_some_pureWave' grade xi r c (suffixFrequency xi r.val + Q)
                  (hstep r.val r.isLt)
                rw [ho.1] at hs
                have h2 : suffixFrequency xi s + Q + xi (s + 1) = suffixFrequency xi (s + 1) + Q := by
                  rw [suffixFrequency_succ]; ring
                rw [hs, h2]
                simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ha


theorem suffixFrequency_add_last' {k : ℕ} (r : Fin (2 * k + 2) → ℝ) :
    suffixFrequency (innerFrequencies r) (2 * k) + r (Fin.last (2 * k + 1)) = ∑ i, r i := by
  have hs : suffixFrequency (innerFrequencies r) (2 * k) =
      ∑ i : Fin (2 * k + 1), r i.castSucc := by
    rw [suffixFrequency, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (i : ℕ) < 2 * k + 2 := by omega
    simp only [innerFrequencies, dite_eq_left hi]
    rfl
  rw [hs, ← Fin.sum_univ_castSucc]

theorem planeWave_mul_pureWave (q : ℝ) (g : ℕ) (c F : ℝ) :
    (fun m x => planeWave q x * pureWave g c F m x) = pureWave g c (F + q) := by
  funext m x
  simp only [pureWave]
  split_ifs
  · rw [add_comm F q, planeWave_add]; ring
  · simp

theorem midWord_split {j k : ℕ} (v : Fin (2 * j) → Option (Fin (2 * k))) (hv : v ∈ words j k) :
    ∃ t1 : ℕ, t1 ≤ 2 * k ∧
      (((List.ofFn v).take j).filterMap id).map Fin.val = List.range' 0 t1 ∧
      (((List.ofFn v).drop j).filterMap id).map Fin.val = List.range' t1 (2 * k - t1) := by
  have hv' : (List.ofFn v).filterMap id = List.finRange (2 * k) := (Finset.mem_filter.mp hv).2
  have hmap : ((List.ofFn v).filterMap id).map Fin.val = List.range' 0 (2 * k) := by
    rw [hv']; apply List.ext_getElem <;> simp
  set L := List.ofFn v with hL
  have hmap2 : ((L.take j ++ L.drop j).filterMap id).map Fin.val = List.range' 0 (2 * k) := by
    rw [List.take_append_drop]; exact hmap
  rw [List.filterMap_append, List.map_append] at hmap2
  set t1 := ((L.take j).filterMap id).length with ht1
  have hlen : (((L.take j).filterMap id).map Fin.val).length = t1 := by simp [ht1]
  have hle : t1 ≤ 2 * k := by
    have := congrArg List.length hmap2
    simp only [List.length_append, List.length_map, List.length_range'] at this
    omega
  have hcat : List.range' 0 (2 * k) = List.range' 0 t1 ++ List.range' (0 + t1) (2 * k - t1) := by
    have h := List.range'_append_1 (s := 0) (m := t1) (n := 2 * k - t1)
    rw [show t1 + (2 * k - t1) = 2 * k by omega] at h
    exact h.symm
  rw [hcat] at hmap2
  have := List.append_inj hmap2 (by rw [hlen, List.length_range'])
  exact ⟨t1, hle, this.1, by simpa using this.2⟩

theorem midWord_identity {j k : ℕ} (q : ℝ) (r : Fin (2 * k + 2) → ℝ)
    (hmom : q + ∑ i, r i = 0) (p : Paths k) (v : Fin (2 * j) → Option (Fin (2 * k)))
    (hv : v ∈ words j k) (x : ℝ) :
    planeWave (r (Fin.last (2 * k + 1))) x *
        midWordAction q (grade p) (innerFrequencies r) v 0 x =
      (midMultiplier q (grade p) (innerFrequencies r) v : ℂ) := by
  obtain ⟨t1, ht1, h1, h2⟩ := midWord_split v hv
  have hseed : (fun m x => if m = 0 then planeWave (innerFrequencies r 0) x else (0 : ℂ)) =
      pureWave (grade p 0) 1 (suffixFrequency (innerFrequencies r) 0 + 0) := by
    funext m x
    simp [pureWave, grade_zero p, suffixFrequency_zero]
  obtain ⟨c1, hc1, ha1⟩ := foldl_action_pureWave_shift (grade p) (innerFrequencies r) 0
    (grade_step p) ((List.ofFn v).take j) 0 t1 1 h1
  obtain ⟨c2, hc2, ha2⟩ := foldl_action_pureWave_shift (grade p) (innerFrequencies r) q
    (grade_step p) ((List.ofFn v).drop j) t1 (2 * k - t1) c1 (by simpa using h2)
  have hmid : midWordAction q (grade p) (innerFrequencies r) v =
      ((List.ofFn v).drop j).foldl (fun h letter => letterAction (grade p) (innerFrequencies r) letter h)
        (pureWave (grade p t1) c1 (suffixFrequency (innerFrequencies r) t1 + q)) := by
    unfold midWordAction
    rw [hseed, ha1]
    have hq : (fun m x => planeWave q x *
        pureWave (grade p (0 + t1)) c1 (suffixFrequency (innerFrequencies r) (0 + t1) + 0) m x) =
        pureWave (grade p t1) c1 (suffixFrequency (innerFrequencies r) t1 + q) := by
      simpa only [zero_add, add_zero] using
        planeWave_mul_pureWave q (grade p t1) c1 (suffixFrequency (innerFrequencies r) t1)
    rw [hq]
  have hmult : midMultiplier q (grade p) (innerFrequencies r) v = c2 := by
    unfold midMultiplier
    rw [hc1]
    simp only [zero_add]
    rw [hc2]
  have h2k : t1 + (2 * k - t1) = 2 * k := by omega
  rw [hmid, ha2, h2k, hmult, grade_end p]
  simp only [pureWave, if_true]
  have hz := suffixFrequency_add_last' r
  have hw : planeWave (r (Fin.last (2 * k + 1))) x *
      planeWave (suffixFrequency (innerFrequencies r) (2 * k) + q) x = 1 := by
    rw [← planeWave_add]
    have : r (Fin.last (2 * k + 1)) + (suffixFrequency (innerFrequencies r) (2 * k) + q) = 0 := by
      linarith
    rw [this]; simp [planeWave]
  calc planeWave (r (Fin.last (2 * k + 1))) x *
        ((c2 : ℂ) * planeWave (suffixFrequency (innerFrequencies r) (2 * k) + q) x)
      = (c2 : ℂ) * (planeWave (r (Fin.last (2 * k + 1))) x *
        planeWave (suffixFrequency (innerFrequencies r) (2 * k) + q) x) := by ring
    _ = c2 := by rw [hw, mul_one]


/-! ### The majorant: augmented-tuple subset sums and domination -/

/-- augmented tuple `(q, r_0, …, r_{2k+1})` -/
def augTuple {k : ℕ} (q : ℝ) (r : Fin (2 * k + 2) → ℝ) : Option (Fin (2 * k + 2)) → ℝ
  | none => q
  | some i => r i

theorem sum_augTuple {k : ℕ} (q : ℝ) (r : Fin (2 * k + 2) → ℝ) :
    ∑ o, augTuple q r o = q + ∑ i, r i := by
  rw [Fintype.sum_option]; rfl

theorem sum_abs_augTuple {k : ℕ} (q : ℝ) (r : Fin (2 * k + 2) → ℝ) :
    ∑ o, |augTuple q r o| = |q| + ∑ i, |r i| := by
  rw [Fintype.sum_option]; rfl

theorem suffix_shift_le {k : ℕ} (q : ℝ) (r : Fin (2 * k + 2) → ℝ) (hmom : q + ∑ i, r i = 0)
    (s : ℕ) (hs : s ≤ 2 * k) :
    |suffixFrequency (innerFrequencies r) s| ≤ (|q| + ∑ i, |r i|) / 2 ∧
    |suffixFrequency (innerFrequencies r) s + q| ≤ (|q| + ∑ i, |r i|) / 2 := by
  classical
  have hm : ∑ o, augTuple q r o = 0 := by rw [sum_augTuple]; exact hmom
  have hsum : ∑ o, |augTuple q r o| = |q| + ∑ i, |r i| := sum_abs_augTuple q r
  have hS : suffixFrequency (innerFrequencies r) s =
      ∑ o ∈ (Finset.univ.filter (fun i : Fin (2 * k + 2) => i.val ≤ s)).map Function.Embedding.some,
        augTuple q r o := by
    rw [suffixFrequency_eq_sum r s hs, Finset.sum_map]; rfl
  constructor
  · rw [hS]
    have := abs_sum_subset_le_half (augTuple q r) hm
      ((Finset.univ.filter (fun i : Fin (2 * k + 2) => i.val ≤ s)).map Function.Embedding.some)
    rwa [hsum] at this
  · have h2 : suffixFrequency (innerFrequencies r) s + q = ∑ o ∈ insert none
        ((Finset.univ.filter (fun i : Fin (2 * k + 2) => i.val ≤ s)).map Function.Embedding.some),
        augTuple q r o := by
      rw [Finset.sum_insert (by simp), hS]; simp [augTuple, add_comm]
    rw [h2]
    have := abs_sum_subset_le_half (augTuple q r) hm
      (insert none ((Finset.univ.filter (fun i : Fin (2 * k + 2) => i.val ≤ s)).map
        Function.Embedding.some))
    rwa [hsum] at this

/-- comparison of the shifted multiplier fold with the fold for another label sequence whose suffix
frequencies dominate in modulus -/
theorem foldl_abs_le {k : ℕ} (grade : ℕ → ℕ) (xi xi' : ℕ → ℝ) (shift : ℝ) (N : ℕ)
    (hdom : ∀ s ≤ N, |suffixFrequency xi s + shift| ≤ |suffixFrequency xi' s|)
    (l : List (Option (Fin (2 * k)))) :
    ∀ (s : ℕ) (c c' : ℝ), s + (l.filterMap id).length ≤ N → |c| ≤ |c'| →
      (l.foldl (midStep grade xi shift) (s, c)).1 = s + (l.filterMap id).length ∧
      (l.foldl (scalarStep grade xi') (s, c')).1 = s + (l.filterMap id).length ∧
      |(l.foldl (midStep grade xi shift) (s, c)).2| ≤ |(l.foldl (scalarStep grade xi') (s, c')).2| := by
  induction l with
  | nil => intro s c c' _ h; exact ⟨by simp, by simp, by simpa using h⟩
  | cons letter l ih =>
    intro s c c' hN hc
    cases letter with
    | none =>
      have hN' : s + (l.filterMap id).length ≤ N := by simpa using hN
      have hsN : s ≤ N := by omega
      have hpos : (0 : ℝ) < (grade s : ℝ) + 1 := by positivity
      have hstep : |-((suffixFrequency xi s + shift) / ((grade s : ℝ) + 1)) * c| ≤
          |-(suffixFrequency xi' s / ((grade s : ℝ) + 1)) * c'| := by
        rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_div, abs_div, abs_of_pos hpos]
        exact mul_le_mul (div_le_div_of_nonneg_right (hdom s hsN) hpos.le) hc (abs_nonneg _)
          (by positivity)
      have := ih s (-((suffixFrequency xi s + shift) / ((grade s : ℝ) + 1)) * c)
        (-(suffixFrequency xi' s / ((grade s : ℝ) + 1)) * c') hN' hstep
      simpa [List.foldl_cons, midStep, scalarStep] using this
    | some r =>
      have hlen : ((some r :: l).filterMap id).length = (l.filterMap id).length + 1 := rfl
      have hN' : s + 1 + (l.filterMap id).length ≤ N := by rw [hlen] at hN; omega
      have := ih (s + 1) c c' hN' hc
      rw [hlen]
      simpa [List.foldl_cons, midStep, scalarStep, add_assoc, add_comm, add_left_comm] using this


theorem suffixFrequency_const (H : ℝ) (s : ℕ) :
    suffixFrequency (fun t => if t = 0 then H else 0) s = H := by
  induction s with
  | zero => simp [suffixFrequency_zero]
  | succ s ih => rw [suffixFrequency_succ, ih]; simp

theorem abs_midMultiplier_le {j k : ℕ} (q : ℝ) (r : Fin (2 * k + 2) → ℝ)
    (hmom : q + ∑ i, r i = 0) (p : Paths k) (v : Fin (2 * j) → Option (Fin (2 * k)))
    (hv : v ∈ words j k) :
    |midMultiplier q (grade p) (innerFrequencies r) v| ≤
      |multiplier (grade p) (fun t => if t = 0 then (|q| + ∑ i, |r i|) / 2 else 0) v| := by
  set H : ℝ := (|q| + ∑ i, |r i|) / 2 with hH
  have hH0 : 0 ≤ H := by positivity
  set xi' : ℕ → ℝ := fun t => if t = 0 then H else 0 with hxi'
  obtain ⟨t1, ht1, h1, h2⟩ := midWord_split v hv
  have hl1 : (((List.ofFn v).take j).filterMap id).length = t1 := by
    simpa using congrArg List.length h1
  have hl2 : (((List.ofFn v).drop j).filterMap id).length = 2 * k - t1 := by
    simpa using congrArg List.length h2
  have hd0 : ∀ s ≤ 2 * k, |suffixFrequency (innerFrequencies r) s + 0| ≤
      |suffixFrequency xi' s| := by
    intro s hs
    rw [suffixFrequency_const, abs_of_nonneg hH0, add_zero]
    exact (suffix_shift_le q r hmom s hs).1
  have hdq : ∀ s ≤ 2 * k, |suffixFrequency (innerFrequencies r) s + q| ≤
      |suffixFrequency xi' s| := by
    intro s hs
    rw [suffixFrequency_const, abs_of_nonneg hH0]
    exact (suffix_shift_le q r hmom s hs).2
  obtain ⟨hA1, hB1, hAB⟩ := foldl_abs_le (k := k) (grade p) (innerFrequencies r) xi' 0 (2 * k) hd0
    ((List.ofFn v).take j) 0 1 1 (by rw [hl1]; omega) le_rfl
  set A := ((List.ofFn v).take j).foldl (midStep (grade p) (innerFrequencies r) 0) (0, (1 : ℝ)) with hA
  set B := ((List.ofFn v).take j).foldl (scalarStep (grade p) xi') (0, (1 : ℝ)) with hB
  have hAeq : A = (t1, A.2) := Prod.ext (by rw [hA1, hl1, zero_add]) rfl
  have hBeq : B = (t1, B.2) := Prod.ext (by rw [hB1, hl1, zero_add]) rfl
  obtain ⟨-, -, hAB2⟩ := foldl_abs_le (k := k) (grade p) (innerFrequencies r) xi' q (2 * k) hdq
    ((List.ofFn v).drop j) t1 A.2 B.2 (by rw [hl2]; omega) hAB
  have hfull : multiplier (grade p) xi' v =
      (((List.ofFn v).drop j).foldl (scalarStep (grade p) xi') B).2 := by
    unfold multiplier
    have : (List.ofFn v).foldl (fun state letter => scalarStep (grade p) xi' state letter) (0, (1 : ℝ)) =
        ((List.ofFn v).drop j).foldl (scalarStep (grade p) xi') B := by
      conv_lhs => rw [← List.take_append_drop j (List.ofFn v), List.foldl_append]
    exact congrArg Prod.snd this
  rw [hfull]
  unfold midMultiplier
  rw [← hA]
  rw [hAeq] at *
  rw [hBeq] at *
  exact hAB2


/-- Per-path midpoint majorant: the sum over placement words of one fixed path. -/
theorem midPathSymbols_bound (j k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) (q : ℝ)
    (r : Fin (2 * k + 2) → ℝ) (hmom : q + ∑ i, r i = 0) (p : Paths k) :
    (∑ v ∈ words j k, |midMultiplier q (grade p) (innerFrequencies r) v|) ≤
      (4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * ((|q| + ∑ i, |r i|) / 2) ^ (2 * j - 2 * k) := by
  set H : ℝ := (|q| + ∑ i, |r i|) / 2 with hH
  have hH0 : 0 ≤ H := by positivity
  set xi' : ℕ → ℝ := fun t => if t = 0 then H else 0 with hxi'
  have h := derivative_placement_identity j k hk hkj (grade p) (grade_zero p) (grade_end p)
    (grade_step p) xi'
  dsimp only at h
  have hb := (h.2.2.2 H hH0 (fun s => by
    rw [hxi', suffixFrequency_const, abs_of_nonneg hH0])).1
  have hS : (∑ v ∈ words j k, |midMultiplier q (grade p) (innerFrequencies r) v|) ≤
      ∑ v ∈ words j k, |multiplier (grade p) xi' v| :=
    Finset.sum_le_sum fun v hv => abs_midMultiplier_le q r hmom p v hv
  simpa only [show 2 * j - 2 * k + k = 2 * j - k by omega] using hS.trans hb

theorem midAbsoluteSymbols_bound (j k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) (q : ℝ)
    (r : Fin (2 * k + 2) → ℝ) (hmom : q + ∑ i, r i = 0) :
    midAbsoluteSymbols j k q r ≤
      (16 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * ((|q| + ∑ i, |r i|) / 2) ^ (2 * j - 2 * k) := by
  set H : ℝ := (|q| + ∑ i, |r i|) / 2 with hH
  have hH0 : 0 ≤ H := by positivity
  set xi' : ℕ → ℝ := fun t => if t = 0 then H else 0 with hxi'
  have hpath (p : Paths k) := midPathSymbols_bound j k hk hkj q r hmom p
  have hc : (Fintype.card (Paths k) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast card_paths_le k
  calc midAbsoluteSymbols j k q r
      ≤ ∑ _p : Paths k, (4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k) :=
        Finset.sum_le_sum fun p _ => hpath p
    _ = (Fintype.card (Paths k) : ℝ) *
        ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ k * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((4 : ℝ) ^ k * (4 : ℝ) ^ k) * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

end WordSymbol

/-- Midpoint-insertion word majorant (proof-internal helper of `thm:MO-15`). -/
theorem midpoint_word_majorant
    (j k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) (q : ℝ)
    (r : Fin (2 * k + 2) → ℝ) (hmomentum : q + ∑ i, r i = 0) :
    let H : ℝ := (|q| + ∑ i, |r i|) / 2
    (∀ p : WordSymbol.Paths k, ∀ v ∈ DerivativePlacement.words j k, ∀ x : ℝ,
      DerivativePlacement.planeWave (r (Fin.last (2 * k + 1))) x *
          WordSymbol.midWordAction q (WordSymbol.grade p) (WordSymbol.innerFrequencies r) v 0 x =
        (WordSymbol.midMultiplier q (WordSymbol.grade p) (WordSymbol.innerFrequencies r) v : ℂ)) ∧
    WordSymbol.midAbsoluteSymbols j k q r ≤
      (16 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k) :=
  ⟨fun p v hv x => WordSymbol.midWord_identity q r hmomentum p v hv x,
    WordSymbol.midAbsoluteSymbols_bound j k hk hkj q r hmomentum⟩

end NlsGge.Hierarchy.Positive
