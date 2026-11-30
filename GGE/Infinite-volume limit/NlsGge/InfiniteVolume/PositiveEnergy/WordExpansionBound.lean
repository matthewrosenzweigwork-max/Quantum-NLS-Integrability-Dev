import NlsGge.InfiniteVolume.PositiveEnergy.TripleSymbols

/-!
# MO-15 adapters (A2): bound of the off-diagonal word sum by the sum over triples

Proof-internal helper of `thm:MO-15`.  For fixed multiplier mode `b` and seed mode `n0`, the sum of the
moduli of the words with at least one off-diagonal letter is at most the explicit majorant
`offBound` (sum over `k ≥ 1`, path `p`, labels, exterior mode).
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff Classical

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

variable {ι κ : Type*}

/-- the explicit majorant of the off-diagonal sector for seed mode `n0` and multiplier mode `b` -/
def offBound [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) (j : ℕ)
    (n0 : ι) (b : κ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 j, ∑ p : Paths k, ∑ lab : Fin (2 * k) → ι,
    L * ‖c n0‖ * ‖d b‖ * (∏ r : Fin (2 * k), ‖c (lab r)‖) *
      ∑ e, (if sfreq ξ n0 p lab + qφ b = ξ e then
        ‖c e‖ * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
          tripleH (qφ b) ξ n0 lab e ^ (2 * j - 2 * k)) else 0)

/-- the term of a word pair -/
def wordTerm [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) (j : ℕ)
    (n0 : ι) (b : κ) (x : (Fin j → Letter ι) × (Fin j → Letter ι)) : ℂ :=
  statePair L c ξ (evalL c ξ (List.ofFn x.2) (mulState d qφ b
    (evalL c ξ (List.ofFn x.1) (some (0, c n0, ξ n0)))))

/-- number of off-diagonal letters of a word pair -/
def offLen {j : ℕ} (x : (Fin j → Letter ι) × (Fin j → Letter ι)) : ℕ :=
  (offs (List.ofFn x.1 ++ List.ofFn x.2)).length

theorem statePair_ne_zero {ι : Type*} [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ)
    (st : Option WState) (h : statePair L c ξ st ≠ 0) : ∃ a q, st = some (0, a, q) := by
  cases st with
  | none => simp [statePair] at h
  | some s =>
      obtain ⟨g, a, q⟩ := s
      by_cases hg : g = 0
      · subst hg; exact ⟨a, q, rfl⟩
      · simp [statePair, hg] at h

theorem offLen_le {j : ℕ} (x : (Fin j → Letter ι) × (Fin j → Letter ι)) : offLen x ≤ 2 * j := by
  unfold offLen offs
  refine (List.length_filterMap_le _ _).trans ?_
  simp; omega

theorem triple_of_ne_zero [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ)
    (j : ℕ) (n0 : ι) (b : κ) (x : (Fin j → Letter ι) × (Fin j → Letter ι))
    (hx : wordTerm L c ξ d qφ j n0 b x ≠ 0) :
    (∃ k, offLen x = 2 * k) ∧ ∀ k, offLen x = 2 * k →
      ∃ (p : Paths k) (lab : Fin (2 * k) → ι) (v : Fin (2 * j) → Option (Fin (2 * k))),
        v ∈ words j k ∧ ((List.ofFn v).take j).map (toLetter p lab) = List.ofFn x.1 ∧
          ((List.ofFn v).drop j).map (toLetter p lab) = List.ofFn x.2 := by
  obtain ⟨a, q, ha⟩ := statePair_ne_zero L c ξ _ hx
  refine ⟨?_, fun k hk => exists_triple_k c ξ d qφ b n0 j _ _ (List.length_ofFn) (List.length_ofFn)
    a q ha k hk⟩
  obtain ⟨k', -, -, -, -, -, -, hk'⟩ := exists_triple c ξ d qφ b n0 j _ _ (List.length_ofFn)
    (List.length_ofFn) a q ha
  exact ⟨k', hk'⟩

theorem fiber_bound [Fintype ι] (L : ℝ) (hL : 0 ≤ L) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ) (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j) :
    ∑ x ∈ Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) =>
        offLen x = 2 * k ∧ wordTerm L c ξ d qφ j n0 b x ≠ 0), ‖wordTerm L c ξ d qφ j n0 b x‖ ≤
      ∑ p : Paths k, ∑ lab : Fin (2 * k) → ι,
        L * ‖c n0‖ * ‖d b‖ * (∏ r : Fin (2 * k), ‖c (lab r)‖) *
          ∑ e, (if sfreq ξ n0 p lab + qφ b = ξ e then
            ‖c e‖ * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
              tripleH (qφ b) ξ n0 lab e ^ (2 * j - 2 * k)) else 0) := by
  set Sk := Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) =>
        offLen x = 2 * k ∧ wordTerm L c ξ d qφ j n0 b x ≠ 0) with hSk
  let G : Paths k × (Fin (2 * k) → ι) × (Fin (2 * j) → Option (Fin (2 * k))) → ℝ := fun t =>
    ‖(L : ℂ) * (c n0 * d b * ((List.ofFn t.2.2).map (coefOf c t.1 t.2.1)).prod) *
        (midMultiplier (qφ b) (grade t.1) (xiOf ξ n0 t.1 t.2.1) t.2.2 : ℝ) *
        ∑ n, (if suffixFrequency (xiOf ξ n0 t.1 t.2.1) (2 * k) + qφ b = ξ n then
          conj (c n) else 0)‖
  have hex : ∀ x : Sk, ∃ t : Paths k × (Fin (2 * k) → ι) × (Fin (2 * j) → Option (Fin (2 * k))),
      t.2.2 ∈ words j k ∧ ((List.ofFn t.2.2).take j).map (toLetter t.1 t.2.1) = List.ofFn x.1.1 ∧
        ((List.ofFn t.2.2).drop j).map (toLetter t.1 t.2.1) = List.ofFn x.1.2 := by
    intro x
    have hx := (Finset.mem_filter.mp x.2).2
    obtain ⟨p, lab, v, hv, e1, e2⟩ :=
      (triple_of_ne_zero L c ξ d qφ j n0 b x.1 hx.2).2 k hx.1
    exact ⟨(p, lab, v), hv, e1, e2⟩
  choose tf htf using hex
  have hG : ∀ x : Sk, ‖wordTerm L c ξ d qφ j n0 b x.1‖ = G (tf x) := by
    intro x
    obtain ⟨hv, e1, e2⟩ := htf x
    unfold wordTerm
    rw [← e1, ← e2]
    exact congrArg norm (term_eq_triple L c ξ d qφ b n0 (tf x).1 (tf x).2.1 (tf x).2.2 hv)
  have hinj : Function.Injective tf := by
    intro x y hxy
    have e1x := (htf x).2.1
    have e2x := (htf x).2.2
    have e1y := (htf y).2.1
    have e2y := (htf y).2.2
    rw [hxy] at e1x e2x
    apply Subtype.ext
    apply Prod.ext
    · exact List.ofFn_injective (e1x.symm.trans e1y)
    · exact List.ofFn_injective (e2x.symm.trans e2y)
  have hnn : ∀ t, 0 ≤ G t := fun t => norm_nonneg _
  calc ∑ x ∈ Sk, ‖wordTerm L c ξ d qφ j n0 b x‖
      = ∑ x : Sk, ‖wordTerm L c ξ d qφ j n0 b x.1‖ := (Finset.sum_coe_sort Sk _).symm
    _ = ∑ x : Sk, G (tf x) := Finset.sum_congr rfl fun x _ => hG x
    _ = ∑ t ∈ Finset.univ.image tf, G t := (Finset.sum_image fun x _ y _ h => hinj h).symm
    _ ≤ ∑ t ∈ (Finset.univ : Finset (Paths k)) ×ˢ (Finset.univ : Finset (Fin (2 * k) → ι)) ×ˢ
          words j k, G t := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
          simp only [Finset.mem_product, Finset.mem_univ, true_and]
          exact (htf x).1
        · intro t _ _; exact hnn t
    _ = ∑ p : Paths k, ∑ lab : Fin (2 * k) → ι, ∑ v ∈ words j k, G (p, lab, v) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_product]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun lab _ => ?_
        exact sum_words_term_le L hL c ξ d qφ b n0 hk hkj p lab

/-- the offdiagonal sector bound for fixed seed and multiplier modes -/
theorem offdiag_sum_bound [Fintype ι] (L : ℝ) (hL : 0 ≤ L) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ) :
    ∑ x ∈ Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
      ‖wordTerm L c ξ d qφ j n0 b x‖ ≤ offBound L c ξ d qφ j n0 b := by
  set E := Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x)
  set S := E.filter (fun x => wordTerm L c ξ d qφ j n0 b x ≠ 0) with hS
  have h1 : ∑ x ∈ E, ‖wordTerm L c ξ d qφ j n0 b x‖ = ∑ x ∈ S, ‖wordTerm L c ξ d qφ j n0 b x‖ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxS
    have : wordTerm L c ξ d qφ j n0 b x = 0 := by
      by_contra h
      exact hxS (Finset.mem_filter.mpr ⟨hx, h⟩)
    simp [this]
  have hmaps : ∀ x ∈ S, offLen x / 2 ∈ Finset.Icc 1 j := by
    intro x hx
    obtain ⟨hxE, hne⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk⟩ := (triple_of_ne_zero L c ξ d qφ j n0 b x hne).1
    have hpos := (Finset.mem_filter.mp hxE).2
    have hle := offLen_le x
    rw [Finset.mem_Icc]
    omega
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold offBound
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hk2 := (Finset.mem_Icc.mp hk).2
  refine le_trans (le_of_eq ?_) (fiber_bound L hL c ξ d qφ j n0 b k hk1 hk2)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, E]
  constructor
  · rintro ⟨⟨hpos, hne⟩, hk'⟩
    obtain ⟨k', hk''⟩ := (triple_of_ne_zero L c ξ d qφ j n0 b x hne).1
    exact ⟨by omega, hne⟩
  · rintro ⟨hlen, hne⟩
    exact ⟨⟨by omega, hne⟩, by omega⟩

end

end FourierWords
end NlsGge.Hierarchy.Positive
