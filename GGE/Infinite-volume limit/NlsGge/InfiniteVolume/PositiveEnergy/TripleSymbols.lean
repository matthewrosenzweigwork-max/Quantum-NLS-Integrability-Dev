import NlsGge.InfiniteVolume.PositiveEnergy.WordToTriple

/-!
# MO-15 adapters (A2): numerical facts about a certified triple (coefficients, frequencies)
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

variable {ι : Type*}

theorem prod_map_filterMap {N : ℕ} {M : Type*} [CommMonoid M] (g : Option (Fin N) → M)
    (hg : g none = 1) (l : List (Option (Fin N))) :
    (l.map g).prod = ((l.filterMap id).map fun r => g (some r)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases a with
      | none => simp [hg, ih]
      | some r => simp [ih]

/-- modulus of the coefficient product of a placement word -/
theorem norm_prod_coefOf (c : ι → ℂ) {j k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (v : Fin (2 * j) → Option (Fin (2 * k))) (hv : v ∈ words j k) :
    ‖((List.ofFn v).map (coefOf c p lab)).prod‖ = ∏ r : Fin (2 * k), ‖c (lab r)‖ := by
  have hv' : (List.ofFn v).filterMap id = List.finRange (2 * k) := (Finset.mem_filter.mp hv).2
  rw [prod_map_filterMap _ rfl, hv', ← Fin.prod_univ_def, norm_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  simp only [coefOf]
  split_ifs <;> simp

/-- suffix frequency of the labelled word -/
theorem suffixFrequency_xiOf (ξ : ι → ℝ) (n0 : ι) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) :
    suffixFrequency (xiOf ξ n0 p lab) (2 * k) =
      ξ n0 + ∑ r : Fin (2 * k), (if upAt p r.1 then ξ (lab r) else -ξ (lab r)) := by
  unfold suffixFrequency
  rw [Finset.sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range
    (fun t => xiOf ξ n0 p lab (t + 1)) (2 * k)]
  simp only [xiOf, if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [r.2]

theorem sum_abs_xiOf (ξ : ι → ℝ) (n0 : ι) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) :
    ∑ t ∈ Finset.range (2 * k + 1), |xiOf ξ n0 p lab t| =
      |ξ n0| + ∑ r : Fin (2 * k), |ξ (lab r)| := by
  rw [Finset.sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range
    (fun t => |xiOf ξ n0 p lab (t + 1)|) (2 * k)]
  simp only [xiOf, if_true, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [r.2, dite_true]
  split_ifs <;> simp

/-- midpoint multiplier depends only on the frequencies of index `≤ N` -/
theorem foldl_midStep_fst {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ) (shift : ℝ)
    (l : List (Option (Fin (2 * k)))) (st : ℕ × ℝ) :
    (l.foldl (midStep grade xi shift) st).1 = st.1 + (l.filterMap id).length := by
  induction l generalizing st with
  | nil => simp
  | cons a l ih =>
      cases a with
      | none => simp [midStep, ih]
      | some r => simp [midStep, ih]; omega

theorem foldl_midStep_congr {k : ℕ} (grade : ℕ → ℕ) (xi xi' : ℕ → ℝ) (shift : ℝ) (N : ℕ)
    (hxi : ∀ t ≤ N, xi t = xi' t) (l : List (Option (Fin (2 * k)))) :
    ∀ st : ℕ × ℝ, st.1 + (l.filterMap id).length ≤ N →
      l.foldl (midStep grade xi shift) st = l.foldl (midStep grade xi' shift) st := by
  induction l with
  | nil => intro st _; rfl
  | cons a l ih =>
      intro st h
      cases a with
      | none =>
          have hs : suffixFrequency xi st.1 = suffixFrequency xi' st.1 := by
            unfold suffixFrequency
            refine Finset.sum_congr rfl fun t ht => hxi t ?_
            have := Finset.mem_range.mp ht
            simp at h
            omega
          simp only [List.foldl_cons, midStep, hs]
          exact ih _ (by simpa using h)
      | some r =>
          simp only [List.foldl_cons, midStep]
          exact ih _ (by simp at h ⊢; omega)

theorem midMultiplier_congr {j k : ℕ} (q : ℝ) (grade : ℕ → ℕ) (xi xi' : ℕ → ℝ)
    (hxi : ∀ t ≤ 2 * k, xi t = xi' t) (v : Fin (2 * j) → Option (Fin (2 * k))) (hv : v ∈ words j k) :
    midMultiplier q grade xi v = midMultiplier q grade xi' v := by
  have hv' : (List.ofFn v).filterMap id = List.finRange (2 * k) := (Finset.mem_filter.mp hv).2
  have hlen : ((List.ofFn v).filterMap id).length = 2 * k := by rw [hv']; simp
  have hsplit : ((List.ofFn v).take j).filterMap id ++ ((List.ofFn v).drop j).filterMap id =
      (List.ofFn v).filterMap id := by
    rw [← List.filterMap_append, List.take_append_drop]
  have hlen2 := congrArg List.length hsplit
  rw [List.length_append] at hlen2
  unfold midMultiplier
  have e1 := foldl_midStep_congr grade xi xi' 0 (2 * k) hxi ((List.ofFn v).take j) (0, 1)
    (by show 0 + _ ≤ _; omega)
  rw [e1]
  have e2 := foldl_midStep_congr grade xi xi' q (2 * k) hxi ((List.ofFn v).drop j)
    (((List.ofFn v).take j).foldl (midStep grade xi' 0) (0, (1 : ℝ)))
    (by rw [foldl_midStep_fst]; show 0 + _ + _ ≤ _; omega)
  rw [e2]

/-- `ξ_{n0} + ∑ ± ξ_{lab}`: the frequency produced by the labelled path -/
def sfreq (ξ : ι → ℝ) (n0 : ι) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) : ℝ :=
  ξ n0 + ∑ r : Fin (2 * k), (if upAt p r.1 then ξ (lab r) else -ξ (lab r))

/-- the half-sum of absolute frequencies of the augmented tuple -/
def tripleH (qb : ℝ) (ξ : ι → ℝ) (n0 : ι) {k : ℕ} (lab : Fin (2 * k) → ι) (e : ι) : ℝ :=
  (|qb| + (|ξ n0| + ∑ r : Fin (2 * k), |ξ (lab r)|) + |ξ e|) / 2

/-- the tuple `(q_φ; ξ_{n0}, ±ξ_{lab}, -ξ_e)` of the polarized word -/
def augTuple' (ξ : ι → ℝ) (n0 : ι) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) (e : ι) :
    Fin (2 * k + 2) → ℝ := fun i => if i.1 < 2 * k + 1 then xiOf ξ n0 p lab i.1 else -ξ e

theorem sum_augTuple' (ξ : ι → ℝ) (n0 : ι) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) (e : ι) :
    ∑ i, augTuple' ξ n0 p lab e i = sfreq ξ n0 p lab - ξ e := by
  unfold augTuple'
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < 2 * k + 1 then xiOf ξ n0 p lab t else -ξ e)
    (2 * k + 2), Finset.sum_range_succ]
  have : ∑ t ∈ Finset.range (2 * k + 1), (if t < 2 * k + 1 then xiOf ξ n0 p lab t else -ξ e) =
      ∑ t ∈ Finset.range (2 * k + 1), xiOf ξ n0 p lab t :=
    Finset.sum_congr rfl fun t ht => by simp [Finset.mem_range.mp ht]
  rw [this]
  have h := suffixFrequency_xiOf ξ n0 p lab
  unfold suffixFrequency at h
  rw [h, sfreq]
  simp only [lt_irrefl, ↓reduceIte]
  ring

theorem sum_abs_augTuple' (ξ : ι → ℝ) (n0 : ι) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (e : ι) :
    ∑ i, |augTuple' ξ n0 p lab e i| = |ξ n0| + ∑ r : Fin (2 * k), |ξ (lab r)| + |ξ e| := by
  unfold augTuple'
  have : ∀ i : Fin (2 * k + 2), |(if i.1 < 2 * k + 1 then xiOf ξ n0 p lab i.1 else -ξ e)| =
      (fun t => if t < 2 * k + 1 then |xiOf ξ n0 p lab t| else |ξ e|) i.1 := by
    intro i; by_cases h : i.1 < 2 * k + 1 <;> simp [h]
  simp_rw [this]
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < 2 * k + 1 then |xiOf ξ n0 p lab t| else |ξ e|)
    (2 * k + 2), Finset.sum_range_succ]
  have h2 : ∑ t ∈ Finset.range (2 * k + 1), (if t < 2 * k + 1 then |xiOf ξ n0 p lab t| else |ξ e|) =
      ∑ t ∈ Finset.range (2 * k + 1), |xiOf ξ n0 p lab t| :=
    Finset.sum_congr rfl fun t ht => by simp [Finset.mem_range.mp ht]
  rw [h2, sum_abs_xiOf]
  simp

theorem innerFrequencies_augTuple' (ξ : ι → ℝ) (n0 : ι) {k : ℕ} (p : Paths k)
    (lab : Fin (2 * k) → ι) (e : ι) (t : ℕ) (ht : t ≤ 2 * k) :
    innerFrequencies (augTuple' ξ n0 p lab e) t = xiOf ξ n0 p lab t := by
  unfold innerFrequencies augTuple'
  rw [dif_pos (by omega)]
  simp [show t < 2 * k + 1 by omega]

/-- Per-path, per-label bound on the absolute terms of all placement words. -/
theorem sum_words_term_le {κ : Type*} [Fintype ι] (L : ℝ) (hL : 0 ≤ L) (c : ι → ℂ) (ξ : ι → ℝ)
    (d : κ → ℂ) (qφ : κ → ℝ) (b : κ) (n0 : ι) {j k : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j)
    (p : Paths k) (lab : Fin (2 * k) → ι) :
    ∑ v ∈ words j k, ‖(L : ℂ) * (c n0 * d b * ((List.ofFn v).map (coefOf c p lab)).prod) *
        (midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v : ℝ) *
        ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then conj (c n) else 0)‖ ≤
      L * ‖c n0‖ * ‖d b‖ * (∏ r : Fin (2 * k), ‖c (lab r)‖) *
        ∑ e, (if sfreq ξ n0 p lab + qφ b = ξ e then
          ‖c e‖ * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
            tripleH (qφ b) ξ n0 lab e ^ (2 * j - 2 * k)) else 0) := by
  set S : ℝ := ∑ n, (if sfreq ξ n0 p lab + qφ b = ξ n then ‖c n‖ else 0) with hS
  have hnorm : ∀ v ∈ words j k, ‖(L : ℂ) * (c n0 * d b * ((List.ofFn v).map (coefOf c p lab)).prod) *
        (midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v : ℝ) *
        ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then conj (c n) else 0)‖ ≤
      (L * ‖c n0‖ * ‖d b‖ * (∏ r : Fin (2 * k), ‖c (lab r)‖)) *
        (|midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v| * S) := by
    intro v hv
    have hsf : suffixFrequency (xiOf ξ n0 p lab) (2 * k) = sfreq ξ n0 p lab :=
      suffixFrequency_xiOf ξ n0 p lab
    simp only [norm_mul, norm_prod_coefOf c p lab v hv]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL]
    have hsum : ‖∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then conj (c n) else (0 : ℂ))‖ ≤ S := by
      rw [hsf]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      split_ifs <;> simp
    have h0 : 0 ≤ ‖c n0‖ * ‖d b‖ := by positivity
    calc _ ≤ L * (‖c n0‖ * ‖d b‖ * ∏ r : Fin (2 * k), ‖c (lab r)‖) *
          |midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v| * S := by gcongr
      _ = _ := by ring
  have hS2 : (∑ v ∈ words j k, |midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v|) * S ≤
      ∑ e, (if sfreq ξ n0 p lab + qφ b = ξ e then
          ‖c e‖ * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
            tripleH (qφ b) ξ n0 lab e ^ (2 * j - 2 * k)) else 0) := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hc : sfreq ξ n0 p lab + qφ b = ξ e
    · simp only [hc, if_true]
      have hmom : qφ b + ∑ i, augTuple' ξ n0 p lab e i = 0 := by
        rw [sum_augTuple']; linarith
      have hb := midPathSymbols_bound j k hk hkj (qφ b) (augTuple' ξ n0 p lab e) hmom p
      rw [sum_abs_augTuple'] at hb
      have hcong : ∑ v ∈ words j k, |midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v| =
          ∑ v ∈ words j k, |midMultiplier (qφ b) (grade p)
            (innerFrequencies (augTuple' ξ n0 p lab e)) v| :=
        Finset.sum_congr rfl fun v hv => by
          rw [midMultiplier_congr (qφ b) (grade p) (xiOf ξ n0 p lab)
            (innerFrequencies (augTuple' ξ n0 p lab e))
            (fun t ht => (innerFrequencies_augTuple' ξ n0 p lab e t ht).symm) v hv]
      rw [hcong]
      have : tripleH (qφ b) ξ n0 lab e = (|qφ b| + (|ξ n0| + ∑ r : Fin (2 * k), |ξ (lab r)| + |ξ e|)) / 2 := by
        unfold tripleH; ring
      rw [this]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    · simp [hc]
  calc ∑ v ∈ words j k, _ ≤ ∑ v ∈ words j k, (L * ‖c n0‖ * ‖d b‖ * (∏ r : Fin (2 * k), ‖c (lab r)‖)) *
        (|midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v| * S) := Finset.sum_le_sum hnorm
    _ = (L * ‖c n0‖ * ‖d b‖ * (∏ r : Fin (2 * k), ‖c (lab r)‖)) *
        ((∑ v ∈ words j k, |midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v|) * S) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left hS2
        positivity

end

end FourierWords
end NlsGge.Hierarchy.Positive
