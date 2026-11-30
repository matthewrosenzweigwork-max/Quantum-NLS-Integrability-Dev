import NlsGge.InfiniteVolume.PositiveEnergy.PolarizedWord

/-!
# MO-15 (W6c, part 2): fibre sums of the polarized word derivatives
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff Classical

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

variable {ι κ : Type*}

/-- the per-(path, label) polarized sector term -/
def polSector [Fintype ι] (L : ℝ) (ξ : ι → ℝ) (qb w : ℝ) (j k : ℕ) (p : Paths k) (n0 : ι)
    (lab : Fin (2 * k) → ι) (α : Fin (2 * k + 2) → ι → ℝ) : ℝ :=
  L * α 0 n0 * w * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r)) *
    ∑ e, (if sfreq ξ n0 p lab + qb = ξ e then
      α (Fin.last _) e * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
        tripleH qb ξ n0 lab e ^ (2 * j - 2 * k)) else 0)

theorem sum_words_slot_le [Fintype ι] (L : ℝ) (hL : 0 ≤ L) (ξ : ι → ℝ) (qb w : ℝ) (hw : 0 ≤ w)
    (n0 : ι) {j k : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) (p : Paths k) (lab : Fin (2 * k) → ι)
    (α : Fin (2 * k + 2) → ι → ℝ) (hα : ∀ i n, 0 ≤ α i n) :
    ∑ v ∈ words j k, L * w * |midMultiplier qb (grade p) (xiOf ξ n0 p lab) v| *
        slotG ξ qb n0 p lab α ≤ polSector L ξ qb w j k p n0 lab α := by
  set S : ℝ := ∑ n, (if sfreq ξ n0 p lab + qb = ξ n then α (Fin.last _) n else 0) with hS
  have hsf : suffixFrequency (xiOf ξ n0 p lab) (2 * k) = sfreq ξ n0 p lab :=
    suffixFrequency_xiOf ξ n0 p lab
  have hslot : ∀ v : Fin (2 * j) → Option (Fin (2 * k)),
      slotG ξ qb n0 p lab α = α 0 n0 * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r)) * S := by
    intro v
    unfold slotG; rw [hsf]
  have hP0 : 0 ≤ ∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r) :=
    Finset.prod_nonneg fun r _ => hα _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by split_ifs; exact hα _ _; exact le_rfl
  have hS2 : (∑ v ∈ words j k, |midMultiplier qb (grade p) (xiOf ξ n0 p lab) v|) * S ≤
      ∑ e, (if sfreq ξ n0 p lab + qb = ξ e then
          α (Fin.last _) e * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
            tripleH qb ξ n0 lab e ^ (2 * j - 2 * k)) else 0) := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases hc : sfreq ξ n0 p lab + qb = ξ e
    · simp only [hc, if_true]
      have hmom : qb + ∑ i, augTuple' ξ n0 p lab e i = 0 := by
        rw [sum_augTuple']; linarith
      have hb := midPathSymbols_bound j k hk hkj qb (augTuple' ξ n0 p lab e) hmom p
      rw [sum_abs_augTuple'] at hb
      have hcong : ∑ v ∈ words j k, |midMultiplier qb (grade p) (xiOf ξ n0 p lab) v| =
          ∑ v ∈ words j k, |midMultiplier qb (grade p)
            (innerFrequencies (augTuple' ξ n0 p lab e)) v| :=
        Finset.sum_congr rfl fun v hv => by
          rw [midMultiplier_congr qb (grade p) (xiOf ξ n0 p lab)
            (innerFrequencies (augTuple' ξ n0 p lab e))
            (fun t ht => (innerFrequencies_augTuple' ξ n0 p lab e t ht).symm) v hv]
      rw [hcong]
      have : tripleH qb ξ n0 lab e = (|qb| + (|ξ n0| + ∑ r : Fin (2 * k), |ξ (lab r)| + |ξ e|)) / 2 := by
        unfold tripleH; ring
      rw [this, mul_comm]
      exact mul_le_mul_of_nonneg_left hb (hα _ _)
    · simp [hc]
  have hmain : ∀ v ∈ words j k, L * w * |midMultiplier qb (grade p) (xiOf ξ n0 p lab) v| *
      slotG ξ qb n0 p lab α =
      (L * w * α 0 n0 * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r))) *
        (|midMultiplier qb (grade p) (xiOf ξ n0 p lab) v| * S) := by
    intro v _
    rw [hslot v]; ring
  rw [Finset.sum_congr rfl hmain, ← Finset.mul_sum, ← Finset.sum_mul]
  unfold polSector
  have h0 : 0 ≤ L * w * α 0 n0 * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hL hw) (hα _ _)) hP0
  calc (L * w * α 0 n0 * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r))) *
        ((∑ v ∈ words j k, |midMultiplier qb (grade p) (xiOf ξ n0 p lab) v|) * S)
      ≤ (L * w * α 0 n0 * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r))) *
        ∑ e, (if sfreq ξ n0 p lab + qb = ξ e then
          α (Fin.last _) e * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
            tripleH qb ξ n0 lab e ^ (2 * j - 2 * k)) else 0) := mul_le_mul_of_nonneg_left hS2 h0
    _ = _ := by ring

/-- generic injection argument: a family of nonnegative numbers indexed by word pairs admitting a
certified triple is bounded by the sum over triples of a majorant. -/
theorem sum_fiber_le [Fintype ι] {j k : ℕ} (S : Finset ((Fin j → Letter ι) × (Fin j → Letter ι)))
    (Dn : (Fin j → Letter ι) × (Fin j → Letter ι) → ℝ)
    (G : Paths k → (Fin (2 * k) → ι) → (Fin (2 * j) → Option (Fin (2 * k))) → ℝ)
    (hG : ∀ p lab v, 0 ≤ G p lab v)
    (hex : ∀ x ∈ S, ∃ (p : Paths k) (lab : Fin (2 * k) → ι) (v : Fin (2 * j) → Option (Fin (2 * k))),
      v ∈ words j k ∧ ((List.ofFn v).take j).map (toLetter p lab) = List.ofFn x.1 ∧
        ((List.ofFn v).drop j).map (toLetter p lab) = List.ofFn x.2)
    (hD : ∀ x p lab v, v ∈ words j k → ((List.ofFn v).take j).map (toLetter p lab) = List.ofFn x.1 →
        ((List.ofFn v).drop j).map (toLetter p lab) = List.ofFn x.2 → Dn x ≤ G p lab v) :
    ∑ x ∈ S, Dn x ≤ ∑ p : Paths k, ∑ lab : Fin (2 * k) → ι, ∑ v ∈ words j k, G p lab v := by
  have hex' : ∀ x : S, ∃ t : Paths k × (Fin (2 * k) → ι) × (Fin (2 * j) → Option (Fin (2 * k))),
      t.2.2 ∈ words j k ∧ ((List.ofFn t.2.2).take j).map (toLetter t.1 t.2.1) = List.ofFn x.1.1 ∧
        ((List.ofFn t.2.2).drop j).map (toLetter t.1 t.2.1) = List.ofFn x.1.2 := by
    intro x
    obtain ⟨p, lab, v, hv, e1, e2⟩ := hex x.1 x.2
    exact ⟨(p, lab, v), hv, e1, e2⟩
  choose tf htf using hex'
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
  have hnn : ∀ t : Paths k × (Fin (2 * k) → ι) × (Fin (2 * j) → Option (Fin (2 * k))),
      0 ≤ G t.1 t.2.1 t.2.2 := fun t => hG _ _ _
  calc ∑ x ∈ S, Dn x = ∑ x : S, Dn x.1 := (Finset.sum_coe_sort S _).symm
    _ ≤ ∑ x : S, G (tf x).1 (tf x).2.1 (tf x).2.2 := Finset.sum_le_sum fun x _ =>
        hD x.1 _ _ _ (htf x).1 (htf x).2.1 (htf x).2.2
    _ = ∑ t ∈ Finset.univ.image tf, G t.1 t.2.1 t.2.2 :=
        (Finset.sum_image (f := fun t : Paths k × (Fin (2 * k) → ι) × (Fin (2 * j) → Option (Fin (2 * k))) =>
          G t.1 t.2.1 t.2.2) fun x _ y _ h => hinj h).symm
    _ ≤ ∑ t ∈ (Finset.univ : Finset (Paths k)) ×ˢ (Finset.univ : Finset (Fin (2 * k) → ι)) ×ˢ
          words j k, G t.1 t.2.1 t.2.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
          simp only [Finset.mem_product, Finset.mem_univ, true_and]
          exact (htf x).1
        · intro t _ _; exact hnn t
    _ = ∑ p : Paths k, ∑ lab : Fin (2 * k) → ι, ∑ v ∈ words j k, G p lab v := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_product]

end

end FourierWords
end NlsGge.Hierarchy.Positive
