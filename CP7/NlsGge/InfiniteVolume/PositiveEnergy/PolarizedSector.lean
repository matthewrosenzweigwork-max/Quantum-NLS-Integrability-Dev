import NlsGge.InfiniteVolume.PositiveEnergy.PolarizedFinite
import NlsGge.InfiniteVolume.PositiveEnergy.FinitePlaneBound

/-!
# MO-15 (W6c, part 4): the polarized sector sum is bounded by the integer-tuple sector sum `sectorT`

Slot-wise version of `sector_le` / `offB_sum_le'`: slot `i` of the reflected tuple
`(n0, ±lab_0, …, ±lab_{2k-1}, -e)` carries its own symmetric majorant `β i`.
-/

set_option autoImplicit false
open scoped ENNReal ComplexConjugate

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.InfiniteVolume

noncomputable section

theorem prod_tup' {S : Finset ℤ} {k : ℕ} (p : Paths k) (n0 : S) (lab : Fin (2 * k) → S) (e : S)
    {M : Type*} [CommMonoid M] (g : Fin (2 * k + 2) → ℤ → M) :
    ∏ i, g i (tup p n0 lab e i) =
      g 0 n0 * (∏ r, g (Fin.castSucc (Fin.succ r)) (sgnLab p lab r)) * g (Fin.last _) (-(e : ℤ)) := by
  unfold tup
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- tuple sector term with slot-dependent majorants (path constant `4^k`) -/
def tupleTermA (L : ℝ) (j k : ℕ) (m : ℤ) (β : Fin (2 * k + 2) → ℤ → ℝ) (n : Fin (2 * k + 2) → ℤ) :
    ℝ≥0∞ :=
  if ∑ i, n i = -m then
    ENNReal.ofReal ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k)) *
      ∏ i, ENNReal.ofReal (β i (n i))
  else 0

theorem polSector_nonneg {L : ℝ} (hL : 0 < L) {S : Finset ℤ} (q w : ℝ) (hw : 0 ≤ w) (j k : ℕ)
    (p : Paths k) (n0 : S) (lab : Fin (2 * k) → S) (α : Fin (2 * k + 2) → S → ℝ)
    (hα : ∀ i n, 0 ≤ α i n) : 0 ≤ polSector L (planeFreq L) q w j k p n0 lab α := by
  unfold polSector
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL.le (hα _ _)) hw)
    (Finset.prod_nonneg fun r _ => hα _ _)) (Finset.sum_nonneg fun e _ => ?_)
  split_ifs
  · have := tripleH_nonneg' q (planeFreq L) n0 lab e
    exact mul_nonneg (hα _ _) (by positivity)
  · exact le_rfl

theorem polSector_le {L : ℝ} (hL : 0 < L) {S : Finset ℤ} {k : ℕ} (α : Fin (2 * k + 2) → S → ℝ)
    (β : Fin (2 * k + 2) → ℤ → ℝ) (hα : ∀ i n, 0 ≤ α i n) (hβ0 : ∀ i n, 0 ≤ β i n)
    (hαβ : ∀ i (n : S), α i n ≤ (Real.sqrt L)⁻¹ * β i (n : ℤ)) (hβe : ∀ i n, β i (-n) = β i n)
    (j : ℕ) (p : Paths k) (m' : ℤ) (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal (∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        polSector L (planeFreq L) (freq L m') w j k p n0 lab α) ≤
      ENNReal.ofReal ((L⁻¹) ^ k * w) * ∑' n : Fin (2 * k + 2) → ℤ, tupleTermA L j k m' β n := by
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hsp : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  have hterm : ∀ (n0 : S) (lab : Fin (2 * k) → S),
      polSector L (planeFreq L) (freq L m') w j k p n0 lab α =
        ∑ e : S, (L * α 0 n0 * w * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r))) *
          (if sfreq (planeFreq L) n0 p lab + freq L m' = planeFreq L e then
            α (Fin.last _) e * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
              tripleH (freq L m') (planeFreq L) n0 lab e ^ (2 * j - 2 * k)) else 0) := by
    intro n0 lab
    unfold polSector
    rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  set Φ : (S × (Fin (2 * k) → S)) × S → (Fin (2 * k + 2) → ℤ) :=
    fun x => tup p x.1.1 x.1.2 x.2 with hΦ
  have hΦinj : Function.Injective Φ := by
    intro x y h
    have := tup_injective p (a₁ := (x.1.1, x.1.2, x.2)) (a₂ := (y.1.1, y.1.2, y.2)) h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Prod.ext this.1 this.2.1) this.2.2
  have hkey : L * ((Real.sqrt L)⁻¹) ^ (2 * k + 2) = (L⁻¹) ^ k := by
    have h2 : ((Real.sqrt L)⁻¹) ^ 2 = L⁻¹ := by rw [inv_pow, hsq]
    rw [pow_add, pow_mul, h2]
    field_simp
  have hpt : ∀ x : (S × (Fin (2 * k) → S)) × S,
      ENNReal.ofReal ((L * α 0 x.1.1 * w * ∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (x.1.2 r)) *
          if sfreq (planeFreq L) x.1.1 p x.1.2 + freq L m' = planeFreq L x.2 then
            α (Fin.last _) x.2 * (4 ^ k * ↑((2 * j - k).choose k) *
              tripleH (freq L m') (planeFreq L) x.1.1 x.1.2 x.2 ^ (2 * j - 2 * k)) else 0) ≤
        ENNReal.ofReal ((L⁻¹) ^ k * w) * tupleTermA L j k m' β (Φ x) := by
    intro x
    obtain ⟨⟨n0, lab⟩, e⟩ := x
    simp only
    by_cases hcon : sfreq (planeFreq L) n0 p lab + freq L m' = planeFreq L e
    · rw [if_pos hcon]
      have hmom := (constraint_iff hL p n0 lab e m').1 hcon
      simp only [hΦ, tupleTermA, if_pos hmom]
      have hH := tripleH_eq (L := L) p n0 lab e m'
      rw [hH]
      set A : ℝ := (4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * tupleH L m' (tup p n0 lab e) ^ (2 * j - 2 * k)
        with hA
      have hA0 : 0 ≤ A := by
        have := tupleH_nonneg L m' (tup p n0 lab e)
        positivity
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hβ0 _ _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [prod_tup' p n0 lab e β]
      have hs0 : 0 ≤ (Real.sqrt L)⁻¹ := by positivity
      have h1 : α 0 n0 ≤ (Real.sqrt L)⁻¹ * β 0 n0 := hαβ 0 n0
      have h2 : α (Fin.last _) e ≤ (Real.sqrt L)⁻¹ * β (Fin.last _) (-(e : ℤ)) := by
        rw [hβe]; exact hαβ _ e
      have h3 : ∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r) ≤
          ((Real.sqrt L)⁻¹) ^ (2 * k) *
            ∏ r : Fin (2 * k), β (Fin.castSucc (Fin.succ r)) (sgnLab p lab r) := by
        have : ∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r) ≤
            ∏ r : Fin (2 * k), ((Real.sqrt L)⁻¹ * β (Fin.castSucc (Fin.succ r)) (sgnLab p lab r)) := by
          refine Finset.prod_le_prod₀ (fun r _ => hα _ _) fun r _ => ?_
          have hb : β (Fin.castSucc (Fin.succ r)) (sgnLab p lab r) =
              β (Fin.castSucc (Fin.succ r)) (lab r) := by
            unfold sgnLab; split_ifs
            · rfl
            · exact hβe _ _
          rw [hb]; exact hαβ _ (lab r)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hP0 : 0 ≤ ∏ r : Fin (2 * k), β (Fin.castSucc (Fin.succ r)) (sgnLab p lab r) :=
        Finset.prod_nonneg fun r _ => hβ0 _ _
      have hPa : 0 ≤ ∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r) :=
        Finset.prod_nonneg fun r _ => hα _ _
      have h12 : α 0 n0 * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r)) * α (Fin.last _) e ≤
          ((Real.sqrt L)⁻¹ * β 0 n0) * (((Real.sqrt L)⁻¹) ^ (2 * k) *
            ∏ r : Fin (2 * k), β (Fin.castSucc (Fin.succ r)) (sgnLab p lab r)) *
            ((Real.sqrt L)⁻¹ * β (Fin.last _) (-(e : ℤ))) := by
        exact mul_le_mul (mul_le_mul h1 h3 hPa (mul_nonneg hs0 (hβ0 _ _))) h2 (hα _ _)
          (mul_nonneg (mul_nonneg hs0 (hβ0 _ _)) (mul_nonneg (pow_nonneg hs0 _) hP0))
      have hLw : 0 ≤ L * w := by positivity
      calc L * α 0 n0 * w * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r)) *
            (α (Fin.last _) e * A)
          = (L * w) * A * (α 0 n0 * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r)) *
              α (Fin.last _) e) := by ring
        _ ≤ (L * w) * A * (((Real.sqrt L)⁻¹ * β 0 n0) * (((Real.sqrt L)⁻¹) ^ (2 * k) *
              ∏ r : Fin (2 * k), β (Fin.castSucc (Fin.succ r)) (sgnLab p lab r)) *
              ((Real.sqrt L)⁻¹ * β (Fin.last _) (-(e : ℤ)))) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = (L⁻¹) ^ k * w * (A * (β 0 n0 * (∏ r : Fin (2 * k),
              β (Fin.castSucc (Fin.succ r)) (sgnLab p lab r)) * β (Fin.last _) (-(e : ℤ)))) := by
            have : L * ((Real.sqrt L)⁻¹) ^ (2 * k + 2) = (L⁻¹) ^ k := hkey
            rw [← this]; ring
    · rw [if_neg hcon]; simp
  have hnn : ∀ x : (S × (Fin (2 * k) → S)) × S,
      0 ≤ (L * α 0 x.1.1 * w * ∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (x.1.2 r)) *
          if sfreq (planeFreq L) x.1.1 p x.1.2 + freq L m' = planeFreq L x.2 then
            α (Fin.last _) x.2 * (4 ^ k * ↑((2 * j - k).choose k) *
              tripleH (freq L m') (planeFreq L) x.1.1 x.1.2 x.2 ^ (2 * j - 2 * k)) else 0 := by
    intro x
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hL.le (hα _ _)) hw)
      (Finset.prod_nonneg fun r _ => hα _ _)) ?_
    split_ifs
    · have := tripleH_nonneg' (freq L m') (planeFreq L) x.1.1 x.1.2 x.2
      exact mul_nonneg (hα _ _) (by positivity)
    · exact le_rfl
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x)]
  calc ∑ x, ENNReal.ofReal _ ≤ ∑ x : (S × (Fin (2 * k) → S)) × S,
        ENNReal.ofReal ((L⁻¹) ^ k * w) * tupleTermA L j k m' β (Φ x) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ENNReal.ofReal ((L⁻¹) ^ k * w) * ∑' x : (S × (Fin (2 * k) → S)) × S,
          tupleTermA L j k m' β (Φ x) := by
        rw [tsum_fintype, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact ENNReal.tsum_comp_le_tsum_of_injective hΦinj _

end

end NlsGge.InfiniteVolume.PositiveEnergy
