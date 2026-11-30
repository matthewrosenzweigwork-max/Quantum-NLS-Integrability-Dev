import NlsGge.InfiniteVolume.PositiveEnergy.TupleMap

/-!
# MO-15 (adapter G1, part 2): one labelled-path sector is bounded by the integer-tuple sector sum
-/

set_option autoImplicit false
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.InfiniteVolume

noncomputable section

/-- unnormalized coefficients of a finite plane `∑_{n∈S} T^{-1/2} cc_n e^{iξ_n x}` -/
def planeCoeff (L : ℝ) (cc : ℤ → ℂ) {S : Finset ℤ} (n : S) : ℂ := ((Real.sqrt L)⁻¹ : ℝ) * cc n

/-- lattice frequencies on `S` -/
def planeFreq (L : ℝ) {S : Finset ℤ} (n : S) : ℝ := freq L n

theorem norm_planeCoeff (L : ℝ) (hL : 0 < L) (cc : ℤ → ℂ) {S : Finset ℤ} (n : S) :
    ‖planeCoeff L cc n‖ = (Real.sqrt L)⁻¹ * ‖cc n‖ := by
  unfold planeCoeff
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem sfreq_eq {L : ℝ} {S : Finset ℤ} {k : ℕ} (p : Paths k) (n0 : S) (lab : Fin (2 * k) → S) :
    sfreq (planeFreq L) n0 p lab = freq L n0 + ∑ r, freq L (sgnLab p lab r) := by
  unfold sfreq planeFreq
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold sgnLab
  split_ifs
  · rfl
  · rw [freq_neg]

theorem constraint_iff {L : ℝ} (hL : 0 < L) {S : Finset ℤ} {k : ℕ} (p : Paths k) (n0 : S)
    (lab : Fin (2 * k) → S) (e : S) (m' : ℤ) :
    sfreq (planeFreq L) n0 p lab + freq L m' = planeFreq L e ↔
      ∑ i, tup p n0 lab e i = -m' := by
  rw [sum_tup p n0 lab e (fun t => t), sfreq_eq]
  unfold planeFreq
  simp only [freq_mul]
  have hc : (2 * Real.pi / L) ≠ 0 := by positivity
  constructor
  · intro h
    have h2 : (2 * Real.pi / L) * (((n0 : ℤ) + ∑ r, sgnLab p lab r + -(e : ℤ) + m' : ℤ) : ℝ) = 0 := by
      push_cast
      rw [← Finset.mul_sum] at h
      linear_combination h
    have := (mul_eq_zero.1 h2).resolve_left hc
    have h3 : ((n0 : ℤ) + ∑ r, sgnLab p lab r + -(e : ℤ) + m' : ℤ) = 0 := by exact_mod_cast this
    omega
  · intro h
    have h3 : (((n0 : ℤ) + ∑ r, sgnLab p lab r + -(e : ℤ)) : ℤ) = -m' := h
    have h4 : (((n0 : ℤ) : ℝ) + ∑ r, ((sgnLab p lab r : ℤ) : ℝ) + -((e : ℤ) : ℝ)) = -(m' : ℝ) := by
      exact_mod_cast h3
    rw [← Finset.mul_sum]
    linear_combination (2 * Real.pi / L) * h4

theorem tripleH_eq {L : ℝ} {S : Finset ℤ} {k : ℕ} (p : Paths k) (n0 : S) (lab : Fin (2 * k) → S)
    (e : S) (m' : ℤ) :
    tripleH (freq L m') (planeFreq L) n0 lab e = tupleH L m' (tup p n0 lab e) := by
  unfold tripleH tupleH
  rw [sum_tup p n0 lab e (fun t => |freq L t|)]
  have : ∀ r, |freq L (sgnLab p lab r)| = |planeFreq L (lab r)| := by
    intro r
    unfold sgnLab planeFreq
    split_ifs
    · rfl
    · rw [freq_neg, abs_neg]
  simp only [this, freq_neg, abs_neg]
  unfold planeFreq
  ring

theorem tripleH_nonneg' {ι : Type*} [Fintype ι] (qb : ℝ) (ξ : ι → ℝ) (n0 : ι) {k : ℕ}
    (lab : Fin (2 * k) → ι) (e : ι) : 0 ≤ tripleH qb ξ n0 lab e := by
  unfold tripleH; positivity

/-- the summand of one labelled-path sector, with the multiplier weight `w` -/
def sectorTerm (L : ℝ) {S : Finset ℤ} (c : S → ℂ) (q w : ℝ) (j k : ℕ) (p : Paths k) (n0 : S)
    (lab : Fin (2 * k) → S) : ℝ :=
  L * ‖c n0‖ * w * (∏ r : Fin (2 * k), ‖c (lab r)‖) *
    ∑ e : S, (if sfreq (planeFreq L) n0 p lab + q = planeFreq L e then
      ‖c e‖ * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
        tripleH q (planeFreq L) n0 lab e ^ (2 * j - 2 * k)) else 0)

theorem sector_le {L : ℝ} (hL : 0 < L) (cc : ℤ → ℂ) {S : Finset ℤ} (β : ℤ → ℝ)
    (hβ : ∀ n, ‖cc n‖ ≤ β n) (hβe : ∀ n, β (-n) = β n) (j k : ℕ) (p : Paths k) (m' : ℤ)
    (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal (∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab) ≤
      ENNReal.ofReal ((L⁻¹) ^ k * w) * ∑' n : Fin (2 * k + 2) → ℤ, tupleTerm L j k m' β n := by
  set c : S → ℂ := planeCoeff L cc with hc
  have hβ0 : ∀ n, 0 ≤ β n := fun n => (norm_nonneg _).trans (hβ n)
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hsp : 0 < Real.sqrt L := Real.sqrt_pos.2 hL
  -- pointwise bound of the summand over the triple
  have hterm : ∀ (n0 : S) (lab : Fin (2 * k) → S),
      sectorTerm L c (freq L m') w j k p n0 lab =
        ∑ e : S, (L * ‖c n0‖ * w * (∏ r : Fin (2 * k), ‖c (lab r)‖)) *
          (if sfreq (planeFreq L) n0 p lab + freq L m' = planeFreq L e then
            ‖c e‖ * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
              tripleH (freq L m') (planeFreq L) n0 lab e ^ (2 * j - 2 * k)) else 0) := by
    intro n0 lab
    unfold sectorTerm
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
      ENNReal.ofReal ((L * ‖c x.1.1‖ * w * ∏ r, ‖c (x.1.2 r)‖) *
          if sfreq (planeFreq L) x.1.1 p x.1.2 + freq L m' = planeFreq L x.2 then
            ‖c x.2‖ * (4 ^ k * ↑((2 * j - k).choose k) *
              tripleH (freq L m') (planeFreq L) x.1.1 x.1.2 x.2 ^ (2 * j - 2 * k)) else 0) ≤
        ENNReal.ofReal ((L⁻¹) ^ k * w) * tupleTerm L j k m' β (Φ x) := by
    intro x
    obtain ⟨⟨n0, lab⟩, e⟩ := x
    simp only
    by_cases hcon : sfreq (planeFreq L) n0 p lab + freq L m' = planeFreq L e
    · rw [if_pos hcon]
      have hmom := (constraint_iff hL p n0 lab e m').1 hcon
      simp only [hΦ, tupleTerm, if_pos hmom]
      have hH := tripleH_eq (L := L) p n0 lab e m'
      rw [hH]
      set A : ℝ := (4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * tupleH L m' (tup p n0 lab e) ^ (2 * j - 2 * k)
        with hA
      have hA0 : 0 ≤ A := by
        have := tupleH_nonneg L m' (tup p n0 lab e)
        positivity
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hβ0 _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [prod_tup p n0 lab e β]
      have h1 : ‖c n0‖ ≤ (Real.sqrt L)⁻¹ * β n0 := by
        rw [hc, norm_planeCoeff L hL]; exact mul_le_mul_of_nonneg_left (hβ _) (by positivity)
      have h2 : ‖c e‖ ≤ (Real.sqrt L)⁻¹ * β (-(e : ℤ)) := by
        rw [hc, norm_planeCoeff L hL, hβe]; exact mul_le_mul_of_nonneg_left (hβ _) (by positivity)
      have h3 : ∏ r : Fin (2 * k), ‖c (lab r)‖ ≤
          ((Real.sqrt L)⁻¹) ^ (2 * k) * ∏ r : Fin (2 * k), β (sgnLab p lab r) := by
        have : ∏ r : Fin (2 * k), ‖c (lab r)‖ ≤ ∏ r : Fin (2 * k), ((Real.sqrt L)⁻¹ * β (sgnLab p lab r)) := by
          refine Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) fun r _ => ?_
          rw [hc, norm_planeCoeff L hL]
          have hb : β (sgnLab p lab r) = β (lab r) := by
            unfold sgnLab; split_ifs
            · rfl
            · exact hβe _
          rw [hb]; exact mul_le_mul_of_nonneg_left (hβ _) (by positivity)
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hP0 : 0 ≤ ∏ r : Fin (2 * k), β (sgnLab p lab r) := Finset.prod_nonneg fun r _ => hβ0 _
      have hs0 : 0 ≤ (Real.sqrt L)⁻¹ := by positivity
      have h12 : ‖c n0‖ * (∏ r : Fin (2 * k), ‖c (lab r)‖) * ‖c e‖ ≤
          ((Real.sqrt L)⁻¹ * β n0) * (((Real.sqrt L)⁻¹) ^ (2 * k) * ∏ r : Fin (2 * k), β (sgnLab p lab r)) *
            ((Real.sqrt L)⁻¹ * β (-(e : ℤ))) := by
        exact mul_le_mul (mul_le_mul h1 h3 (Finset.prod_nonneg fun r _ => norm_nonneg _)
          (mul_nonneg hs0 (hβ0 _))) h2 (norm_nonneg _)
          (mul_nonneg (mul_nonneg hs0 (hβ0 _)) (mul_nonneg (pow_nonneg hs0 _) hP0))
      have hLw : 0 ≤ L * w := by positivity
      calc L * ‖c n0‖ * w * (∏ r : Fin (2 * k), ‖c (lab r)‖) * (‖c e‖ * A)
          = (L * w) * A * (‖c n0‖ * (∏ r : Fin (2 * k), ‖c (lab r)‖) * ‖c e‖) := by ring
        _ ≤ (L * w) * A * (((Real.sqrt L)⁻¹ * β n0) *
              (((Real.sqrt L)⁻¹) ^ (2 * k) * ∏ r : Fin (2 * k), β (sgnLab p lab r)) *
              ((Real.sqrt L)⁻¹ * β (-(e : ℤ)))) :=
            mul_le_mul_of_nonneg_left h12 (by positivity)
        _ = (L⁻¹) ^ k * w * (A * (β n0 * (∏ r : Fin (2 * k), β (sgnLab p lab r)) * β (-(e : ℤ)))) := by
            have : L * ((Real.sqrt L)⁻¹) ^ (2 * k + 2) = (L⁻¹) ^ k := hkey
            rw [← this]; ring
    · rw [if_neg hcon]; simp
  have hnn : ∀ x : (S × (Fin (2 * k) → S)) × S,
      0 ≤ (L * ‖c x.1.1‖ * w * ∏ r, ‖c (x.1.2 r)‖) *
          if sfreq (planeFreq L) x.1.1 p x.1.2 + freq L m' = planeFreq L x.2 then
            ‖c x.2‖ * (4 ^ k * ↑((2 * j - k).choose k) *
              tripleH (freq L m') (planeFreq L) x.1.1 x.1.2 x.2 ^ (2 * j - 2 * k)) else 0 := by
    intro x
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · have := tripleH_nonneg' (freq L m') (planeFreq L) x.1.1 x.1.2 x.2
      positivity
    · exact le_rfl
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x)]
  calc ∑ x, ENNReal.ofReal _ ≤ ∑ x : (S × (Fin (2 * k) → S)) × S,
        ENNReal.ofReal ((L⁻¹) ^ k * w) * tupleTerm L j k m' β (Φ x) := Finset.sum_le_sum fun x _ => hpt x
    _ = ENNReal.ofReal ((L⁻¹) ^ k * w) * ∑' x : (S × (Fin (2 * k) → S)) × S, tupleTerm L j k m' β (Φ x) := by
        rw [tsum_fintype, Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        exact ENNReal.tsum_comp_le_tsum_of_injective hΦinj _

theorem sectorTerm_nonneg {L : ℝ} (hL : 0 < L) {S : Finset ℤ} (c : S → ℂ) (q w : ℝ) (hw : 0 ≤ w)
    (j k : ℕ) (p : Paths k) (n0 : S) (lab : Fin (2 * k) → S) :
    0 ≤ sectorTerm L c q w j k p n0 lab := by
  unfold sectorTerm
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => ?_)
  split_ifs
  · have := tripleH_nonneg' q (planeFreq L) n0 lab e
    positivity
  · exact le_rfl

/-- the hierarchy-`j` tuple sector sum with the full path constant `16^k` -/
def secSum (L : ℝ) (j k : ℕ) (m : ℤ) (β : ℤ → ℝ) : ℝ≥0∞ :=
  ∑' n : Fin (2 * k + 2) → ℤ, if ∑ i, n i = -m then
    ENNReal.ofReal ((16 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k)) *
      ∏ i, ENNReal.ofReal (β (n i))
  else 0

theorem card_mul_tupleTerm_le (L : ℝ) (j k : ℕ) (m : ℤ) (β : ℤ → ℝ) (hβ : ∀ n, 0 ≤ β n) :
    (Fintype.card (Paths k) : ℝ≥0∞) * ∑' n, tupleTerm L j k m β n ≤ secSum L j k m β := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  unfold tupleTerm
  split_ifs
  · rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hc : (Fintype.card (Paths k) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast card_paths_le k
    have hH := tupleH_nonneg L m n
    have h16 : (16 : ℝ) ^ k = 4 ^ k * 4 ^ k := by
      rw [← mul_pow]; norm_num
    rw [h16]
    have h0 : 0 ≤ ((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k) := by positivity
    calc (Fintype.card (Paths k) : ℝ) * ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) *
          tupleH L m n ^ (2 * j - 2 * k))
        = ((Fintype.card (Paths k) : ℝ) * 4 ^ k) *
          (((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k)) := by ring
      _ ≤ (4 ^ k * 4 ^ k) * (((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k)) := by
          gcongr
      _ = _ := by ring
  · simp

theorem offB_sum_le {L : ℝ} (hL : 0 < L) (cc : ℤ → ℂ) {S : Finset ℤ} (β : ℤ → ℝ)
    (hβ : ∀ n, ‖cc n‖ ≤ β n) (hβe : ∀ n, β (-n) = β n) (j : ℕ) (m' : ℤ) (w : ℝ) (hw : 0 ≤ w) :
    ENNReal.ofReal (∑ n0 : S,
        offB L (planeCoeff L cc (S := S)) (planeFreq L) (freq L m') w j n0) ≤
      ∑ k ∈ Finset.Icc 1 j, ENNReal.ofReal ((L⁻¹) ^ k * w) * secSum L j k m' β := by
  have hβ0 : ∀ n, 0 ≤ β n := fun n => (norm_nonneg _).trans (hβ n)
  have hoff : ∀ n0 : S, offB L (planeCoeff L cc (S := S)) (planeFreq L) (freq L m') w j n0 =
      ∑ k ∈ Finset.Icc 1 j, ∑ p : Paths k, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab := by
    intro n0
    unfold offB; unfold offBound
    beta_reduce
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw, sectorTerm]
  simp_rw [hoff]
  rw [Finset.sum_comm]
  have hnn : ∀ k, ∀ p : Paths k, 0 ≤ ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
      sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab :=
    fun k p => Finset.sum_nonneg fun n0 _ => Finset.sum_nonneg fun lab _ =>
      sectorTerm_nonneg hL _ _ _ hw j k p n0 lab
  have hk : ∀ k ∈ Finset.Icc 1 j, ∑ n0 : S, ∑ p : Paths k, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab = ∑ p : Paths k,
          ∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab :=
    fun k _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hk]
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg fun p _ => hnn k p)]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn k p)]
  calc ∑ p : Paths k, ENNReal.ofReal (∑ n0 : S, ∑ lab : Fin (2 * k) → S,
        sectorTerm L (planeCoeff L cc (S := S)) (freq L m') w j k p n0 lab)
      ≤ ∑ p : Paths k, ENNReal.ofReal ((L⁻¹) ^ k * w) * ∑' n, tupleTerm L j k m' β n :=
        Finset.sum_le_sum fun p _ => sector_le hL cc β hβ hβe j k p m' w hw
    _ = ENNReal.ofReal ((L⁻¹) ^ k * w) * ((Fintype.card (Paths k) : ℝ≥0∞) * ∑' n, tupleTerm L j k m' β n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]
    _ ≤ _ := by
        gcongr
        exact card_mul_tupleTerm_le L j k m' β hβ0

end

end NlsGge.InfiniteVolume.PositiveEnergy
