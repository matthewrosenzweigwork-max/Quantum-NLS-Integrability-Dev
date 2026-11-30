import NlsGge.Signed.ScalarRemainderTailsSummed
import NlsGge.Signed.ScalarRemainderTailsHomogBound
import NlsGge.Signed.ScalarRemainderTailsEntireAbstract

/-!
# FP-10 clause (3): the summed remainder is real entire on `X_{S,s,L}` (hard-chain, round 39)


multilinear maps (`homCMM`, jets); each is bounded by its single-degree word sector (`homCMM_bound`, the certified word
estimate restricted to one degree); the certified uniform tail (first conjunct of `uniform_tail_periodic`) with a
family supported in one degree gives ball bounds uniform in the degree; real polarization (`abs_sum_perm_le`) with
`n^n/n! ≤ e^n` gives the coefficient norms; the absolutely summable double series gives the sum
(`hasFPowerSeriesOnBall_top`).  `L ≥ 1` directly; `0 < L < 1` by the exact rescaling (`remainder_rescale`).
-/

set_option autoImplicit false
open scoped ENNReal ContDiff
open Finset

namespace NlsGge.Signed.Periodic.ScalarTails

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
open NlsGge.Hierarchy.Positive.WordSymbol NlsGge.Signed

noncomputable section

section Carrier

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
  (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r) {s : ℝ} {L : ℝ} (hL : 0 < L)

include hp in
/-- the degree-`n` component of `R_{j,L}` on `X_{S,s,L}` -/
def homXS (j n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => WeightedCircle (sobolevWeight S hSpos s) L) ℝ :=
  (homCMM (by linarith) hb (isConvexReference_factorialWeight p b) s hL j n).compContinuousLinearMap
    (fun _ => inclFCLM (by linarith) hcS hlow hSpos s L)

theorem homXS_diag (j n : ℕ) (y : WeightedCircle (sobolevWeight S hSpos s) L) :
    homXS hp hb hcS hlow hSpos hL j n (fun _ => y) =
      homCMM (by linarith) hb (isConvexReference_factorialWeight p b) s hL j n
        (fun _ => inclFCLM (by linarith) hcS hlow hSpos s L y) := rfl

theorem homXS_zero (j n : ℕ) (hn : ∀ k, 1 ≤ k → k ≤ j → n ≠ 2 * k + 2)
    (y : WeightedCircle (sobolevWeight S hSpos s) L) : homXS hp hb hcS hlow hSpos hL j n (fun _ => y) = 0 := by
  rw [homXS_diag]
  exact homCMM_zero _ hb _ s hL j n hn _

theorem remXS_eq_sum (j : ℕ) (y : WeightedCircle (sobolevWeight S hSpos s) L) :
    remXS S hSpos s L j y = ∑ n ∈ Finset.range (2 * j + 3), homXS hp hb hcS hlow hSpos hL j n (fun _ => y) := by
  have hp0 : 0 < p := by linarith
  have h1 := congrFun (remainderXS_eq hp0 hb hcS hlow hSpos s hL j) y
  rw [show remXS S hSpos s L j y = _ from h1,
    weightedRemainder_eq_sum_homCMM hp0 hb _ s hL j (inclFCLM hp0 hcS hlow hSpos s L y)]
  set D := (remPoly j).totalDegree
  have hz1 : ∀ n, D < n → homXS hp hb hcS hlow hSpos hL j n (fun _ => y) = 0 := fun n hn => by
    rw [homXS_diag]; exact homCMM_diag_eq_zero _ hb _ s hL j n hn _
  have hz2 : ∀ n, 2 * j + 3 ≤ n → homXS hp hb hcS hlow hSpos hL j n (fun _ => y) = 0 := fun n hn =>
    homXS_zero hp hb hcS hlow hSpos hL j n (fun k _ hk => by omega) y
  have e1 : ∑ n ∈ Finset.range (D + 1), homXS hp hb hcS hlow hSpos hL j n (fun _ => y) =
      ∑ n ∈ Finset.range (D + 1 + (2 * j + 3)), homXS hp hb hcS hlow hSpos hL j n (fun _ => y) :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun n hn hn' => hz1 n (by
      simp only [Finset.mem_range] at hn hn'; omega)
  have e2 : ∑ n ∈ Finset.range (2 * j + 3), homXS hp hb hcS hlow hSpos hL j n (fun _ => y) =
      ∑ n ∈ Finset.range (D + 1 + (2 * j + 3)), homXS hp hb hcS hlow hSpos hL j n (fun _ => y) :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun n hn hn' => hz2 n (by
      simp only [Finset.mem_range] at hn hn'; omega)
  exact e1.trans e2.symm

/-- the single-degree sector majorant of `p_{j,n}` -/
theorem homXS_term_le (j n : ℕ) (y : WeightedCircle (sobolevWeight S hSpos s) L)
    (β : (k : ℕ) → Paths k → Fin (2 * k + 2) → ℤ → ℝ)
    (hβ : ∀ k x, 2 * k + 2 = n → β k x = fun _ t => max ‖(y : ℤ → ℂ) t‖ ‖(y : ℤ → ℂ) (-t)‖) :
    ENNReal.ofReal |homXS hp hb hcS hlow hSpos hL j n (fun _ => y)| ≤
      ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) * ∑ x : Paths k, sectorT j k L 0 (β k x) := by
  have hp0 : 0 < p := by linarith
  by_cases hk : ∃ k, 1 ≤ k ∧ k ≤ j ∧ n = 2 * k + 2
  · obtain ⟨k, hk1, hkj, rfl⟩ := hk
    rw [homXS_diag]
    have hb' := homCMM_bound hp0 hb (isConvexReference_factorialWeight p b) s hL j k hk1 hkj
      (inclFCLM hp0 hcS hlow hSpos s L y)
    rw [inclFCLM_coe] at hb'
    refine hb'.trans (le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k => ENNReal.ofReal ((L ^ k)⁻¹) *
      ∑ x : Paths k, sectorT j k L 0 (β k x)) (fun _ _ => bot_le) (Finset.mem_Icc.2 ⟨hk1, hkj⟩)))
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hβ k x rfl]
  · push_neg at hk
    rw [homXS_zero hp hb hcS hlow hSpos hL j n (fun k h1 h2 h3 => hk k h1 h2 h3) y, abs_zero,
      ENNReal.ofReal_zero]
    exact bot_le

end Carrier

theorem sectorT_zero (j k : ℕ) (L : ℝ) (m : ℤ) : sectorT j k L m (fun _ _ => 0) = 0 := by
  unfold sectorT
  refine ENNReal.tsum_eq_zero.2 fun n => ?_
  split_ifs
  · rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp), mul_zero]
  · rfl

variable {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {S : ℝ → ℝ} {cS : ℝ} (hcS : 0 < cS)
  (hlow : ∀ r, cS * factorialSymbol p b r ≤ S r) (hSpos : ∀ r, 0 < S r)
  {B : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (haB : ∀ j, a j ≤ B * factorialWeight p b j)
  {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)

include hp hb hcS hlow ha0 haB hs1 hs2 in
/-- **FP-10 clause (3), entire series, `L ≥ 1`** -/
theorem entire_XS_ge_one (κ : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j) {L : ℝ} (hL1 : 1 ≤ L) :
    ∃ P : FormalMultilinearSeries ℝ (WeightedCircle (sobolevWeight S hSpos s) L) ℝ,
      HasFPowerSeriesOnBall (fun c => ∑' j : ℕ, κ j * remXS S hSpos s L j c) P 0 ⊤ := by
  have hp0 : 0 < p := by linarith
  have hL : 0 < L := by linarith
  have hF := isConvexReference_factorialWeight p b
  set Mx := fun j n => homXS hp hb hcS hlow hSpos (s := s) hL j n with hMx
  -- (U): degree-wise ball bounds
  have hU : ∀ r : ℝ, 0 ≤ r → ∃ K : ℝ, ∀ (n : ℕ) (y : WeightedCircle (sobolevWeight S hSpos s) L),
      ‖y‖ ≤ r → ∑' j : ℕ, ENNReal.ofReal (a j * |Mx j n (fun _ => y)|) ≤ ENNReal.ofReal K := by
    intro r _
    obtain ⟨⟨T, hT⟩, _⟩ := uniform_tail_periodic hp hb hF (s := s) (by linarith) hs2 (B := B)
      (fun j => ⟨ha0 j, haB j⟩) 4 (Real.sqrt (2 * cS⁻¹) * max r 1) (by norm_num)
    refine ⟨T, fun n y hy => ?_⟩
    set bc : ℤ → ℝ := fun t => max ‖(y : ℤ → ℂ) t‖ ‖(y : ℤ → ℂ) (-t)‖ with hbc
    have hslot := slot_ball_XS hp0 hcS hlow hSpos s r y (hy.trans (le_max_left _ _))
    set β : (k : ℕ) → Paths k → Fin (2 * k + 2) → ℤ → ℝ :=
      fun k _ _ t => if 2 * k + 2 = n then bc t else 0 with hβ
    refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
      (hT 0 L hL1 (fun k => Paths k) (fun k => by
          have := card_paths_le k
          calc (Fintype.card (Paths k) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast this
            _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
        β (fun k x i t => by
          simp only [hβ]; split_ifs
          · exact le_trans (norm_nonneg _) (le_max_left _ _)
          · exact le_rfl)
        (fun k x i => by
          simp only [hβ]
          split_ifs
          · exact hslot
          · simp))
    rw [ENNReal.ofReal_mul (ha0 j)]
    have hG := mul_le_mul' (le_refl (ENNReal.ofReal (a j)))
      (homXS_term_le hp hb hcS hlow hSpos hL j n y β (fun k x hk => by
        funext i t; simp only [hβ, if_pos hk, hbc]))
    by_cases hj : 0 < j
    · simp only [if_pos hj]; exact hG
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [lt_irrefl, if_false]
      refine hG.trans (le_of_eq ?_)
      simp
  -- (Tot): the absolute double series
  have hTot : ∀ y : WeightedCircle (sobolevWeight S hSpos s) L, ∃ K : ℝ, ∑' j : ℕ, ENNReal.ofReal
      (a j * ∑ n ∈ Finset.range (2 * j + 3), |Mx j n (fun _ => y)|) ≤ ENNReal.ofReal K := by
    intro y
    obtain ⟨⟨T, hT⟩, _⟩ := uniform_tail_periodic hp hb hF (s := s) (by linarith) hs2 (B := B)
      (fun j => ⟨ha0 j, haB j⟩) 4 (Real.sqrt (2 * cS⁻¹) * max ‖y‖ 1) (by norm_num)
    refine ⟨T, ?_⟩
    set bc : ℤ → ℝ := fun t => max ‖(y : ℤ → ℂ) t‖ ‖(y : ℤ → ℂ) (-t)‖ with hbc
    have hslot := slot_ball_XS hp0 hcS hlow hSpos s ‖y‖ y (le_max_left _ _)
    refine le_trans (ENNReal.tsum_le_tsum fun j => ?_)
      (hT 0 L hL1 (fun k => Paths k) (fun k => by
          have := card_paths_le k
          calc (Fintype.card (Paths k) : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast this
            _ ≤ (4 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega))
        (fun k _ _ t => bc t) (fun k x i t => le_trans (norm_nonneg _) (le_max_left _ _))
        (fun k x i => hslot))
    -- the range sum is the sum over the degrees `2k+2`, `1 ≤ k ≤ j`
    have himg : ∑ n ∈ Finset.range (2 * j + 3), |Mx j n (fun _ => y)| =
        ∑ k ∈ Icc 1 j, |Mx j (2 * k + 2) (fun _ => y)| := by
      rw [← Finset.sum_image (f := fun n => |Mx j n (fun _ => y)|) (g := fun k => 2 * k + 2)
        (fun k₁ _ k₂ _ h => by simp only at h; omega)]
      symm
      refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
        rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [homXS_zero hp hb hcS hlow hSpos hL j n (fun k h1 h2 h3 => hn'
          (Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, h3.symm⟩)) y, abs_zero]
    rw [himg, ENNReal.ofReal_mul (ha0 j), ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    have hk : ∀ k ∈ Icc 1 j, ENNReal.ofReal |Mx j (2 * k + 2) (fun _ => y)| ≤
        ENNReal.ofReal ((L ^ k)⁻¹) * ∑ _x : Paths k, sectorT j k L 0 (fun _ t => bc t) := by
      intro k hk
      rw [homXS_diag]
      rw [Finset.mem_Icc] at hk
      have hb' := homCMM_bound hp0 hb hF s hL j k hk.1 hk.2 (inclFCLM hp0 hcS hlow hSpos s L y)
      rw [inclFCLM_coe] at hb'
      exact hb'
    have hG := mul_le_mul' (le_refl (ENNReal.ofReal (a j))) (Finset.sum_le_sum hk)
    by_cases hj : 0 < j
    · simp only [if_pos hj]; exact hG
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [lt_irrefl, if_false]
      refine hG.trans (le_of_eq ?_)
      simp
  exact ⟨_, hasFPowerSeriesOnBall_top Mx κ a hκ hU (remXS S hSpos s L)
    (fun j y => remXS_eq_sum hp hb hcS hlow hSpos hL j y)
    (fun j n y hn => homXS_zero hp hb hcS hlow hSpos hL j n (fun k _ hk => by omega) y) hTot⟩

include hp hb hcS hlow ha0 haB hs1 hs2 in
/-- **FP-10 clause (3), entire series**, every period `L > 0` (`L < 1` by exact rescaling). -/
theorem entire_XS (κ : ℕ → ℝ) (hκ : ∀ j, |κ j| ≤ a j) {L : ℝ} (hL : 0 < L) :
    ∃ P : FormalMultilinearSeries ℝ (WeightedCircle (sobolevWeight S hSpos s) L) ℝ,
      HasFPowerSeriesOnBall (fun c => ∑' j : ℕ, κ j * remXS S hSpos s L j c) P 0 ⊤ := by
  by_cases hL1 : 1 ≤ L
  · exact entire_XS_ge_one hp hb hcS hlow hSpos ha0 haB hs1 hs2 κ hκ hL1
  have hL1' : L ≤ 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hb' : 0 < b / L := div_pos hb hL
  have hlow' : ∀ r, cS * factorialSymbol p (b / L) r ≤ S (r / L) := fun r => by
    rw [factorialSymbol_div_period L hL hp0]; exact hlow _
  set A : ℕ → ℝ := fun j => a j / L ^ (2 * j + 1) with hA
  have hA0 : ∀ j, 0 ≤ A j := fun j => div_nonneg (ha0 j) (pow_nonneg hL.le _)
  have hAB : ∀ j, A j ≤ (B / L) * factorialWeight p (b / L) j := fun j => by
    rw [factorialWeight_div_period L hL]
    calc A j ≤ (B * factorialWeight p b j) / L ^ (2 * j + 1) :=
          div_le_div_of_nonneg_right (haB j) (pow_nonneg hL.le _)
      _ = (B / L) * (factorialWeight p b j / L ^ (2 * j)) := by rw [pow_succ]; field_simp
  set κ' : ℕ → ℝ := fun j => κ j / L ^ (2 * j + 1) with hκ'
  have hκA : ∀ j, |κ' j| ≤ A j := fun j => by
    rw [hκ', abs_div, abs_of_pos (pow_pos hL _)]
    exact div_le_div_of_nonneg_right (hκ j) (pow_nonneg hL.le _)
  obtain ⟨P', hP'⟩ := entire_XS_ge_one hp hb' hcS hlow' (fun r => hSpos (r / L)) hA0 hAB hs1 hs2 κ' hκA
    (le_refl (1 : ℝ))
  set T := rescaleCLM hSpos hs0 hL hL1'
  have hV : ∀ c : WeightedCircle (sobolevWeight S hSpos s) L,
      ∑' j : ℕ, κ j * remXS S hSpos s L j c =
        ∑' j : ℕ, κ' j * remXS (fun r => S (r / L)) (fun r => hSpos (r / L)) s 1 j (T c) := by
    intro c
    refine tsum_congr fun j => ?_
    have h : remXS S hSpos s L j c = (L ^ (2 * j + 1))⁻¹ *
        remXS (fun r => S (r / L)) (fun r => hSpos (r / L)) s 1 j (T c) :=
      congrFun (remainder_rescale hp0 hb hcS hlow hSpos hs0 hL hL1' j) c
    rw [h, hκ']
    simp only
    field_simp
  refine ⟨fun n => (P' n).compContinuousLinearMap (fun _ => T), ?_, ENNReal.zero_lt_top, fun {y} _ => ?_⟩
  · refine (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).ge
    obtain ⟨C, -, hC⟩ := P'.norm_mul_pow_le_of_lt_radius (r := ‖T‖₊ * r)
      (by rw [top_le_iff.1 hP'.r_le]; exact ENNReal.coe_lt_top)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    refine le_trans ?_ (hC n)
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (P' n) (fun _ : Fin n => T)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    calc ‖(P' n).compContinuousLinearMap (fun _ => T)‖ * (r : ℝ) ^ n
        ≤ ‖P' n‖ * ‖T‖ ^ n * (r : ℝ) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖P' n‖ * ((‖T‖₊ * r : NNReal) : ℝ) ^ n := by push_cast; ring
  · have hs := hP'.hasSum (y := T y) (by simp)
    rw [zero_add] at hs ⊢
    rw [hV y]
    exact hs

end

end NlsGge.Signed.Periodic.ScalarTails
