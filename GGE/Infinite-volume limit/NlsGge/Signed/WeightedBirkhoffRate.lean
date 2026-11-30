import NlsGge.Signed.WeightedBirkhoffWeight
import NlsGge.Signed.GeneralWeightSmoothing
import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# IN-WEIGHTED-BIRKHOFF: the `RateData` of a convex reference

`convexRateData` packages `a_n = S(2πn)` (`S = evenSeries sc`, convex reference, `p > 2`) as the
`RateData` of the general-weight orbit smoothing (`GeneralWeightSmoothing`): positivity, evenness,
superpolynomial growth (so `E_s ⊆ h^r` for every `r`) and admissibility of every orbit weight
`√a_n ⟨n⟩^{-s-1}` (from `convexOrbitWeight_admissible`).
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.WeightedAux

open NlsGge.Composition NlsGge.Signed

theorem convex_lower_const {p b : ℝ} (hp : 0 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) :
    ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, η ≤ evenSeries sc r := by
  obtain ⟨B, η, h⟩ := hS
  refine ⟨η, h.2.1, fun r => ?_⟩
  have h1 := factorialSymbol_one_le (b := b) hp r
  have h2 := h.le_evenSeries hp r
  nlinarith [h.2.1]

theorem poly_le_S {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    (m : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, jbr (n : ℝ) ^ m ≤ C * evenSeries sc (2 * Real.pi * (n : ℝ)) := by
  have hpi := Real.pi_pos
  obtain ⟨η, hη, hηS⟩ := convex_lower_const hp hS
  set j : ℕ := ⌈m⌉₊ with hj
  have hmj : m ≤ 2 * (j : ℝ) := by
    have := Nat.le_ceil m
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  obtain ⟨C0, hC0, hgr⟩ := NlsGge.InfiniteVolume.convex_growth hp hb hS j
  have hc2 : 0 < C0 * (2 * Real.pi) ^ (2 * j) := by positivity
  refine ⟨2 ^ j * (η⁻¹ + (C0 * (2 * Real.pi) ^ (2 * j))⁻¹), by positivity, fun n => ?_⟩
  set S : ℝ := evenSeries sc (2 * Real.pi * (n : ℝ)) with hSdef
  have hS1 : η ≤ S := hηS _
  have hS2 : C0 * (2 * Real.pi) ^ (2 * j) * (n : ℝ) ^ (2 * j) ≤ S := by
    have := hgr (2 * Real.pi * (n : ℝ))
    calc _ = C0 * (2 * Real.pi * (n : ℝ)) ^ (2 * j) := by rw [mul_pow]; ring
      _ ≤ S := this
  have hj1 : 1 ≤ jbr (n : ℝ) := one_le_jbr _
  have h1 : jbr (n : ℝ) ^ m ≤ jbr (n : ℝ) ^ ((2 * j : ℕ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hj1
    push_cast; exact hmj
  have h2 : jbr (n : ℝ) ^ ((2 * j : ℕ) : ℝ) = (1 + (n : ℝ) ^ 2) ^ j := by
    rw [Real.rpow_natCast, pow_mul, jbr_sq]
  have h3 : (1 + (n : ℝ) ^ 2) ^ j ≤ 2 ^ j * (1 + (n : ℝ) ^ (2 * j)) := by
    have hle : 1 + (n : ℝ) ^ 2 ≤ 2 * max 1 ((n : ℝ) ^ 2) := by
      rcases le_total 1 ((n : ℝ) ^ 2) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; nlinarith [sq_nonneg (n : ℝ)]
    calc (1 + (n : ℝ) ^ 2) ^ j ≤ (2 * max 1 ((n : ℝ) ^ 2)) ^ j :=
          pow_le_pow_left₀ (by positivity) hle j
      _ = 2 ^ j * max 1 ((n : ℝ) ^ 2) ^ j := mul_pow _ _ _
      _ ≤ 2 ^ j * (1 + (n : ℝ) ^ (2 * j)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_total 1 ((n : ℝ) ^ 2) with h | h
          · rw [max_eq_right h, ← pow_mul]; linarith
          · rw [max_eq_left h, one_pow]
            have := pow_nonneg (sq_nonneg (n : ℝ)) j
            rw [← pow_mul] at this; linarith
  have h4 : 1 + (n : ℝ) ^ (2 * j) ≤ (η⁻¹ + (C0 * (2 * Real.pi) ^ (2 * j))⁻¹) * S := by
    have e1 : 1 ≤ η⁻¹ * S := by
      rw [← div_eq_inv_mul, le_div_iff₀ hη]; linarith
    have e2 : (n : ℝ) ^ (2 * j) ≤ (C0 * (2 * Real.pi) ^ (2 * j))⁻¹ * S := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc2]; linarith
    nlinarith
  calc jbr (n : ℝ) ^ m ≤ (1 + (n : ℝ) ^ 2) ^ j := h2 ▸ h1
    _ ≤ 2 ^ j * (1 + (n : ℝ) ^ (2 * j)) := h3
    _ ≤ 2 ^ j * ((η⁻¹ + (C0 * (2 * Real.pi) ^ (2 * j))⁻¹) * S) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end NlsGge.Signed.WeightedAux

namespace NlsGge.Birkhoff

open NlsGge.Pilot NlsGge.Composition NlsGge.Signed NlsGge.Signed.WeightedAux

/-- The `RateData` `a_n = S(2πn)` of a convex reference at `p > 2`, `b > 0`. -/
def convexRateData {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) : RateData where
  a n := evenSeries sc (2 * Real.pi * (n : ℝ))
  pos n := IsConvexReference.evenSeries_pos (by linarith) hS _
  even n := by
    have : 2 * Real.pi * (((-n : ℤ)) : ℝ) = -(2 * Real.pi * (n : ℝ)) := by push_cast; ring
    rw [this, evenSeries_neg]
  growth r s := by
    obtain ⟨C, hC, h⟩ := poly_le_S (by linarith) hb hS (2 * r + 2 * s)
    refine ⟨C, hC, fun n => ?_⟩
    have hj := jbr_pos (n : ℝ)
    have e : japaneseBracket n = jbr (n : ℝ) := rfl
    show jbr (n : ℝ) ^ (2 * r) ≤ C * (evenSeries sc (2 * Real.pi * (n : ℝ)) * jbr (n : ℝ) ^ (-2 * s))
    have : jbr (n : ℝ) ^ (2 * r) = jbr (n : ℝ) ^ (2 * r + 2 * s) * jbr (n : ℝ) ^ (-2 * s) := by
      rw [← Real.rpow_add hj]; congr 1; ring
    rw [this]
    calc jbr (n : ℝ) ^ (2 * r + 2 * s) * jbr (n : ℝ) ^ (-2 * s)
        ≤ (C * evenSeries sc (2 * Real.pi * (n : ℝ))) * jbr (n : ℝ) ^ (-2 * s) :=
          mul_le_mul_of_nonneg_right (h n) (Real.rpow_nonneg hj.le _)
      _ = _ := by ring
  adm s := convexOrbitWeight_admissible hp hb hS (-s - 1)

end NlsGge.Birkhoff
