import NlsGge.Signed.WeightedBirkhoffBounds
import NlsGge.Composition.Model

/-!
# IN-WEIGHTED-BIRKHOFF, M1: admissibility of the convex orbit weight

For a convex reference `S = evenSeries sc` (`IsConvexReference p b sc`, `2 < p`, `0 < b`) and a real
exponent `e`, the weight `w_n = √S(2πn) ⟨n⟩^e` (the spec's orbit weight is `e = -(s+1)`) is an
`NlsGge.Composition.AdmissibleWeight`: positive, even, `∑ w_n^{-2} < ∞`, ratio majorant
`w_{k+l} ≤ r_l w_k w_l` for `|l| ≤ |k|` with `r ∈ ℓ²` (cancellation `k+l` small is allowed), and
`∑ w_n² e^{-c|n|} < ∞` for every `c > 0`.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.WeightedAux

open NlsGge.Composition NlsGge.Signed NlsGge.Signed.CovarianceAux Set

/-- The orbit weight `w_n = √S(2πn) ⟨n⟩^e`. -/
def convexOrbitWeight (sc : ℕ → ℝ) (e : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (evenSeries sc (2 * Real.pi * (n : ℝ))) * jbr (n : ℝ) ^ e

theorem evenSeries_neg (sc : ℕ → ℝ) (r : ℝ) : evenSeries sc (-r) = evenSeries sc r := by
  unfold evenSeries
  congr 1
  funext j
  rw [pow_mul, pow_mul, neg_sq]

theorem convexOrbitWeight_pos {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    (e : ℝ) (n : ℤ) : 0 < convexOrbitWeight sc e n :=
  mul_pos (Real.sqrt_pos.2 (IsConvexReference.evenSeries_pos (by linarith) hS _))
    (Real.rpow_pos_of_pos (jbr_pos _) _)

theorem convexOrbitWeight_neg (sc : ℕ → ℝ) (e : ℝ) (n : ℤ) :
    convexOrbitWeight sc e (-n) = convexOrbitWeight sc e n := by
  unfold convexOrbitWeight
  have : 2 * Real.pi * (((-n : ℤ)) : ℝ) = -(2 * Real.pi * (n : ℝ)) := by push_cast; ring
  rw [this, evenSeries_neg]
  push_cast
  rw [jbr_neg]

theorem convexOrbitWeight_sq {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    (e : ℝ) (n : ℤ) :
    convexOrbitWeight sc e n ^ 2 = evenSeries sc (2 * Real.pi * (n : ℝ)) * jbr (n : ℝ) ^ (2 * e) := by
  unfold convexOrbitWeight
  rw [mul_pow, Real.sq_sqrt (IsConvexReference.evenSeries_pos (by linarith) hS _).le,
    ← Real.rpow_natCast, ← Real.rpow_mul (jbr_pos _).le]
  push_cast
  ring_nf

theorem summable_inv_sq {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (e : ℝ) :
    Summable fun n : ℤ => (convexOrbitWeight sc e n)⁻¹ ^ 2 := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 < 2 / p := by positivity
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := convex_inv_bounds hp hb hS
  have hpi := Real.pi_pos
  have hκ : 0 < p * (2 * Real.pi * b) ^ (2 / p) := by positivity
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_)
    (((summable_jbr_exp (1 - 2 * e) hκ hρ0).mul_left (K₂ * (1 + 2 * Real.pi * b))))
  have hsq := convexOrbitWeight_sq hp hS e n
  have hSp := IsConvexReference.evenSeries_pos hp0 hS (2 * Real.pi * (n : ℝ))
  have hj := jbr_pos (n : ℝ)
  have e1 : (convexOrbitWeight sc e n)⁻¹ ^ 2 =
      (evenSeries sc (2 * Real.pi * (n : ℝ)))⁻¹ * jbr (n : ℝ) ^ (-(2 * e)) := by
    rw [inv_pow, hsq, mul_inv, Real.rpow_neg hj.le]
  rw [e1]
  have h2 := (hK (2 * Real.pi * (n : ℝ))).2
  have h3 := profile_le (b := b) (α := (p - 1) / p) (κ := p) (ρ := 2 / p) hb
    (by rw [div_le_one hp0]; linarith) n
  have e2 : jbr (n : ℝ) ^ (1 - 2 * e) = jbr (n : ℝ) * jbr (n : ℝ) ^ (-(2 * e)) := by
    rw [show 1 - 2 * e = 1 + -(2 * e) by ring, Real.rpow_add hj, Real.rpow_one]
  have e3 : p * ((2 * Real.pi * b) ^ (2 / p) * |(n : ℝ)| ^ (2 / p)) =
      p * (2 * Real.pi * b) ^ (2 / p) * |(n : ℝ)| ^ (2 / p) := by ring
  rw [e3] at h3
  have hjp : 0 ≤ jbr (n : ℝ) ^ (-(2 * e)) := (Real.rpow_pos_of_pos hj _).le
  calc (evenSeries sc (2 * Real.pi * (n : ℝ)))⁻¹ * jbr (n : ℝ) ^ (-(2 * e))
      ≤ (K₂ * stretchQ p b |2 * Real.pi * (n : ℝ)|) * jbr (n : ℝ) ^ (-(2 * e)) :=
        mul_le_mul_of_nonneg_right h2 hjp
    _ ≤ (K₂ * ((1 + 2 * Real.pi * b) * jbr (n : ℝ) *
          Real.exp (-(p * (2 * Real.pi * b) ^ (2 / p) * |(n : ℝ)| ^ (2 / p))))) *
          jbr (n : ℝ) ^ (-(2 * e)) := by
        apply mul_le_mul_of_nonneg_right _ hjp
        exact mul_le_mul_of_nonneg_left h3 hK₂.le
    _ = K₂ * (1 + 2 * Real.pi * b) * (jbr (n : ℝ) ^ (1 - 2 * e) *
          Real.exp (-(p * (2 * Real.pi * b) ^ (2 / p) * |(n : ℝ)| ^ (2 / p)))) := by
        rw [e2]; ring

theorem summable_exp_decay {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (e c : ℝ) (hc : 0 < c) :
    Summable fun n : ℤ => convexOrbitWeight sc e n ^ 2 * Real.exp (-c * |(n : ℝ)|) := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 < 2 / p := by positivity
  have hρ1 : 2 / p < 1 := by rw [div_lt_one hp0]; linarith
  obtain ⟨K₁, K₂, hK₁, hK₂, hK⟩ := convex_inv_bounds hp hb hS
  have hpi := Real.pi_pos
  obtain ⟨C0, hC0, hY⟩ := young_rpow_le (A := p * (2 * Real.pi * b) ^ (2 / p)) (c := c / 2)
    (ρ := 2 / p) (by positivity) (by positivity) hρ0 hρ1
  have hsum := (summable_jbr_exp (2 * e) (c := c / 2) (ρ := 1) (by positivity) one_pos).mul_left
    (K₁⁻¹ * Real.exp C0)
  refine Summable.of_nonneg_of_le (fun n => by
      have := convexOrbitWeight_sq hp hS e n
      positivity) (fun n => ?_) hsum
  have hj := jbr_pos (n : ℝ)
  have hsq := convexOrbitWeight_sq hp hS e n
  have hSp := IsConvexReference.evenSeries_pos hp0 hS (2 * Real.pi * (n : ℝ))
  set v : ℝ := |2 * Real.pi * (n : ℝ)| with hv
  have hq := stretchQ_pos (p := p) hb (abs_nonneg (2 * Real.pi * (n : ℝ)))
  have hS1 : evenSeries sc (2 * Real.pi * (n : ℝ)) ≤ (K₁ * stretchQ p b v)⁻¹ := by
    have := inv_anti₀ (mul_pos hK₁ hq) (hK (2 * Real.pi * (n : ℝ))).1
    rwa [inv_inv] at this
  have h1v : 1 ≤ 1 + b * v := by nlinarith [mul_nonneg hb.le (abs_nonneg (2 * Real.pi * (n : ℝ)))]
  have hα0 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
  have hqinv : (stretchQ p b v)⁻¹ ≤ Real.exp (p * (b * v) ^ (2 / p)) := by
    unfold stretchQ
    rw [mul_inv, ← Real.exp_neg, neg_neg]
    have : ((1 + b * v) ^ ((p - 1) / p))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_rpow h1v hα0)
    have := Real.exp_pos (p * (b * v) ^ (2 / p))
    nlinarith
  have habs : v = 2 * Real.pi * |(n : ℝ)| := by
    rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hbv : (b * v) ^ (2 / p) = (2 * Real.pi * b) ^ (2 / p) * |(n : ℝ)| ^ (2 / p) := by
    rw [habs, show b * (2 * Real.pi * |(n : ℝ)|) = (2 * Real.pi * b) * |(n : ℝ)| by ring]
    exact Real.mul_rpow (by positivity) (abs_nonneg _)
  have hy := hY |(n : ℝ)| (abs_nonneg _)
  have hexp : Real.exp (p * (b * v) ^ (2 / p)) ≤ Real.exp (c / 2 * |(n : ℝ)| + C0) := by
    apply Real.exp_le_exp.2
    rw [hbv, ← mul_assoc]
    exact hy
  have hS2 : evenSeries sc (2 * Real.pi * (n : ℝ)) ≤ K₁⁻¹ * Real.exp (c / 2 * |(n : ℝ)| + C0) := by
    calc _ ≤ (K₁ * stretchQ p b v)⁻¹ := hS1
      _ = K₁⁻¹ * (stretchQ p b v)⁻¹ := mul_inv _ _
      _ ≤ K₁⁻¹ * Real.exp (c / 2 * |(n : ℝ)| + C0) :=
          mul_le_mul_of_nonneg_left (hqinv.trans hexp) (inv_pos.2 hK₁).le
  rw [hsq]
  have hjn : 0 ≤ jbr (n : ℝ) ^ (2 * e) := (Real.rpow_pos_of_pos hj _).le
  have hex : Real.exp (-c * |(n : ℝ)|) * Real.exp (c / 2 * |(n : ℝ)|) =
      Real.exp (-(c / 2 * |(n : ℝ)| ^ (1 : ℝ))) := by
    rw [← Real.exp_add, Real.rpow_one]; congr 1; ring
  calc evenSeries sc (2 * Real.pi * (n : ℝ)) * jbr (n : ℝ) ^ (2 * e) * Real.exp (-c * |(n : ℝ)|)
      ≤ (K₁⁻¹ * Real.exp (c / 2 * |(n : ℝ)| + C0)) * jbr (n : ℝ) ^ (2 * e) *
          Real.exp (-c * |(n : ℝ)|) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right hS2 hjn
    _ = K₁⁻¹ * Real.exp C0 * (jbr (n : ℝ) ^ (2 * e) *
          Real.exp (-(c / 2 * |(n : ℝ)| ^ (1 : ℝ)))) := by
        rw [← hex, Real.exp_add]; ring

theorem stretchG_pos {p b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) : 0 < stretchG p b x := by
  unfold stretchG
  have : 0 < 1 + b * x := by nlinarith [mul_nonneg hb.le hx]
  positivity

theorem ratio_majorant {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (e : ℝ) :
    ∃ r : ℤ → ℝ, RatioMajorant (convexOrbitWeight sc e) r := by
  have hp0 : 0 < p := by linarith
  have hρ0 : 0 < 2 / p := by positivity
  have hρ1 : 2 / p < 1 := by rw [div_lt_one hp0]; linarith
  have hpi := Real.pi_pos
  obtain ⟨M, hM, hMr⟩ := convex_ratio_le hp hb hS
  have hδ : 0 < p * (2 - (2 : ℝ) ^ (2 / p)) := by
    have : (2 : ℝ) ^ (2 / p) < 2 := by
      calc (2 : ℝ) ^ (2 / p) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hρ1
        _ = 2 := Real.rpow_one 2
    exact mul_pos hp0 (by linarith)
  have hκ : 0 < p * (2 - (2 : ℝ) ^ (2 / p)) * (2 * Real.pi * b) ^ (2 / p) := by positivity
  set A : ℝ := (2 : ℝ) ^ (|e| / 2) with hA
  have hA0 : 0 < A := by positivity
  let r : ℤ → ℝ := fun l =>
    Real.sqrt (M * stretchG p b |2 * Real.pi * (l : ℝ)|) * (A * jbr (l : ℝ) ^ (2 * |e|))
  have hg0 : ∀ l : ℤ, 0 < stretchG p b |2 * Real.pi * (l : ℝ)| := fun l => stretchG_pos hb (abs_nonneg _)
  refine ⟨r, ⟨convexOrbitWeight_pos hp hS e, fun l => ?_, ?_, ?_⟩⟩
  · exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hA0.le (Real.rpow_nonneg (jbr_pos _).le _))
  · -- r ∈ ℓ²
    refine Summable.of_nonneg_of_le (fun l => sq_nonneg _) (fun l => ?_)
      ((summable_jbr_exp (1 + 2 * |e| * 2) hκ hρ0).mul_left (M * (1 + 2 * Real.pi * b) * A ^ 2))
    have hj := jbr_pos (l : ℝ)
    have hrsq : r l ^ 2 = M * stretchG p b |2 * Real.pi * (l : ℝ)| *
        (A ^ 2 * jbr (l : ℝ) ^ (2 * |e| * 2)) := by
      show (Real.sqrt (M * stretchG p b |2 * Real.pi * (l : ℝ)|) * (A * jbr (l : ℝ) ^ (2 * |e|))) ^ 2 = _
      have hJ2 : (jbr (l : ℝ) ^ (2 * |e|)) ^ 2 = jbr (l : ℝ) ^ (2 * |e| * 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; norm_num
      rw [mul_pow, Real.sq_sqrt (mul_pos hM (hg0 l)).le, mul_pow, hJ2]
    have hg := profile_le (b := b) (α := (p - 1) / p) (κ := p * (2 - (2 : ℝ) ^ (2 / p))) (ρ := 2 / p) hb
      (by rw [div_le_one hp0]; linarith) l
    have e3 : p * (2 - (2 : ℝ) ^ (2 / p)) * ((2 * Real.pi * b) ^ (2 / p) * |(l : ℝ)| ^ (2 / p)) =
        p * (2 - (2 : ℝ) ^ (2 / p)) * (2 * Real.pi * b) ^ (2 / p) * |(l : ℝ)| ^ (2 / p) := by ring
    rw [e3] at hg
    have hg' : stretchG p b |2 * Real.pi * (l : ℝ)| ≤ (1 + 2 * Real.pi * b) * jbr (l : ℝ) *
        Real.exp (-(p * (2 - (2 : ℝ) ^ (2 / p)) * (2 * Real.pi * b) ^ (2 / p) * |(l : ℝ)| ^ (2 / p))) := hg
    have e2 : jbr (l : ℝ) ^ (1 + 2 * |e| * 2) = jbr (l : ℝ) * jbr (l : ℝ) ^ (2 * |e| * 2) := by
      rw [Real.rpow_add hj, Real.rpow_one]
    rw [hrsq]
    have hJ : 0 ≤ A ^ 2 * jbr (l : ℝ) ^ (2 * |e| * 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hj.le _)
    calc M * stretchG p b |2 * Real.pi * (l : ℝ)| * (A ^ 2 * jbr (l : ℝ) ^ (2 * |e| * 2))
        ≤ M * ((1 + 2 * Real.pi * b) * jbr (l : ℝ) *
            Real.exp (-(p * (2 - (2 : ℝ) ^ (2 / p)) * (2 * Real.pi * b) ^ (2 / p) * |(l : ℝ)| ^ (2 / p)))) *
            (A ^ 2 * jbr (l : ℝ) ^ (2 * |e| * 2)) := by
          apply mul_le_mul_of_nonneg_right _ hJ
          exact mul_le_mul_of_nonneg_left hg' hM.le
      _ = M * (1 + 2 * Real.pi * b) * A ^ 2 * (jbr (l : ℝ) ^ (1 + 2 * |e| * 2) *
            Real.exp (-(p * (2 - (2 : ℝ) ^ (2 / p)) * (2 * Real.pi * b) ^ (2 / p) * |(l : ℝ)| ^ (2 / p)))) := by
          rw [e2]; ring
  · -- the ratio estimate
    intro k l hkl
    have hkl' : |(l : ℝ)| ≤ |(k : ℝ)| := by exact_mod_cast hkl
    have hz : |2 * Real.pi * (((k + l : ℤ)) : ℝ)| ≤
        |2 * Real.pi * (k : ℝ)| + |2 * Real.pi * (l : ℝ)| := by
      have : 2 * Real.pi * (((k + l : ℤ)) : ℝ) = 2 * Real.pi * (k : ℝ) + 2 * Real.pi * (l : ℝ) := by
        push_cast; ring
      rw [this]; exact abs_add_le _ _
    have hy : |2 * Real.pi * (l : ℝ)| ≤ |2 * Real.pi * (k : ℝ)| := by
      rw [abs_mul (2 * Real.pi) (l : ℝ), abs_mul (2 * Real.pi) (k : ℝ),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hkl' (by positivity)
    have hS' := hMr _ _ _ hz hy
    have Sx := (IsConvexReference.evenSeries_pos hp0 hS (2 * Real.pi * (k : ℝ))).le
    have Sy := (IsConvexReference.evenSeries_pos hp0 hS (2 * Real.pi * (l : ℝ))).le
    have hMg : 0 ≤ M * stretchG p b |2 * Real.pi * (l : ℝ)| := (mul_pos hM (hg0 l)).le
    have hsq : Real.sqrt (evenSeries sc (2 * Real.pi * (((k + l : ℤ)) : ℝ))) ≤
        Real.sqrt (M * stretchG p b |2 * Real.pi * (l : ℝ)|) *
          (Real.sqrt (evenSeries sc (2 * Real.pi * (k : ℝ))) *
            Real.sqrt (evenSeries sc (2 * Real.pi * (l : ℝ)))) := by
      calc _ ≤ Real.sqrt (M * stretchG p b |2 * Real.pi * (l : ℝ)| *
              (evenSeries sc (2 * Real.pi * (k : ℝ)) * evenSeries sc (2 * Real.pi * (l : ℝ)))) :=
            Real.sqrt_le_sqrt hS'
        _ = _ := by rw [Real.sqrt_mul hMg, Real.sqrt_mul Sx]
    have hj := jbr_rpow_add_le e (k : ℝ) (l : ℝ)
    have hj' : jbr (((k + l : ℤ)) : ℝ) ^ e ≤ A * jbr (l : ℝ) ^ (2 * |e|) *
        (jbr (k : ℝ) ^ e * jbr (l : ℝ) ^ e) := by
      push_cast; exact hj
    unfold convexOrbitWeight
    calc Real.sqrt (evenSeries sc (2 * Real.pi * (((k + l : ℤ)) : ℝ))) * jbr (((k + l : ℤ)) : ℝ) ^ e
        ≤ (Real.sqrt (M * stretchG p b |2 * Real.pi * (l : ℝ)|) *
          (Real.sqrt (evenSeries sc (2 * Real.pi * (k : ℝ))) *
            Real.sqrt (evenSeries sc (2 * Real.pi * (l : ℝ))))) *
          (A * jbr (l : ℝ) ^ (2 * |e|) * (jbr (k : ℝ) ^ e * jbr (l : ℝ) ^ e)) :=
          mul_le_mul hsq hj' (Real.rpow_nonneg (jbr_pos _).le _) (by positivity)
      _ = r l * (Real.sqrt (evenSeries sc (2 * Real.pi * (k : ℝ))) * jbr (k : ℝ) ^ e *
          (Real.sqrt (evenSeries sc (2 * Real.pi * (l : ℝ))) * jbr (l : ℝ) ^ e)) := by
          show _ = Real.sqrt (M * stretchG p b |2 * Real.pi * (l : ℝ)|) *
            (A * jbr (l : ℝ) ^ (2 * |e|)) * _
          ring

theorem convexOrbitWeight_admissible {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) (e : ℝ) : AdmissibleWeight (convexOrbitWeight sc e) where
  pos := convexOrbitWeight_pos hp hS e
  even := convexOrbitWeight_neg sc e
  inv_sq := summable_inv_sq hp hb hS e
  ratio := ratio_majorant hp hb hS e
  exp_decay := fun c hc => summable_exp_decay hp hb hS e c hc

end NlsGge.Signed.WeightedAux
