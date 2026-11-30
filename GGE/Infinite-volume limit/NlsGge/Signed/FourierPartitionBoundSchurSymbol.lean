import NlsGge.Signed.FourierPartitionBoundPlane

/-! CP7 FP-13 item (2)(d): the symbol growth `log a_n ≤ C + C|n|^ρ`, `ρ = 2/p`, `a_n = S(2πn)`, via
`F_{p,b}(r) ≤ exp(p (b|r|)^{2/p})` (the `ℓ^p ≤ ℓ^1` comparison of the series `∑ (y^j/j!)^p`). -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Signed.Periodic
open NlsGge.Signed

theorem factorialSymbol_le_exp {p b : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    factorialSymbol p b r ≤ Real.exp (p * |b * r| ^ (2 / p)) := by
  have hp0 : 0 < p := by linarith
  set y : ℝ := |b * r| ^ (2 / p) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg (abs_nonneg _) _
  set a : ℕ → ℝ := fun j => y ^ j / (j.factorial : ℝ) with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have hsum : Summable a := Real.summable_pow_div_factorial y
  have hS : ∑' j, a j = Real.exp y := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hyp : y ^ p = |b * r| ^ 2 := by
    rw [hy, ← Real.rpow_mul (abs_nonneg _)]
    rw [div_mul_cancel₀ _ hp0.ne']
    norm_num
  have hterm : ∀ j : ℕ, factorialWeight p b j * r ^ (2 * j) = a j ^ p := by
    intro j
    have e : (y ^ j) ^ p = (b * r) ^ (2 * j) := by
      rw [← Real.rpow_natCast y j, ← Real.rpow_mul hy0, mul_comm, Real.rpow_mul hy0, hyp,
        Real.rpow_natCast, sq_abs, ← pow_mul]
    simp only [factorialWeight, ha]
    rw [Real.div_rpow (by positivity) (by positivity), e, mul_pow]
    ring
  have hle : ∀ j, a j ≤ Real.exp y := fun j => by
    rw [← hS]; exact hsum.le_tsum j (fun i _ => ha0 i)
  have hp1 : 0 ≤ p - 1 := by linarith
  have hbound : ∀ j, a j ^ p ≤ Real.exp y ^ (p - 1) * a j := by
    intro j
    have : a j ^ p = a j ^ (p - 1) * a j := by
      rw [← Real.rpow_add_one' (ha0 j) (by linarith)]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ha0 j) (hle j) hp1) (ha0 j)
  have hF : factorialSymbol p b r ≤ Real.exp y ^ (p - 1) * ∑' j, a j := by
    unfold factorialSymbol evenSeries
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_) ?_ (hsum.mul_left _)
    · rw [hterm j]; exact hbound j
    · exact (factorialSymbol_summable hp0 b r)
  rw [hS, ← Real.rpow_add_one' (Real.exp_pos y).le (by linarith)] at hF
  calc factorialSymbol p b r ≤ Real.exp y ^ (p - 1 + 1) := hF
    _ = Real.exp (p * y) := by
      rw [← Real.exp_mul]; ring_nf

/-- Growth of a reference: `log S(2πn) ≤ C + C|n|^{2/p}`. -/
theorem log_symbol_le {p b : ℝ} (hp : 1 ≤ p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (hp0 : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ,
      Real.log (evenSeries σ (2 * Real.pi * n)) ≤ C + C * |(n : ℝ)| ^ (2 / p) := by
  obtain ⟨B, η, hW⟩ := hσ
  have hB := hW.1
  have hpos : ∀ r, 0 < evenSeries σ r := fun r => IsConvexReference.evenSeries_pos hp0 ⟨B, η, hW⟩ r
  refine ⟨|Real.log B| + p * (2 * Real.pi * b) ^ (2 / p), by positivity, fun n => ?_⟩
  have h1 : evenSeries σ (2 * Real.pi * n) ≤ B * factorialSymbol p b (2 * Real.pi * n) := by
    have hs := evenSeries_summable_of_bound hp0 hW.2.2.1 (2 * Real.pi * n)
    have hF := factorialSymbol_summable hp0 b (2 * Real.pi * n)
    simp only [factorialSymbol, evenSeries]
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_) hs (hF.mul_left B)
    have hr : 0 ≤ (2 * Real.pi * n) ^ (2 * j) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) j
    calc σ j * (2 * Real.pi * n) ^ (2 * j) ≤ |σ j| * (2 * Real.pi * n) ^ (2 * j) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hr
      _ ≤ (B * factorialWeight p b j) * (2 * Real.pi * n) ^ (2 * j) :=
          mul_le_mul_of_nonneg_right (hW.2.2.1 j) hr
      _ = B * (factorialWeight p b j * (2 * Real.pi * n) ^ (2 * j)) := by ring
  have h2 := factorialSymbol_le_exp (b := b) hp (2 * Real.pi * n)
  have hF0 : 0 < factorialSymbol p b (2 * Real.pi * n) :=
    lt_of_lt_of_le one_pos (NlsGge.Signed.factorialSymbol_one_le hp0 _)
  have h3 : Real.log (evenSeries σ (2 * Real.pi * n)) ≤ Real.log B + p * |b * (2 * Real.pi * n)| ^ (2 / p) := by
    calc Real.log (evenSeries σ (2 * Real.pi * n)) ≤ Real.log (B * factorialSymbol p b (2 * Real.pi * n)) :=
          Real.log_le_log (hpos _) h1
      _ = Real.log B + Real.log (factorialSymbol p b (2 * Real.pi * n)) := Real.log_mul hB.ne' hF0.ne'
      _ ≤ Real.log B + p * |b * (2 * Real.pi * n)| ^ (2 / p) := by
          have := Real.log_le_log hF0 h2
          rw [Real.log_exp] at this
          linarith
  have h4 : |b * (2 * Real.pi * n)| ^ (2 / p) = (2 * Real.pi * b) ^ (2 / p) * |(n : ℝ)| ^ (2 / p) := by
    rw [show |b * (2 * Real.pi * n)| = (2 * Real.pi * b) * |(n : ℝ)| by
      rw [show b * (2 * Real.pi * n) = (2 * Real.pi * b) * n by ring, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi * b)],
      Real.mul_rpow (by positivity) (abs_nonneg _)]
  rw [h4] at h3
  have hn0 : 0 ≤ |(n : ℝ)| ^ (2 / p) := Real.rpow_nonneg (abs_nonneg _) _
  have hc0 : 0 ≤ p * (2 * Real.pi * b) ^ (2 / p) := by positivity
  nlinarith [le_abs_self (Real.log B), abs_nonneg (Real.log B)]

end NlsGge.Signed.Periodic
