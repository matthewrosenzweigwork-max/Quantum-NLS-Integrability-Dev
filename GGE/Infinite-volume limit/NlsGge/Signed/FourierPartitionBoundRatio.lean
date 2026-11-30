import NlsGge.Signed.FourierLowChargeTailsAux
import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# FP-13 generic part: the reserve and the free-product ratio

For a convex reference `S` (`IsConvexReferenceWith p b σ B η`) and `δ = η ω_k / 4`:
* `reserve_small`: `δ r^{2k} ≤ S(r)/4` for all real `r` (the reserved reference `S − δ r^{2k}` keeps `S/2 ≤ ·`);
* `reserve_product_ratio`: `1 ≤ ∏_{n∈Λ} S(ξ_n)/(S(ξ_n) − δ ξ_n^{2k}) ≤ exp(2δ ∑ ξ_n^{2k}/S(ξ_n)) < ∞`
  uniformly over ALL finite `Λ ⊂ ℤ` (the proper-complex product, no square root).
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.FourierPartitionRatio

open NlsGge.Signed

theorem reserve_small {p b : ℝ} (hp : 0 < p) {σ : ℕ → ℝ} {B η : ℝ}
    (hW : IsConvexReferenceWith p b σ B η) (hb : 0 < b) (k : ℕ) (r : ℝ) :
    (η * factorialWeight p b k / 4) * r ^ (2 * k) ≤ evenSeries σ r / 4 := by
  have h1 := hW.le_evenSeries hp r
  have h2 := NlsGge.InfiniteVolume.factorialSymbol_ge_term (b := b) hp k r
  have hη : 0 < η := hW.2.1
  nlinarith [mul_le_mul_of_nonneg_left h2 hη.le]

theorem reserve_product_ratio {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (k : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hsmall : ∀ r : ℝ, δ * r ^ (2 * k) ≤ evenSeries σ r / 2) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ Λ : Finset ℤ,
      ∏ n ∈ Λ, (evenSeries σ (2 * Real.pi * n / L) /
        (evenSeries σ (2 * Real.pi * n / L) - δ * (2 * Real.pi * n / L) ^ (2 * k))) ≤ c := by
  have hS0 : ∀ r, 0 < evenSeries σ r := fun r => IsConvexReference.evenSeries_pos hp hσ r
  set x : ℤ → ℝ := fun n => δ * (2 * Real.pi * n / L) ^ (2 * k) / evenSeries σ (2 * Real.pi * n / L) with hx
  have hr : ∀ n : ℤ, 0 ≤ (2 * Real.pi * n / L) ^ (2 * k) := fun n => by rw [pow_mul]; positivity
  have hx0 : ∀ n, 0 ≤ x n := fun n => by
    have := hS0 (2 * Real.pi * n / L); have := hr n; positivity
  have hx1 : ∀ n, x n ≤ 1 / 2 := fun n => by
    have h := hsmall (2 * Real.pi * n / L)
    have h0 := hS0 (2 * Real.pi * n / L)
    rw [hx]; dsimp only
    rw [div_le_iff₀ h0]; linarith
  have hsum : Summable x := by
    have := (FourierTailAux.summable_poly_div_convex hp hb hσ L hL k).mul_left δ
    refine Summable.of_nonneg_of_le hx0 (fun n => ?_) this
    have h0 := hS0 (2 * Real.pi * n / L)
    have := hr n
    simp only [hx]
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ h0.le
    nlinarith
  refine ⟨Real.exp (2 * ∑' n, x n), ?_, fun Λ => ?_⟩
  · have : 0 ≤ ∑' n, x n := tsum_nonneg hx0
    exact Real.one_le_exp (by linarith)
  · have hterm : ∀ n : ℤ, evenSeries σ (2 * Real.pi * n / L) /
        (evenSeries σ (2 * Real.pi * n / L) - δ * (2 * Real.pi * n / L) ^ (2 * k)) ≤ Real.exp (2 * x n) := by
      intro n
      have h0 := hS0 (2 * Real.pi * n / L)
      have hxn : δ * (2 * Real.pi * n / L) ^ (2 * k) = x n * evenSeries σ (2 * Real.pi * n / L) := by
        simp only [hx]; field_simp
      rw [hxn]
      have hpos : 0 < 1 - x n := by linarith [hx1 n]
      have e : evenSeries σ (2 * Real.pi * n / L) - x n * evenSeries σ (2 * Real.pi * n / L) =
          (1 - x n) * evenSeries σ (2 * Real.pi * n / L) := by ring
      have e2 : evenSeries σ (2 * Real.pi * n / L) /
          ((1 - x n) * evenSeries σ (2 * Real.pi * n / L)) = (1 - x n)⁻¹ := by
        field_simp
      rw [e, e2]
      have := FourierTailAux.exp_neg_two_mul_le_one_sub (hx0 n) (hx1 n)
      rw [inv_le_comm₀ hpos (Real.exp_pos _), ← Real.exp_neg]
      calc Real.exp (-(2 * x n)) = Real.exp (-2 * x n) := by ring_nf
        _ ≤ 1 - x n := this
    calc ∏ n ∈ Λ, (evenSeries σ (2 * Real.pi * n / L) /
          (evenSeries σ (2 * Real.pi * n / L) - δ * (2 * Real.pi * n / L) ^ (2 * k)))
        ≤ ∏ n ∈ Λ, Real.exp (2 * x n) := by
          refine Finset.prod_le_prod₀ (fun n _ => ?_) (fun n _ => hterm n)
          have h0 := hS0 (2 * Real.pi * n / L)
          have hxn : δ * (2 * Real.pi * n / L) ^ (2 * k) ≤ evenSeries σ (2 * Real.pi * n / L) / 2 :=
            hsmall _
          exact div_nonneg h0.le (by linarith)
      _ = Real.exp (2 * ∑ n ∈ Λ, x n) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (2 * ∑' n, x n) := by
          apply Real.exp_le_exp.2
          have := hsum.sum_le_tsum Λ (fun n _ => hx0 n)
          linarith

end NlsGge.Signed.FourierPartitionRatio
