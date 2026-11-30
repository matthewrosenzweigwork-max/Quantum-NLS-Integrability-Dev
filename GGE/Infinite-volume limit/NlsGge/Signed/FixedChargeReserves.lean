import NlsGge.Signed.FinitePerturbation
import NlsGge.Signed.PeriodicGaussian
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Ingredients for fixed-charge reference reserves

These lemmas implement the decrement and free-product steps of CP7 FP-11,

existence, convergence, or uniform bounds for the canonical laws. In particular
none of FP-02, FP-04, FP-06, or FP-13 is assumed under a renamed interface.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FixedCharge

/-- The source decrement preserves convexity without requiring `0 < σ k`. -/
theorem reference_decrement {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η) (k : ℕ) :
    IsConvexReferenceWith p b (decrementSeq p b σ k (η / 4))
      (B + η / 4) (η - η / 4) ∧
    ∀ r : ℝ,
      0 ≤ (η * factorialWeight p b k / 4) * r ^ (2 * k) / evenSeries σ r ∧
      (η * factorialWeight p b k / 4) * r ^ (2 * k) / evenSeries σ r ≤ 1 / 4 := by
  have hη : 0 < η := hσ.2.1
  have hε : 0 < η / 4 := div_pos hη (by norm_num)
  obtain ⟨hdec, hratio⟩ := (admissible_finite_perturbation hp hb).2 σ B η hσ k
    (η / 4) hε (by linarith only [hη])
  refine ⟨hdec, fun r => ?_⟩
  have hquarter : η / 4 / η = (1 : ℝ) / 4 := by field_simp
  have heq : η / 4 * factorialWeight p b k = η * factorialWeight p b k / 4 := by ring
  have hr := hratio r
  rw [heq, hquarter] at hr
  exact ⟨hr.1, hr.2.1⟩

/-- Splitting the complete charge series after proving its summability.
The decremented series is summable as well. The charge sequence is arbitrary;
this is applied to the actual charges of each chart, without a charge cutoff. -/
theorem chargeEnergy_decrement (p b : ℝ) (σ q : ℕ → ℝ) (k : ℕ) (ε : ℝ)
    (hs : Summable (fun j => σ j * q j)) :
    Summable (fun j => decrementSeq p b σ k ε j * q j) ∧
      chargeEnergy (decrementSeq p b σ k ε) q =
        chargeEnergy σ q - ε * factorialWeight p b k * q k := by
  have hsingle : Summable (fun j : ℕ => if j = k then ε * factorialWeight p b k * q k else 0) :=
    (hasSum_ite_eq k (ε * factorialWeight p b k * q k)).summable
  have hterm : (fun j => decrementSeq p b σ k ε j * q j) =
      fun j => σ j * q j - (if j = k then ε * factorialWeight p b k * q k else 0) := by
    funext j
    by_cases hj : j = k
    · subst j; simp only [decrementSeq, ite_true]; ring
    · simp only [decrementSeq, hj, ite_false, sub_zero]
  refine ⟨hterm ▸ hs.sub hsingle, ?_⟩
  unfold chargeEnergy
  rw [hterm, hs.tsum_sub hsingle, tsum_ite_eq]

/-- A fixed polynomial divided by the reference has an inverse-square bound
away from zero, obtained from the next term of the same factorial symbol. -/
theorem pow_div_reference_le {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    r ^ (2 * k) / evenSeries σ r ≤
      (η * factorialWeight p b (k + 1))⁻¹ / r ^ 2 := by
  have hη : 0 < η := hσ.2.1
  have hA : 0 < η * factorialWeight p b (k + 1) :=
    mul_pos hη (factorialWeight_pos hb _)
  have hS : 0 < evenSeries σ r :=
    IsConvexReference.evenSeries_pos hp ⟨B, η, hσ⟩ r
  have hterm := (mul_le_mul_of_nonneg_left (single_term_le_symbol hp (k + 1) r)
    hη.le).trans (convexReference_ge hp hσ r)
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add] at hterm
  rw [div_le_div_iff₀ hS (sq_pos_of_ne_zero hr)]
  have h : r ^ (2 * k) * r ^ 2 ≤ evenSeries σ r /
      (η * factorialWeight p b (k + 1)) := (le_div_iff₀ hA).2 (by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hterm)
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

/-- The lattice polynomial/reference ratio is summable for every fixed charge,
including `k = 0`. The zero frequency is retained as one finite term. -/
theorem summable_pow_div_reference {p b : ℝ} (hp : 0 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) (k : ℕ) :
    Summable (fun n : ℤ => physicalFrequency L n ^ (2 * k) /
      evenSeries σ (physicalFrequency L n)) := by
  let C : ℝ := (η * factorialWeight p b (k + 1))⁻¹ * (L / (2 * Real.pi)) ^ 2
  have hmajor : Summable (fun n : ℤ => C * (1 / (n : ℝ) ^ 2) +
      if n = 0 then (1 / evenSeries σ 0) else 0) :=
    ((Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left C).add
      (hasSum_ite_eq (0 : ℤ) (1 / evenSeries σ 0)).summable
  refine Summable.of_nonneg_of_le (fun n => div_nonneg
    (Even.pow_nonneg ⟨k, by omega⟩ _) (IsConvexReference.evenSeries_pos hp ⟨B, η, hσ⟩ _).le)
    (fun n => ?_) hmajor
  by_cases hn : n = 0
  · subst n
    simp only [physicalFrequency, Int.cast_zero, mul_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0),
      one_div, inv_zero, ite_true, zero_add]
    by_cases hk : k = 0
    · subst k; simp
    · have hk' : 2 * k ≠ 0 := by omega
      simp only [zero_pow hk', zero_div]
      exact (inv_pos.mpr (IsConvexReference.evenSeries_pos hp ⟨B, η, hσ⟩ 0)).le
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hr : physicalFrequency L n ≠ 0 := by
      unfold physicalFrequency
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hnR) hL.ne'
    rw [ite_eq_right (by exact hn), add_zero]
    refine (pow_div_reference_le hp hb hσ k hr).trans_eq ?_
    dsimp only [physicalFrequency, C]
    simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, inv_inv, inv_pow]
    ring

/-- Scalar estimate used in the source finite-product comparison. -/
theorem ratio_le_exp {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (hhalf : δ / a ≤ 1 / 2) :
    a / (a - δ) ≤ Real.exp (2 * (δ / a)) := by
  have ht : 0 ≤ δ / a := div_nonneg hδ ha.le
  have hsmall : 0 < 1 - δ / a := by linarith only [hhalf]
  have heq : a / (a - δ) = 1 / (1 - δ / a) := by field_simp
  rw [heq, div_le_iff₀ hsmall]
  have hexp : 1 + 2 * (δ / a) ≤ Real.exp (2 * (δ / a)) := by
    simpa only [add_comm] using Real.add_one_le_exp (2 * (δ / a))
  have hprod := mul_le_mul_of_nonneg_right hexp hsmall.le
  nlinarith only [hprod, mul_nonneg ht (sub_nonneg.mpr hhalf)]

/-- Uniform over all finite coordinate sets, including the empty set. -/
theorem prod_ratio_le_exp_tsum {ι : Type*} (a δ : ι → ℝ)
    (ha : ∀ i, 0 < a i) (hδ : ∀ i, 0 ≤ δ i)
    (hhalf : ∀ i, δ i / a i ≤ 1 / 2) (hs : Summable (fun i => δ i / a i))
    (Λ : Finset ι) :
    (∏ i ∈ Λ, a i / (a i - δ i)) ≤ Real.exp (2 * ∑' i, δ i / a i) := by
  have hden : ∀ i, 0 < a i - δ i := by
    intro i
    have := (div_le_iff₀ (ha i)).mp (hhalf i)
    linarith only [this, ha i]
  calc
    (∏ i ∈ Λ, a i / (a i - δ i)) ≤ ∏ i ∈ Λ, Real.exp (2 * (δ i / a i)) :=
      Finset.prod_le_prod₀ (fun i _ => (div_pos (ha i) (hden i)).le)
        (fun i _ => ratio_le_exp (ha i) (hδ i) (hhalf i))
    _ = Real.exp (2 * ∑ i ∈ Λ, δ i / a i) := by rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp (2 * ∑' i, δ i / a i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum Λ (fun i _ => div_nonneg (hδ i) (ha i).le)) (by norm_num))

/-- The source free-product bound at the exact reserve `η ω_k / 4`, for every
finite active set and every fixed positive physical period. -/
theorem reference_prod_ratio_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) (k : ℕ) (Λ : Finset ℤ) :
    (∏ n ∈ Λ, evenSeries σ (physicalFrequency L n) /
      evenSeries (decrementSeq p b σ k (η / 4)) (physicalFrequency L n)) ≤
      Real.exp (2 * (η * factorialWeight p b k / 4) *
        ∑' n : ℤ, physicalFrequency L n ^ (2 * k) / evenSeries σ (physicalFrequency L n)) := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  let d : ℝ := η * factorialWeight p b k / 4
  let a : ℤ → ℝ := fun n => evenSeries σ (physicalFrequency L n)
  let δ : ℤ → ℝ := fun n => d * physicalFrequency L n ^ (2 * k)
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hσ.2.1.le (factorialWeight_nonneg p b k))
    (by norm_num)
  have ha : ∀ n, 0 < a n := fun n =>
    IsConvexReference.evenSeries_pos hp0 ⟨B, η, hσ⟩ _
  have hδ : ∀ n, 0 ≤ δ n := fun n => mul_nonneg hd (Even.pow_nonneg ⟨k, by omega⟩ _)
  have hhalf : ∀ n, δ n / a n ≤ 1 / 2 := fun n =>
    ((reference_decrement hp hb hσ k).2 (physicalFrequency L n)).2.trans (by norm_num)
  have hs : Summable (fun n => δ n / a n) := by
    simpa only [δ, a, mul_div_assoc] using
      (summable_pow_div_reference hp0 hb hσ L hL k).mul_left d
  have hbound := prod_ratio_le_exp_tsum a δ ha hδ hhalf hs Λ
  have hdec : ∀ n, evenSeries (decrementSeq p b σ k (η / 4)) (physicalFrequency L n) =
      a n - δ n := by
    intro n
    rw [evenSeries_decrement hp0 hσ.2.2.1]
    dsimp only [a, δ, d]
    ring
  simp_rw [hdec]
  convert hbound using 1
  rw [show (fun n => δ n / a n) =
      (fun n => d * (physicalFrequency L n ^ (2 * k) / evenSeries σ (physicalFrequency L n)))
      by funext n; dsimp only [δ, a]; ring, tsum_mul_left]
  dsimp only [d]
  congr 1
  ring

/-- Exact exponential moment/partition identity before normalization. Both sides
are nonnegative extended-real integrals; no integrability is inferred from a
totalized real integral. This is the scalar density calculation used by FP-11. -/
theorem lintegral_exp_charge_withDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E Q : X → ℝ) (hE : Measurable E) (hQ : Measurable Q) (d : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (d * Q x))
      ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-E x)))) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(E x - d * Q x))) ∂μ := by
  have hED : Measurable (fun x => ENNReal.ofReal (Real.exp (-E x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hE.neg)
  have hQD : Measurable (fun x => ENNReal.ofReal (Real.exp (d * Q x))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hQ.const_mul d))
  rw [lintegral_withDensity_eq_lintegral_mul μ hED hQD]
  apply lintegral_congr
  intro x
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- Positive finite Fourier normalizers converging to a positive limit have one
positive lower bound. This generic sequential fact makes no physical
convergence assumption; FP-06 supplies the required convergence when available. -/
theorem exists_pos_le_of_tendsto {z : ℕ → ℝ} {Z : ℝ}
    (hz : ∀ n, 0 < z n) (hZ : 0 < Z) (ht : Tendsto z atTop (𝓝 Z)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ z n := by
  have hevent : ∀ᶠ n in atTop, Z / 2 < z n :=
    ht.eventually (eventually_gt_nhds (by linarith only [hZ]))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  have hfinite : ∀ M : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n < M, c ≤ z n := by
    intro M
    induction M with
    | zero => exact ⟨1, one_pos, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    | succ M ih =>
      obtain ⟨c, hc, hcle⟩ := ih
      refine ⟨min c (z M), lt_min hc (hz M), fun n hn => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
      · exact (min_le_left _ _).trans (hcle n hlt)
      · exact min_le_right _ _
  obtain ⟨c, hc, hcle⟩ := hfinite N
  refine ⟨min c (Z / 2), lt_min hc (by linarith only [hZ]), fun n => ?_⟩
  by_cases hn : n < N
  · exact (min_le_left _ _).trans (hcle n hn)
  · exact (min_le_right _ _).trans (hN n (Nat.le_of_not_gt hn)).le

/-- The same nonnegative density calculation after any measurable chart and
scalar normalization. A canonical application supplies its already guarded
inverse partition as `c`. -/
theorem lintegral_exp_charge_map_withDensity {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (chart : X → Y) (hchart : Measurable chart) (E : X → ℝ) (Q : Y → ℝ)
    (hE : Measurable E) (hQ : Measurable Q) (d : ℝ) (c : ℝ≥0∞) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (d * Q y))
      ∂Measure.map chart (c • μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-E x))))) =
      c * ∫⁻ x, ENNReal.ofReal (Real.exp (-(E x - d * Q (chart x)))) ∂μ := by
  have hw : Measurable (fun y => ENNReal.ofReal (Real.exp (d * Q y))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hQ.const_mul d))
  rw [lintegral_map hw hchart, lintegral_smul_measure]
  congr 1
  exact lintegral_exp_charge_withDensity μ E (Q ∘ chart) hE (hQ.comp hchart) d

/-- The final monotone truncation step of the reserve argument, entirely in
`ℝ≥0∞`. Bounded continuous tests must supply the truncation bounds separately. -/
theorem lintegral_le_of_truncations {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ≥0∞) (hw : Measurable w) (C : ℝ≥0∞)
    (hC : ∀ M : ℕ, (∫⁻ x, min (w x) (M : ℝ≥0∞) ∂μ) ≤ C) :
    (∫⁻ x, w x ∂μ) ≤ C := by
  have heq : w = fun x => ⨆ M : ℕ, min (w x) (M : ℝ≥0∞) := by
    funext x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  conv_lhs => rw [heq]
  rw [lintegral_iSup (fun M => hw.min measurable_const)
    (fun M N hMN x => min_le_min le_rfl (by exact_mod_cast hMN))]
  exact iSup_le hC

end NlsGge.Signed.Periodic.FixedCharge
