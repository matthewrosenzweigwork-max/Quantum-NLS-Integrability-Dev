import NlsGge.InfiniteVolume.Moments.ReferenceReservesPassage

/-!
# FP-05 piece: weak convergence of tilted laws against EVERY bounded continuous test (hard-chain, round 42)

`proof:FP-05`, second paragraph ("Fix a bounded continuous test … truncate the weight … let the approximation tend to its
limit, then let M → ∞").  Generic: if `μ_n → μ` against all bounded continuous tests read through `e : X → Y`, `F` is
continuous on `Y`, and `exp G` with `2|F ∘ e| ≤ G` has uniformly bounded expectations under every `μ_n`, then the
probability tilts `μ_n.tilted (F ∘ e)` converge to `μ.tilted (F ∘ e)` against every bounded continuous test.
Reuses the hierarchy's built truncation/square-moment passage `tendsto_moments_of_bounded_tests`
(`ReferenceReservesPassage`): the two nonnegative continuous functions `(H + ‖H‖) e^F` and `e^F` are passed and
recombined; no new limit argument.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FiniteTiltsFP05

noncomputable section

/-- the tilted integral of a test, through two nonnegative integrands -/
theorem integral_tilted_test {X : Type*} [MeasurableSpace X] (ρ : Measure X) (Φ h : X → ℝ) (c : ℝ)
    (h1 : Integrable (fun x => (h x + c) * Real.exp (Φ x)) ρ) (h2 : Integrable (fun x => Real.exp (Φ x)) ρ) :
    ∫ x, h x ∂(ρ.tilted Φ) =
      ((∫ x, (h x + c) * Real.exp (Φ x) ∂ρ) - c * ∫ x, Real.exp (Φ x) ∂ρ) / ∫ x, Real.exp (Φ x) ∂ρ := by
  rw [integral_tilted, ← integral_const_mul, ← integral_sub h1 (h2.const_mul c), div_eq_inv_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

/-- **Tilted weak convergence** against every bounded continuous test. -/
theorem tendsto_tilted_bcf {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y]
    (μn : ℕ → Measure X) (μ : Measure X) [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (e : X → Y) (he : Measurable e)
    (hweak : ∀ H : BoundedContinuousFunction Y ℝ,
      Tendsto (fun n => ∫ x, H (e x) ∂μn n) atTop (𝓝 (∫ x, H (e x) ∂μ)))
    (F : Y → ℝ) (hF : Continuous F) (G : X → ℝ)
    (hGn : ∀ n, Integrable (fun x => Real.exp (G x)) (μn n))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, Real.exp (G x) ∂μn n) ≤ C)
    (hdom : ∀ x, 2 * |F (e x)| ≤ G x) (H : BoundedContinuousFunction Y ℝ) :
    Tendsto (fun n => ∫ x, H (e x) ∂(μn n).tilted (fun x => F (e x))) atTop
      (𝓝 (∫ x, H (e x) ∂μ.tilted (fun x => F (e x)))) := by
  set c : ℝ := ‖H‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have hHc : ∀ y, 0 ≤ H y + c := fun y => by
    have := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ H.norm_coe_le_norm y)).1; linarith
  have hHc2 : ∀ y, H y + c ≤ 2 * c := fun y => by
    have := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ H.norm_coe_le_norm y)).2; linarith
  have hFm : Measurable (fun x => F (e x)) := hF.measurable.comp he
  have hHm : Measurable (fun x => H (e x)) := H.continuous.measurable.comp he
  have hexp2 : ∀ x, Real.exp (F (e x)) ^ 2 ≤ Real.exp (G x) := fun x => by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by have := le_abs_self (F (e x)); push_cast; linarith [hdom x])
  -- the two nonnegative continuous integrands
  have pass : ∀ (f : Y → ℝ) (hf : Continuous f) (hf0 : ∀ y, 0 ≤ f y) (K : ℝ) (hK : 0 ≤ K),
      Measurable (fun x => f (e x)) → (∀ x, f (e x) ^ 2 ≤ K * Real.exp (G x)) →
      Integrable (fun x => f (e x)) μ ∧ (∀ n, Integrable (fun x => f (e x)) (μn n)) ∧
      Tendsto (fun n => ∫ x, f (e x) ∂μn n) atTop (𝓝 (∫ x, f (e x) ∂μ)) := by
    intro f hf hf0 K hK hfm hfK
    have hsqi : ∀ n, Integrable (fun x => f (e x) ^ 2) (μn n) := fun n =>
      ((hGn n).const_mul K).mono' (hfm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hfK x)
    have hsqb : ∀ n, (∫ x, f (e x) ^ 2 ∂μn n) ≤ K * C := fun n => by
      refine (integral_mono (hsqi n) ((hGn n).const_mul K) hfK).trans ?_
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hbound n) hK
    have h := NlsGge.InfiniteVolume.Moments.ReferenceReserves.tendsto_moments_of_bounded_tests
      μn μ e hweak f hf hf0 hfm hsqi (K * C) (mul_nonneg hK hC) hsqb
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have P1 := pass (fun y => (H y + c) * Real.exp (F y))
    ((H.continuous.add continuous_const).mul (Real.continuous_exp.comp hF))
    (fun y => mul_nonneg (hHc y) (Real.exp_nonneg _)) ((2 * c) ^ 2) (sq_nonneg _)
    ((hHm.add measurable_const).mul (Real.measurable_exp.comp hFm)) (fun x => by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ (hHc _) (hHc2 _) 2) (hexp2 x) (sq_nonneg _) (sq_nonneg _))
  have P2 := pass (fun y => Real.exp (F y)) (Real.continuous_exp.comp hF) (fun _ => Real.exp_nonneg _) 1
    zero_le_one (Real.measurable_exp.comp hFm) (fun x => by rw [one_mul]; exact hexp2 x)
  have hrep : ∀ ρ : Measure X, Integrable (fun x => (H (e x) + c) * Real.exp (F (e x))) ρ →
      Integrable (fun x => Real.exp (F (e x))) ρ →
      ∫ x, H (e x) ∂ρ.tilted (fun x => F (e x)) =
        ((∫ x, (H (e x) + c) * Real.exp (F (e x)) ∂ρ) - c * ∫ x, Real.exp (F (e x)) ∂ρ) /
          ∫ x, Real.exp (F (e x)) ∂ρ :=
    fun ρ h1 h2 => integral_tilted_test ρ (fun x => F (e x)) (fun x => H (e x)) c h1 h2
  rw [hrep μ P1.1 P2.1]
  simp_rw [hrep _ (P1.2.1 _) (P2.2.1 _)]
  exact (P1.2.2.sub (P2.2.2.const_mul c)).div P2.2.2 (integral_exp_pos P2.1).ne'

end

end NlsGge.Signed.Periodic.FiniteTiltsFP05
