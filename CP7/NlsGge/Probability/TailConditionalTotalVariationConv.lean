import Mathlib

/-! PB-20 generic helpers (owned by the PB-20 worker; not the main theorem).
(b) joint measurability of kernel averages `(y,x) ↦ ∫ F(ω',x) dR(y)(ω')` (IN-MEASURE-KERNEL, Mathlib kernel lintegral);
(F) Fubini swap: per-x P-a.e. convergence gives P-a.e. ω with p-a.e. x convergence;
(d) TV-to-zero: a.e. convergence of nonnegative densities to one gives `1 - ∫ min(g_n,1) dp → 0` (dominated convergence);
(L1) bounded a.e. convergence to zero gives convergence of integrals. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace NlsGge.Probability

theorem kernel_average_measurable {Y Ω X : Type*} [MeasurableSpace Y] [MeasurableSpace Ω] [MeasurableSpace X]
    (R : Kernel Y Ω) [IsMarkovKernel R] (F : Ω → X → ℝ≥0∞)
    (hF : Measurable (fun q : Ω × X => F q.1 q.2)) :
    Measurable (fun q : Y × X => ∫⁻ ω', F ω' q.2 ∂(R q.1)) := by
  have hf : Measurable (fun z : (Y × X) × Ω => F z.2 z.1.2) :=
    hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h := Measurable.lintegral_kernel_prod_right' (κ := R.comap Prod.fst measurable_fst) hf
  simpa [Kernel.comap_apply] using h

theorem ae_convergence_swap {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : Measure X) [IsProbabilityMeasure p]
    (f : ℕ → Ω → X → ℝ) (hf : ∀ n, Measurable (fun q : Ω × X => f n q.1 q.2))
    (h : ∀ᵐ x ∂p, ∀ᵐ ω ∂P, Tendsto (fun n => f n ω x) atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂p, Tendsto (fun n => f n ω x) atTop (𝓝 1) := by
  have hsetXΩ : MeasurableSet {q : X × Ω | Tendsto (fun n => f n q.2 q.1) atTop (𝓝 1)} :=
    measurableSet_tendsto_fun (f := fun n (q : X × Ω) => f n q.2 q.1)
      (fun n => (hf n).comp measurable_swap) measurable_const
  have h1 : ∀ᵐ q ∂(p.prod P), Tendsto (fun n => f n q.2 q.1) atTop (𝓝 1) :=
    (Measure.ae_prod_iff_ae_ae hsetXΩ).2 h
  have hsetΩX : MeasurableSet {q : Ω × X | Tendsto (fun n => f n q.1 q.2) atTop (𝓝 1)} :=
    measurableSet_tendsto_fun (f := fun n (q : Ω × X) => f n q.1 q.2) hf measurable_const
  have hswap : P.prod p = (p.prod P).map Prod.swap := Measure.prod_swap.symm
  have h2 : ∀ᵐ q ∂(P.prod p), Tendsto (fun n => f n q.1 q.2) atTop (𝓝 1) := by
    rw [hswap, ae_map_iff measurable_swap.aemeasurable hsetΩX]
    exact h1
  exact Measure.ae_ae_of_ae_prod h2

theorem tendsto_one_sub_integral_min_of_ae {X : Type*} [MeasurableSpace X] (p : Measure X)
    [IsProbabilityMeasure p] (g : ℕ → X → ℝ) (hgm : ∀ n, Measurable (g n))
    (hg0 : ∀ n x, 0 ≤ g n x) (h : ∀ᵐ x ∂p, Tendsto (fun n => g n x) atTop (𝓝 1)) :
    Tendsto (fun n => 1 - ∫ x, min (g n x) 1 ∂p) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ∫ x, min (g n x) 1 ∂p) atTop (𝓝 (∫ _x, (1 : ℝ) ∂p)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((hgm n).min measurable_const).aestronglyMeasurable) (integrable_const 1) ?_ ?_
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 n x) zero_le_one)]
      exact min_le_right _ _
    · filter_upwards [h] with x hx
      have := hx.min (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using this
  have hone : (∫ _x, (1 : ℝ) ∂p) = 1 := by simp
  rw [hone] at hlim
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  simpa using this

theorem tendsto_integral_zero_of_ae {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (u : ℕ → Ω → ℝ) (hum : ∀ n, Measurable (u n)) (hu0 : ∀ n ω, 0 ≤ u n ω) (hu1 : ∀ n ω, u n ω ≤ 1)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => u n ω) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, u n ω ∂P) atTop (𝓝 0) := by
  have hlim := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
    (fun n => (hum n).aestronglyMeasurable) (integrable_const 1)
    (fun n => Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hu0 n ω)]
      exact hu1 n ω) h
  simpa using hlim

end NlsGge.Probability
