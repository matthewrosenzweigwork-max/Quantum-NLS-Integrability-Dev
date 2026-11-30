import Mathlib

/-!
# Bounded varying tests under a common modulus (spec `thm:PB-17`)



Route: Egorov (`MeasureTheory.tendstoUniformlyOn_of_ae_tendsto'`) on Γ for the real functions
`‖g n‖`, then the pointwise bound `‖g n‖ ≤ ε/4 + M·1_E`, integrated against `π n`.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace NlsGge.Probability

theorem bounded_varying_tests {Ω : Type*} [MeasurableSpace Ω]
    (Γ : Measure Ω) [IsProbabilityMeasure Γ]
    (π : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (π n)]
    (ω : ℝ → ℝ) (hωmono : MonotoneOn ω (Icc 0 1))
    (hωrange : MapsTo ω (Icc 0 1) (Icc 0 1))
    (hωzero : Tendsto ω (𝓝[Icc 0 1] 0) (𝓝 0))
    (hdom : ∀ n A, MeasurableSet A → (π n A).toReal ≤ ω (Γ A).toReal)
    (𝕜 : Type) [RCLike 𝕜] (g : ℕ → Ω → 𝕜) (M : ℝ)
    (hgmeas : ∀ n, Measurable (g n)) (hbound : ∀ n x, ‖g n x‖ ≤ M)
    (hlim : ∀ᵐ x ∂Γ, Tendsto (fun n => g n x) atTop (𝓝 0)) :
    (∀ n, Integrable (g n) (π n)) ∧
    Tendsto (fun n => ∫ x, ‖g n x‖ ∂π n) atTop (𝓝 0) := by
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure Γ
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 hΩ.some)
  have hint : ∀ n, Integrable (g n) (π n) := fun n =>
    Integrable.of_bound (hgmeas n).aestronglyMeasurable M
      (Eventually.of_forall fun x => hbound n x)
  refine ⟨hint, ?_⟩
  -- real-valued functions ‖g n‖
  have hfsm : ∀ n, StronglyMeasurable (fun x => ‖g n x‖) := fun n =>
    ((hgmeas n).norm).stronglyMeasurable
  have hflim : ∀ᵐ x ∂Γ, Tendsto (fun n => ‖g n x‖) atTop (𝓝 ((fun _ => (0 : ℝ)) x)) := by
    filter_upwards [hlim] with x hx
    simpa using hx.norm
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- smallness of ω near zero
  set c : ℝ := ε / 4 / (M + 1) with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨δ, hδ, hωδ⟩ : ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, t < δ → ω t < c := by
    have h := Metric.tendsto_nhds.mp hωzero c hc
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, h⟩ := h
    refine ⟨δ, hδ, fun t ht htd => ?_⟩
    have htd' : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact htd
    have := h htd' ht
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  -- Egorov on Γ with a small exceptional set
  have hδ2 : (0 : ENNReal) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.2 (half_pos hδ)
  obtain ⟨E, hEm, hEμ, hEunif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto' hfsm stronglyMeasurable_const hflim hδ2
  have hEr : (Γ E).toReal < δ := by
    have h1 : (Γ E).toReal ≤ δ / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hEμ
    linarith
  have hEω : ω (Γ E).toReal < c := by
    refine hωδ _ ⟨ENNReal.toReal_nonneg, ?_⟩ hEr
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Γ) (s := E))
  have hMc : M * c ≤ ε / 4 := by
    have key : M * c = (M / (M + 1)) * (ε / 4) := by rw [hc_def]; ring
    have hle : M / (M + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    rw [key]
    exact mul_le_of_le_one_left (by positivity) hle
  have hunif := Metric.tendstoUniformlyOn_iff.mp hEunif (ε / 4) (by positivity)
  filter_upwards [hunif] with n hn
  -- pointwise domination ‖g n x‖ ≤ ε/4 + M·1_E x
  have hpt : ∀ x, ‖g n x‖ ≤ ε / 4 + E.indicator (fun _ => M) x := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      linarith [hbound n x]
    · have hxc : x ∈ Eᶜ := hx
      have h1 := hn x hxc
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at h1
      rw [Set.indicator_of_notMem hx]
      linarith
  have hIE : Integrable (E.indicator (fun _ => M)) (π n) :=
    (integrable_const M).indicator hEm
  have hmono :
      ∫ x, ‖g n x‖ ∂π n ≤ ∫ x, (ε / 4 + E.indicator (fun _ => M) x) ∂π n :=
    integral_mono (hint n).norm ((integrable_const _).add hIE) hpt
  have hcalc :
      ∫ x, (ε / 4 + E.indicator (fun _ => M) x) ∂π n = ε / 4 + M * (π n E).toReal := by
    rw [integral_add (integrable_const _) hIE, integral_const, integral_indicator_const _ hEm]
    simp [Measure.real, mul_comm]
  have hnonneg : 0 ≤ ∫ x, ‖g n x‖ ∂π n := integral_nonneg fun x => norm_nonneg _
  have hπE : M * (π n E).toReal ≤ ε / 4 := by
    have h1 : (π n E).toReal ≤ ω (Γ E).toReal := hdom n E hEm
    have h2 : M * (π n E).toReal ≤ M * c :=
      mul_le_mul_of_nonneg_left (h1.trans hEω.le) hM
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have : ∫ x, ‖g n x‖ ∂π n ≤ ε / 4 + ε / 4 := by
    linarith [hmono, hcalc, hπE]
  linarith

end NlsGge.Probability
