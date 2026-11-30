import Mathlib

/-! ===== FP-06 (hard-chain2), part A: generic measure theory (statement-shape independent).

* `integral_abs_sub_tendsto_of_ae`: the source's minimum identity
  `∫|f_N − f| = ∫f_N + ∫f − 2∫min(f_N,f)` with `min(f_N,f) → f` dominated by `f` (Scheffé step).
* `lintegral_abs_sub_tendsto_of_tendstoInMeasure`: the source's subsequence criterion: convergence in probability
  plus convergence of the integrals of nonnegative integrable functions gives `∫⁻ ofReal|f_N − f| → 0`.
  (Integrability of every `f_N` and of `f` is a hypothesis BEFORE the real integrals are used.)
* `tendsto_integral_mul_of_L1`: `L¹` convergence of densities plus a.e. convergence of uniformly bounded tests.
* equivalence from positivity: `c • Γ.withDensity f ≪ Γ` and `Γ ≪ c • Γ.withDensity f` (`c ≠ 0`, `f > 0` a.e.).

Convention kept explicit: these are `L¹(Γ)` statements about densities on ONE common space; they are not total
variation statements between finite-plane laws. -/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.Periodic.FP06HC

open MeasureTheory Filter Topology
open scoped ENNReal

section Generic

variable {X : Type*} [MeasurableSpace X]

/-- Scheffé step along an a.e.-convergent sequence (source minimum identity). -/
theorem integral_abs_sub_tendsto_of_ae {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hfnn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hg : Integrable g μ) (hgnn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hint : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hmint : ∀ n, Integrable (fun x => min (f n x) (g x)) μ := fun n => (hf n).inf hg
  have hmin : Tendsto (fun n => ∫ x, min (f n x) (g x) ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |g x|)
      (fun n => (hmint n).aestronglyMeasurable) hg.abs (fun n => ?_) ?_
    · filter_upwards [hfnn n, hgnn] with x h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min h1 h2), abs_of_nonneg h2]
      exact min_le_right _ _
    · filter_upwards [hae] with x hx
      have h := hx.min (tendsto_const_nhds (x := g x))
      simpa using h
  have heq : ∀ n, ∫ x, |f n x - g x| ∂μ =
      ∫ x, f n x ∂μ + ∫ x, g x ∂μ - 2 * ∫ x, min (f n x) (g x) ∂μ := by
    intro n
    have hpt : ∫ x, |f n x - g x| ∂μ = ∫ x, ((f n x + g x) - 2 * min (f n x) (g x)) ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show |f n x - g x| = f n x + g x - 2 * min (f n x) (g x)
      rcases le_total (f n x) (g x) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    have hI1 : Integrable (fun x => f n x + g x) μ := (hf n).add hg
    have hI2 : Integrable (fun x => 2 * min (f n x) (g x)) μ := (hmint n).const_mul 2
    rw [hpt, integral_sub hI1 hI2, integral_add (hf n) hg, integral_const_mul]
  simp_rw [heq]
  have h := (hint.add (tendsto_const_nhds (x := ∫ x, g x ∂μ))).sub (hmin.const_mul 2)
  convert h using 2
  ring

/-- Subsequence criterion: convergence in measure and of the integrals gives `L¹` convergence, stated as the
nonnegative extended integral of `|f_N − f|` (finite by the integrability hypotheses). -/
theorem lintegral_abs_sub_tendsto_of_tendstoInMeasure {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hfnn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hg : Integrable g μ) (hgnn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hconv : TendstoInMeasure μ f atTop g)
    (hint : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, hms, hae⟩ := (hconv.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    exact integral_abs_sub_tendsto_of_ae (f := fun n => f (ns (ms n))) (fun n => hf _) (fun n => hfnn _)
      hg hgnn hae ((hint.comp hns).comp hms.tendsto_atTop)
  have heq : ∀ n, ∫⁻ x, ENNReal.ofReal |f n x - g x| ∂μ = ENNReal.ofReal (∫ x, |f n x - g x| ∂μ) :=
    fun n => (ofReal_integral_eq_lintegral_ofReal ((hf n).sub hg).abs
      (Eventually.of_forall fun x => abs_nonneg _)).symm
  simp_rw [heq]
  simpa using ENNReal.tendsto_ofReal hreal

/-- Real `L¹` convergence from the extended one (both functions integrable). -/
theorem integral_abs_sub_tendsto_of_lintegral {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (h : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal |f n x - g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have heq : ∀ n, ∫ x, |f n x - g x| ∂μ = (∫⁻ x, ENNReal.ofReal |f n x - g x| ∂μ).toReal := fun n =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => abs_nonneg _)
      ((hf n).sub hg).abs.aestronglyMeasurable
  simp_rw [heq]
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at h2
  exact h2

/-- `L¹` convergence of densities and a.e. convergence of uniformly bounded tests give convergence of
`∫ G_N f_N` to `∫ G f`. -/
theorem tendsto_integral_mul_of_L1 {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hL1 : Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0))
    {G : ℕ → X → ℝ} {G₀ : X → ℝ} (B : ℝ) (hGm : ∀ n, AEStronglyMeasurable (G n) μ)
    (hGb : ∀ n x, |G n x| ≤ B)
    (hGt : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (G₀ x))) :
    Tendsto (fun n => ∫ x, G n x * f n x ∂μ) atTop (𝓝 (∫ x, G₀ x * g x ∂μ)) := by
  have hb : ∀ n, ∀ᵐ x ∂μ, ‖G n x‖ ≤ B := fun n =>
    Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hGb n x
  have hIf : ∀ n, Integrable (fun x => G n x * f n x) μ := fun n => (hf n).bdd_mul (hGm n) (hb n)
  have hIg : ∀ n, Integrable (fun x => G n x * g x) μ := fun n => hg.bdd_mul (hGm n) (hb n)
  -- second piece: dominated convergence
  have h2 : Tendsto (fun n => ∫ x, G n x * g x ∂μ) atTop (𝓝 (∫ x, G₀ x * g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => B * |g x|)
      (fun n => (hIg n).aestronglyMeasurable) (hg.abs.const_mul B) (fun n => ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hGb n x) (abs_nonneg _)
    · filter_upwards [hGt] with x hx
      exact hx.mul_const _
  -- first piece: bounded by max B 0 * ∫|f_n - g|
  have h1 : Tendsto (fun n => ∫ x, G n x * f n x ∂μ - ∫ x, G n x * g x ∂μ) atTop (𝓝 0) := by
    have hB' : ∀ n x, |G n x| ≤ max B 0 := fun n x => (hGb n x).trans (le_max_left _ _)
    have heq : ∀ n, ∫ x, G n x * f n x ∂μ - ∫ x, G n x * g x ∂μ = ∫ x, G n x * (f n x - g x) ∂μ := by
      intro n
      rw [← integral_sub (hIf n) (hIg n)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show G n x * f n x - G n x * g x = G n x * (f n x - g x)
      ring
    have hlim : Tendsto (fun n => ∫ x, max B 0 * |f n x - g x| ∂μ) atTop (𝓝 0) := by
      simp_rw [integral_const_mul]
      simpa using hL1.const_mul (max B 0)
    refine squeeze_zero_norm (fun n => ?_) hlim
    rw [heq]
    refine norm_integral_le_of_norm_le (((hf n).sub hg).abs.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB' n x) (abs_nonneg _)
  have := h1.add h2
  simpa using this

/-- `c • Γ.withDensity f ≪ Γ`. -/
theorem smul_withDensity_ac (Γ : Measure X) (c : ℝ≥0∞) (f : X → ℝ) :
    (c • Γ.withDensity fun x => ENNReal.ofReal (f x)) ≪ Γ :=
  (withDensity_absolutelyContinuous Γ _).smul_left c

/-- `Γ ≪ c • Γ.withDensity f` for `c ≠ 0` and `f > 0` a.e. -/
theorem ac_smul_withDensity (Γ : Measure X) {c : ℝ≥0∞} (hc : c ≠ 0) {f : X → ℝ} (hfm : AEMeasurable f Γ)
    (hpos : ∀ᵐ x ∂Γ, 0 < f x) :
    Γ ≪ (c • Γ.withDensity fun x => ENNReal.ofReal (f x)) :=
  (withDensity_absolutelyContinuous' hfm.ennreal_ofReal
    (by filter_upwards [hpos] with x hx; exact (ENNReal.ofReal_pos.2 hx).ne')).smul_right hc

end Generic

end NlsGge.Signed.Periodic.FP06HC

