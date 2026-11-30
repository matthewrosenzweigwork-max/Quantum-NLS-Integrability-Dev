import NlsGge.Signed.FixedChargeReserves
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Varying-measure moment truncations for MO-04


`r₀ = 2`. These generic lemmas apply separately to each approximation scheme.
The physical second-moment bounds and bounded-test convergence are not proved
here and no canonical-law conclusion is assumed or exported.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Deterministic discarded-mass bound, choosing the source's allowed r₀=2. -/
theorem truncation_error_le_square {x M : ℝ} (hx : 0 ≤ x) (hM : 0 < M) :
    0 ≤ x - min x M ∧ x - min x M ≤ x ^ 2 / M := by
  constructor
  · exact sub_nonneg.mpr (min_le_left _ _)
  · by_cases hxM : x ≤ M
    · rw [min_eq_left hxM, sub_self]
      exact div_nonneg (sq_nonneg _) hM.le
    · rw [min_eq_right (le_of_not_ge hxM), le_div_iff₀ hM]
      have h : 0 ≤ x * (x - M) := mul_nonneg hx (sub_nonneg.mpr (le_of_not_ge hxM))
      nlinarith only [h, sq_nonneg M]

/-- Square integrability implies first-moment integrability on a finite measure.
This guard is established before any first-moment identity is used. -/
theorem integrable_of_integrable_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (hsq : Integrable (fun x => f x ^ 2) μ) : Integrable f μ := by
  apply ((integrable_const (1 : ℝ)).add hsq).mono' hf.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  have h := sq_nonneg (|f x| - 1)
  have habs := sq_abs (f x)
  dsimp only [Pi.add_apply]
  nlinarith only [h, habs]

/-- The tail estimate against one finite measure, with all integral guards.
The same lemma can be used with each different cutoff law. -/
theorem integral_truncation_error_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hsq : Integrable (fun x => f x ^ 2) μ)
    {M : ℝ} (hM : 0 < M) :
    Integrable f μ ∧ Integrable (fun x => min (f x) M) μ ∧
    0 ≤ (∫ x, f x ∂μ) - ∫ x, min (f x) M ∂μ ∧
    (∫ x, f x ∂μ) - ∫ x, min (f x) M ∂μ ≤ (∫ x, f x ^ 2 ∂μ) / M := by
  have hfi := integrable_of_integrable_square μ f hf hsq
  have hmin : Integrable (fun x => min (f x) M) μ := hfi.inf (integrable_const M)
  have hnonneg : 0 ≤ ∫ x, f x - min (f x) M ∂μ :=
    integral_nonneg (fun x => (truncation_error_le_square (hf0 x) hM).1)
  have hbound := integral_mono (hfi.sub hmin) (hsq.div_const M)
    (fun x => (truncation_error_le_square (hf0 x) hM).2)
  dsimp only [Pi.sub_apply] at hbound
  rw [integral_sub hfi hmin] at hnonneg hbound
  rw [integral_div] at hbound
  exact ⟨hfi, hmin, hnonneg, hbound⟩

/-- Uniform square moments turn convergence of bounded truncations into
convergence of full expectations, even when the underlying measures vary.
This is a generic analytic step; it asserts no physical weak convergence. -/
theorem tendsto_integral_of_square_bound {X : Type*} [MeasurableSpace X]
    (μn : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsFiniteMeasure (μn n)] [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hsqn : ∀ n, Integrable (fun x => f x ^ 2) (μn n))
    (hsq : Integrable (fun x => f x ^ 2) μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, (∫ x, f x ^ 2 ∂μn n) ≤ C)
    (hboundμ : (∫ x, f x ^ 2 ∂μ) ≤ C)
    (htrunc : ∀ M : ℝ, 0 < M →
      Tendsto (fun n => ∫ x, min (f x) M ∂μn n) atTop
        (𝓝 (∫ x, min (f x) M ∂μ))) :
    Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let M : ℝ := 6 * (C + 1) / ε
  have hM : 0 < M := div_pos (by linarith only [hC]) hε
  have htail : C / M < ε / 3 := by
    rw [div_lt_iff₀ hM]
    dsimp only [M]
    field_simp
    nlinarith only [hC, hε]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (htrunc M hM) (ε / 3)
    (div_pos hε (by norm_num))
  refine ⟨N, fun n hn => ?_⟩
  have h₁ := integral_truncation_error_le (μn n) f hf hf0 (hsqn n) hM
  have h₂ := integral_truncation_error_le μ f hf hf0 hsq hM
  have h₁small : (∫ x, f x ∂μn n) - ∫ x, min (f x) M ∂μn n < ε / 3 :=
    h₁.2.2.2.trans_lt ((div_le_div_of_nonneg_right (hbound n) hM.le).trans_lt htail)
  have h₂small : (∫ x, f x ∂μ) - ∫ x, min (f x) M ∂μ < ε / 3 :=
    h₂.2.2.2.trans_lt ((div_le_div_of_nonneg_right hboundμ hM.le).trans_lt htail)
  have hmid := hN n hn
  rw [Real.dist_eq, abs_lt] at hmid ⊢
  constructor <;> linarith only [h₁.2.2.1, h₂.2.2.1, h₁small, h₂small, hmid.1, hmid.2]

/-- The limit's square moment is first proved finite by nonnegative monotone
truncation. It is not assumed from totalized real integrals. -/
theorem square_bound_of_truncation_convergence {X : Type*} [MeasurableSpace X]
    (μn : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsFiniteMeasure (μn n)] [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f)
    (hsqn : ∀ n, Integrable (fun x => f x ^ 2) (μn n))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, f x ^ 2 ∂μn n) ≤ C)
    (htrunc : ∀ M : ℝ, 0 < M →
      Tendsto (fun n => ∫ x, min (f x ^ 2) M ∂μn n) atTop
        (𝓝 (∫ x, min (f x ^ 2) M ∂μ))) :
    Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ C := by
  have hmeas : Measurable (fun x => f x ^ 2) := hf.pow_const 2
  have hmini : ∀ M : ℕ, Integrable (fun x => min (f x ^ 2) (M : ℝ)) μ := by
    intro M
    apply (integrable_const (M : ℝ)).mono'
      (hmeas.min measurable_const).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg M))]
    exact min_le_right _ _
  have hminbound : ∀ M : ℕ, (∫ x, min (f x ^ 2) (M : ℝ) ∂μ) ≤ C := by
    intro M
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simpa only [Nat.cast_zero, min_eq_right (sq_nonneg _), integral_zero] using hC
    · apply le_of_tendsto' (htrunc M (by exact_mod_cast hM))
      intro n
      exact (integral_mono ((hsqn n).inf (integrable_const (M : ℝ))) (hsqn n)
        (fun x => min_le_left _ _)).trans (hbound n)
  have hlin : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
    apply NlsGge.Signed.Periodic.FixedCharge.lintegral_le_of_truncations μ
      (fun x => ENNReal.ofReal (f x ^ 2)) (ENNReal.measurable_ofReal.comp hmeas)
      (ENNReal.ofReal C)
    intro M
    have heq : (fun x => min (ENNReal.ofReal (f x ^ 2)) (M : ℝ≥0∞)) =
        (fun x => ENNReal.ofReal (min (f x ^ 2) (M : ℝ))) := by
      funext x
      simp only [ENNReal.ofReal_min, ENNReal.ofReal_natCast]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hmini M)
      (ae_of_all μ (fun x => le_min (sq_nonneg _) (Nat.cast_nonneg M)))]
    exact ENNReal.ofReal_le_ofReal (hminbound M)
  have hsq : Integrable (fun x => f x ^ 2) μ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all μ (fun x => sq_nonneg (f x)))).mpr
        (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hsq, ?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rw [ENNReal.toReal_ofReal hC, ← integral_eq_lintegral_of_nonneg_ae
    (ae_of_all μ (fun x => sq_nonneg (f x))) hmeas.aestronglyMeasurable] at ht
  exact ht

/-- Full expectation convergence, including proof of the limit's integrability,
from bounded first- and second-moment tests and a uniform square-moment bound. -/
theorem tendsto_integral_of_truncations {X : Type*} [MeasurableSpace X]
    (μn : ℕ → Measure X) (μ : Measure X)
    [∀ n, IsFiniteMeasure (μn n)] [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hsqn : ∀ n, Integrable (fun x => f x ^ 2) (μn n))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, f x ^ 2 ∂μn n) ≤ C)
    (htrunc : ∀ M : ℝ, 0 < M →
      Tendsto (fun n => ∫ x, min (f x) M ∂μn n) atTop
        (𝓝 (∫ x, min (f x) M ∂μ)))
    (htruncsq : ∀ M : ℝ, 0 < M →
      Tendsto (fun n => ∫ x, min (f x ^ 2) M ∂μn n) atTop
        (𝓝 (∫ x, min (f x ^ 2) M ∂μ))) :
    Integrable f μ ∧ (∀ n, Integrable f (μn n)) ∧
      Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  obtain ⟨hsq, hsqbound⟩ := square_bound_of_truncation_convergence
    μn μ f hf hsqn C hC hbound htruncsq
  exact ⟨integrable_of_integrable_square μ f hf hsq,
    fun n => integrable_of_integrable_square (μn n) f hf (hsqn n),
    tendsto_integral_of_square_bound μn μ f hf hf0 hsqn hsq C hC hbound hsqbound htrunc⟩

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
