/-
LLFP-S2-012, generic transport layer (CONDITIONAL node, support-only, no ledger credit): for ANY atomless Borel
probability measure `mu` on `R` with distribution function `F = cdf mu` and increasing quantile `q = F^{-1}`
(`LLFPS2009Quantile`) and any `f` nondecreasing on `(0,1)` and square integrable there, the map `T = f ∘ F` (value `0`
off `{0 < F < 1}`) is a measurable transport: it is nondecreasing on the `mu`-full-measure set `{0 < F < 1}`, satisfies
`T ∘ q = f` (everywhere on `(0,1)`, in particular a.e.) and `∫ T^2 dmu = ∫_0^1 f^2`.
Mentions no spectral object and no contract.  Frozen source SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561 (l.459-464, `sp:prop:minimizer`).
Aux names `LLFPCond_aux_S2012_*`, headlines `LLFPS2012_*`.
-/
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LiebLiniger.FixedPeriod.Conditional.S2009Quantile

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set ProbabilityTheory Filter Topology Function
open scoped ENNReal

/-- The full-measure set `{r | 0 < F_mu(r) < 1}` of the statement. -/
def LLFPS2012Support (μ : Measure ℝ) : Set ℝ := {r : ℝ | 0 < cdf μ r ∧ cdf μ r < 1}

/-- The transport `T(r) = f(F_mu(r))` when `0 < F_mu(r) < 1`, and `0` otherwise. -/
def LLFPS2012Transport (μ : Measure ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < cdf μ r ∧ cdf μ r < 1 then f (cdf μ r) else 0

section Transport

set_option linter.unusedSectionVars false

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem LLFPCond_aux_S2012_support_measurable : MeasurableSet (LLFPS2012Support μ) :=
  (measurableSet_lt measurable_const (monotone_cdf μ).measurable).inter
    (measurableSet_lt (monotone_cdf μ).measurable measurable_const)

/-- For an atomless `mu`, `F(q(t)) = t` for every `t in (0,1)` (`>=` is the Galois property; `<=` is continuity of `F`). -/
theorem LLFPCond_aux_S2012_cdf_quantile [NullSingletonClass μ] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    cdf μ (LLFPS2009Quantile μ t) = t := by
  set a := LLFPS2009Quantile μ t with ha
  refine le_antisymm ?_ ((LLFPS2009_quantile_le_iff μ ht a).1 le_rfl)
  have hsing : (cdf μ).measure {a} = 0 := by rw [measure_cdf]; exact measure_singleton a
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hsing
  have hll : leftLim (cdf μ) a ≤ t := by
    refine le_of_tendsto ((monotone_cdf μ).tendsto_leftLim a) (eventually_nhdsWithin_of_forall fun s hs => ?_)
    have : ¬ t ≤ cdf μ s := fun h => absurd ((LLFPS2009_quantile_le_iff μ ht s).2 h) (not_le.2 hs)
    exact (not_le.1 this).le
  linarith

/-- The support `{0 < F < 1}` has full `mu`-measure for atomless `mu`. -/
theorem LLFPCond_aux_S2012_support_full [NullSingletonClass μ] : μ (LLFPS2012Support μ)ᶜ = 0 := by
  have hq := LLFPS2009_quantile_measurable μ
  have hmeas := LLFPCond_aux_S2012_support_measurable μ
  have hmap := LLFPS2009_quantile_map μ
  have hnull : LLFPS2009Quantile μ ⁻¹' (LLFPS2012Support μ)ᶜ ∩ Ioo (0 : ℝ) 1 = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro hS ht
    refine hS ?_
    have := LLFPCond_aux_S2012_cdf_quantile μ ht
    simp only [LLFPS2012Support, mem_setOf_eq, this]
    exact ht
  calc μ (LLFPS2012Support μ)ᶜ
      = (Measure.map (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1))) (LLFPS2012Support μ)ᶜ := by
        rw [hmap]
    _ = 0 := by
        rw [Measure.map_apply hq hmeas.compl, Measure.restrict_apply (hq hmeas.compl), hnull, measure_empty]

end Transport

/-- Measurable in the monotone-on-`(0,1)` representative: `f` extended by `0` off `(0,1)` is measurable. -/
theorem LLFPCond_aux_S2012_ext_measurable {f : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) :
    Measurable (fun t : ℝ => if t ∈ Ioo (0 : ℝ) 1 then f t else 0) := by
  refine measurable_of_Iic fun c => ?_
  have h : (fun t : ℝ => if t ∈ Ioo (0 : ℝ) 1 then f t else 0) ⁻¹' Iic c =
      {t | t ∈ Ioo (0 : ℝ) 1 ∧ f t ≤ c} ∪ (Ioo (0 : ℝ) 1)ᶜ ∩ {_t | 0 ≤ c} := by
    ext t
    simp only [mem_preimage, mem_Iic, mem_union, mem_setOf_eq, mem_inter_iff, mem_compl_iff]
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [if_pos ht]
      exact ⟨fun h => Or.inl ⟨ht, h⟩, fun h => h.elim (fun h => h.2) (fun h => absurd ht h.1)⟩
    · rw [if_neg ht]
      exact ⟨fun h => Or.inr ⟨ht, h⟩, fun h => h.elim (fun h => absurd h.1 ht) (fun h => h.2)⟩
  rw [h]
  refine MeasurableSet.union ?_ (measurableSet_Ioo.compl.inter (MeasurableSet.const _))
  refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
  exact ⟨⟨(hx.1.1.trans_le hz.1), (hz.2.trans_lt hy.1.2)⟩,
    (hf ⟨hx.1.1.trans_le hz.1, hz.2.trans_lt hy.1.2⟩ hy.1 hz.2).trans hy.2⟩

section Transport2

set_option linter.unusedSectionVars false

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ}

theorem LLFPCond_aux_S2012_transport_eq_ext (f : ℝ → ℝ) :
    LLFPS2012Transport μ f = (fun t : ℝ => if t ∈ Ioo (0 : ℝ) 1 then f t else 0) ∘ cdf μ := by
  funext r
  simp only [LLFPS2012Transport, Function.comp, mem_Ioo]

theorem LLFPS2012_transport_measurable (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) :
    Measurable (LLFPS2012Transport μ f) := by
  rw [LLFPCond_aux_S2012_transport_eq_ext]
  exact (LLFPCond_aux_S2012_ext_measurable hf).comp (monotone_cdf μ).measurable

theorem LLFPS2012_transport_monotoneOn (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) :
    MonotoneOn (LLFPS2012Transport μ f) (LLFPS2012Support μ) := by
  intro r hr r' hr' hrr'
  have h1 : 0 < cdf μ r ∧ cdf μ r < 1 := hr
  have h2 : 0 < cdf μ r' ∧ cdf μ r' < 1 := hr'
  simp only [LLFPS2012Transport, h1, h2, and_self, ↓reduceIte]
  exact hf h1 h2 (monotone_cdf μ hrr')

/-- `T(q(t)) = f(t)` for every `t in (0,1)` (atomless `mu`). -/
theorem LLFPS2012_transport_quantile [NullSingletonClass μ] {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    LLFPS2012Transport μ f (LLFPS2009Quantile μ t) = f t := by
  have h := LLFPCond_aux_S2012_cdf_quantile μ ht
  simp only [LLFPS2012Transport, h, ht.1, ht.2, and_self, ↓reduceIte]

/-- **Generic monotone transport.**  For atomless `mu`, `f` nondecreasing on `(0,1)` and in `L^2(0,1)`: `T = f ∘ F` is
measurable, `mu`-a.e. supported on `{0 < F < 1}`, nondecreasing there, `T ∘ q = f` a.e. on `(0,1)`, `T ∈ L^2(mu)` and
`∫ T^2 dmu = ∫_0^1 f^2`. -/
theorem LLFPS2012_transport [NullSingletonClass μ] (hf : MonotoneOn f (Ioo (0 : ℝ) 1))
    (hf2 : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Measurable (LLFPS2012Transport μ f) ∧ μ (LLFPS2012Support μ)ᶜ = 0 ∧
    MonotoneOn (LLFPS2012Transport μ f) (LLFPS2012Support μ) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), LLFPS2012Transport μ f (LLFPS2009Quantile μ t) = f t) ∧
    MemLp (LLFPS2012Transport μ f) 2 μ ∧
    ∫ r, (LLFPS2012Transport μ f r) ^ 2 ∂μ = ∫ t in Ioo (0 : ℝ) 1, (f t) ^ 2 := by
  have hq := LLFPS2009_quantile_measurable μ
  have hmap := LLFPS2009_quantile_map μ
  have hT := LLFPS2012_transport_measurable μ hf
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), LLFPS2012Transport μ f (LLFPS2009Quantile μ t) = f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact LLFPS2012_transport_quantile μ ht
  refine ⟨hT, LLFPCond_aux_S2012_support_full μ, LLFPS2012_transport_monotoneOn μ hf, hae, ?_, ?_⟩
  · have h1 : MemLp (LLFPS2012Transport μ f ∘ LLFPS2009Quantile μ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hf2.ae_eq (hae.mono fun t ht => ht.symm)
    have h2 : MemLp (LLFPS2012Transport μ f) 2
        (Measure.map (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1))) :=
      (memLp_map_measure_iff hT.aestronglyMeasurable hq.aemeasurable).2 h1
    rwa [hmap] at h2
  · calc ∫ r, (LLFPS2012Transport μ f r) ^ 2 ∂μ
      = ∫ r, (LLFPS2012Transport μ f r) ^ 2
          ∂(Measure.map (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1))) := by rw [hmap]
    _ = ∫ t in Ioo (0 : ℝ) 1, (LLFPS2012Transport μ f (LLFPS2009Quantile μ t)) ^ 2 :=
        integral_map hq.aemeasurable (hT.pow_const 2).aestronglyMeasurable
    _ = ∫ t in Ioo (0 : ℝ) 1, (f t) ^ 2 := integral_congr_ae (hae.mono fun t ht => by simp only [ht])

end Transport2

end LiebLiniger.FixedPeriod.Conditional
