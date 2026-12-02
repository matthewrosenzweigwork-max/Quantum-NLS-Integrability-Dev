/-
LLFP-S2-004, provider-free core (CONDITIONAL node, support-only, no ledger credit): "Integrate the negative logarithmic
singularity".  Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.420-424
(`sp:prop:minimizer`, the displayed `sup_x int_{|x-y|<1} -log|x-y| rho(y) dy <= 2 ||rho||_infty`).

This module is pure measure theory: for ANY nonnegative measurable `rho : R -> R` with `rho <= B` a.e. (resp. `rho in L^infty`),
`int_{|x-y|<1} -log|x-y| rho(y) dy <= 2 B` for every `x`, and, if `int rho = 1`, the negative logarithmic part is integrable against
`rho (x) rho (x)` (iterated Lebesgue form of the record, and the product measure `(rho dr) ⊗ (rho dr)` form, with the diagonal
`{x = y}` recorded as product-null and the kernel taking the value `+oo` there).  It mentions no Birkhoff map and no contract.
Aux names `LLFPCond_aux_S2004_*`, headlines `LLFPS2004_*`.
-/
import Mathlib

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open scoped ENNReal

/-- The extended-valued negative logarithmic kernel `-log|x-y|` (negative part), with the value `+oo` on the diagonal
`x = y` (the null diagonal of the product measure; hazard of the record). -/
def LLFPS2004ExtKernel (x y : ℝ) : ℝ≥0∞ :=
  if x = y then ⊤ else ENNReal.ofReal (-Real.log |x - y|)

/-- The sup norm `‖rho‖_{L^infty}` (essential supremum, as a real number). -/
def LLFPS2004SupNorm (ρ : ℝ → ℝ) : ℝ := (eLpNorm ρ ⊤ (volume : Measure ℝ)).toReal

/-! ### The one-dimensional integral `int_{-1}^1 -log|t| dt = 2` -/

theorem LLFPCond_aux_S2004_ofReal_max (a : ℝ) : ENNReal.ofReal (max 0 a) = ENNReal.ofReal a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

theorem LLFPCond_aux_S2004_neglog_nonneg {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ -Real.log |t| := by
  rw [neg_nonneg]
  exact Real.log_nonpos (abs_nonneg t) ht

theorem LLFPCond_aux_S2004_neglog_nonpos {t : ℝ} (ht : 1 ≤ |t|) : -Real.log |t| ≤ 0 := by
  rw [neg_nonpos]
  exact Real.log_nonneg ht

/-- The kernel is the indicator of `[-1,1]` of `-log t` (Lean's `log t = log |t|`). -/
theorem LLFPCond_aux_S2004_kernel_eq_indicator (t : ℝ) :
    ENNReal.ofReal (-Real.log |t|) =
      (Icc (-1 : ℝ) 1).indicator (fun s : ℝ => ENNReal.ofReal (-Real.log s)) t := by
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem ht, Real.log_abs]
  · rw [indicator_of_notMem ht]
    have : 1 ≤ |t| := by
      by_contra h
      push Not at h
      exact ht (abs_le.1 h.le)
    exact ENNReal.ofReal_of_nonpos (LLFPCond_aux_S2004_neglog_nonpos this)

theorem LLFPCond_aux_S2004_lintegral_kernel :
    ∫⁻ t : ℝ, ENNReal.ofReal (-Real.log |t|) = ENNReal.ofReal 2 := by
  simp_rw [LLFPCond_aux_S2004_kernel_eq_indicator]
  rw [lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun s : ℝ => -Real.log s) (Icc (-1 : ℝ) 1) volume := by
    have h : IntervalIntegrable Real.log volume (-1) 1 := intervalIntegral.intervalIntegrable_log'
    have h2 : IntegrableOn Real.log (Ioc (-1 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 h
    exact ((integrableOn_Icc_iff_integrableOn_Ioc).2 h2).neg
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] fun s : ℝ => -Real.log s := by
    refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have := LLFPCond_aux_S2004_neglog_nonneg (abs_le.2 hs)
    rwa [Real.log_abs] at this
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_neg, integral_log]
  simp
  norm_num

/-! ### Pointwise bound -/

theorem LLFPCond_aux_S2004_kernel_measurable (x : ℝ) :
    Measurable fun y : ℝ => ENNReal.ofReal (-Real.log |x - y|) :=
  ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp (measurable_const.sub measurable_id).abs).neg)

/-- Lintegral form of the pointwise bound: `int K(x-y) rho(y) dy <= 2 B` for any `rho <= B` a.e. -/
theorem LLFPS2004_lintegral_pointwise {ρ : ℝ → ℝ} {B : ℝ} (hB : ∀ᵐ y : ℝ, ρ y ≤ B) (x : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (-Real.log |x - y|) * ENNReal.ofReal (ρ y) ≤ ENNReal.ofReal (2 * B) := by
  have h1 : ∫⁻ y : ℝ, ENNReal.ofReal (-Real.log |x - y|) * ENNReal.ofReal (ρ y) ≤
      ∫⁻ y : ℝ, ENNReal.ofReal (-Real.log |x - y|) * ENNReal.ofReal B := by
    refine lintegral_mono_ae ?_
    filter_upwards [hB] with y hy
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hy) _
  have h2 : ∫⁻ y : ℝ, ENNReal.ofReal (-Real.log |x - y|) = ENNReal.ofReal 2 := by
    rw [lintegral_sub_left_eq_self (fun t : ℝ => ENNReal.ofReal (-Real.log |t|)) x]
    exact LLFPCond_aux_S2004_lintegral_kernel
  refine h1.trans ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h2]
  rcases le_total 0 B with hB0 | hB0
  · rw [← ENNReal.ofReal_mul (by norm_num)]
  · rw [ENNReal.ofReal_of_nonpos hB0, mul_zero, ENNReal.ofReal_of_nonpos (by linarith)]

/-- **`LLFP-S2-004`, pointwise statement (Bochner form).**  `rho >= 0` measurable and `rho <= B` a.e.: for every `x`,
`y |-> -log|x-y| rho(y)` is integrable on `{|x-y| < 1}` and `int_{|x-y|<1} -log|x-y| rho(y) dy <= 2 B`. -/
theorem LLFPS2004_pointwise {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y) {B : ℝ}
    (hB : ∀ᵐ y : ℝ, ρ y ≤ B) (x : ℝ) :
    IntegrableOn (fun y : ℝ => -Real.log |x - y| * ρ y) {y : ℝ | |x - y| < 1} volume ∧
      ∫ y in {y : ℝ | |x - y| < 1}, -Real.log |x - y| * ρ y ≤ 2 * B := by
  have hB0 : 0 ≤ B := by
    obtain ⟨y, hy⟩ := hB.exists
    exact (hρ0 y).trans hy
  set S : Set ℝ := {y : ℝ | |x - y| < 1} with hS
  have hSm : MeasurableSet S := measurableSet_lt (measurable_const.sub measurable_id).abs measurable_const
  -- the nonnegative function `f = indicator_S (-log|x-y| rho)` equals `max 0 (-log) * rho`
  set f : ℝ → ℝ := fun y => max 0 (-Real.log |x - y|) * ρ y with hf
  have hfS : S.indicator (fun y : ℝ => -Real.log |x - y| * ρ y) = f := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, hf]
      have : 0 ≤ -Real.log |x - y| := LLFPCond_aux_S2004_neglog_nonneg (le_of_lt hy)
      simp only [max_eq_right this]
    · rw [indicator_of_notMem hy, hf]
      have : 1 ≤ |x - y| := by
        by_contra h
        exact hy (not_le.1 h)
      have h2 := LLFPCond_aux_S2004_neglog_nonpos this
      simp only [max_eq_left h2, zero_mul]
  have hf0 : ∀ y, 0 ≤ f y := fun y => mul_nonneg (le_max_left _ _) (hρ0 y)
  have hfm : Measurable f :=
    (measurable_const.max
      ((Real.measurable_log.comp (measurable_const.sub measurable_id).abs).neg)).mul hρm
  have hle : ∫⁻ y : ℝ, ENNReal.ofReal (f y) ≤ ENNReal.ofReal (2 * B) := by
    refine le_trans (le_of_eq ?_) (LLFPS2004_lintegral_pointwise hB x)
    refine lintegral_congr fun y => ?_
    rw [hf, ENNReal.ofReal_mul (le_max_left _ _), LLFPCond_aux_S2004_ofReal_max]
  have hfi : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · rw [← integrable_indicator_iff hSm, hfS]
    exact hfi
  · rw [← integral_indicator hSm, hfS,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hfm.aestronglyMeasurable]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by linarith)] at this

/-- `‖rho‖_∞` is an a.e. upper bound of a nonnegative `L^∞` function. -/
theorem LLFPS2004_ae_le_supNorm {ρ : ℝ → ℝ} (hρ0 : ∀ y, 0 ≤ ρ y) (hρ : MemLp ρ ⊤ (volume : Measure ℝ)) :
    ∀ᵐ y : ℝ, ρ y ≤ LLFPS2004SupNorm ρ := by
  have h := ae_le_eLpNormEssSup (f := ρ) (μ := (volume : Measure ℝ))
  filter_upwards [h] with y hy
  have hfin : eLpNorm ρ ⊤ (volume : Measure ℝ) ≠ ⊤ := hρ.eLpNorm_ne_top
  rw [Real.enorm_eq_ofReal (hρ0 y)] at hy
  rw [← eLpNorm_exponent_top hρ.aestronglyMeasurable] at hy
  unfold LLFPS2004SupNorm
  rw [← ENNReal.ofReal_toReal hfin] at hy
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hy

/-- **`LLFP-S2-004`, the displayed estimate** `sup_x int_{|x-y|<1} -log|x-y| rho(y) dy <= 2 ‖rho‖_infty`. -/
theorem LLFPS2004_pointwise_supNorm {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ : MemLp ρ ⊤ (volume : Measure ℝ)) (x : ℝ) :
    IntegrableOn (fun y : ℝ => -Real.log |x - y| * ρ y) {y : ℝ | |x - y| < 1} volume ∧
      ∫ y in {y : ℝ | |x - y| < 1}, -Real.log |x - y| * ρ y ≤ 2 * LLFPS2004SupNorm ρ :=
  LLFPS2004_pointwise hρm hρ0 (LLFPS2004_ae_le_supNorm hρ0 hρ) x

/-! ### Integrability against `rho ⊗ rho` -/

/-- The record's iterated form: `int int K(x-y) rho(y) rho(x) dy dx <= 2 B` when `int rho = 1`. -/
theorem LLFPS2004_iterated {ρ : ℝ → ℝ} {B : ℝ} (hB : ∀ᵐ y : ℝ, ρ y ≤ B)
    (hmass : ∫⁻ r : ℝ, ENNReal.ofReal (ρ r) = 1) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (max 0 (-Real.log |x - y|)) * ENNReal.ofReal (ρ y) *
        ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal (2 * B) := by
  have h1 : ∀ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (max 0 (-Real.log |x - y|)) * ENNReal.ofReal (ρ y) *
        ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal (2 * B) * ENNReal.ofReal (ρ x) := by
    intro x
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_left ?_ _
    simp_rw [LLFPCond_aux_S2004_ofReal_max]
    exact LLFPS2004_lintegral_pointwise hB x
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hmass, mul_one]

/-- Product-measure form.  `mu = rho dr` (a probability measure): the extended kernel is `mu ⊗ mu`-integrable, with
`int int K d mu d mu <= 2 B`; the diagonal `{x = y}` is `mu ⊗ mu`-null. -/
theorem LLFPS2004_product {ρ : ℝ → ℝ} (hρm : Measurable ρ) {B : ℝ} (hB : ∀ᵐ y : ℝ, ρ y ≤ B)
    (hmass : ∫⁻ r : ℝ, ENNReal.ofReal (ρ r) = 1) :
    ((volume.withDensity fun r => ENNReal.ofReal (ρ r)).prod
        (volume.withDensity fun r => ENNReal.ofReal (ρ r))) {z : ℝ × ℝ | z.1 = z.2} = 0 ∧
    ∫⁻ z : ℝ × ℝ, LLFPS2004ExtKernel z.1 z.2 ∂((volume.withDensity fun r => ENNReal.ofReal (ρ r)).prod
        (volume.withDensity fun r => ENNReal.ofReal (ρ r))) ≤ ENNReal.ofReal (2 * B) ∧
    Integrable (fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|))
      ((volume.withDensity fun r => ENNReal.ofReal (ρ r)).prod
        (volume.withDensity fun r => ENNReal.ofReal (ρ r))) := by
  set μ : Measure ℝ := volume.withDensity fun r => ENNReal.ofReal (ρ r) with hμ
  have hρe : Measurable fun r : ℝ => ENNReal.ofReal (ρ r) := ENNReal.measurable_ofReal.comp hρm
  have : IsProbabilityMeasure μ := ⟨by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hmass⟩
  have hsing : ∀ x : ℝ, μ {x} = 0 := fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x)
  have hdiagm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hdiag : (μ.prod μ) {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply hdiagm]
    have : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0 := fun x => by
      have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
        ext y; simp [eq_comm]
      rw [this]; exact hsing x
    simp only [this, lintegral_zero]
  have hKm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (-Real.log |z.1 - z.2|) :=
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).abs).neg)
  have hae : (fun z : ℝ × ℝ => LLFPS2004ExtKernel z.1 z.2) =ᵐ[μ.prod μ]
      fun z : ℝ × ℝ => ENNReal.ofReal (-Real.log |z.1 - z.2|) := by
    have : ∀ᵐ z ∂(μ.prod μ), ¬ (z.1 = z.2) := by
      rw [ae_iff]; simpa using hdiag
    filter_upwards [this] with z hz
    simp [LLFPS2004ExtKernel, hz]
  -- bound of the iterated integral
  have hinner : ∀ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (-Real.log |x - y|) ∂μ ≤ ENNReal.ofReal (2 * B) := by
    intro x
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hρe (LLFPCond_aux_S2004_kernel_measurable x)]
    refine le_trans (le_of_eq ?_) (LLFPS2004_lintegral_pointwise hB x)
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm]
  have hbound : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (-Real.log |z.1 - z.2|) ∂(μ.prod μ) ≤ ENNReal.ofReal (2 * B) := by
    rw [lintegral_prod _ hKm.aemeasurable]
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  refine ⟨hdiag, ?_, ?_⟩
  · rw [lintegral_congr_ae hae]; exact hbound
  · have hm : Measurable fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|) :=
      measurable_const.max ((Real.measurable_log.comp (measurable_fst.sub measurable_snd).abs).neg)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have hnn : 0 ≤ᵐ[μ.prod μ] fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|) :=
      Filter.Eventually.of_forall fun z => le_max_left _ _
    rw [hasFiniteIntegral_iff_ofReal hnn]
    simp_rw [LLFPCond_aux_S2004_ofReal_max]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top

/-! ### The packaged statement -/

/-- **The statement of `LLFP-S2-004`** for a density `rho : R -> R` (source l.420-424, `sp:prop:minimizer`):
1. for every `x`, `y |-> -log|x-y| rho(y)` is integrable on `{|x-y| < 1}` and
   `int_{|x-y|<1} -log|x-y| rho(y) dy <= 2 ‖rho‖_infty` (`LLFPS2004SupNorm`, the essential supremum);
2. the iterated form of the record's Lean-facing statement
   `int int ofReal (max 0 (-log|x-y|)) rho(y) rho(x) dy dx <= 2 ‖rho‖_infty`
   (here `ofReal` of both densities; the Lean value of `log 0` is `0`, which is harmless: the diagonal is null, see 3);
3. product-measure form with `mu = rho dr`: the diagonal `{x = y}` is `mu ⊗ mu`-null, the extended kernel
   (`+oo` on the diagonal) has `int K d(mu ⊗ mu) <= 2 ‖rho‖_infty`, and the negative logarithmic part
   `max 0 (-log|x-y|)` is `mu ⊗ mu`-integrable. -/
def LLFPS2004Statement (ρ : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, IntegrableOn (fun y : ℝ => -Real.log |x - y| * ρ y) {y : ℝ | |x - y| < 1} volume ∧
      ∫ y in {y : ℝ | |x - y| < 1}, -Real.log |x - y| * ρ y ≤ 2 * LLFPS2004SupNorm ρ) ∧
  ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (max 0 (-Real.log |x - y|)) * ENNReal.ofReal (ρ y) *
      ENNReal.ofReal (ρ x) ≤ ENNReal.ofReal (2 * LLFPS2004SupNorm ρ) ∧
  ((volume.withDensity fun r => ENNReal.ofReal (ρ r)).prod
      (volume.withDensity fun r => ENNReal.ofReal (ρ r))) {z : ℝ × ℝ | z.1 = z.2} = 0 ∧
  ∫⁻ z : ℝ × ℝ, LLFPS2004ExtKernel z.1 z.2 ∂((volume.withDensity fun r => ENNReal.ofReal (ρ r)).prod
      (volume.withDensity fun r => ENNReal.ofReal (ρ r))) ≤ ENNReal.ofReal (2 * LLFPS2004SupNorm ρ) ∧
  Integrable (fun z : ℝ × ℝ => max 0 (-Real.log |z.1 - z.2|))
    ((volume.withDensity fun r => ENNReal.ofReal (ρ r)).prod
      (volume.withDensity fun r => ENNReal.ofReal (ρ r)))

/-- Provider-free: a measurable nonnegative `rho in L^infty` with `int rho = 1` satisfies `LLFPS2004Statement`. -/
theorem LLFPS2004_of_density {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ : MemLp ρ ⊤ (volume : Measure ℝ)) (hmass : ∫⁻ r : ℝ, ENNReal.ofReal (ρ r) = 1) :
    LLFPS2004Statement ρ := by
  have hB := LLFPS2004_ae_le_supNorm hρ0 hρ
  obtain ⟨p1, p2, p3⟩ := LLFPS2004_product hρm hB hmass
  exact ⟨fun x => LLFPS2004_pointwise_supNorm hρm hρ0 hρ x, LLFPS2004_iterated hB hmass, p1, p2, p3⟩

end LiebLiniger.FixedPeriod.Conditional
