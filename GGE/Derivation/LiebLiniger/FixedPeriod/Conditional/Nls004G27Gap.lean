import LiebLiniger.FixedPeriod.Conditional.Nls004Defs
import LiebLiniger.FixedPeriod.Conditional.Nls004G25Dilation
import LiebLiniger.FixedPeriod.Conditional.F0012Reflected
import LiebLiniger.FixedPeriod.Spectral.FullWeight

/-! # NLS-004 G27b: literal single-gap period substitution

Support only. The field is arbitrary in physical `PeriodL2 L`; no Birkhoff
hypothesis occurs. The measure factor is `L`, cancelling the factor `1/L`
in the geometric symbol. All gap labels, including closed gaps, are retained.
-/

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open MeasureTheory Set NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Conditional.F0007Chain

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Literal scalar identity; it uses the complete totalized series termwise. -/
theorem G27b_V_inv_eq (L : ℝ) (c : ℕ → ℝ) (r : ℝ) :
    V (1 / L) (fun j => c j / L) r = weight c (r / L) / L := by
  unfold V weight
  rw [← tsum_div_const]
  apply tsum_congr
  intro j
  unfold weightTerm coefficient
  simp only [div_eq_mul_inv, one_mul]
  ring

/-- Coordinate-rate specialization of the literal scalar identity. -/
theorem G27b_rate_inv_eq (L : ℝ) (c : ℕ → ℝ) (m : ℤ) :
    rate (1 / L) (fun j => c j / L) m =
      weight c (2 * Real.pi * (m : ℝ) / L) / L :=
  G27b_V_inv_eq L c (2 * Real.pi * (m : ℝ))

/-- Each reflected labelled gap is carried by the positive dilation `r ↦ L*r`. -/
theorem rescaledGap_scale (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (m : ℤ) :
    reflectedGap 1 (G25_SL L u) m = (fun r : ℝ => L * r) '' reflectedGap L u m := by
  have hL : 0 < L := Fact.out
  rw [LLFPF0012_reflectedGap_eq_Icc, LLFPF0012_reflectedGap_eq_Icc,
    G25_SL_rescaled]
  simp only [div_one]
  ext r
  simp only [mem_Icc, mem_image]
  constructor
  · rintro ⟨hrlo, hrhi⟩
    refine ⟨r / L, ⟨?_, ?_⟩, mul_div_cancel₀ r hL.ne'⟩
    · apply (le_div_iff₀ hL).2
      convert hrlo using 1
      field_simp [hL.ne']
    · apply (div_le_iff₀ hL).2
      convert hrhi using 1
      field_simp [hL.ne']
  · rintro ⟨x, ⟨hxlo, hxhi⟩, rfl⟩
    constructor
    · have h := mul_le_mul_of_nonneg_left hxlo hL.le
      convert h using 1
      field_simp [hL.ne']
    · have h := mul_le_mul_of_nonneg_left hxhi hL.le
      convert h using 1
      field_simp [hL.ne']

private theorem G27b_density_scale (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) (r : ℝ) :
    (1 / Real.pi) * rescaledPeriodHeight 1 (G25_SL L u) (-(L * r) / 2) =
      (L / Real.pi) * rescaledPeriodHeight L u (-r / 2) := by
  rw [rescaledPeriodHeight_eq_unit, rescaledPeriodHeight_eq_unit, G25_SL_rescaled]
  simp only [one_mul, div_one]
  rw [show -(L * r) / 2 = L * (-r / 2) by ring]
  field_simp [(Fact.out : 0 < L).ne']

/-- The reflected spectral measure has outer factor `L` under dilation. -/
theorem sigma_scale (L : ℝ) [Fact (0 < L)] (u : PeriodL2 L) :
    reflectedGapMeasure 1 (G25_SL L u) =
      ENNReal.ofReal L • (reflectedGapMeasure L u).map (fun r : ℝ => L * r) := by
  have hL : 0 < L := Fact.out
  let d1 : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal
    ((1 / Real.pi) * rescaledPeriodHeight 1 (G25_SL L u) (-r / 2))
  let dL : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal
    ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2))
  have hd1 : Measurable d1 := by
    have hv := LLFPCond_aux_F12_height_continuous 1 (G25_SL L u)
    fun_prop
  apply Measure.ext
  intro s hs
  rw [Measure.smul_apply, Measure.map_apply (measurable_const_mul L) hs]
  change (volume.withDensity d1) s =
    ENNReal.ofReal L * (volume.withDensity dL) ((fun r : ℝ => L * r) ⁻¹' s)
  rw [withDensity_apply _ hs,
    withDensity_apply _ ((measurable_const_mul L) hs)]
  have hchange := G25_lintegral_dilate L hL (s.indicator d1) (hd1.indicator hs)
  have hfun : (fun x : ℝ => (s.indicator d1) (L * x)) =
      ((fun x : ℝ => L * x) ⁻¹' s).indicator dL := by
    funext x
    by_cases hx : L * x ∈ s
    · simp only [indicator_of_mem hx, mem_preimage, hx, indicator_of_mem]
      exact congrArg ENNReal.ofReal (G27b_density_scale L u x)
    · simp only [indicator_of_notMem hx, mem_preimage, hx, not_false_eq_true,
        indicator_of_notMem]
  rw [hfun, lintegral_indicator hs,
    lintegral_indicator ((measurable_const_mul L) hs)] at hchange
  exact hchange

/-- Restriction to the same labelled gap commutes with the spectral dilation. -/
theorem G27b_restrict_sigma_scale (L : ℝ) [Fact (0 < L)]
    (u : PeriodL2 L) (m : ℤ) :
    (reflectedGapMeasure 1 (G25_SL L u)).restrict (reflectedGap 1 (G25_SL L u) m) =
      ENNReal.ofReal L • ((reflectedGapMeasure L u).restrict
        (reflectedGap L u m)).map (fun r : ℝ => L * r) := by
  have hL : 0 < L := Fact.out
  have hf : MeasurableEmbedding (fun r : ℝ => L * r) := by
    simpa only [Homeomorph.coe_mulLeft₀] using (Homeomorph.mulLeft₀ L hL.ne').measurableEmbedding
  rw [sigma_scale, Measure.restrict_smul, hf.restrict_map,
    rescaledGap_scale, hf.injective.preimage_image]

private theorem G27b_gapIntegrand_scale (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (m : ℤ) (r : ℝ) :
    V (1 / L) (fun j => c j / L) (L * r) - rate (1 / L) (fun j => c j / L) m =
      (weight c r - weight c (2 * Real.pi * (m : ℝ) / L)) / L := by
  rw [G27b_V_inv_eq, G27b_rate_inv_eq,
    mul_div_cancel_left₀ r (Fact.out : 0 < L).ne']
  ring

/-- Per-gap integrability is equivalent under the same substitution; no
coefficient bound or integrability premise is hidden in this equivalence. -/
theorem gapIntegrable_scale_iff (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (u : PeriodL2 L) (m : ℤ) :
    IntegrableOn (fun r => V (1 / L) (fun j => c j / L) r -
      rate (1 / L) (fun j => c j / L) m)
      (reflectedGap 1 (G25_SL L u) m) (reflectedGapMeasure 1 (G25_SL L u)) ↔
    IntegrableOn (fun r => weight c r - weight c (2 * Real.pi * (m : ℝ) / L))
      (reflectedGap L u m) (reflectedGapMeasure L u) := by
  have hL : 0 < L := Fact.out
  have hf : MeasurableEmbedding (fun r : ℝ => L * r) := by
    simpa only [Homeomorph.coe_mulLeft₀] using (Homeomorph.mulLeft₀ L hL.ne').measurableEmbedding
  unfold IntegrableOn
  rw [G27b_restrict_sigma_scale,
    integrable_smul_measure (ne_of_gt (ENNReal.ofReal_pos.mpr hL)) ENNReal.ofReal_ne_top,
    hf.integrable_map_iff]
  simp only [Function.comp_def, G27b_gapIntegrand_scale]
  simp only [div_eq_mul_inv]
  exact integrable_mul_const_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hL.ne')) _

/-- The bounded-base physical weight is integrable on each compact reflected
gap at every positive physical period. Integrability precedes its use below. -/
theorem G27b_reflected_gap_integrable (L : ℝ) [Fact (0 < L)]
    {lo up : ℝ} (c : BoundedCoefficients lo up) (u : PeriodL2 L) (m : ℤ) :
    IntegrableOn (fun r => weight c.val r - weight c.val (2 * Real.pi * (m : ℝ) / L))
      (reflectedGap L u m) (reflectedGapMeasure L u) := by
  have hL : 0 < L := Fact.out
  have hc : CoefficientBounds c.val :=
    { lower := lo, upper := up, lower_pos := c.property.1,
      lower_le_upper := c.property.2.1,
      lower_le := fun j => (c.property.2.2 j).1,
      le_upper := fun j => (c.property.2.2 j).2 }
  have hW : Continuous (weight c.val) := (Spectral.fullWeight_contDiff hc).continuous
  have hv := LLFPCond_aux_F12_height_continuous L u
  have hd : Measurable (fun r : ℝ => ENNReal.ofReal
      ((L / Real.pi) * rescaledPeriodHeight L u (-r / 2))) := by
    fun_prop
  have hn (r : ℝ) : 0 ≤ (L / Real.pi) * rescaledPeriodHeight L u (-r / 2) :=
    mul_nonneg (div_nonneg hL.le Real.pi_pos.le) (LLFPCond_aux_F12_height_nonneg L u _)
  unfold IntegrableOn reflectedGapMeasure
  rw [restrict_withDensity (measurableSet_reflectedGap L u m),
    integrable_withDensity_iff_integrable_smul' hd (by simp)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  rw [LLFPF0012_reflectedGap_eq_Icc]
  exact (((continuous_const.mul (hv.comp (continuous_id.neg.div_const 2))).mul
    (hW.sub continuous_const)).continuousOn).integrableOn_Icc

/-- The geometric symbol obtained from the physical bounded base is likewise
integrable on every corresponding unit-period gap. -/
theorem G27b_rescaled_gap_integrable (L : ℝ) [Fact (0 < L)]
    {lo up : ℝ} (c : BoundedCoefficients lo up) (u : PeriodL2 L) (m : ℤ) :
    IntegrableOn (fun r => V (1 / L) (fun j => c.val j / L) r -
      rate (1 / L) (fun j => c.val j / L) m)
      (reflectedGap 1 (G25_SL L u) m) (reflectedGapMeasure 1 (G25_SL L u)) :=
  (gapIntegrable_scale_iff L c.val u m).mpr (G27b_reflected_gap_integrable L c u m)

/-- Literal single-gap remainder substitution. The identity is unconditional
in the coefficient sequence, using measurable embedding for totalized integrals.
The bounded-base integrability obligations have been discharged separately. -/
theorem gapTerm_scale (L : ℝ) [Fact (0 < L)]
    (c : ℕ → ℝ) (u : PeriodL2 L) (m : ℤ) :
    (∫ r, (V (1 / L) (fun j => c j / L) r - rate (1 / L) (fun j => c j / L) m)
      ∂((reflectedGapMeasure 1 (G25_SL L u)).restrict (reflectedGap 1 (G25_SL L u) m))) =
    ∫ r, (weight c r - weight c (2 * Real.pi * (m : ℝ) / L))
      ∂((reflectedGapMeasure L u).restrict (reflectedGap L u m)) := by
  have hL : 0 < L := Fact.out
  have hf : MeasurableEmbedding (fun r : ℝ => L * r) := by
    simpa only [Homeomorph.coe_mulLeft₀] using (Homeomorph.mulLeft₀ L hL.ne').measurableEmbedding
  rw [G27b_restrict_sigma_scale, integral_smul_measure, hf.integral_map,
    ENNReal.toReal_ofReal hL.le]
  simp only [G27b_gapIntegrand_scale, smul_eq_mul]
  rw [integral_div, mul_div_cancel₀ _ hL.ne']

end LiebLiniger.FixedPeriod.Conditional.Nls004
