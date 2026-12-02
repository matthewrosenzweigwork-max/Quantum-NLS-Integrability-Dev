import NlsGge.Spectral.ActualSpectralRemainderE02_38

 



noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open NlsGge.SpectralFoundations NlsGge.Pilot NlsGge.Analysis

namespace LLFPUnitHeightPVCandidate

private lemma truncated_integrable {f : ℝ → ℝ} (hf : Integrable f) (hc : Continuous f)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t => f t / (r-t)) {t : ℝ | δ < |t-r|} := by
  refine (hf.abs.div_const δ).integrableOn.mono'
    ((hc.measurable.div (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const (by fun_prop))] with t ht
  rw [Real.norm_eq_abs, abs_div, abs_sub_comm r t]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hδ ht.le

private lemma tail_integrable {u : PhysicalL2} (hu : SobolevSquareSummable 1 (physicalFourier u))
    {A d : ℝ} (hc : IsBandCutE02_38 u A d) (r : ℝ) (hr : |r| ≤ A) :
    Integrable (fun t => gapTailE02_38 u A t / (r-t)) := by
  have hi := integrable_gapTailE02_38 u hu A d hc
  refine (hi.div_const d).mono'
    (((continuous_gapTailE02_38 u A).measurable.div
      (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
  filter_upwards with t
  by_cases ht : gapTailE02_38 u A t = 0
  · simp only [ht, zero_div, norm_zero, le_refl]
  · have hd := tail_dist_E02_38 hc r hr t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (hc.tail_le t).1, abs_sub_comm r t]
    exact div_le_div_of_nonneg_left (hc.tail_le t).1 hc.1 hd

private lemma tail_truncation_eq {u : PhysicalL2}
    {A d : ℝ} (hc : IsBandCutE02_38 u A d) (r : ℝ) (hr : |r| ≤ A)
    {δ : ℝ} (hδ : δ < d) :
    (∫ t in {t : ℝ | δ < |t-r|}, gapTailE02_38 u A t / (r-t)) =
      ∫ t, gapTailE02_38 u A t / (r-t) := by
  rw [← integral_indicator (measurableSet_lt measurable_const (by fun_prop))]
  apply integral_congr_ae
  filter_upwards with t
  change (if δ < |t-r| then gapTailE02_38 u A t / (r-t) else (0 : ℝ)) =
    gapTailE02_38 u A t / (r-t)
  by_cases ht : δ < |t-r|
  · exact if_pos ht
  · have hw : gapTailE02_38 u A t = 0 := by
      by_contra hn
      have hd := tail_dist_E02_38 hc r hr t hn
      exact (not_lt.mpr hd) ((le_of_not_gt ht).trans_lt hδ)
    simp only [if_neg ht, hw, zero_div]

/-- The actual infinite-gap unit height has a symmetric principal value at
EVERY real point under genuine H1 regularity. No compact-support, spectral
regularity, gap label, PV existence or boundary identity is an input. -/
theorem unit_height_principal_value (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u)) (r : ℝ) :
    ∃ h : ℝ,
      Tendsto (fun δ : ℝ => ∫ t in {t : ℝ | δ < |t-r|},
        actualGapHeightE02_38 u t / (r-t)) (𝓝[>] 0) (𝓝 h) ∧
      h = Real.pi * (r - actualQuasimomentumRealPartE02_38 u r) := by
  obtain ⟨K, hK, hloc⟩ := gapLocalization_of_sobolev_E02_38 u hu
  obtain ⟨A, hA, hc⟩ := exists_bandCut_E02_38 u K hK hloc (|r|+1)
  have hr : |r| ≤ A := le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)) hA
  have hA0 : 0 ≤ A := (abs_nonneg r).trans hr
  obtain ⟨H, hH, hholder⟩ := gapCut_holder_E02_38 u A hA0
  have hv : Integrable (actualGapHeightE02_38 u) := (actualGapHeight_integral_eq_normSq_E02_38 u hu).1
  have hci : Integrable (gapCutE02_38 u A) :=
    (continuous_gapCutE02_38 u A).integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc hc.cut_supp)
  have hti := tail_integrable hu hc r hr
  have hpv := tendsto_pvHilbert_E02_38 (continuous_gapCutE02_38 u A) hH hA0 hc.cut_supp hholder r
  let h : ℝ := pvHilbert (gapCutE02_38 u A) r + ∫ t, gapTailE02_38 u A t / (r-t)
  have hsum : Tendsto
      (fun δ : ℝ => (∫ t in {t : ℝ | δ < |t-r|}, gapCutE02_38 u A t / (r-t)) +
        ∫ t, gapTailE02_38 u A t / (r-t)) (𝓝[>] 0) (𝓝 h) :=
    hpv.add_const _
  have heq : (fun δ : ℝ => ∫ t in {t : ℝ | δ < |t-r|}, actualGapHeightE02_38 u t / (r-t))
      =ᶠ[𝓝[>] 0] (fun δ : ℝ =>
        (∫ t in {t : ℝ | δ < |t-r|}, gapCutE02_38 u A t / (r-t)) +
          ∫ t, gapTailE02_38 u A t / (r-t)) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with δ hδ hδ1
    have hδpos : 0 < δ := hδ
    have hfull := truncated_integrable hv (continuous_actualGapHeightE02_38 u) r hδpos
    have hcut := truncated_integrable hci (continuous_gapCutE02_38 u A) r hδpos
    have hf : (fun t => actualGapHeightE02_38 u t / (r-t)) =
        (fun t => gapCutE02_38 u A t / (r-t) + gapTailE02_38 u A t / (r-t)) := by
      funext t
      rw [← add_div]
      congr 1
      unfold gapTailE02_38
      ring
    rw [hf, integral_add hcut hti.integrableOn, tail_truncation_eq hc r hr hδ1]
  refine ⟨h, hsum.congr' heq.symm, ?_⟩
  have hs := realPart_sub_split_E02_38 u hu A 1 hc r hr
  change r - actualQuasimomentumRealPartE02_38 u r = (1 / Real.pi) * h at hs
  calc
    h = Real.pi * ((1 / Real.pi) * h) := by field_simp [Real.pi_ne_zero]
    _ = Real.pi * (r - actualQuasimomentumRealPartE02_38 u r) := by rw [← hs]

/-- The full-height symmetric PV is the negative real upper Cauchy boundary.
The Cauchy integrals are genuinely integrable for each positive height; the
real quasimomentum value is the existing boundary extension, never an
unconstrained evaluation of the chosen upper branch on the real axis. -/
theorem unit_height_principal_value_cauchy_boundary (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u)) (r : ℝ) :
    ∃ h : ℝ,
      Tendsto (fun δ : ℝ => ∫ t in {t : ℝ | δ < |t-r|},
        actualGapHeightE02_38 u t / (r-t)) (𝓝[>] 0) (𝓝 h) ∧
      (∀ η : ℝ, 0 < η → Integrable (fun t : ℝ =>
        (actualGapHeightE02_38 u t : ℂ) /
          ((t : ℂ) - ((r : ℂ) + Complex.I * (η : ℂ))))) ∧
      Tendsto (fun η : ℝ => (∫ t : ℝ,
        (actualGapHeightE02_38 u t : ℂ) /
          ((t : ℂ) - ((r : ℂ) + Complex.I * (η : ℂ)))).re)
        (𝓝[>] 0) (𝓝 (-h)) ∧
      h = Real.pi * (r - actualQuasimomentumRealPartE02_38 u r) := by
  obtain ⟨h, hpv, hh⟩ := unit_height_principal_value u hu r
  let z : ℝ → ℂ := fun η => (r : ℂ) + Complex.I * (η : ℂ)
  let C : ℝ → ℂ := fun η => ∫ t : ℝ,
    (actualGapHeightE02_38 u t : ℂ) / ((t : ℂ) - z η)
  have hi : ∀ η : ℝ, 0 < η → Integrable (fun t : ℝ =>
      (actualGapHeightE02_38 u t : ℂ) / ((t : ℂ) - z η)) := by
    intro η hη
    exact (actualQuasimomentum_herglotz_E02_38 u hu (z η)
      (by simpa only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] using hη)).1
  have hz : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 (r : ℂ)) := by
    have hc : Continuous z := by fun_prop
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [z, Complex.ofReal_zero, mul_zero, add_zero] using ht
  have hk : Tendsto (fun η : ℝ => actualQuasimomentumE02_38 u (z η))
      (𝓝[>] 0) (𝓝 (actualQuasimomentumBoundaryE02_38 u r)) :=
    (tendsto_actualQuasimomentumBoundaryE02_38 u r).comp (vertical_tendsto_upper_E02_38 r)
  have hlim : Tendsto (fun η : ℝ => (Real.pi : ℂ) *
      (actualQuasimomentumE02_38 u (z η) - z η)) (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) * (actualQuasimomentumBoundaryE02_38 u r - (r : ℂ)))) :=
    tendsto_const_nhds.mul (hk.sub hz)
  have heq : C =ᶠ[𝓝[>] (0 : ℝ)] (fun η : ℝ => (Real.pi : ℂ) *
      (actualQuasimomentumE02_38 u (z η) - z η)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hηpos : (0 : ℝ) < η := mem_Ioi.mp hη
    have hzpos : 0 < (z η).im := by
      simpa only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] using hηpos
    have hrep := (actualQuasimomentum_herglotz_E02_38 u hu (z η) hzpos).2
    change actualQuasimomentumE02_38 u (z η) = z η + (1 / Real.pi : ℂ) * C η at hrep
    rw [hrep]
    field_simp [Real.pi_ne_zero]
    <;> ring
  have hreal := (Complex.continuous_re.tendsto _).comp (hlim.congr' heq.symm)
  have hvalue : ((Real.pi : ℂ) *
      (actualQuasimomentumBoundaryE02_38 u r - (r : ℂ))).re = -h := by
    rw [hh]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, zero_mul, sub_zero, actualQuasimomentumRealPartE02_38]
    ring
  refine ⟨h, hpv, hi, ?_, hh⟩
  simpa only [Function.comp_def, C, z, hvalue] using hreal

end LLFPUnitHeightPVCandidate
