import NlsGge.InfiniteVolume.Specification.GaussianShiftMixtureMeasurability
import NlsGge.InfiniteVolume.Specification.MixtureTruncation

/-! Bounded Cameron–Martin shifts and tightness estimates for SP-08. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open NlsGge.Probability

noncomputable section
namespace NlsGge.Specification

variable {H B E : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace B] [MeasurableSpace E]

/-- PB-18 after a measurable observation, uniformly on a CM norm ball. -/
theorem cameronMartin_observed_forward_bounded
    (G : Measure H) [IsGaussian G]
    (hcenter : ∀ L : H →L[ℝ] ℝ, (∫ x, L x ∂G) = 0)
    (T : H → B) (hT : Measurable T) (h : CameronMartinSpace G)
    {M : ℝ} (hM : 0 ≤ M) (hh : ‖h‖ ≤ M)
    (D : Set B) (hD : MeasurableSet D) :
    (G.map (fun x => T (x + cameronMartinInclusion G h))).real D ≤
      Real.exp (M ^ 2 / 2) * Real.sqrt ((G.map T).real D) := by
  have hb := cameronMartin_forward_event_bound G hcenter h (T ⁻¹' D) (hD.preimage hT)
  simp only [Measure.real]
  rw [Measure.map_apply hT hD] 
  rw [Measure.map_apply (show Measurable (fun x : H => T (x + cameronMartinInclusion G h))
    from hT.comp (measurable_id.add_const _)) hD]
  rw [Measure.map_apply (by fun_prop) (hD.preimage hT)] at hb
  have he : Real.exp (cameronMartinNormSq G h / 2) ≤ Real.exp (M ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    unfold cameronMartinNormSq
    nlinarith [norm_nonneg h]
  exact hb.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))

/-- The opposite PB-18 inequality on the same CM norm ball. -/
theorem cameronMartin_observed_reverse_bounded
    (G : Measure H) [IsGaussian G]
    (hcenter : ∀ L : H →L[ℝ] ℝ, (∫ x, L x ∂G) = 0)
    (T : H → B) (hT : Measurable T) (h : CameronMartinSpace G)
    {M : ℝ} (hM : 0 ≤ M) (hh : ‖h‖ ≤ M)
    (D : Set B) (hD : MeasurableSet D) :
    (G.map T).real D ≤ Real.exp (M ^ 2 / 2) *
      Real.sqrt ((G.map (fun x => T (x + cameronMartinInclusion G h))).real D) := by
  have hb := cameronMartin_reverse_event_bound G hcenter h (T ⁻¹' D) (hD.preimage hT)
  simp only [Measure.real]
  rw [Measure.map_apply hT hD]
  rw [Measure.map_apply (show Measurable (fun x : H => T (x + cameronMartinInclusion G h))
    from hT.comp (measurable_id.add_const _)) hD]
  rw [Measure.map_apply (by fun_prop) (hD.preimage hT)] at hb
  have he : Real.exp (cameronMartinNormSq G h / 2) ≤ Real.exp (M ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    unfold cameronMartinNormSq
    nlinarith [norm_nonneg h]
  exact hb.trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))

/-- Uniform tightness controls the supremum of the discarded masses. -/
theorem shift_tail_iSup_le {ι : Type*} (E : ι → Type*) [∀ i, MeasurableSpace (E i)]
    (π : ∀ i, Measure (E i)) (r : ∀ i, E i → ℝ)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ i,
      π i {e | M < r i e} ≤ ENNReal.ofReal ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ (⨆ i, π i {e | M < r i e}) ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM⟩ := htight ε hε
  refine ⟨max M 0, le_max_right _ _, iSup_le fun i => ?_⟩
  exact (measure_mono (μ := π i) (show {e | max M 0 < r i e} ⊆ {e | M < r i e}
    from fun e he => lt_of_le_of_lt (le_max_left M 0) (show max M 0 < r i e from he))).trans (hM i)

/-- The supremum of tail masses tends to zero with the common threshold. -/
theorem shift_tail_iSup_tendsto_zero {ι : Type*}
    (E : ι → Type*) [∀ i, MeasurableSpace (E i)]
    (π : ∀ i, Measure (E i)) (r : ∀ i, E i → ℝ)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ i,
      π i {e | M < r i e} ≤ ENNReal.ofReal ε) :
    Tendsto (fun M : ℝ => ⨆ i, π i {e | M < r i e}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨δ, hδ, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨M, _, hM⟩ := shift_tail_iSup_le E π r htight (by simpa using hδpos)
  filter_upwards [eventually_ge_atTop M] with N hN
  exact le_trans (iSup_le fun i => (measure_mono (fun _ he =>
    lt_of_le_of_lt hN he)).trans (le_iSup (fun i => π i {e | M < r i e}) i))
    (hM.trans hδε.le)

end NlsGge.Specification

namespace NlsGge.Specification

variable {H B E : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace B] [MeasurableSpace E]

/-- Forward event control for the actual shift mixture. -/
theorem cameronMartin_mixture_forward_real
    (G : Measure H) [IsGaussian G]
    (hcenter : ∀ L : H →L[ℝ] ℝ, (∫ x, L x ∂G) = 0)
    (T : H → B) (hT : Measurable T) (π : Measure E) [IsProbabilityMeasure π]
    (h : E → CameronMartinSpace G)
    (hh : @Measurable E (CameronMartinSpace G) _ (borel _) h)
    {M : ℝ} (hM : 0 ≤ M) (D : Set B) (hD : MeasurableSet D) :
    (∫ e, (G.map (fun x => T (x + cameronMartinInclusion G (h e)))).real D ∂π) ≤
      π.real {e | M < ‖h e‖} + Real.exp (M ^ 2 / 2) * Real.sqrt ((G.map T).real D) := by
  let F : E × H → B := fun p => T (p.2 + cameronMartinInclusion G (h p.1))
  have hF := measurable_cameronMartin_observation G h hh T hT
  have hm := (Measure.measurable_coe hD).comp (measurable_parameter_map G F hF)
  have hprob (e : E) : IsProbabilityMeasure (G.map (fun x => F (e, x))) :=
    Measure.isProbabilityMeasure_map_iff
      (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable |>.2 inferInstance
  have hi := integrable_probability_event_function π hm.ennreal_toReal
    (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  have hs : MeasurableSet {e | ‖h e‖ ≤ M} :=
    measurableSet_le (measurable_cameronMartin_norm G h hh) measurable_const
  have hb := integral_event_le_bad_mass_add π hi (fun _ => measureReal_le_one) hs
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    (fun e he => cameronMartin_observed_forward_bounded G hcenter T hT (h e) hM he D hD)
  simpa only [Set.compl_ofPred, not_le, Function.comp_apply, F, Measure.real] using hb

/-- Reverse event control once at least half the shifts lie in the norm ball. -/
theorem cameronMartin_mixture_reverse_real
    (G : Measure H) [IsGaussian G]
    (hcenter : ∀ L : H →L[ℝ] ℝ, (∫ x, L x ∂G) = 0)
    (T : H → B) (hT : Measurable T) (π : Measure E) [IsProbabilityMeasure π]
    (h : E → CameronMartinSpace G)
    (hh : @Measurable E (CameronMartinSpace G) _ (borel _) h)
    {M : ℝ} (hM : 0 ≤ M) (hmass : π.real {e | M < ‖h e‖} ≤ 1 / 2)
    (D : Set B) (hD : MeasurableSet D) :
    (G.map T).real D ≤ Real.sqrt 2 * Real.exp (M ^ 2 / 2) *
      Real.sqrt (∫ e, (G.map (fun x => T (x + cameronMartinInclusion G (h e)))).real D ∂π) := by
  let F : E × H → B := fun p => T (p.2 + cameronMartinInclusion G (h p.1))
  have hF := measurable_cameronMartin_observation G h hh T hT
  have hm := (Measure.measurable_coe hD).comp (measurable_parameter_map G F hF)
  have hprob (e : E) : IsProbabilityMeasure (G.map (fun x => F (e, x))) :=
    Measure.isProbabilityMeasure_map_iff
      (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable |>.2 inferInstance
  have hi := integrable_probability_event_function π hm.ennreal_toReal
    (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  have hs : MeasurableSet {e | ‖h e‖ ≤ M} :=
    measurableSet_le (measurable_cameronMartin_norm G h hh) measurable_const
  have hhalf : (1 / 2 : ℝ) ≤ π.real {e | ‖h e‖ ≤ M} := by
    have hc := measureReal_add_measureReal_compl (μ := π) hs
    simp only [Set.compl_ofPred, not_le, probReal_univ] at hc
    linarith only [hc, hmass]
  exact event_le_sqrt_integral_of_half_mass π hi (fun _ => measureReal_nonneg) hs
    hhalf measureReal_nonneg (Real.exp_pos _).le
    (fun e he => cameronMartin_observed_reverse_bounded G hcenter T hT (h e) hM he D hD)

end NlsGge.Specification

namespace NlsGge.Specification

variable {E H B : Type*} [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace B]

/-- Real event evaluation of a probability mixture, with integrability established first. -/
theorem parameterMixture_real_apply
    (G : Measure H) [IsProbabilityMeasure G] (π : Measure E) [IsProbabilityMeasure π]
    (F : E × H → B) (hF : Measurable F) (D : Set B) (hD : MeasurableSet D) :
    ((parameterMixture G π F hF : ProbabilityMeasure B) : Measure B).real D =
      ∫ e, (G.map (fun x => F (e, x))).real D ∂π := by
  have hm : Measurable (fun e => G.map (fun x => F (e, x)) D) :=
    (Measure.measurable_coe hD).comp (measurable_parameter_map G F hF)
  have hprob (e : E) : IsProbabilityMeasure (G.map (fun x => F (e, x))) :=
    Measure.isProbabilityMeasure_map_iff
      (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable |>.2 inferInstance
  have hi : Integrable (fun e => (G.map (fun x => F (e, x))).real D) π :=
    integrable_probability_event_function π hm.ennreal_toReal
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  change (π.bind (fun e => G.map (fun x => F (e, x))) D).toReal = _
  rw [Measure.bind_apply hD (measurable_parameter_map G F hF).aemeasurable]
  exact (integral_toReal hm.aemeasurable
    (Eventually.of_forall fun e => measure_lt_top _ _)).symm

end NlsGge.Specification
