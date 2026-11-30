import NlsGge.InfiniteVolume.Specification.GaussianShiftMixtureBounds
import NlsGge.InfiniteVolume.Specification.ShiftMixtureModulus

/-! Integrating component event bounds and assembling the common SP-08 modulus. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open NlsGge.Probability

noncomputable section
namespace NlsGge.Specification

theorem ofReal_sqrt_measure {B : Type*} [MeasurableSpace B]
    (Q : Measure B) [IsFiniteMeasure Q] (D : Set B) :
    ENNReal.ofReal (Real.sqrt (Q.real D)) = (Q D) ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by norm_num),
    ofReal_measureReal]

/-- Pure integration and optimization step. In its applications the component
bounds are supplied by the checked PB-18 single or product lemmas. -/
theorem parameter_mixture_uniform_comparison
    {ι : Type*} (H E B : ι → Type*)
    [∀ i, MeasurableSpace (H i)] [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (B i)]
    (G : ∀ i, Measure (H i)) [∀ i, IsProbabilityMeasure (G i)]
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (Q : ∀ i, Measure (B i)) [∀ i, IsProbabilityMeasure (Q i)]
    (F : ∀ i, E i × H i → B i) (hF : ∀ i, Measurable (F i))
    (r : ∀ i, E i → ℝ) (hr : ∀ i, Measurable (r i))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ i,
      π i {e | M < r i e} ≤ ENNReal.ofReal ε)
    (hcomponent : ∀ M : ℝ, 0 ≤ M → ∀ i e, r i e ≤ M → ∀ D, MeasurableSet D →
      (G i |>.map (fun x => F i (e, x))).real D ≤
          Real.exp (M ^ 2 / 2) * Real.sqrt ((Q i).real D) ∧
      (Q i).real D ≤ Real.exp (M ^ 2 / 2) *
        Real.sqrt ((G i |>.map (fun x => F i (e, x))).real D)) :
    let R : ∀ i, ProbabilityMeasure (B i) := fun i => parameterMixture (G i) (π i) (F i) (hF i)
    let η : ℝ → ℝ≥0∞ := fun M => ⨆ i, π i {e | M < r i e}
    (∃ ω : ℝ → ℝ, UniformMutualAC (fun i => (R i : Measure (B i))) Q ω) ∧
    (∀ M : ℝ, 0 ≤ M → ∀ i D, MeasurableSet D →
      (R i : Measure (B i)) D ≤ η M + ENNReal.ofReal (Real.exp (M ^ 2 / 2)) * (Q i D) ^ (1 / 2 : ℝ)) ∧
    (∀ M : ℝ, 0 ≤ M → η M ≤ 1 / 2 → ∀ i D, MeasurableSet D →
      Q i D ≤ ENNReal.ofReal (Real.sqrt 2 * Real.exp (M ^ 2 / 2)) *
        ((R i : Measure (B i)) D) ^ (1 / 2 : ℝ)) := by
  intro R η
  have hprob (i : ι) (e : E i) : IsProbabilityMeasure ((G i).map (fun x => F i (e, x))) :=
    Measure.isProbabilityMeasure_map_iff
      ((hF i).comp (measurable_const.prodMk measurable_id)).aemeasurable |>.2 inferInstance
  have hi (i : ι) (D : Set (B i)) (hD : MeasurableSet D) :
      Integrable (fun e => ((G i).map (fun x => F i (e, x))).real D) (π i) := by
    apply integrable_probability_event_function (π i)
      (((Measure.measurable_coe hD).comp (measurable_parameter_map (G i) (F i) (hF i))).ennreal_toReal)
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  have hs (i : ι) (M : ℝ) : MeasurableSet {e | r i e ≤ M} :=
    measurableSet_le (hr i) measurable_const
  have hηle (M : ℝ) : η M ≤ 1 := iSup_le fun _ => prob_le_one
  have hηfin (M : ℝ) : η M ≠ ∞ := ne_of_lt ((hηle M).trans_lt (by simp))
  have hfw (M : ℝ) (hM : 0 ≤ M) (i : ι) (D : Set (B i)) (hD : MeasurableSet D) :
      (R i : Measure (B i)).real D ≤ (π i).real {e | M < r i e} +
        Real.exp (M ^ 2 / 2) * Real.sqrt ((Q i).real D) := by
    rw [parameterMixture_real_apply (G i) (π i) (F i) (hF i) D hD]
    simpa only [Set.compl_ofPred, not_le] using
      integral_event_le_bad_mass_add (π i) (hi i D hD) (fun _ => measureReal_le_one) (hs i M)
        (by positivity : 0 ≤ Real.exp (M ^ 2 / 2) * Real.sqrt ((Q i).real D))
        (fun e he => (hcomponent M hM i e he D hD).1)
  have hrv (M : ℝ) (hM : 0 ≤ M) (hη : η M ≤ 1 / 2)
      (i : ι) (D : Set (B i)) (hD : MeasurableSet D) :
      (Q i).real D ≤ Real.sqrt 2 * Real.exp (M ^ 2 / 2) *
        Real.sqrt ((R i : Measure (B i)).real D) := by
    have htail : (π i).real {e | M < r i e} ≤ 1 / 2 := by
      have hb := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞)
        ((le_iSup (fun i => π i {e | M < r i e}) i).trans hη)
      simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, Measure.real] using hb
    have hhalf : (1 / 2 : ℝ) ≤ (π i).real {e | r i e ≤ M} := by
      have hc := measureReal_add_measureReal_compl (μ := π i) (hs i M)
      simp only [Set.compl_ofPred, not_le, probReal_univ] at hc
      linarith only [hc, htail]
    rw [parameterMixture_real_apply (G i) (π i) (F i) (hF i) D hD]
    exact event_le_sqrt_integral_of_half_mass (π i) (hi i D hD)
      (fun _ => measureReal_nonneg) (hs i M) hhalf measureReal_nonneg (Real.exp_pos _).le
      (fun e he => (hcomponent M hM i e he D hD).2)
  have hτtight : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ (η M).toReal < ε := by
    intro ε hε
    obtain ⟨M, hM, hsmall⟩ := shift_tail_iSup_le E π r htight (half_pos hε)
    refine ⟨M, hM, ?_⟩
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall
    rw [ENNReal.toReal_ofReal (half_pos hε).le] at hb
    linarith only [hb, hε]
  obtain ⟨M₀, hM₀, hhalf⟩ := shift_tail_iSup_le E π r htight (by norm_num : (0 : ℝ) < 1 / 2)
  have hhalf' : η M₀ ≤ 1 / 2 := by
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] using hhalf
  refine ⟨?_, ?_, ?_⟩
  · apply exists_uniformMutualAC_of_sqrt_bounds (fun i => (R i : Measure (B i))) Q
      (fun M => (η M).toReal) (fun M => Real.exp (M ^ 2 / 2))
      (fun _ => ENNReal.toReal_nonneg) (fun _ => (Real.exp_pos _).le) hτtight
      (Real.sqrt 2 * Real.exp (M₀ ^ 2 / 2)) (by positivity) ?_ (hrv M₀ hM₀ hhalf')
    intro M hM i D hD
    exact (hfw M hM i D hD).trans (add_le_add
      (ENNReal.toReal_mono (hηfin M) (le_iSup (fun i => π i {e | M < r i e}) i)) le_rfl)
  · intro M hM i D hD
    have hb := ENNReal.ofReal_le_ofReal (hfw M hM i D hD)
    rw [ofReal_measureReal,
      ENNReal.ofReal_add measureReal_nonneg (by positivity), ofReal_measureReal,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_sqrt_measure] at hb
    exact hb.trans (add_le_add (le_iSup (fun i => π i {e | M < r i e}) i) le_rfl)
  · intro M hM hη i D hD
    have hb := ENNReal.ofReal_le_ofReal (hrv M hM hη i D hD)
    rw [ofReal_measureReal,
      ENNReal.ofReal_mul (by positivity), ofReal_sqrt_measure] at hb
    exact hb

end NlsGge.Specification
