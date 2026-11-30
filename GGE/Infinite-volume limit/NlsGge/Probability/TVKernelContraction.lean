import Mathlib
import NlsGge.Probability.TotalVariation

/-! PB-02: total-variation kernel contraction, tensoring and less conditioning (spec thm:PB-02,

-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace NlsGge.Probability



section Layer

variable {X : Type*} [MeasurableSpace X]

/-- Layer-cake representation of the integral of a `[0,1]`-valued measurable test. -/
lemma integral_eq_setIntegral_meas_lt (μ : Measure X) [IsProbabilityMeasure μ]
    {h : X → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) :
    ∫ x, h x ∂μ = ∫ t in Ioi 0, (μ {x | t < h x}).toReal := by
  have hnn : 0 ≤ᵐ[μ] h := Eventually.of_forall h0
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  have hl := lintegral_eq_lintegral_meas_lt μ hnn hm.aemeasurable
  have hanti : Antitone fun t : ℝ => μ {x | t < h x} := by
    intro s t hst
    exact measure_mono fun x hx => lt_of_le_of_lt hst hx
  rw [hl, integral_toReal hanti.measurable.aemeasurable]
  exact Filter.Eventually.of_forall fun t => measure_lt_top _ _

lemma integrable_layer (μ : Measure X) [IsProbabilityMeasure μ]
    {h : X → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1) :
    Integrable (fun t : ℝ => (μ {x | t < h x}).toReal) (volume.restrict (Ioi 0)) := by
  have hanti : Antitone fun t : ℝ => μ {x | t < h x} := by
    intro s t hst
    exact measure_mono fun x hx => lt_of_le_of_lt hst hx
  refine integrable_toReal_of_lintegral_ne_top hanti.measurable.aemeasurable ?_
  have hl := lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall h0) hm.aemeasurable
  rw [← hl]
  have hle : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ 1 := by
    calc ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ :=
          lintegral_mono fun x => ENNReal.ofReal_le_one.2 (h1 x)
      _ = 1 := by simp
  exact ne_top_of_le_ne_top ENNReal.one_ne_top hle

lemma abs_integral_sub_le_probabilityTV (p q : Measure X) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {h : X → ℝ} (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x)
    (h1 : ∀ x, h x ≤ 1) :
    |∫ x, h x ∂p - ∫ x, h x ∂q| ≤ probabilityTV p q := by
  rw [integral_eq_setIntegral_meas_lt p hm h0, integral_eq_setIntegral_meas_lt q hm h0,
    ← integral_sub (integrable_layer p hm h0 h1) (integrable_layer q hm h0 h1)]
  have hTV : ∫ t in Ioi (0:ℝ), |(p {x | t < h x}).toReal - (q {x | t < h x}).toReal|
      ≤ ∫ t in Ioi (0:ℝ), (Ioc (0:ℝ) 1).indicator (fun _ => probabilityTV p q) t := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t ht => ?_
    · exact ((integrable_layer p hm h0 h1).sub (integrable_layer q hm h0 h1)).abs
    · refine (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const ?_ ?_)
      · rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self]
        simp
      · simp
    · by_cases ht1 : t ≤ 1
      · rw [Set.indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht, ht1⟩)]
        exact abs_real_sub_le_probabilityTV p q (measurableSet_lt measurable_const hm)
      · have hset : {x | t < h x} = ∅ := by
          ext x
          simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
          exact (h1 x).trans (not_le.1 ht1).le
        have hp : p {x | t < h x} = 0 := by rw [hset, measure_empty]
        have hq : q {x | t < h x} = 0 := by rw [hset, measure_empty]
        rw [Set.indicator_of_notMem (fun hm' => ht1 hm'.2), hp, hq]
        simp
  have hconst : ∫ t in Ioi (0:ℝ), (Ioc (0:ℝ) 1).indicator (fun _ => probabilityTV p q) t
      = probabilityTV p q := by
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self, setIntegral_const]
    simp
  calc |∫ t in Ioi (0:ℝ), ((p {x | t < h x}).toReal - (q {x | t < h x}).toReal)|
      ≤ ∫ t in Ioi (0:ℝ), |(p {x | t < h x}).toReal - (q {x | t < h x}).toReal| :=
        abs_integral_le_integral_abs
    _ ≤ _ := hTV
    _ = probabilityTV p q := hconst

end Layer

section Parts

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The integral of the sections of a measurable set against a probability (real form). -/
lemma bind_real_eq_integral (μ : Measure X) [IsProbabilityMeasure μ] (T : Kernel X Y)
    [IsMarkovKernel T] {D : Set Y} (hD : MeasurableSet D) :
    (μ.bind fun x => T x).real D = ∫ x, (T x D).toReal ∂μ := by
  rw [Measure.real, Measure.bind_apply hD (Kernel.aemeasurable T),
    integral_toReal (Kernel.measurable_coe T hD).aemeasurable
      (Filter.Eventually.of_forall fun x => measure_lt_top _ _)]

/-- Part (a): kernel contraction of total variation. -/
theorem probabilityTV_bind_le (p q : Measure X) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (T : Kernel X Y) [IsMarkovKernel T] :
    probabilityTV (p.bind fun x => T x) (q.bind fun x => T x) ≤ probabilityTV p q := by
  haveI : IsProbabilityMeasure (p.bind fun x => T x) :=
    isProbabilityMeasure_bind (Kernel.aemeasurable T) (Filter.Eventually.of_forall fun x => inferInstance)
  haveI : IsProbabilityMeasure (q.bind fun x => T x) :=
    isProbabilityMeasure_bind (Kernel.aemeasurable T) (Filter.Eventually.of_forall fun x => inferInstance)
  haveI : Nonempty {D : Set Y // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  unfold probabilityTV
  refine ciSup_le fun D => ?_
  rw [bind_real_eq_integral p T D.2, bind_real_eq_integral q T D.2]
  exact abs_integral_sub_le_probabilityTV p q
    (Kernel.measurable_coe T D.2 |>.ennreal_toReal)
    (fun x => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))

/-- Part (b): tensoring both probabilities with a fixed probability preserves the distance. -/
theorem probabilityTV_prod_eq (p q : Measure X) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (r : Measure Y) [IsProbabilityMeasure r] :
    probabilityTV (p.prod r) (q.prod r) = probabilityTV p q := by
  haveI : Nonempty {D : Set X // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  haveI : Nonempty {D : Set (X × Y) // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  apply le_antisymm
  · unfold probabilityTV
    refine ciSup_le fun D => ?_
    have hD := D.2
    have hsec : ∀ μ : Measure X, [IsProbabilityMeasure μ] →
        (μ.prod r).real D.1 = ∫ x, (r (Prod.mk x ⁻¹' D.1)).toReal ∂μ := by
      intro μ _
      rw [Measure.real, Measure.prod_apply hD, integral_toReal
        (measurable_measure_prodMk_left hD).aemeasurable
        (Filter.Eventually.of_forall fun x => measure_lt_top _ _)]
    rw [hsec p, hsec q]
    exact abs_integral_sub_le_probabilityTV p q
      ((measurable_measure_prodMk_left hD).ennreal_toReal)
      (fun x => ENNReal.toReal_nonneg)
      (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  · unfold probabilityTV
    refine ciSup_le fun A => ?_
    have hA := A.2
    have hprod : MeasurableSet (A.1 ×ˢ (univ : Set Y)) := hA.prod MeasurableSet.univ
    have key := abs_real_sub_le_probabilityTV (p.prod r) (q.prod r) hprod
    have hpr : (p.prod r).real (A.1 ×ˢ univ) = p.real A.1 := by
      simp [Measure.real, Measure.prod_prod]
    have hqr : (q.prod r).real (A.1 ×ˢ univ) = q.real A.1 := by
      simp [Measure.real, Measure.prod_prod]
    rw [hpr, hqr] at key
    exact key

end Parts


/-- Convexity of total variation in the first argument for kernel mixtures (the step used in (c)). -/
theorem probabilityTV_bind_kernel_le_integral {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [StandardBorelSpace Y] [StandardBorelSpace X] (ν : Measure Y) [IsProbabilityMeasure ν]
    (K : Kernel Y X) [IsMarkovKernel K] (r : Measure X) [IsProbabilityMeasure r] :
    probabilityTV (ν.bind fun y => K y) r ≤ ∫ y, probabilityTV (K y) r ∂ν := by
  haveI : IsProbabilityMeasure (ν.bind fun y => K y) :=
    isProbabilityMeasure_bind (Kernel.aemeasurable K) (Filter.Eventually.of_forall fun _ => inferInstance)
  have hmeas : Measurable fun y => probabilityTV (K y) ((Kernel.const Y r) y) :=
    (totalVariation_jointKernels ν K (Kernel.const Y r)).1
  simp only [Kernel.const_apply] at hmeas
  have hint : Integrable (fun y => probabilityTV (K y) r) ν :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (probabilityTV_nonneg (K y) r)]
        exact probabilityTV_le_one (K y) r)
  haveI : Nonempty {D : Set X // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  unfold probabilityTV
  refine ciSup_le fun D => ?_
  have hD := D.2
  have hK : Integrable (fun y => (K y).real D.1) ν :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Kernel.measurable_coe K hD).ennreal_toReal.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hsub : (ν.bind fun y => K y).real D.1 - r.real D.1
      = ∫ y, ((K y).real D.1 - r.real D.1) ∂ν := by
    rw [integral_sub hK (integrable_const _), integral_const, bind_real_eq_integral ν K hD]
    simp [Measure.real]
  calc |(ν.bind fun y => K y).real D.1 - r.real D.1|
      = |∫ y, ((K y).real D.1 - r.real D.1) ∂ν| := by rw [hsub]
    _ ≤ ∫ y, |(K y).real D.1 - r.real D.1| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ y, probabilityTV (K y) r ∂ν :=
        integral_mono ((hK.sub (integrable_const _)).abs) hint
          fun y => abs_real_sub_le_probabilityTV (K y) r hD

end NlsGge.Probability

namespace NlsGge.Probability


theorem condDistrib_tower {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xr : Ω → X) (Yr : Ω → Y)
    (hX : Measurable Xr) (hY : Measurable Yr) (g : Y → Z) (hg : Measurable g) :
    condDistrib Xr (g ∘ Yr) P =ᵐ[P.map (g ∘ Yr)]
      (condDistrib Xr Yr P ∘ₖ condDistrib Yr (g ∘ Yr) P) := by
  have hZ : Measurable (g ∘ Yr) := hg.comp hY
  set κ : Kernel Z X := condDistrib Xr Yr P ∘ₖ condDistrib Yr (g ∘ Yr) P with hκdef
  have hκ : P.map (fun ω => ((g ∘ Yr) ω, Xr ω)) = (P.map (g ∘ Yr)) ⊗ₘ κ := by
    have hPZ : (P.map (g ∘ Yr)) ⊗ₘ (condDistrib Yr (g ∘ Yr) P) =
        P.map (fun ω => ((g ∘ Yr) ω, Yr ω)) :=
      compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable
    refine ext_of_generate_finite
      (image2 (· ×ˢ ·) {s : Set Z | MeasurableSet s} {t : Set X | MeasurableSet t})
      generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨s, hs, t, ht, rfl⟩
      have hs' : MeasurableSet s := hs
      have ht' : MeasurableSet t := ht
      rw [Measure.map_apply (hZ.prodMk hX) (hs'.prod ht'),
        Measure.compProd_apply_prod hs' ht']
      have hpre : (fun ω => ((g ∘ Yr) ω, Xr ω)) ⁻¹' (s ×ˢ t) =
          Yr ⁻¹' (g ⁻¹' s) ∩ Xr ⁻¹' t := by
        ext ω; simp
      rw [hpre]
      let F : Z × Y → ℝ≥0∞ := fun q => s.indicator (fun _ => (1 : ℝ≥0∞)) q.1 *
        condDistrib Xr Yr P q.2 t
      have hFm : Measurable F :=
        ((measurable_const.indicator hs').comp measurable_fst).mul
          ((Kernel.measurable_coe _ ht').comp measurable_snd)
      have hA : ∫⁻ ω, F ((g ∘ Yr) ω, Yr ω) ∂P = P (Yr ⁻¹' (g ⁻¹' s) ∩ Xr ⁻¹' t) := by
        have hpt : ∀ ω, F ((g ∘ Yr) ω, Yr ω) =
            (Yr ⁻¹' (g ⁻¹' s)).indicator (fun ω => condDistrib Xr Yr P (Yr ω) t) ω := by
          intro ω
          by_cases h : g (Yr ω) ∈ s
          · have h' : ω ∈ Yr ⁻¹' (g ⁻¹' s) := h
            simp only [F, Function.comp_apply, Set.indicator_of_mem h, one_mul,
              Set.indicator_of_mem h']
          · have h' : ω ∉ Yr ⁻¹' (g ⁻¹' s) := h
            simp only [F, Function.comp_apply, Set.indicator_of_notMem h, zero_mul,
              Set.indicator_of_notMem h']
        rw [lintegral_congr hpt, lintegral_indicator (hY (hg hs'))]
        exact setLIntegral_preimage_condDistrib hY hX.aemeasurable ht' (hg hs')
      have hB : ∫⁻ ω, F ((g ∘ Yr) ω, Yr ω) ∂P =
          ∫⁻ z in s, κ z t ∂(P.map (g ∘ Yr)) := by
        rw [← lintegral_map hFm (hZ.prodMk hY), ← hPZ, Measure.lintegral_compProd hFm]
        have hinner : ∀ z, ∫⁻ y, F (z, y) ∂(condDistrib Yr (g ∘ Yr) P z) =
            s.indicator (fun z => κ z t) z := by
          intro z
          have hκz : κ z t = ∫⁻ y, condDistrib Xr Yr P y t ∂(condDistrib Yr (g ∘ Yr) P z) := by
            rw [hκdef, Kernel.comp_apply, Measure.bind_apply ht' (Kernel.aemeasurable _)]
          by_cases hz : z ∈ s
          · rw [Set.indicator_of_mem hz, hκz]
            simp only [F, Set.indicator_of_mem hz, one_mul]
          · rw [Set.indicator_of_notMem hz]
            simp only [F, Set.indicator_of_notMem hz, zero_mul, lintegral_zero]
        rw [lintegral_congr hinner, lintegral_indicator hs']
      exact hA.symm.trans hB
    · simp [measure_univ]
  exact condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hX.aemeasurable hκ

end NlsGge.Probability

namespace NlsGge.Probability


theorem integral_pair_eq_integral_condDistrib {Ω Z Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Zr : Ω → Z) (Yr : Ω → Y)
    (hZ : Measurable Zr) (hY : Measurable Yr) {F : Z × Y → ℝ} (hF : Measurable F)
    (C : ℝ) (hC : ∀ p, |F p| ≤ C) :
    ∫ ω, F (Zr ω, Yr ω) ∂P = ∫ z, ∫ y, F (z, y) ∂(condDistrib Yr Zr P z) ∂(P.map Zr) := by
  have hmap : ∫ ω, F (Zr ω, Yr ω) ∂P = ∫ p, F p ∂(P.map fun ω => (Zr ω, Yr ω)) := by
    rw [integral_map (hZ.prodMk hY).aemeasurable hF.aestronglyMeasurable]
  rw [hmap, ← compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable]
  refine integral_compProd (Integrable.mono' (integrable_const C) hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_))
  rw [Real.norm_eq_abs]
  exact hC p

end NlsGge.Probability

namespace NlsGge.Probability

/-- Congruence of total variation in the first measure (instances are propositional). -/
lemma probabilityTV_congr_one {α : Type*} [MeasurableSpace α] {μ μ' : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : μ = μ') : probabilityTV μ ν = probabilityTV μ' ν := by
  subst h; rfl

theorem less_conditioning {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (Xr : Ω → X) (Yr : Ω → Y) (g : Y → Z)
    (r : Measure X) [IsProbabilityMeasure r]
    (hX : Measurable Xr) (hY : Measurable Yr) (hg : Measurable g) :
    ∫ ω, probabilityTV (condDistrib Xr (g ∘ Yr) P (g (Yr ω))) r ∂P ≤
      ∫ ω, probabilityTV (condDistrib Xr Yr P (Yr ω)) r ∂P := by
  have hZ : Measurable (g ∘ Yr) := hg.comp hY
  set K := condDistrib Xr Yr P with hK
  set νz := condDistrib Yr (g ∘ Yr) P with hνz
  set κ : Kernel Z X := K ∘ₖ νz with hκ
  set f : Y → ℝ := fun y => probabilityTV (K y) r with hf
  have hfm : Measurable f := by
    have h := (totalVariation_jointKernels (P.map Yr) K (Kernel.const Y r)).1
    simpa [hf] using h
  have hf0 : ∀ y, 0 ≤ f y := fun y => probabilityTV_nonneg (K y) r
  have hf1 : ∀ y, f y ≤ 1 := fun y => probabilityTV_le_one (K y) r
  have hae := condDistrib_tower P Xr Yr hX hY g hg
  have hae' : ∀ᵐ ω ∂P, condDistrib Xr (g ∘ Yr) P ((g ∘ Yr) ω) = κ ((g ∘ Yr) ω) :=
    ae_of_ae_map hZ.aemeasurable hae
  have hκm : Measurable fun z => probabilityTV (κ z) r := by
    have h := (totalVariation_jointKernels (P.map (g ∘ Yr)) κ (Kernel.const Z r)).1
    simpa using h
  have hconv : ∀ z, probabilityTV (κ z) r ≤ ∫ y, f y ∂(νz z) := by
    intro z
    have hk : κ z = (νz z).bind (fun y => K y) := by
      rw [hκ]; exact Kernel.comp_apply K νz z
    exact (probabilityTV_congr_one r hk).le.trans (probabilityTV_bind_kernel_le_integral (νz z) K r)
  have hmeas_inner : StronglyMeasurable fun z => ∫ y, f y ∂(νz z) :=
    (hfm.stronglyMeasurable).integral_kernel
  have hinner_bd : ∀ z, ‖∫ y, f y ∂(νz z)‖ ≤ 1 := by
    intro z
    have h := norm_integral_le_of_norm_le_const (μ := νz z) (C := 1)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]; exact hf1 y)
    simpa using h
  have hmid : ∫ ω, (∫ y, f y ∂(νz ((g ∘ Yr) ω))) ∂P = ∫ ω, f (Yr ω) ∂P := by
    have h2 := integral_pair_eq_integral_condDistrib P (g ∘ Yr) Yr hZ hY
      (F := fun q : Z × Y => f q.2) (hfm.comp measurable_snd) 1
      (fun q => by
        rw [abs_of_nonneg (hf0 q.2)]; exact hf1 q.2)
    rw [integral_map hZ.aemeasurable hmeas_inner.aestronglyMeasurable] at h2
    exact h2.symm
  have int1 : Integrable (fun ω => probabilityTV (κ ((g ∘ Yr) ω)) r) P :=
    Integrable.mono' (integrable_const (1 : ℝ)) ((hκm.comp hZ).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (probabilityTV_nonneg (κ ((g ∘ Yr) ω)) r)]
        exact probabilityTV_le_one (κ ((g ∘ Yr) ω)) r)
  have int2 : Integrable (fun ω => ∫ y, f y ∂(νz ((g ∘ Yr) ω))) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((hmeas_inner.comp_measurable hZ).aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hinner_bd _)
  calc ∫ ω, probabilityTV (condDistrib Xr (g ∘ Yr) P (g (Yr ω))) r ∂P
      = ∫ ω, probabilityTV (κ ((g ∘ Yr) ω)) r ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hae'] with ω hω
        exact probabilityTV_congr_one r hω
    _ ≤ ∫ ω, ∫ y, f y ∂(νz ((g ∘ Yr) ω)) ∂P :=
        integral_mono int1 int2 (fun ω => hconv _)
    _ = ∫ ω, f (Yr ω) ∂P := hmid


/-- PB-02 (node): (a) contraction, (b) tensoring, (c) less conditioning. Each clause is quantified independently;
standard Borel spaces appear only in (c), as in the source (09_probability_C06.tex lines 77-120). The kernels
KY and KZ in (c) are ARBITRARY regular conditional laws of X given Y and given Z = g ∘ Y, expressed by the
defining joint-law equations hKY and hKZ. -/
theorem tv_kernel_contraction :
    (∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (p q : Measure X)
      [IsProbabilityMeasure p] [IsProbabilityMeasure q] (T : Kernel X Y) [IsMarkovKernel T],
      letI : IsProbabilityMeasure (p.bind fun x => T x) :=
        isProbabilityMeasure_bind (Kernel.aemeasurable T) (Filter.Eventually.of_forall fun _ => inferInstance)
      letI : IsProbabilityMeasure (q.bind fun x => T x) :=
        isProbabilityMeasure_bind (Kernel.aemeasurable T) (Filter.Eventually.of_forall fun _ => inferInstance)
      probabilityTV (p.bind fun x => T x) (q.bind fun x => T x) ≤ probabilityTV p q) ∧
    (∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (p q : Measure X)
      [IsProbabilityMeasure p] [IsProbabilityMeasure q] (r : Measure Y) [IsProbabilityMeasure r],
      probabilityTV (p.prod r) (q.prod r) = probabilityTV p q) ∧
    (∀ {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
      [MeasurableSpace Z] [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
      (P : Measure Ω) [IsProbabilityMeasure P] (Xr : Ω → X) (Yr : Ω → Y) (g : Y → Z)
      (KY : Kernel Y X) [IsMarkovKernel KY] (KZ : Kernel Z X) [IsMarkovKernel KZ] (r : Measure X)
      [IsProbabilityMeasure r],
      Measurable Xr → Measurable Yr → Measurable g →
      P.map (fun ω => (Yr ω, Xr ω)) = P.map Yr ⊗ₘ KY →
      P.map (fun ω => (g (Yr ω), Xr ω)) = P.map (g ∘ Yr) ⊗ₘ KZ →
      ∫ ω, probabilityTV (KZ (g (Yr ω))) r ∂P ≤ ∫ ω, probabilityTV (KY (Yr ω)) r ∂P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y _ _ p q _ _ T _
    exact probabilityTV_bind_le p q T
  · intro X Y _ _ p q _ _ r _
    exact probabilityTV_prod_eq p q r
  · intro Ω X Y Z _ _ _ _ _ _ _ P _ Xr Yr g KY _ KZ _ r _ hX hY hg hKY hKZ
    haveI : Nonempty X := ⟨Xr (nonempty_of_isProbabilityMeasure P).some⟩
    haveI : Nonempty Y := ⟨Yr (nonempty_of_isProbabilityMeasure P).some⟩
    have hZ : Measurable (g ∘ Yr) := hg.comp hY
    have hKY' : condDistrib Xr Yr P =ᵐ[P.map Yr] KY :=
      condDistrib_ae_eq_of_measure_eq_compProd hY.aemeasurable hX.aemeasurable hKY
    have hKZ' : condDistrib Xr (g ∘ Yr) P =ᵐ[P.map (g ∘ Yr)] KZ :=
      condDistrib_ae_eq_of_measure_eq_compProd hZ.aemeasurable hX.aemeasurable hKZ
    have hYae : ∀ᵐ ω ∂P, KY (Yr ω) = condDistrib Xr Yr P (Yr ω) :=
      ae_of_ae_map hY.aemeasurable hKY'.symm
    have hZae : ∀ᵐ ω ∂P, KZ ((g ∘ Yr) ω) = condDistrib Xr (g ∘ Yr) P ((g ∘ Yr) ω) :=
      ae_of_ae_map hZ.aemeasurable hKZ'.symm
    have hL : ∫ ω, probabilityTV (KZ (g (Yr ω))) r ∂P =
        ∫ ω, probabilityTV (condDistrib Xr (g ∘ Yr) P (g (Yr ω))) r ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hZae] with ω hω
      exact probabilityTV_congr_one r hω
    have hR : ∫ ω, probabilityTV (KY (Yr ω)) r ∂P =
        ∫ ω, probabilityTV (condDistrib Xr Yr P (Yr ω)) r ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hYae] with ω hω
      exact probabilityTV_congr_one r hω
    rw [hL, hR]
    exact less_conditioning P Xr Yr g r hX hY hg

end NlsGge.Probability


