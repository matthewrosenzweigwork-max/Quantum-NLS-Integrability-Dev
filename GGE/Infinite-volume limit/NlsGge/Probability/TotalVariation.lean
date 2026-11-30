import Mathlib
import NlsGge.Probability.TotalVariationDefinitions

/-! PB-21 production module (spec thm:PB-21, sections/09_probability_C06.tex). Statement approved by Terra;


  countable generating algebra of the standard Borel space E  ->  approximation of TV by the algebra
  -> probabilityTV equals a countable supremum -> measurability of y ↦ probabilityTV (K y) (L y)
  -> upper bound by section integration -> lower bound by a measurable first-index partition.
Ingredients (M1), (M2) are as in draft_partial_v1.lean. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal symmDiff

namespace NlsGge.Probability

section Ingredients

variable {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E]

/-- (M1) Fibrewise section bound. -/
lemma fibre_abs_real_sub_le (K L : Kernel Y E) [IsMarkovKernel K] [IsMarkovKernel L]
    {B : Set (Y × E)} (hB : MeasurableSet B) (y : Y) :
    |(K y).real (Prod.mk y ⁻¹' B) - (L y).real (Prod.mk y ⁻¹' B)| ≤ probabilityTV (K y) (L y) :=
  abs_real_sub_le_probabilityTV (K y) (L y) (measurable_prodMk_left hB)

/-- (M2) Joint real masses are integrals of fibrewise real masses. -/
lemma compProd_real_eq_integral (ν : Measure Y) [IsProbabilityMeasure ν] (K : Kernel Y E)
    [IsMarkovKernel K] {B : Set (Y × E)} (hB : MeasurableSet B) :
    (ν.compProd K).real B = ∫ y, (K y).real (Prod.mk y ⁻¹' B) ∂ν := by
  have hmeas : Measurable fun y => K y (Prod.mk y ⁻¹' B) :=
    Kernel.measurable_kernel_prodMk_left hB
  have h := integral_toReal (μ := ν) (f := fun y => K y (Prod.mk y ⁻¹' B))
    hmeas.aemeasurable (Filter.Eventually.of_forall fun y => measure_lt_top _ _)
  simp only [Measure.real]
  rw [Measure.compProd_apply hB]
  exact h.symm

end Ingredients

section Algebra

variable {E : Type*} [MeasurableSpace E]

/-- A countable algebra generating the σ-algebra of a standard Borel space. -/
lemma exists_countable_generating_algebra [StandardBorelSpace E] :
    ∃ 𝒜 : Set (Set E), 𝒜.Countable ∧ IsSetAlgebra 𝒜 ∧
      MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace E› := by
  refine ⟨generateSetAlgebra (MeasurableSpace.countableGeneratingSet E),
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet,
    isSetAlgebra_generateSetAlgebra, ?_⟩
  rw [generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]

omit [MeasurableSpace E] in
lemma univ_mem_of_isSetAlgebra {𝒜 : Set (Set E)} (h𝒜 : IsSetAlgebra 𝒜) :
    (univ : Set E) ∈ 𝒜 := by
  simpa using h𝒜.compl_mem h𝒜.empty_mem

lemma measurableSet_of_mem_algebra {𝒜 : Set (Set E)}
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace E›) {s : Set E} (hs : s ∈ 𝒜) :
    MeasurableSet s := by
  rw [← hgen]
  exact MeasurableSpace.measurableSet_generateFrom hs

/-- Approximation of a measurable set by an algebra set in a finite measure. -/
lemma exists_approx_of_algebra {𝒜 : Set (Set E)} (h𝒜c : 𝒜.Countable) (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace E›)
    {μ : Measure E} [IsFiniteMeasure μ] {s : Set E} (hs : MeasurableSet s) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ t ∈ 𝒜, μ (t ∆ s) < ε := by
  have huniv : ⋃₀ 𝒜 = univ :=
    Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem (univ_mem_of_isSetAlgebra h𝒜))
  refine exists_measure_symmDiff_lt_of_generateFrom_isSetRing h𝒜.isSetRing
    ⟨𝒜, h𝒜c, subset_rfl, ?_⟩ hgen.symm hs hε
  rw [huniv, compl_univ, measure_empty]

/-- Real approximation of the difference of two probability measures on a measurable set. -/
lemma exists_real_approx {𝒜 : Set (Set E)} (h𝒜c : 𝒜.Countable) (h𝒜 : IsSetAlgebra 𝒜)
    (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace E›)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : Set E} (hD : MeasurableSet D) {η : ℝ} (hη : 0 < η) :
    ∃ t ∈ 𝒜, |(P.real D - Q.real D) - (P.real t - Q.real t)| < 2 * η := by
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.2 hη
  obtain ⟨t, ht, hsymm⟩ := exists_approx_of_algebra h𝒜c h𝒜 hgen (μ := P + Q) hD hε
  refine ⟨t, ht, ?_⟩
  have htm : MeasurableSet t := measurableSet_of_mem_algebra hgen ht
  have hPle : ∀ s : Set E, P.real s ≤ (P + Q).real s := fun s => by
    simp only [Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_add_right le_rfl s)
  have hQle : ∀ s : Set E, Q.real s ≤ (P + Q).real s := fun s => by
    simp only [Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_add_left le_rfl s)
  have hsmall : (P + Q).real (D ∆ t) < η := by
    simp only [Measure.real]
    rw [symmDiff_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hsymm
  have hP : |P.real D - P.real t| ≤ P.real (D ∆ t) :=
    abs_measureReal_sub_le_measureReal_symmDiff' hD.nullMeasurableSet htm.nullMeasurableSet
      (measure_ne_top _ _) (measure_ne_top _ _)
  have hQ : |Q.real D - Q.real t| ≤ Q.real (D ∆ t) :=
    abs_measureReal_sub_le_measureReal_symmDiff' hD.nullMeasurableSet htm.nullMeasurableSet
      (measure_ne_top _ _) (measure_ne_top _ _)
  have h1 := hPle (D ∆ t)
  have h2 := hQle (D ∆ t)
  calc |(P.real D - Q.real D) - (P.real t - Q.real t)|
      = |(P.real D - P.real t) - (Q.real D - Q.real t)| := by ring_nf
    _ ≤ |P.real D - P.real t| + |Q.real D - Q.real t| := abs_sub _ _
    _ ≤ P.real (D ∆ t) + Q.real (D ∆ t) := add_le_add hP hQ
    _ < 2 * η := by linarith

end Algebra

section Main

/-- A measurable first-index partition from a countable measurable cover. -/
lemma exists_first_partition {Z : Type*} [MeasurableSpace Z] {ι : Type*} [Countable ι]
    [Encodable ι] (S : ι → Set Z) (hS : ∀ i, MeasurableSet (S i))
    (hcov : ∀ z, ∃ i, z ∈ S i) :
    ∃ F : ι → Set Z, (∀ j, MeasurableSet (F j)) ∧ (∀ j, F j ⊆ S j) ∧
      (∀ z, ∃ j, z ∈ F j) ∧ (∀ z j k, z ∈ F j → z ∈ F k → j = k) := by
  classical
  refine ⟨fun j => S j ∩ ⋂ i ∈ {i | Encodable.encode i < Encodable.encode j}, (S i)ᶜ,
    ?_, fun j => inter_subset_left, ?_, ?_⟩
  · intro j
    exact (hS j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hS i).compl)
  · intro z
    have hex : ∃ n, ∃ i, Encodable.encode i = n ∧ z ∈ S i := by
      obtain ⟨i, hi⟩ := hcov z
      exact ⟨_, i, rfl, hi⟩
    obtain ⟨j, hj, hzj⟩ := Nat.find_spec hex
    refine ⟨j, hzj, ?_⟩
    rw [Set.mem_iInter₂]
    intro i hi hzi
    exact Nat.find_min hex (by rw [← hj]; exact hi) ⟨i, rfl, hzi⟩
  · intro z j k hj hk
    by_contra hne
    rcases lt_trichotomy (Encodable.encode j) (Encodable.encode k) with h | h | h
    · exact ((Set.mem_iInter₂.1 hk.2) j h) hj.1
    · exact hne (Encodable.encode_injective h)
    · exact ((Set.mem_iInter₂.1 hj.2) k h) hk.1

variable {E : Type*} [MeasurableSpace E]

lemma measurable_real_kernel {Y' : Type*} [MeasurableSpace Y'] (K : Kernel Y' E) [IsMarkovKernel K]
    {s : Set E} (hs : MeasurableSet s) : Measurable fun y => (K y).real s :=
  (Kernel.measurable_coe K hs).ennreal_toReal

/-- The total variation of two probability measures is a countable supremum over a countable
generating algebra. -/
lemma probabilityTV_eq_ciSup_algebra {𝒜 : Set (Set E)} (h𝒜c : 𝒜.Countable)
    (h𝒜 : IsSetAlgebra 𝒜) (hgen : MeasurableSpace.generateFrom 𝒜 = ‹MeasurableSpace E›)
    (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probabilityTV P Q = ⨆ j : 𝒜, |P.real j.1 - Q.real j.1| := by
  haveI : Nonempty 𝒜 := ⟨⟨univ, univ_mem_of_isSetAlgebra h𝒜⟩⟩
  have hbdd : BddAbove (Set.range fun j : 𝒜 => |P.real j.1 - Q.real j.1|) :=
    ⟨1, by rintro _ ⟨j, rfl⟩; exact abs_real_sub_le_one P Q j.1⟩
  apply le_antisymm
  · unfold probabilityTV
    refine ciSup_le fun D => ?_
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨t, ht, hlt⟩ := exists_real_approx h𝒜c h𝒜 hgen P Q D.2 (η := η / 2) (by positivity)
    have hle : |P.real t - Q.real t| ≤ ⨆ j : 𝒜, |P.real j.1 - Q.real j.1| :=
      le_ciSup hbdd (⟨t, ht⟩ : 𝒜)
    have htri : |P.real D.1 - Q.real D.1| ≤
        |(P.real D.1 - Q.real D.1) - (P.real t - Q.real t)| + |P.real t - Q.real t| := by
      have := abs_add_le ((P.real D.1 - Q.real D.1) - (P.real t - Q.real t)) (P.real t - Q.real t)
      simpa using this
    linarith
  · refine ciSup_le fun j => ?_
    exact abs_real_sub_le_probabilityTV P Q (measurableSet_of_mem_algebra hgen j.2)

end Main

section Theorem

variable {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E]

theorem totalVariation_jointKernels {Y E : Type*} [MeasurableSpace Y] [MeasurableSpace E]
    [StandardBorelSpace Y] [StandardBorelSpace E]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (K L : Kernel Y E) [IsMarkovKernel K] [IsMarkovKernel L] :
    Measurable (fun y => probabilityTV (K y) (L y)) ∧
    probabilityTV (ν.compProd K) (ν.compProd L) = ∫ y, probabilityTV (K y) (L y) ∂ν := by
  obtain ⟨𝒜, h𝒜c, h𝒜, hgen⟩ := exists_countable_generating_algebra (E := E)
  haveI : Countable 𝒜 := h𝒜c.to_subtype
  haveI : Encodable 𝒜 := Encodable.ofCountable 𝒜
  haveI : Nonempty 𝒜 := ⟨⟨univ, univ_mem_of_isSetAlgebra h𝒜⟩⟩
  have hd : ∀ y, probabilityTV (K y) (L y) = ⨆ j : 𝒜, |(K y).real j.1 - (L y).real j.1| :=
    fun y => probabilityTV_eq_ciSup_algebra h𝒜c h𝒜 hgen (K y) (L y)
  have hdmeas : Measurable fun y => probabilityTV (K y) (L y) := by
    have hfun : (fun y => probabilityTV (K y) (L y))
        = fun y => ⨆ j : 𝒜, |(K y).real j.1 - (L y).real j.1| := funext hd
    rw [hfun]
    refine Measurable.iSup fun j => ?_
    exact ((measurable_real_kernel K (measurableSet_of_mem_algebra hgen j.2)).sub
      (measurable_real_kernel L (measurableSet_of_mem_algebra hgen j.2))).abs
  have hd0 : ∀ y, 0 ≤ probabilityTV (K y) (L y) := fun y => probabilityTV_nonneg (K y) (L y)
  have hd1 : ∀ y, probabilityTV (K y) (L y) ≤ 1 := fun y => probabilityTV_le_one (K y) (L y)
  have hdint : Integrable (fun y => probabilityTV (K y) (L y)) ν :=
    Integrable.mono' (integrable_const (1 : ℝ)) hdmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hd0 y)]; exact hd1 y)
  have hsecK : ∀ {B : Set (Y × E)}, MeasurableSet B →
      Integrable (fun y => (K y).real (Prod.mk y ⁻¹' B)) ν := by
    intro B hB
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((Kernel.measurable_kernel_prodMk_left hB).ennreal_toReal).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hsecK' : ∀ {B : Set (Y × E)}, MeasurableSet B →
      Integrable (fun y => (L y).real (Prod.mk y ⁻¹' B)) ν := by
    intro B hB
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((Kernel.measurable_kernel_prodMk_left hB).ennreal_toReal).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hsec : ∀ {B : Set (Y × E)}, MeasurableSet B →
      Integrable (fun y => (K y).real (Prod.mk y ⁻¹' B) - (L y).real (Prod.mk y ⁻¹' B)) ν := by
    intro B hB
    exact (hsecK hB).sub (hsecK' hB)
  have hjoint : ∀ {B : Set (Y × E)}, MeasurableSet B →
      (ν.compProd K).real B - (ν.compProd L).real B
        = ∫ y, ((K y).real (Prod.mk y ⁻¹' B) - (L y).real (Prod.mk y ⁻¹' B)) ∂ν := by
    intro B hB
    rw [compProd_real_eq_integral ν K hB, compProd_real_eq_integral ν L hB]
    exact (integral_sub (hsecK hB) (hsecK' hB)).symm
  -- upper bound
  have hup : ∀ {B : Set (Y × E)}, MeasurableSet B →
      |(ν.compProd K).real B - (ν.compProd L).real B|
        ≤ ∫ y, probabilityTV (K y) (L y) ∂ν := by
    intro B hB
    rw [hjoint hB]
    calc |∫ y, ((K y).real (Prod.mk y ⁻¹' B) - (L y).real (Prod.mk y ⁻¹' B)) ∂ν|
        ≤ ∫ y, |(K y).real (Prod.mk y ⁻¹' B) - (L y).real (Prod.mk y ⁻¹' B)| ∂ν :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, probabilityTV (K y) (L y) ∂ν :=
          integral_mono (hsec hB).abs hdint fun y => fibre_abs_real_sub_le K L hB y
  have hupper : probabilityTV (ν.compProd K) (ν.compProd L) ≤ ∫ y, probabilityTV (K y) (L y) ∂ν := by
    unfold probabilityTV
    haveI : Nonempty {D : Set (Y × E) // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    exact ciSup_le fun D => hup D.2
  -- lower bound
  have hlow : ∫ y, probabilityTV (K y) (L y) ∂ν ≤ probabilityTV (ν.compProd K) (ν.compProd L) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcov : ∀ y, ∃ j : 𝒜, probabilityTV (K y) (L y) - ε
        < (K y).real j.1 - (L y).real j.1 := by
      intro y
      have hlt : probabilityTV (K y) (L y) - ε < ⨆ j : 𝒜, |(K y).real j.1 - (L y).real j.1| := by
        rw [← hd y]; linarith
      obtain ⟨j, hj⟩ := exists_lt_of_lt_ciSup hlt
      by_cases hs : 0 ≤ (K y).real j.1 - (L y).real j.1
      · exact ⟨j, by rw [abs_of_nonneg hs] at hj; exact hj⟩
      · refine ⟨⟨j.1ᶜ, h𝒜.compl_mem j.2⟩, ?_⟩
        have hm : MeasurableSet j.1 := measurableSet_of_mem_algebra hgen j.2
        have hcomp : (K y).real j.1ᶜ - (L y).real j.1ᶜ
            = -((K y).real j.1 - (L y).real j.1) := by
          rw [probReal_compl_eq_one_sub hm, probReal_compl_eq_one_sub hm]; ring
        show _ < (K y).real j.1ᶜ - (L y).real j.1ᶜ
        rw [hcomp]
        rw [abs_of_neg (not_le.1 hs)] at hj
        linarith
    set S : 𝒜 → Set Y := fun j => {y | probabilityTV (K y) (L y) - ε
        < (K y).real j.1 - (L y).real j.1} with hSdef
    have hS : ∀ j, MeasurableSet (S j) := fun j =>
      measurableSet_lt (hdmeas.sub_const ε)
        ((measurable_real_kernel K (measurableSet_of_mem_algebra hgen j.2)).sub
          (measurable_real_kernel L (measurableSet_of_mem_algebra hgen j.2)))
    obtain ⟨F, hFm, hFS, hFcov, hFuniq⟩ := exists_first_partition S hS
      (fun y => let ⟨j, hj⟩ := hcov y; ⟨j, hj⟩)
    set B : Set (Y × E) := ⋃ j : 𝒜, F j ×ˢ j.1 with hBdef
    have hBm : MeasurableSet B :=
      MeasurableSet.iUnion fun j => (hFm j).prod (measurableSet_of_mem_algebra hgen j.2)
    have hsection : ∀ y j0, y ∈ F j0 → Prod.mk y ⁻¹' B = j0.1 := by
      intro y j0 hy0
      ext x
      simp only [hBdef, Set.mem_preimage, Set.mem_iUnion, Set.mem_prod]
      constructor
      · rintro ⟨j, hyj, hxj⟩
        have := hFuniq y j j0 hyj hy0
        rw [this] at hxj
        exact hxj
      · intro hx
        exact ⟨j0, hy0, hx⟩
    have hpt : ∀ y, probabilityTV (K y) (L y) - ε
        ≤ (K y).real (Prod.mk y ⁻¹' B) - (L y).real (Prod.mk y ⁻¹' B) := by
      intro y
      obtain ⟨j0, hy0⟩ := hFcov y
      rw [hsection y j0 hy0]
      exact le_of_lt (hFS j0 hy0)
    have hint : ∫ y, (probabilityTV (K y) (L y) - ε) ∂ν
        ≤ ∫ y, ((K y).real (Prod.mk y ⁻¹' B) - (L y).real (Prod.mk y ⁻¹' B)) ∂ν :=
      integral_mono (hdint.sub (integrable_const ε)) (hsec hBm) hpt
    rw [integral_sub hdint (integrable_const ε), integral_const] at hint
    have hTV : (ν.compProd K).real B - (ν.compProd L).real B
        ≤ probabilityTV (ν.compProd K) (ν.compProd L) :=
      le_trans (le_abs_self _) (abs_real_sub_le_probabilityTV _ _ hBm)
    rw [hjoint hBm] at hTV
    simp only [probReal_univ, smul_eq_mul, mul_one] at hint
    linarith
  exact ⟨hdmeas, le_antisymm (hupper) hlow⟩

end Theorem

end NlsGge.Probability
