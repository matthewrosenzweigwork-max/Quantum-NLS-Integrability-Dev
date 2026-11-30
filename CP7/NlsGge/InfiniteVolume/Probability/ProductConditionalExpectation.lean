import NlsGge.Probability.ConditionalExpectation
import NlsGge.Probability.MeasureConvergence
import NlsGge.Probability.ProductIntegration

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace NlsGge.InfiniteVolume.Probability

/-- The product sub-sigma-algebra remains sigma-finite; the time spanning
sets, crossed with the entire probability space, are explicit witnesses. -/
private theorem sigmaFinite_product_trim {T Ω : Type*}
    (𝒢 : MeasurableSpace Ω) [mT : MeasurableSpace T] [mΩ : MeasurableSpace Ω]
    (μ : Measure T) (P : Measure Ω) [SigmaFinite μ] [IsProbabilityMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) :
    SigmaFinite ((μ.prod P).trim
      (show mT.prod 𝒢 ≤ mT.prod mΩ from
        sup_le_sup le_rfl (MeasurableSpace.comap_mono h𝒢))) := by
  let hm : mT.prod 𝒢 ≤ mT.prod mΩ :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono h𝒢)
  have hsets : ∀ n : ℕ,
      @MeasurableSet (T × Ω) (mT.prod 𝒢) (spanningSets μ n ×ˢ (univ : Set Ω)) :=
    fun n => (measurableSet_spanningSets μ n).prod MeasurableSet.univ
  let fs : ((μ.prod P).trim hm).FiniteSpanningSetsIn
      {S : Set (T × Ω) | @MeasurableSet (T × Ω) (mT.prod 𝒢) S} := {
    set := fun n => spanningSets μ n ×ˢ univ
    set_mem := hsets
    finite := fun n => by
      rw [trim_measurableSet_eq hm (hsets n), Measure.prod_prod]
      simpa only [measure_univ, mul_one] using measure_spanningSets_lt_top μ n
    spanning := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true]
      exact ⟨fun _ => trivial, fun _ =>
        Set.iUnion_eq_univ_iff.mp (iUnion_spanningSets μ) z.1⟩ }
  exact fs.sigmaFinite

/-- A single nonnegative product conditional expectation has the required
finite-strip identities. Finiteness is established before each real conversion. -/
private theorem exists_product_local_condExp_density {T Ω : Type*}
    (𝒢 : MeasurableSpace Ω) [mT : MeasurableSpace T] [mΩ : MeasurableSpace Ω]
    (μ : Measure T) (P : Measure Ω) [SigmaFinite μ] [IsProbabilityMeasure P]
    (h𝒢 : 𝒢 ≤ mΩ) (H : T × Ω → ℝ≥0∞) (hH : Measurable H) :
    ∃ g : T × Ω → ℝ,
      @Measurable (T × Ω) ℝ (mT.prod 𝒢) (borel ℝ) g ∧
      (∀ z, 0 ≤ g z) ∧
      ∀ J : Set T, MeasurableSet J →
        (∫⁻ z in J ×ˢ (univ : Set Ω), H z ∂μ.prod P) < ⊤ →
        (∀ᵐ ω ∂P, (∫⁻ t in J, H (t, ω) ∂μ) < ⊤) ∧
        Integrable (fun ω => (∫⁻ t in J, H (t, ω) ∂μ).toReal) P ∧
        Integrable (fun ω => ∫ t in J, g (t, ω) ∂μ) P ∧
        (∀ᵐ ω ∂P, IntegrableOn (fun t => g (t, ω)) J μ) ∧
        (fun ω => ∫ t in J, g (t, ω) ∂μ) =ᵐ[P]
          P[(fun ω => (∫⁻ t in J, H (t, ω) ∂μ).toReal) | 𝒢] ∧
        (∫ ω, (∫ t in J, g (t, ω) ∂μ) ∂P) =
          (∫⁻ ω, (∫⁻ t in J, H (t, ω) ∂μ) ∂P).toReal ∧
        (∫⁻ ω, (∫⁻ t in J, ENNReal.ofReal (g (t, ω)) ∂μ) ∂P) =
          ∫⁻ ω, (∫⁻ t in J, H (t, ω) ∂μ) ∂P := by
  let ν := μ.prod P
  have hm : mT.prod 𝒢 ≤ mT.prod mΩ :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono h𝒢)
  let : SigmaFinite (ν.trim hm) := sigmaFinite_product_trim 𝒢 μ P h𝒢
  let c : T × Ω → ℝ≥0∞ := ν⁻[H | mT.prod 𝒢]
  let g : T × Ω → ℝ := fun z => (c z).toReal
  have hcm : @Measurable (T × Ω) ℝ≥0∞ (mT.prod 𝒢) inferInstance c :=
    measurable_condLExp _ _ _
  have hcma : Measurable c := hcm.mono hm le_rfl
  have hgm : @Measurable (T × Ω) ℝ (mT.prod 𝒢) (borel ℝ) g := hcm.ennreal_toReal
  refine ⟨g, hgm, fun _ => ENNReal.toReal_nonneg, ?_⟩
  intro J hJ hfin
  have hJprod : @MeasurableSet (T × Ω) (mT.prod 𝒢) (J ×ˢ (univ : Set Ω)) :=
    hJ.prod MeasurableSet.univ
  have hcfin : (∫⁻ z in J ×ˢ (univ : Set Ω), c z ∂ν) < ⊤ := by
    rw [show c = ν⁻[H | mT.prod 𝒢] from rfl, setLIntegral_condLExp hm ν H hJprod]
    exact hfin
  have hcint : Integrable g ((μ.restrict J).prod P) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact integrable_toReal_of_lintegral_ne_top hcma.aemeasurable.restrict hcfin.ne
  have hHint : Integrable (fun z => (H z).toReal) ((μ.restrict J).prod P) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact integrable_toReal_of_lintegral_ne_top hH.aemeasurable.restrict hfin.ne
  have hHouter : (∫⁻ ω, (∫⁻ t in J, H (t, ω) ∂μ) ∂P) < ⊤ := by
    rw [← lintegral_prod_symm H hH.aemeasurable, Measure.restrict_prod_eq_prod_univ]
    exact hfin
  have hHsectionm : Measurable (fun ω => ∫⁻ t in J, H (t, ω) ∂μ) :=
    hH.lintegral_prod_left'
  have hHsectionfin : ∀ᵐ ω ∂P, (∫⁻ t in J, H (t, ω) ∂μ) < ⊤ :=
    ae_lt_top hHsectionm hHouter.ne
  have hHsectionint : Integrable (fun ω => (∫⁻ t in J, H (t, ω) ∂μ).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hHsectionm.aemeasurable hHouter.ne
  have hHreal : (fun ω => ∫ t in J, (H (t, ω)).toReal ∂μ) =ᵐ[P]
      (fun ω => (∫⁻ t in J, H (t, ω) ∂μ).toReal) := by
    filter_upwards [hHsectionfin] with ω hω
    exact integral_toReal ((hH.comp measurable_prodMk_right).aemeasurable)
      (ae_lt_top (hH.comp measurable_prodMk_right) hω.ne)
  have hgi := hcint.integral_prod_right
  have hce : (fun ω => ∫ t in J, g (t, ω) ∂μ) =ᵐ[P]
      P[(fun ω => ∫ t in J, (H (t, ω)).toReal ∂μ) | 𝒢] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hHint.integral_prod_right
      (fun _ _ _ => hgi.integrableOn) ?_ ?_
    · intro A hA _
      have hrect : @MeasurableSet (T × Ω) (mT.prod 𝒢) (J ×ˢ A) := hJ.prod hA
      have hsub : J ×ˢ A ⊆ J ×ˢ (univ : Set Ω) := fun z hz => ⟨hz.1, Set.mem_univ z.2⟩
      have hcfinA : (∫⁻ z in J ×ˢ A, c z ∂ν) < ⊤ :=
        (lintegral_mono_set hsub).trans_lt hcfin
      have hHfinA : (∫⁻ z in J ×ˢ A, H z ∂ν) < ⊤ :=
        (lintegral_mono_set hsub).trans_lt hfin
      have hcgA : Integrable g ((μ.restrict J).prod (P.restrict A)) := by
        rw [Measure.prod_restrict]
        exact (integrable_toReal_of_lintegral_ne_top hcma.aemeasurable.restrict hcfinA.ne)
      have hHfA : Integrable (fun z => (H z).toReal) ((μ.restrict J).prod (P.restrict A)) := by
        rw [Measure.prod_restrict]
        exact (integrable_toReal_of_lintegral_ne_top hH.aemeasurable.restrict hHfinA.ne)
      rw [← integral_prod_symm g hcgA, ← integral_prod_symm (fun z => (H z).toReal) hHfA,
        Measure.prod_restrict]
      change (∫ z in J ×ˢ A, (c z).toReal ∂ν) = ∫ z in J ×ˢ A, (H z).toReal ∂ν
      rw [integral_toReal hcma.aemeasurable.restrict (ae_lt_top' hcma.aemeasurable.restrict hcfinA.ne),
        integral_toReal hH.aemeasurable.restrict (ae_lt_top' hH.aemeasurable.restrict hHfinA.ne),
        show (∫⁻ z in J ×ˢ A, c z ∂ν) = ∫⁻ z in J ×ˢ A, H z ∂ν from
          setLIntegral_condLExp hm ν H hrect]
    · have hs : StronglyMeasurable[𝒢] (fun ω => ∫ t in J, g (t, ω) ∂μ) := by
        let : MeasurableSpace Ω := 𝒢
        exact hgm.stronglyMeasurable.integral_prod_left'
      exact hs.aestronglyMeasurable
  have hce' := hce.trans (condExp_congr_ae hHreal)
  refine ⟨hHsectionfin, hHsectionint, hgi, hcint.prod_left_ae, hce', ?_, ?_⟩
  · calc
      (∫ ω, (∫ t in J, g (t, ω) ∂μ) ∂P) =
          ∫ ω, P[(fun η => (∫⁻ t in J, H (t, η) ∂μ).toReal) | 𝒢] ω ∂P :=
        integral_congr_ae hce'
      _ = ∫ ω, (∫⁻ t in J, H (t, ω) ∂μ).toReal ∂P := integral_condExp h𝒢
      _ = _ := integral_toReal hHsectionm.aemeasurable hHsectionfin
  · rw [← lintegral_prod_symm (fun z => ENNReal.ofReal (g z))
        (hgm.mono hm le_rfl).ennreal_ofReal.aemeasurable,
      ← lintegral_prod_symm H hH.aemeasurable, Measure.restrict_prod_eq_prod_univ]
    calc
      (∫⁻ z in J ×ˢ (univ : Set Ω), ENNReal.ofReal (g z) ∂ν) =
          ∫⁻ z in J ×ˢ (univ : Set Ω), c z ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [ae_lt_top' hcma.aemeasurable.restrict hcfin.ne] with z hz
        exact ENNReal.ofReal_toReal hz.ne
      _ = _ := setLIntegral_condLExp hm ν H hJprod

/-- thm:PB-13. The ambient sigma-algebra is installed AFTER the sub-sigma binder. -/
theorem exists_product_condExp_time_density {Ω : Type*}
    (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    (H : ℝ × Ω → ℝ≥0∞)
    (hH : @Measurable (ℝ × Ω) ℝ≥0∞ ((borel ℝ).prod mΩ) inferInstance H)
    (hlocal : ∀ m : ℕ, 1 ≤ m →
      (∫⁻ z in (Icc (-(m : ℝ)) (m : ℝ)) ×ˢ (univ : Set Ω), H z ∂volume.prod P) < ⊤) :
    ∃ g : ℝ × Ω → ℝ,
      @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod 𝒢) (borel ℝ) g ∧
      (∀ z, 0 ≤ g z) ∧
      (∀ᵐ ω ∂P, ∀ m : ℕ,
        IntegrableOn (fun t => g (t, ω)) (Icc (-(m : ℝ)) (m : ℝ)) volume ∧
        (∫⁻ t in Icc (-(m : ℝ)) (m : ℝ), H (t, ω)) < ⊤) ∧
      (∀ J : Set ℝ, @MeasurableSet ℝ (borel ℝ) J → Bornology.IsBounded J →
        (∀ᵐ ω ∂P, (∫⁻ t in J, H (t, ω)) < ⊤) ∧
        Integrable (fun ω => (∫⁻ t in J, H (t, ω)).toReal) P ∧
        Integrable (fun ω => ∫ t in J, g (t, ω)) P ∧
        (fun ω => ∫ t in J, g (t, ω)) =ᵐ[P]
          P[(fun ω => (∫⁻ t in J, H (t, ω)).toReal) | 𝒢] ∧
        (∫ ω, (∫ t in J, g (t, ω)) ∂P) =
          (∫⁻ ω, (∫⁻ t in J, H (t, ω)) ∂P).toReal ∧
        (∫⁻ ω, (∫⁻ t in J, ENNReal.ofReal (g (t, ω))) ∂P) =
          ∫⁻ ω, (∫⁻ t in J, H (t, ω)) ∂P) ∧
      (∀ᵐ ω ∂P,
        (∀ m : ℕ, IntegrableOn (fun t => g (t, ω))
          (Icc (-(m : ℝ)) (m : ℝ)) volume) ∧
        ∀ a b : ℚ, a ≤ b →
          (∫ t in Icc (a : ℝ) (b : ℝ), g (t, ω)) =
            P[(fun η => (∫⁻ t in Icc (a : ℝ) (b : ℝ), H (t, η)).toReal) | 𝒢] ω) := by
  obtain ⟨g, hgm, hgpos, hgJ⟩ :=
    exists_product_local_condExp_density 𝒢 volume P h𝒢 H hH
  have hstrip : ∀ m : ℕ,
      (∫⁻ z in (Icc (-(m : ℝ)) (m : ℝ)) ×ˢ (univ : Set Ω), H z ∂volume.prod P) < ⊤ := by
    intro m
    have hsub : (Icc (-(m : ℝ)) (m : ℝ)) ×ˢ (univ : Set Ω) ⊆
        (Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ)) ×ˢ (univ : Set Ω) := by
      intro z hz
      exact ⟨⟨by push_cast; linarith [hz.1.1], by push_cast; linarith [hz.1.2]⟩, hz.2⟩
    exact (lintegral_mono_set hsub).trans_lt (hlocal (m + 1) (by omega))
  have hbounded : ∀ J : Set ℝ, Bornology.IsBounded J → ∃ m : ℕ,
      J ⊆ Icc (-(m : ℝ)) (m : ℝ) := by
    intro J hJ
    obtain ⟨R, _, hR⟩ := hJ.exists_pos_norm_le
    obtain ⟨m, hm⟩ := exists_nat_gt R
    refine ⟨m, fun t ht => ?_⟩
    have htR0 : |t| ≤ R := by simpa only [Real.norm_eq_abs] using hR t ht
    have htR : |t| ≤ (m : ℝ) := htR0.trans hm.le
    exact abs_le.mp htR
  have hfinJ : ∀ J : Set ℝ, Bornology.IsBounded J →
      (∫⁻ z in J ×ˢ (univ : Set Ω), H z ∂volume.prod P) < ⊤ := by
    intro J hJ
    obtain ⟨m, hm⟩ := hbounded J hJ
    have hsub : J ×ˢ (univ : Set Ω) ⊆ (Icc (-(m : ℝ)) (m : ℝ)) ×ˢ (univ : Set Ω) :=
      fun z hz => ⟨hm hz.1, hz.2⟩
    exact (lintegral_mono_set hsub).trans_lt (hstrip m)
  have hstrips := fun m : ℕ => hgJ (Icc (-(m : ℝ)) (m : ℝ)) measurableSet_Icc (hstrip m)
  have hcommon : ∀ᵐ ω ∂P, ∀ m : ℕ,
      IntegrableOn (fun t => g (t, ω)) (Icc (-(m : ℝ)) (m : ℝ)) volume ∧
      (∫⁻ t in Icc (-(m : ℝ)) (m : ℝ), H (t, ω)) < ⊤ := by
    apply ae_all_iff.mpr
    intro m
    filter_upwards [(hstrips m).1, (hstrips m).2.2.2.1] with ω hHω hgω
    exact ⟨hgω, hHω⟩
  have hrational : ∀ᵐ ω ∂P, ∀ a b : ℚ,
      (∫ t in Icc (a : ℝ) (b : ℝ), g (t, ω)) =
        P[(fun η => (∫⁻ t in Icc (a : ℝ) (b : ℝ), H (t, η)).toReal) | 𝒢] ω := by
    apply ae_all_iff.mpr
    intro a
    apply ae_all_iff.mpr
    intro b
    exact (hgJ (Icc (a : ℝ) (b : ℝ)) measurableSet_Icc
      (hfinJ _ isCompact_Icc.isBounded)).2.2.2.2.1
  refine ⟨g, hgm, hgpos, hcommon, ?_, ?_⟩
  · intro J hJ hJb
    obtain ⟨hHfin, hHint, hgint, _, hce, hexp, hlexp⟩ := hgJ J hJ (hfinJ J hJb)
    exact ⟨hHfin, hHint, hgint, hce, hexp, hlexp⟩
  · filter_upwards [hcommon, hrational] with ω hω hrat
    exact ⟨fun m => (hω m).1, fun a b _ => hrat a b⟩

end NlsGge.InfiniteVolume.Probability
