import NlsGge.Probability.CameronMartin
import NlsGge.Probability.TotalVariationDefinitions

/-! Generic measurable-kernel and probability facts used by SP-08. -/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace NlsGge.Specification

/-- A jointly measurable family of maps gives a measurable family of image laws. -/
theorem measurable_parameter_map {E H B : Type*}
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace B]
    (G : Measure H) [SFinite G] (F : E × H → B) (hF : Measurable F) :
    Measurable (fun e => G.map (fun x => F (e, x))) := by
  apply Measure.measurable_of_measurable_coe
  intro D hD
  have he : (fun e => G.map (fun x => F (e, x)) D) =
      (fun e => G (Prod.mk e ⁻¹' (F ⁻¹' D))) := by
    funext e
    exact Measure.map_apply (hF.comp (measurable_const.prodMk measurable_id)) hD
  rw [he]
  exact measurable_measure_prodMk_left (hD.preimage hF)

/-- Such mixtures are probability measures when the reference and mixing laws are. -/
theorem isProbabilityMeasure_parameter_mixture {E H B : Type*}
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace B]
    (G : Measure H) [IsProbabilityMeasure G]
    (π : Measure E) [IsProbabilityMeasure π]
    (F : E × H → B) (hF : Measurable F) :
    IsProbabilityMeasure (π.bind (fun e => G.map (fun x => F (e, x)))) := by
  apply isProbabilityMeasure_bind (measurable_parameter_map G F hF).aemeasurable
  exact Filter.Eventually.of_forall fun e =>
    Measure.isProbabilityMeasure_map_iff
      (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable |>.2 inferInstance

/-- Evaluation of the mixture is the actual integral of its component event probabilities. -/
theorem parameter_mixture_apply {E H B : Type*}
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace B]
    (G : Measure H) [SFinite G] (π : Measure E)
    (F : E × H → B) (hF : Measurable F) (D : Set B) (hD : MeasurableSet D) :
    π.bind (fun e => G.map (fun x => F (e, x))) D =
      ∫⁻ e, G (F ∘ Prod.mk e ⁻¹' D) ∂π := by
  rw [Measure.bind_apply hD (measurable_parameter_map G F hF).aemeasurable]
  apply lintegral_congr
  intro e
  exact Measure.map_apply (hF.comp (measurable_const.prodMk measurable_id)) hD

end NlsGge.Specification

namespace NlsGge.Specification
open NlsGge.Probability

/-- Borel measurability of a Cameron–Martin shift gives measurability of its actual translation. -/
theorem measurable_cameronMartin_shift {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (G : Measure H) [IsGaussian G] (h : E → CameronMartinSpace G)
    (hh : @Measurable E (CameronMartinSpace G) _ (borel _) h) :
    Measurable (fun e => cameronMartinInclusion G (h e)) := by
  let : MeasurableSpace (CameronMartinSpace G) := borel _
  let : BorelSpace (CameronMartinSpace G) := ⟨rfl⟩
  exact (cameronMartinInclusion G).continuous.measurable.comp hh

/-- The norm events used for truncating shifts are measurable in the mixing space. -/
theorem measurable_cameronMartin_norm {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (G : Measure H) [IsGaussian G] (h : E → CameronMartinSpace G)
    (hh : @Measurable E (CameronMartinSpace G) _ (borel _) h) :
    Measurable (fun e => ‖h e‖) := by
  let : MeasurableSpace (CameronMartinSpace G) := borel _
  let : BorelSpace (CameronMartinSpace G) := ⟨rfl⟩
  exact continuous_norm.measurable.comp hh

/-- Probability-valued packaging of a jointly measurable mixture. -/
def parameterMixture {E H B : Type*}
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace B]
    (G : Measure H) [IsProbabilityMeasure G]
    (π : Measure E) [IsProbabilityMeasure π]
    (F : E × H → B) (hF : Measurable F) : ProbabilityMeasure B :=
  ⟨π.bind (fun e => G.map (fun x => F (e, x))),
    isProbabilityMeasure_parameter_mixture G π F hF⟩

/-- Joint measurability of translating by the admitted Cameron–Martin inclusion and observing. -/
theorem measurable_cameronMartin_observation {E H B : Type*}
    [MeasurableSpace E] [MeasurableSpace B]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (G : Measure H) [IsGaussian G] (h : E → CameronMartinSpace G)
    (hh : @Measurable E (CameronMartinSpace G) _ (borel _) h)
    (T : H → B) (hT : Measurable T) :
    Measurable (fun p : E × H => T (p.2 + cameronMartinInclusion G (h p.1))) :=
  hT.comp (measurable_snd.add ((measurable_cameronMartin_shift G h hh).comp measurable_fst))

end NlsGge.Specification

namespace NlsGge.Specification
open NlsGge.Probability

/-- The one-map presentation is exactly successive pushforward then observation. -/
theorem parameter_mixture_map_comp {E H B C : Type*}
    [MeasurableSpace E] [MeasurableSpace H] [MeasurableSpace B] [MeasurableSpace C]
    (G : Measure H) (π : Measure E) (F : E × H → B) (hF : Measurable F)
    (T : B → C) (hT : Measurable T) :
    π.bind (fun e => (G.map (fun x => F (e, x))).map T) =
      π.bind (fun e => G.map (fun x => T (F (e, x)))) := by
  congr 1
  funext e
  exact Measure.map_map hT (hF.comp (measurable_const.prodMk measurable_id))

/-- Finite independent CM shifts have a measurable sum-of-squares Hilbert norm. -/
theorem measurable_cameronMartin_product_norm {E ι : Type*} [Fintype ι]
    [MeasurableSpace E] (H : ι → Type*)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, NormedSpace ℝ (H j)]
    [∀ j, CompleteSpace (H j)] [∀ j, MeasurableSpace (H j)]
    [∀ j, BorelSpace (H j)] [∀ j, SecondCountableTopology (H j)]
    (G : ∀ j, Measure (H j)) [∀ j, IsGaussian (G j)]
    (h : E → ∀ j, CameronMartinSpace (G j))
    (hh : ∀ j, @Measurable E (CameronMartinSpace (G j)) _ (borel _) (fun e => h e j)) :
    Measurable (fun e => Real.sqrt (∑ j, cameronMartinNormSq (G j) (h e j))) := by
  have hn (j : ι) : Measurable (fun e => ‖h e j‖) :=
    measurable_cameronMartin_norm (G j) (fun e => h e j) (hh j)
  simp only [cameronMartinNormSq]
  fun_prop

end NlsGge.Specification
