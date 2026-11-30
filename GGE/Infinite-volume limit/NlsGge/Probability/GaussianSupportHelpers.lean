import NlsGge.Probability.FourierCameronMartin

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace NlsGge.Probability

/-- A generic weighted coefficient vector's real squared norm is its finite extended energy. -/
theorem physicalFourierEnergy_toReal (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)]
    (L s : ℝ) (x : CMPhysicalAmbient S L s) :
    (NlsGge.Measure.sequenceEnergy (cmPhysicalAmbientWeight S L s)
      (cmPhysicalCoefficients S L s x)).toReal = ‖x‖ ^ 2 := by
  let w := cmPhysicalAmbientWeight S L s
  have hw : ∀ n, 0 ≤ w n := fun n => (cmPhysicalAmbientWeight_pos S L s).out n |>.le
  dsimp only [NlsGge.Measure.sequenceEnergy, cmPhysicalCoefficients]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _))
    (NlsGge.Pilot.weightedHilbert_hasSum w x).summable,
    ENNReal.toReal_ofReal (tsum_nonneg (fun n => mul_nonneg (hw n) (sq_nonneg _)))]
  exact (NlsGge.Pilot.weightedHilbert_norm_sq w x).symm

/-- Exact second moment for any lift of the independent proper-complex coefficients. -/
theorem physicalFourierGaussian_integral_norm_sq
    (S : ℝ → ℝ) [hS : Fact (∀ ξ, 0 < S ξ)]
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s)
    (Γ : Measure (CMPhysicalAmbient S L s))
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n))) :
    Integrable (fun x : CMPhysicalAmbient S L s => ‖x‖ ^ 2) Γ ∧
    (∫ x : CMPhysicalAmbient S L s, ‖x‖ ^ 2 ∂Γ) =
      ∑' n : ℤ, (1 + cmPhysicalFrequency L n ^ 2) ^ (-s) := by
  have hw : ∀ n, 0 ≤ cmPhysicalAmbientWeight S L s n :=
    fun n => (cmPhysicalAmbientWeight_pos S L s).out n |>.le
  have hsum : Summable (fun n : ℤ => cmPhysicalAmbientWeight S L s n /
      S (cmPhysicalFrequency L n)) := by
    apply (summable_cmPhysicalDecay L hL s hs).congr
    intro n
    exact (mul_div_cancel_left₀ _ (hS.out _).ne').symm
  refine ⟨physicalFourierGaussian_integrable_norm_sq S L s Γ hΓ hL hs, ?_⟩
  calc
    (∫ x : CMPhysicalAmbient S L s, ‖x‖ ^ 2 ∂Γ) =
        ∫ x, (NlsGge.Measure.sequenceEnergy (cmPhysicalAmbientWeight S L s)
          (cmPhysicalCoefficients S L s x)).toReal ∂Γ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => (physicalFourierEnergy_toReal S L s x).symm
    _ = ∫ z, (NlsGge.Measure.sequenceEnergy (cmPhysicalAmbientWeight S L s) z).toReal
        ∂NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)) := by
      rw [← hΓ, integral_map (continuous_cmPhysicalCoefficients S L s).measurable.aemeasurable]
      exact (NlsGge.Measure.measurable_sequenceEnergy _).ennreal_toReal.aestronglyMeasurable
    _ = ∑' n : ℤ, cmPhysicalAmbientWeight S L s n / S (cmPhysicalFrequency L n) :=
      NlsGge.Measure.integral_sequenceEnergy_toReal _ _ (fun n => hS.out _) hw hsum
    _ = _ := by
      apply tsum_congr
      intro n
      exact mul_div_cancel_left₀ _ (hS.out _).ne'

/-- Diagonal real projections converge in every positive weighted coefficient Hilbert space. -/
theorem weightedRealProjection_strong {w : ℤ → ℝ} [Fact (∀ n, 0 < w n)]
    (x : NlsGge.Pilot.WeightedRealHilbert w) :
    Tendsto (fun N : ℕ => NlsGge.Pilot.weightedRealProjectionContinuous w
      (NlsGge.Pilot.symmetricModes N) x) atTop (𝓝 x) := by
  exact NlsGge.Pilot.weightedProjection_tendsto w
    (show NlsGge.Pilot.WeightedHilbert w from x)

/-- Countably many weighted Tonelli conclusions hold on a single product-full event. -/
theorem ae_all_sequenceSummable (q : ℤ → ℝ) (w : ℕ → ℤ → ℝ)
    (hq : ∀ n, 0 < q n) (hw : ∀ m n, 0 ≤ w m n)
    (hsum : ∀ m, Summable (fun n : ℤ => w m n / q n)) :
    ∀ᵐ z ∂NlsGge.Measure.countableComplexGaussian q,
      ∀ m : ℕ, Summable (fun n : ℤ => w m n * ‖z n‖ ^ 2) := by
  exact ae_all_iff.mpr fun m => NlsGge.Measure.ae_sequenceSummable q (w m) hq (hw m) (hsum m)

/-- A genuine Borel realization on the original product coordinates, with the exact lifted law.
This generic lemma uses only the admitted coefficient carrier, not unreviewed smooth definitions. -/
theorem physicalFourierGaussian_sameCoordinates
    (S : ℝ → ℝ) [Fact (∀ ξ, 0 < S ξ)] (L s : ℝ)
    (Γ : Measure (CMPhysicalAmbient S L s))
    (hΓ : Γ.map (cmPhysicalCoefficients S L s) =
      NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n))) :
    ∃ V : (ℤ → ℂ) → CMPhysicalAmbient S L s,
      Measurable V ∧
      (NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n))).map V = Γ ∧
      (∀ᵐ z ∂NlsGge.Measure.countableComplexGaussian (fun n => S (cmPhysicalFrequency L n)),
        cmPhysicalCoefficients S L s (V z) = z ∧
        Tendsto (fun N : ℕ => NlsGge.Pilot.weightedRealProjectionContinuous
          (cmPhysicalAmbientWeight S L s) (NlsGge.Pilot.symmetricModes N) (V z))
          atTop (𝓝 (V z))) := by
  let e := measurableEmbedding_cmPhysicalCoefficients S L s
  let V : (ℤ → ℂ) → CMPhysicalAmbient S L s := e.invFun
  have hV : Measurable V := e.measurable_invFun
  have hleft : Function.LeftInverse V (cmPhysicalCoefficients S L s) := e.leftInverse_invFun
  refine ⟨V, hV, ?_, ?_⟩
  · rw [← hΓ, Measure.map_map hV e.measurable]
    have heq : V ∘ cmPhysicalCoefficients S L s = id := funext hleft
    rw [heq, Measure.map_id]
  · have hrange : ∀ᵐ z ∂NlsGge.Measure.countableComplexGaussian
        (fun n => S (cmPhysicalFrequency L n)), z ∈ Set.range (cmPhysicalCoefficients S L s) := by
      rw [← hΓ]
      exact ae_map_mem_range e.measurableSet_range e.measurable.aemeasurable
    filter_upwards [hrange] with z hz
    obtain ⟨x, rfl⟩ := hz
    rw [hleft x]
    exact ⟨rfl, weightedRealProjection_strong x⟩

end NlsGge.Probability
