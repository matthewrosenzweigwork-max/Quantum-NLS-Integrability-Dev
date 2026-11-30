import NlsGge.Signed.PeriodicGaussian
import NlsGge.Probability.GaussianSupportHelpers
import NlsGge.Probability.GaussianFullSupport
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.Signed.Periodic
/-- thm:IN-GAUSSIAN-SUPPORT, the chosen physical law, same-sample weighted transport, and all support clauses. -/
theorem gaussian_support
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : NlsGge.Signed.IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (s : ℝ) (hs : (1 : ℝ) / 2 < s) :
    ∃ hS : Fact (∀ ξ : ℝ, 0 < (NlsGge.Signed.evenSeries σ) ξ),
      letI : Fact (∀ ξ : ℝ, 0 < (NlsGge.Signed.evenSeries σ) ξ) := hS
      (∀ m : ℕ, Summable (fun n : ℤ =>
        physicalSobolevWeight L m n / (NlsGge.Signed.evenSeries σ) (physicalFrequency L n))) ∧
      (∀ m : ℕ,
        (∀ (A : Finset ℤ) (x y : PeriodicSobolev L m),
          inner ℝ (NlsGge.Pilot.weightedRealProjectionContinuous
            (physicalSobolevWeight L m) A y)
            (x - NlsGge.Pilot.weightedRealProjectionContinuous
              (physicalSobolevWeight L m) A x) = 0) ∧
        (∀ x : PeriodicSobolev L m, Tendsto (fun N : ℕ =>
          NlsGge.Pilot.weightedRealProjectionContinuous (physicalSobolevWeight L m)
            (NlsGge.Pilot.symmetricModes N) x) atTop (𝓝 x))) ∧
      IsProbabilityMeasure (physicalGaussianLaw p b hp hb σ hσ L hL) ∧
      (physicalGaussianLaw p b hp hb σ hσ L hL).map (smoothFourierCoefficients L) =
        fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L ∧
      (Summable (fun n : ℤ => (1 + physicalFrequency L n ^ 2) ^ (-s)) ∧
        ∃! Γ : Measure (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s),
          IsProbabilityMeasure Γ ∧
          Γ.map (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s) =
            fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L ∧
          (∃ U : (ℤ → ℂ) → SmoothPeriodic L,
            ∃ V : (ℤ → ℂ) → GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
            ∃ K : SmoothPeriodic L → GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
              Measurable U ∧ Measurable V ∧ Measurable K ∧
              (fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L).map U =
                physicalGaussianLaw p b hp hb σ hσ L hL ∧
              (fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L).map V = Γ ∧
              (physicalGaussianLaw p b hp hb σ hσ L hL).map K = Γ ∧
              (∀ᵐ u ∂physicalGaussianLaw p b hp hb σ hσ L hL,
                NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (K u) =
                  smoothFourierCoefficients L u) ∧
              (∀ᵐ z ∂fourierCoordinateLaw (NlsGge.Signed.evenSeries σ) L,
                smoothFourierCoefficients L (U z) = z ∧
                NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (V z) = z ∧
                K (U z) = V z ∧
                NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s (V z) =
                  smoothFourierCoefficients L (U z) ∧
                Tendsto (fun N : ℕ => NlsGge.Pilot.weightedRealProjectionContinuous
                  (NlsGge.Probability.cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s)
                  (NlsGge.Pilot.symmetricModes N) (V z)) atTop (𝓝 (V z)) ∧
                (∀ m : ℕ, ∃ x : PeriodicSobolev L m,
                  (show NlsGge.Pilot.WeightedHilbert (physicalSobolevWeight L m) from x).val = z ∧
                  Tendsto (fun N : ℕ => NlsGge.Pilot.weightedRealProjectionContinuous
                    (physicalSobolevWeight L m) (NlsGge.Pilot.symmetricModes N) x)
                    atTop (𝓝 x)) ∧
                (∀ k : ℕ, TendstoUniformlyOn
                  (fun N y => iteratedDeriv k (fourierPartial L N z) y)
                  (iteratedDeriv k (U z).val.toFun) atTop (Set.Icc 0 L)))) ∧
          Integrable (fun x => ‖x‖ ^ 2) Γ ∧
          (∫ x, ‖x‖ ^ 2 ∂Γ) =
            ∑' n : ℤ, (1 + physicalFrequency L n ^ 2) ^ (-s) ∧
          (∀ (x : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) (r : ℝ), 0 < r →
            0 < Γ (Metric.ball x r)) ∧
          (∀ (A : Finset ℤ) (x y : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s),
            inner ℝ (NlsGge.Pilot.weightedRealProjectionContinuous
              (NlsGge.Probability.cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s) A y)
              (x - NlsGge.Pilot.weightedRealProjectionContinuous
                (NlsGge.Probability.cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s) A x) = 0) ∧
          (∀ x : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s, Tendsto (fun N : ℕ =>
            NlsGge.Pilot.weightedRealProjectionContinuous
              (NlsGge.Probability.cmPhysicalAmbientWeight (NlsGge.Signed.evenSeries σ) L s)
              (NlsGge.Pilot.symmetricModes N) x) atTop (𝓝 x)) ∧
          ∃ hG : IsGaussian Γ,
            letI : IsGaussian Γ := hG
            (∀ Λ : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s →L[ℝ] ℝ, (∫ x, Λ x ∂Γ) = 0) ∧
            (∀ n : ℤ,
              Γ.map (fun x => (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x n).re) =
                gaussianReal 0 (Real.toNNReal (1 / (2 * (NlsGge.Signed.evenSeries σ) (physicalFrequency L n)))) ∧
              Γ.map (fun x => (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x n).im) =
                gaussianReal 0 (Real.toNNReal (1 / (2 * (NlsGge.Signed.evenSeries σ) (physicalFrequency L n))))) ∧
            (∀ h : @NlsGge.Probability.CameronMartinSpace (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG,
              Summable (fun n : ℤ => (NlsGge.Signed.evenSeries σ) (physicalFrequency L n) *
                ‖NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s
                  (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s)
                    _ _ _ _ _ _ Γ hG h) n‖ ^ 2) ∧
              @NlsGge.Probability.cameronMartinNormSq (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG h =
                2 * ∑' n : ℤ, (NlsGge.Signed.evenSeries σ) (physicalFrequency L n) *
                  ‖NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s
                    (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s)
                      _ _ _ _ _ _ Γ hG h) n‖ ^ 2 ∧
              ENNReal.ofReal (@NlsGge.Probability.cameronMartinNormSq
                (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ Γ hG h) =
                physicalCMEnergy (NlsGge.Signed.evenSeries σ) L (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s
                  (@NlsGge.Probability.cameronMartinInclusion (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s)
                    _ _ _ _ _ _ Γ hG h))) ∧
            (∀ x : GaussianHilbert (NlsGge.Signed.evenSeries σ) L s,
              x ∈ Set.range (@NlsGge.Probability.cameronMartinInclusion
                (GaussianHilbert (NlsGge.Signed.evenSeries σ) L s) _ _ _ _ _ _ Γ hG) ↔
                physicalCMEnergy (NlsGge.Signed.evenSeries σ) L (NlsGge.Probability.cmPhysicalCoefficients (NlsGge.Signed.evenSeries σ) L s x) < ⊤)) := by
  let S := NlsGge.Signed.evenSeries σ
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  let hS : Fact (∀ ξ : ℝ, 0 < S ξ) :=
    ⟨NlsGge.Signed.IsConvexReference.evenSeries_pos hp0 hσ⟩
  let : Fact (∀ ξ : ℝ, 0 < S ξ) := hS
  obtain ⟨hprobγ, hγ, U, hU, hmapU, hsampleU⟩ :=
    physicalGaussianLaw_characterization p b hp hb σ hσ L hL
  have hsums : ∀ m : ℕ, Summable (fun n : ℤ =>
      physicalSobolevWeight L m n / S (physicalFrequency L n)) := by
    intro m
    have ht := NlsGge.InfiniteVolume.summable_pow_div_convexWeight hp0 hb hσ (m : ℝ) hL 0
    convert ht using 1
    funext n
    simp [physicalSobolevWeight, physicalFrequency, NlsGge.InfiniteVolume.freq,
      S, div_eq_mul_inv]
  refine ⟨hS, hsums, ?_, hprobγ, hγ,
    NlsGge.Probability.summable_cmPhysicalDecay L hL s hs, ?_⟩
  · intro m
    exact ⟨NlsGge.Pilot.weightedRealProjection_range_residual _,
      fun x => NlsGge.Probability.weightedRealProjection_strong x⟩
  obtain ⟨Γ, ⟨hprob, hΓ, hCM⟩, huniq⟩ :=
    NlsGge.Probability.physicalFourierGaussian_existsUnique_cameronMartin S L hL s hs
  let : IsProbabilityMeasure Γ := hprob
  obtain ⟨K, hK, hmapK, hsampleK⟩ :=
    physicalGaussianLaw_weighted_transport p b hp hb σ hσ L hL s hs Γ hΓ
  let V := K ∘ U
  have hV : Measurable V := hK.comp hU
  have hmapV : (fourierCoordinateLaw S L).map V = Γ := by
    rw [← Measure.map_map hK hU, hmapU, hmapK]
  have hsampleKU : ∀ᵐ z ∂fourierCoordinateLaw S L,
      NlsGge.Probability.cmPhysicalCoefficients S L s (K (U z)) =
        smoothFourierCoefficients L (U z) := by
    have ht := hsampleK
    rw [← hmapU] at ht
    exact ae_of_ae_map hU.aemeasurable ht
  have hmoment := NlsGge.Probability.physicalFourierGaussian_integral_norm_sq S L hL s hs Γ hΓ
  refine ⟨Γ, ⟨hprob, hΓ, ?_, hmoment.1, hmoment.2, ?_,
    NlsGge.Pilot.weightedRealProjection_range_residual _,
    fun x => NlsGge.Probability.weightedRealProjection_strong x, hCM⟩, ?_⟩
  · refine ⟨U, V, K, hU, hV, hK, hmapU, hmapV, hmapK, hsampleK, ?_⟩
    filter_upwards [hsampleU, hsampleKU] with z hz hKz
    refine ⟨hz.1, hKz.trans hz.1, rfl, hKz,
      NlsGge.Probability.weightedRealProjection_strong (V z), ?_, hz.2⟩
    intro m
    refine ⟨physicalSobolevEmbedding L hL m (U z), ?_,
      NlsGge.Probability.weightedRealProjection_strong _⟩
    exact hz.1
  · exact NlsGge.Probability.physicalFourierGaussian_ball_pos S L hL s hs Γ hΓ
  · intro ν hν
    exact (NlsGge.Probability.measurableEmbedding_cmPhysicalCoefficients S L s).map_injective
      (hν.2.1.trans hΓ.symm)

end NlsGge.Signed.Periodic
