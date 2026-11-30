import NlsGge.InfiniteVolume.Nls.BorelClasses
import NlsGge.InfiniteVolume.Nls.BorelClassRadius
import NlsGge.InfiniteVolume.Nls.BorelClassVague

/-!
# NS-07 helper: every member of the Borel class lies in the averaged-energy class


density `g_u` of the vague limit (Mathlib `rnDeriv`, `σ`-finite form of IN-MEASURE-RN), upper
semicontinuity of vague limits on the compact interval, and adjacent-integer squeezing in the
spatial radius.
-/

noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

theorem mem_borelPathClass_inAveragedEnergyClass (p a b : ℝ) (u : SmoothNlsPath)
    (hu : u ∈ borelPathClass p a b) : InAveragedEnergyClass p a b u := by
  obtain ⟨hsol, h, μ, hac, hlim⟩ := hu
  have hμ : IsFiniteMeasureOnCompacts μ.1 := μ.2
  refine ⟨hsol, h, fun t => (μ.1.rnDeriv volume t).toReal, ?_⟩
  refine ⟨fun t => ENNReal.toReal_nonneg, ?_, ?_⟩
  · rw [locallyIntegrable_iff]
    intro K hK
    exact Measure.integrableOn_toReal_rnDeriv (hK.measure_lt_top).ne
  · intro τ₀ τ₁ _
    set B : Set ℝ := Set.Icc τ₀ τ₁ with hB
    have hBc : IsCompact B := isCompact_Icc
    set F : ℝ → ℝ≥0∞ := fun R => ∫⁻ t in B, ∫⁻ x in Set.Icc (-R) R,
      PositiveEnergy.energy p a b (evaluate t u) x with hF
    have hFmono : Monotone F := by
      intro R R' hRR'
      apply lintegral_mono
      intro t
      apply lintegral_mono_set
      exact Set.Icc_subset_Icc (neg_le_neg hRR') hRR'
    have hseq : ∀ N : ℕ, (ENNReal.ofReal (2 * ((N : ℝ) + 1)))⁻¹ * F ((N : ℝ) + 1) =
        (averagedEnergyMeasure p a b ⟨u, h⟩ N).1 B := by
      intro N
      exact (averagedEnergyMeasure_apply p a b (⟨u, h⟩ : EnergyIntegrablePath p a b) N B
        hBc.measurableSet).symm ▸ rfl
    have hvag := limsup_measure_compact_le_of_vague
      (fun N => (averagedEnergyMeasure p a b ⟨u, h⟩ N).1)
      (fun N => averagedEnergyMeasure_isFiniteMeasureOnCompacts p a b ⟨u, h⟩ N) μ.1 hlim B hBc
    have hmain := limsup_realRadius_le F hFmono (μ.1 B) (by
      simpa only [hseq] using hvag)
    have hint : ENNReal.ofReal (∫ t in B, (μ.1.rnDeriv volume t).toReal) = μ.1 B := by
      have h1 := Measure.setIntegral_toReal_rnDeriv_eq_withDensity (μ := μ.1) (ν := volume) B
      rw [h1, Measure.withDensity_rnDeriv_eq _ _ hac, measureReal_def,
        ENNReal.ofReal_toReal (hBc.measure_lt_top).ne]
    rw [hint]
    exact hmain

end NlsGge.InfiniteVolume.Nls
