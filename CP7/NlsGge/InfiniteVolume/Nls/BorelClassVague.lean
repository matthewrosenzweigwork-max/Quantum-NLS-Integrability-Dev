import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# NS-07 helper: upper semicontinuity of vague limits on compact sets

If locally finite measures `ν N` converge vaguely to a locally finite `μ` (convergence of every
compactly supported continuous test integral), then `limsup ν N K ≤ μ K` for compact `K`.
No absolute continuity is used.
-/

noncomputable section
open scoped ENNReal Topology CompactlySupported
open MeasureTheory Filter

namespace NlsGge.InfiniteVolume.Nls

theorem limsup_measure_compact_le_of_vague (ν : ℕ → Measure ℝ)
    (hν : ∀ N, IsFiniteMeasureOnCompacts (ν N)) (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ]
    (hlim : ∀ φ : C_c(ℝ, ℝ),
      Tendsto (fun N : ℕ => ∫ t, φ t ∂(ν N)) atTop (𝓝 (∫ t, φ t ∂μ)))
    (K : Set ℝ) (hK : IsCompact K) :
    limsup (fun N : ℕ => ν N K) atTop ≤ μ K := by
  have key : ∀ r : ℝ, 0 < r →
      limsup (fun N : ℕ => ν N K) atTop ≤ μ (Metric.cthickening r K) := by
    intro r hr
    obtain ⟨f, hf1, hfc, hfV, hf01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK
      (Metric.isOpen_thickening (δ := r) (E := K)) (Metric.self_subset_thickening hr K)
    let φ : C_c(ℝ, ℝ) := ⟨f, hfc⟩
    have hφ : ∀ x, φ x = f x := fun x => rfl
    have hint : ∀ (m : Measure ℝ) [IsFiniteMeasureOnCompacts m], Integrable (fun x => φ x) m :=
      fun m _ => f.continuous.integrable_of_hasCompactSupport hfc
    have hnn : ∀ x, 0 ≤ φ x := fun x => by rw [hφ]; exact (hf01 x).1
    have hle : ∀ N, ν N K ≤ ENNReal.ofReal (∫ t, φ t ∂(ν N)) := by
      intro N
      have := hν N
      rw [ofReal_integral_eq_lintegral_ofReal (hint _) (Filter.Eventually.of_forall hnn)]
      calc ν N K = ∫⁻ x in K, 1 ∂(ν N) := by simp
        _ ≤ ∫⁻ x in K, ENNReal.ofReal (φ x) ∂(ν N) := by
            apply setLIntegral_mono' hK.measurableSet
            intro x hx
            rw [hφ, hf1 hx]; simp
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have h1 : limsup (fun N : ℕ => ν N K) atTop ≤ ENNReal.ofReal (∫ t, φ t ∂μ) := by
      calc limsup (fun N : ℕ => ν N K) atTop
          ≤ limsup (fun N : ℕ => ENNReal.ofReal (∫ t, φ t ∂(ν N))) atTop :=
            limsup_le_limsup (Filter.Eventually.of_forall hle)
        _ = ENNReal.ofReal (∫ t, φ t ∂μ) :=
            ((ENNReal.tendsto_ofReal (hlim φ)).limsup_eq)
    refine h1.trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hint _) (Filter.Eventually.of_forall hnn)]
    calc ∫⁻ x, ENNReal.ofReal (φ x) ∂μ
        ≤ ∫⁻ x, (Metric.thickening r K).indicator 1 x ∂μ := by
          apply lintegral_mono
          intro x
          show ENNReal.ofReal (φ x) ≤ _
          by_cases hx : x ∈ Metric.thickening r K
          · rw [Set.indicator_of_mem hx]
            rw [hφ]
            simpa using (hf01 x).2
          · have : f x = 0 := by
              by_contra hne
              exact hx (hfV (subset_tsupport _ hne))
            rw [hφ, this]; simp
      _ = μ (Metric.thickening r K) := by
          rw [lintegral_indicator_one Metric.isOpen_thickening.measurableSet]
      _ ≤ μ (Metric.cthickening r K) := measure_mono (Metric.thickening_subset_cthickening r K)
  have hconv := tendsto_measure_cthickening_of_isCompact (μ := μ) hK
  have hconv' : Tendsto (fun r => μ (Metric.cthickening r K)) (𝓝[>] 0) (𝓝 (μ K)) :=
    hconv.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hconv' (eventually_nhdsWithin_of_forall fun r hr => key r hr)

end NlsGge.InfiniteVolume.Nls
