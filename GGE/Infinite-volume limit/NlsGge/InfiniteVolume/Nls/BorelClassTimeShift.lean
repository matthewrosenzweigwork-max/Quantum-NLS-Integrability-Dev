import NlsGge.InfiniteVolume.Nls.BorelClassRadiusVague

/-!
# NS-07 helper: time shift as a push-forward of the windowed measures

`ν^{T_s u}_N = (t ↦ t - s)_* ν^u_N` (proof:NS-07, time-shift paragraph), the test function
`φ(· - s)` is again compactly supported, so vague convergence and the locally finite absolutely
continuous limit are transported.
-/

noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- The translated test function `t ↦ φ(t - s)`. -/
def ccTrans (φ : C_c(ℝ, ℝ)) (s : ℝ) : C_c(ℝ, ℝ) :=
  ⟨⟨fun t => φ (t - s), φ.continuous.comp (continuous_id.sub continuous_const)⟩,
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight s)⟩

theorem ccTrans_apply (φ : C_c(ℝ, ℝ)) (s t : ℝ) : ccTrans φ s t = φ (t - s) := rfl

theorem winMeasure_timeShift (G : ℝ × ℝ → ℝ≥0∞) (s r y : ℝ) :
    winMeasure (fun z => G (z.1 + s, z.2)) r y =
      (winMeasure G r y).map (fun t : ℝ => t - s) := by
  refine Measure.ext fun B hB => ?_
  have hf : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
  rw [Measure.map_apply hf hB, winMeasure_apply _ _ _ _ hB,
    winMeasure_apply _ _ _ _ (hf hB)]
  set g : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in Set.Icc (y - r) (y + r), G (t, x) with hg
  have hpre : (fun t : ℝ => t + s) ⁻¹' ((fun t : ℝ => t - s) ⁻¹' B) = B := by
    ext t; simp
  have := (measurePreserving_add_right (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight s) g ((fun t : ℝ => t - s) ⁻¹' B)
  rw [hpre] at this
  exact this

theorem VagueTo.map_sub {ι : Type*} {l : Filter ι} {ν : ι → Measure ℝ} {μ : Measure ℝ}
    [∀ i, IsFiniteMeasureOnCompacts (ν i)] [IsFiniteMeasureOnCompacts μ]
    (h : VagueTo l ν μ) (s : ℝ) :
    VagueTo l (fun i => (ν i).map (fun t : ℝ => t - s)) (μ.map (fun t : ℝ => t - s)) := by
  intro φ
  have hm : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
  have e : ∀ m : Measure ℝ, ∫ t, φ t ∂(m.map (fun t : ℝ => t - s)) = ∫ t, ccTrans φ s t ∂m :=
    fun m => integral_map hm.aemeasurable φ.continuous.aestronglyMeasurable
  simp only [e]
  exact h (ccTrans φ s)

theorem isFiniteMeasureOnCompacts_map_sub (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] (s : ℝ) :
    IsFiniteMeasureOnCompacts (μ.map (fun t : ℝ => t - s)) := by
  constructor
  intro K hK
  have hm : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
  rw [Measure.map_apply hm hK.measurableSet]
  have : (fun t : ℝ => t - s) ⁻¹' K = (fun t : ℝ => t + s) '' K := by
    ext t; simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro ht; exact ⟨t - s, ht, by ring⟩
    · rintro ⟨k, hk, rfl⟩; simpa using hk
  rw [this]
  exact (hK.image (continuous_id.add continuous_const)).measure_lt_top

theorem absolutelyContinuous_map_sub (μ : Measure ℝ) (hμ : μ ≪ volume) (s : ℝ) :
    μ.map (fun t : ℝ => t - s) ≪ volume := by
  have hm : Measurable (fun t : ℝ => t - s) := measurable_id.sub_const s
  have h1 := hμ.map hm
  rwa [show (volume : Measure ℝ).map (fun t : ℝ => t - s) = volume from
    map_sub_right_eq_self volume s] at h1

end NlsGge.InfiniteVolume.Nls
