import NlsGge.InfiniteVolume.Nls.BorelClassTimeShift
import NlsGge.InfiniteVolume.Nls.BorelClassEnergy
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology

/-!
# NS-07 helper: pointwise invariance of the path class under every real shift

CP7 NS-07, proof:NS-07, shift paragraphs.  For `w = Θ_{s,y,θ} u` the density is
`D_w(t,x) = D_u(t+s, x+y)`; the averaged measures of `w` are the push-forward under `t ↦ t - s`
of the `y`-shifted windows of `u`; the spatial window shift is controlled by integer/real radius
squeezing.  Everything is deterministic for each path and parameter.
-/

noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

/-- The positive reference energy density of a path. -/
def pathDensity (p a b : ℝ) (u : SmoothNlsPath) : ℝ × ℝ → ℝ≥0∞ :=
  fun z => PositiveEnergy.energy p a b (evaluate z.1 u) z.2

theorem pathDensity_pathShift (p a b s y θ : ℝ) (u : SmoothNlsPath) :
    pathDensity p a b (pathShift s y θ u) = fun z => pathDensity p a b u (z.1 + s, z.2 + y) := by
  funext z
  exact energy_evaluate_pathShift p a b s y θ u z.1 z.2

theorem localEnergyIntegrable_comp_add (G : ℝ × ℝ → ℝ≥0∞) (hG : LocalEnergyIntegrable G)
    (c : ℝ × ℝ) : LocalEnergyIntegrable (fun z => G (z + c)) := by
  have hmp := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) c
  refine ⟨hG.1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving, fun R hR => ?_⟩
  set R' : ℝ := R + |c.1| + |c.2| with hR'
  have hR'pos : 0 < R' := by positivity
  have hsub : Set.Icc (-R, -R) (R, R) ⊆ (fun z : ℝ × ℝ => z + c) ⁻¹' Set.Icc (-R', -R') (R', R') := by
    rintro ⟨t, x⟩ hz
    rw [Set.mem_Icc, Prod.le_def, Prod.le_def] at hz
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
    simp only at h1 h2 h3 h4
    rw [Set.mem_preimage, Set.mem_Icc, Prod.le_def, Prod.le_def]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, hR'] <;>
      linarith [abs_nonneg c.1, abs_nonneg c.2, neg_abs_le c.1, le_abs_self c.1,
        neg_abs_le c.2, le_abs_self c.2]
  calc ∫⁻ z in Set.Icc (-R, -R) (R, R), G (z + c)
      ≤ ∫⁻ z in (fun z : ℝ × ℝ => z + c) ⁻¹' Set.Icc (-R', -R') (R', R'), G (z + c) :=
        lintegral_mono_set hsub
    _ = ∫⁻ z in Set.Icc (-R', -R') (R', R'), G z :=
        hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c) G _
    _ < ⊤ := hG.2 R' hR'pos

theorem winMeasure_spaceShift (G : ℝ × ℝ → ℝ≥0∞) (y' y r : ℝ) :
    winMeasure (fun z => G (z.1, z.2 + y)) r y' = winMeasure G r (y' + y) := by
  unfold winMeasure
  congr 1
  funext t
  have hpre : (fun x : ℝ => x + y) ⁻¹' Set.Icc (y' + y - r) (y' + y + r) =
      Set.Icc (y' - r) (y' + r) := by
    rw [Set.preimage_add_const_Icc]
    congr 1 <;> ring
  have := (measurePreserving_add_right (volume : Measure ℝ) y).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight y) (fun x => G (t, x)) (Set.Icc (y' + y - r) (y' + y + r))
  rw [hpre] at this
  exact this

theorem borelPathClass_iff_vague (p a b : ℝ) (u : SmoothNlsPath) :
    u ∈ borelPathClass p a b ↔
      IsSolution u ∧ ∃ _ : LocalEnergyIntegrable (pathDensity p a b u),
        ∃ μ : Probability.LocalPositiveMeasure, μ.1 ≪ volume ∧
          VagueTo atTop (fun N : ℕ => avgCoeff ((N : ℝ) + 1) •
            winMeasure (pathDensity p a b u) ((N : ℝ) + 1) 0) μ.1 := by
  have key : ∀ h : LocalEnergyIntegrable (pathDensity p a b u), ∀ N : ℕ,
      (averagedEnergyMeasure p a b (⟨u, h⟩ : EnergyIntegrablePath p a b) N).1 =
        avgCoeff ((N : ℝ) + 1) • winMeasure (pathDensity p a b u) ((N : ℝ) + 1) 0 :=
    fun h N => averagedEnergyMeasure_eq p a b ⟨u, h⟩ N
  constructor
  · rintro ⟨hsol, h, μ, hac, hlim⟩
    refine ⟨hsol, h, μ, hac, fun φ => ?_⟩
    simpa only [← key h] using hlim φ
  · rintro ⟨hsol, h, μ, hac, hlim⟩
    refine ⟨hsol, h, μ, hac, fun φ => ?_⟩
    simpa only [key h] using hlim φ

/-- Forward invariance under every real shift. -/
theorem pathShift_mem_borelPathClass (p a b s y θ : ℝ) (u : SmoothNlsPath)
    (hu : u ∈ borelPathClass p a b) : pathShift s y θ u ∈ borelPathClass p a b := by
  obtain ⟨hsol, h, μ, hac, hv⟩ := (borelPathClass_iff_vague p a b u).mp hu
  have hμ : IsFiniteMeasureOnCompacts μ.1 := μ.2
  have hD : pathDensity p a b (pathShift s y θ u) =
      fun z => pathDensity p a b u (z + (s, y)) := pathDensity_pathShift p a b s y θ u
  have h' : LocalEnergyIntegrable (pathDensity p a b (pathShift s y θ u)) :=
    hD ▸ localEnergyIntegrable_comp_add _ h (s, y)
  have hW : ∀ r : ℝ, winMeasure (pathDensity p a b (pathShift s y θ u)) r 0 =
      (winMeasure (pathDensity p a b u) r y).map (fun t : ℝ => t - s) := by
    intro r
    rw [hD]
    have e1 := winMeasure_spaceShift (fun z => pathDensity p a b u (z.1 + s, z.2)) 0 y r
    have e2 := winMeasure_timeShift (pathDensity p a b u) s r y
    rw [zero_add] at e1
    exact e1.trans e2
  have hnat := vague_nat_of_succ _ _ hv
  have hreal := vague_window_shift _ h μ.1 (vague_real_of_nat _ h μ.1 hnat) y
  have hfin : ∀ r : ℝ, IsFiniteMeasureOnCompacts
      (avgCoeff r • winMeasure (pathDensity p a b u) r y) := fun r => by
    have := winMeasure_isFiniteMeasureOnCompacts _ h r y
    infer_instance
  have hmap := (hreal.map_sub s).comp (fun N : ℕ => (N : ℝ) + 1)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine (borelPathClass_iff_vague p a b _).mpr ⟨isSolution_pathShift s y θ u hsol, h',
    ⟨(⟨μ.1.map (fun t : ℝ => t - s), isFiniteMeasureOnCompacts_map_sub μ.1 s⟩ :
        Probability.LocalPositiveMeasure),
      absolutelyContinuous_map_sub μ.1 hac s, ?_⟩⟩
  simp only [hW]
  have e : ∀ N : ℕ, avgCoeff ((N : ℝ) + 1) •
      (winMeasure (pathDensity p a b u) ((N : ℝ) + 1) y).map (fun t : ℝ => t - s) =
      (avgCoeff ((N : ℝ) + 1) • winMeasure (pathDensity p a b u) ((N : ℝ) + 1) y).map
        (fun t : ℝ => t - s) := fun N => (Measure.map_smul _ (measurable_id.sub_const s).aemeasurable).symm
  simp only [e]
  exact hmap

theorem pathShift_inverse (s y θ : ℝ) (u : SmoothNlsPath) :
    pathShift s y θ (pathShift (-s) (-y) (-θ) u) = u := by
  rw [pathShift_comp]; simp [pathShift_zero]

theorem pathShift_inverse' (s y θ : ℝ) (u : SmoothNlsPath) :
    pathShift (-s) (-y) (-θ) (pathShift s y θ u) = u := by
  rw [pathShift_comp]; simp [pathShift_zero]

theorem pathShift_preimage_borelPathClass (p a b s y θ : ℝ) :
    pathShift s y θ ⁻¹' borelPathClass p a b = borelPathClass p a b := by
  ext u
  constructor
  · intro hu
    have := pathShift_mem_borelPathClass p a b (-s) (-y) (-θ) _ hu
    rwa [pathShift_inverse'] at this
  · exact pathShift_mem_borelPathClass p a b s y θ u

theorem pathShift_image_borelPathClass (p a b s y θ : ℝ) :
    pathShift s y θ '' borelPathClass p a b = borelPathClass p a b := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact pathShift_mem_borelPathClass p a b s y θ u hu
  · intro hv
    exact ⟨pathShift (-s) (-y) (-θ) v, pathShift_mem_borelPathClass p a b _ _ _ v hv,
      pathShift_inverse s y θ v⟩

end NlsGge.InfiniteVolume.Nls
