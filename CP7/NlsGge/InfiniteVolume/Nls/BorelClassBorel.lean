import NlsGge.InfiniteVolume.Nls.BorelClassMeasurable

/-!
# NS-07 helper: the Borel class is Borel (conditional on the PB-14 package)

CP7 NS-07, proof:NS-07, convergence-locus paragraph.  `MeasurableSet (borelPathClass p a b)` from
a Polish vague topology on `LocalPositiveMeasure` and a Borel absolute-continuity locus (the two
PB-14 conclusions used; supplied here as a typeclass argument and an explicit hypothesis).  The
final unconditional theorem is assembled only after PB-14 is certified.
-/

noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

open Probability

theorem tendsto_localPositiveMeasure_iff {ι : Type*} (l : Filter ι) (ν : ι → LocalPositiveMeasure)
    (μ : LocalPositiveMeasure) :
    Tendsto ν l (𝓝 μ) ↔ VagueTo l (fun i => (ν i).1) μ.1 := by
  constructor
  · intro h φ
    have hc : Continuous (fun m : LocalPositiveMeasure => testIntegral φ m) := by
      refine continuous_def.mpr fun U hU => ?_
      exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ, U, hU, rfl⟩
    exact (hc.tendsto μ).comp h
  · intro h
    show Tendsto ν l (@nhds _ vagueTopology μ)
    unfold vagueTopology
    rw [TopologicalSpace.nhds_generateFrom]
    refine tendsto_iInf.2 fun s => tendsto_iInf.2 fun hs => tendsto_principal.2 ?_
    obtain ⟨hμs, φ, U, hU, rfl⟩ := hs
    exact (h φ).eventually (hU.mem_nhds hμs)

theorem measurableSet_borelPathClass_of_pb14 [PolishSpace LocalPositiveMeasure]
    (hAC : MeasurableSet {μ : LocalPositiveMeasure | μ.1 ≪ (volume : Measure ℝ)})
    (p a b : ℝ) : MeasurableSet (borelPathClass p a b) := by
  haveI : Nonempty LocalPositiveMeasure := ⟨⟨0, inferInstance⟩⟩
  have hΦ : ∀ N : ℕ, Measurable (avgMeasureMap p a b N) := measurable_avgMeasureMap p a b
  have hseq : ∀ u : SmoothNlsPath, LocalEnergyIntegrable (pathDensity p a b u) →
      (fun N : ℕ => (avgMeasureMap p a b N u).1) =
        fun N : ℕ => avgCoeff ((N : ℝ) + 1) • winMeasure (pathDensity p a b u) ((N : ℝ) + 1) 0 :=
    fun u h => funext fun N => avgMeasureOrZero_of_mem p a b N u h
  let C : Set SmoothNlsPath :=
    {u | ∃ μ' : LocalPositiveMeasure, Tendsto (fun N : ℕ => avgMeasureMap p a b N u) atTop (𝓝 μ')}
  have hC : MeasurableSet C :=
    StronglyMeasurable.measurableSet_exists_tendsto fun N => (hΦ N).stronglyMeasurable
  let ℓ : C → LocalPositiveMeasure := fun c => limUnder atTop (fun N : ℕ => avgMeasureMap p a b N c.1)
  have hℓ : Measurable ℓ := by
    refine measurable_of_tendsto_metrizable' (f := fun (N : ℕ) (c : C) => avgMeasureMap p a b N c.1)
      (g := ℓ) atTop (fun N => (hΦ N).comp measurable_subtype_coe) ?_
    exact tendsto_pi_nhds.2 fun c => (tendsto_nhds_limUnder c.2 : _)
  let E : Set SmoothNlsPath :=
    Subtype.val '' (ℓ ⁻¹' {μ : LocalPositiveMeasure | μ.1 ≪ (volume : Measure ℝ)})
  have hE : MeasurableSet E := MeasurableSet.subtype_image hC (hℓ hAC)
  have hcls : borelPathClass p a b = {u | IsSolution u} ∩
      ({u | LocalEnergyIntegrable (pathDensity p a b u)} ∩ E) := by
    ext u
    rw [borelPathClass_iff_vague]
    constructor
    · rintro ⟨hsol, h, μ, hac, hv⟩
      have ht : Tendsto (fun N : ℕ => avgMeasureMap p a b N u) atTop (𝓝 μ) := by
        rw [tendsto_localPositiveMeasure_iff]
        simpa only [hseq u h] using hv
      refine ⟨hsol, h, ⟨⟨u, μ, ht⟩, ?_, rfl⟩⟩
      show (limUnder atTop (fun N : ℕ => avgMeasureMap p a b N u)).1 ≪ volume
      rw [ht.limUnder_eq]
      exact hac
    · rintro ⟨hsol, h, ⟨c, hc, rfl⟩⟩
      have ht : Tendsto (fun N : ℕ => avgMeasureMap p a b N c.1) atTop (𝓝 (ℓ c)) :=
        tendsto_nhds_limUnder c.2
      rw [tendsto_localPositiveMeasure_iff] at ht
      exact ⟨hsol, h, ℓ c, hc, by simpa only [hseq c.1 h] using ht⟩
  rw [hcls]
  exact (isClosed_isSolution.measurableSet).inter
    ((measurableSet_localEnergyIntegrable p a b).inter hE)

end NlsGge.InfiniteVolume.Nls
