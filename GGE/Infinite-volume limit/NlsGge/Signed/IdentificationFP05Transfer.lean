import NlsGge.Signed.IdentificationNormalizers
import NlsGge.Signed.IdentificationUniqueness
import NlsGge.Signed.IdentificationFP05Statement

/-!
# FP-01 from FP-05 (conditional work): Fourier-object transfer and existence of the limit law (hard-chain, round 41)

* Unconditional transfer: FP-01's Fourier coordinates/energy/partition/normalized coordinate measure (`CP7FP01Probe`) are
  FP-05's (`CP7FP05Probe`) through the shared chart (`fourierSmooth_eq_fourierChart`): `energySummable_FP01_iff_FP05`,
  `fourierPartition_FP01_eq_FP05`, `map_normalizedFourierCoordinateMeasure`, `integral_fourierSmooth_eq`.
* `convexification_data`: IN-CONVEXIFICATION decomposition `β = σ' + P` used by the source proof (`proof:FP-01`).
* `exists_canonicalLimit_of_FP05` (CONDITIONAL on `FP05Statement`): the FP-05 tilted law `μ_P` is a Fourier canonical
  limit of `β`, i.e. the existence half of the `∃!` clause.  Never used in a root theorem.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP01Probe

noncomputable section

theorem fourierSynthesis_eq_chart (L : ℝ) (hL : 0 < L) (N : ℕ) (z : FourierCoordinates N) :
    (CP7FP05Probe.fourierChart L hL N z).val.toFun = fourierSynthesis L N z := by
  rw [CP7FP05Probe.fourierChart_eq_shared, ← fourierSmooth_eq_fourierChart L hL N z]
  rfl

theorem energySummable_FP01_iff_FP05 (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    FourierEnergySummable β L N ↔ CP7FP05Probe.FourierEnergySummable β L hL N := by
  constructor
  · intro h z
    have := h z
    unfold HasChargeEnergy at this
    rwa [← fourierSynthesis_eq_chart L hL N z] at this
  · intro h z
    have := h z
    unfold HasChargeEnergy
    rwa [fourierSynthesis_eq_chart L hL N z] at this

theorem density_FP01_eq_FP05 (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hE5 : CP7FP05Probe.FourierEnergySummable β L hL N)
    (z : FourierCoordinates N) :
    fourierDensity β L N hE z = Real.exp (-CP7FP05Probe.fourierEnergy β L hL N hE5 z) := by
  unfold fourierDensity fullEnergy chargeEnergy CP7FP05Probe.fourierEnergy
  rw [fourierSynthesis_eq_chart]

theorem fourierPartition_FP01_eq_FP05 (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hE5 : CP7FP05Probe.FourierEnergySummable β L hL N) :
    fourierPartition β L N hE = CP7FP05Probe.fourierPartition β L hL N hE5 := by
  unfold fourierPartition CP7FP05Probe.fourierPartition
  exact lintegral_congr fun z => by rw [density_FP01_eq_FP05 β L hL N hE hE5]

theorem map_normalizedFourierCoordinateMeasure (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hpos : 0 < fourierPartition β L N hE)
    (hfin : fourierPartition β L N hE < ⊤)
    (hE5 : CP7FP05Probe.FourierEnergySummable β L hL N)
    (hpos5 : 0 < CP7FP05Probe.fourierPartition β L hL N hE5)
    (hfin5 : CP7FP05Probe.fourierPartition β L hL N hE5 < ⊤) :
    (normalizedFourierCoordinateMeasure β L N hE hpos hfin).map (fourierSmooth L hL.ne' N) =
      CP7FP05Probe.fourierLaw β L hL N hE5 hpos5 hfin5 := by
  have hf : fourierSmooth L hL.ne' N = CP7FP05Probe.fourierChart L hL N :=
    funext fun z => fourierSmooth_eq_fourierChart L hL N z
  have hd : (fun z => ENNReal.ofReal (fourierDensity β L N hE z)) =
      fun z => ENNReal.ofReal (Real.exp (-CP7FP05Probe.fourierEnergy β L hL N hE5 z)) :=
    funext fun z => by rw [density_FP01_eq_FP05 β L hL N hE hE5]
  unfold normalizedFourierCoordinateMeasure CP7FP05Probe.fourierLaw
  rw [hf, fourierPartition_FP01_eq_FP05 β L hL N hE hE5, hd]
  rfl

theorem integral_fourierSmooth_eq (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L N) (hpos : 0 < fourierPartition β L N hE)
    (hfin : fourierPartition β L N hE < ⊤)
    (hE5 : CP7FP05Probe.FourierEnergySummable β L hL N)
    (hpos5 : 0 < CP7FP05Probe.fourierPartition β L hL N hE5)
    (hfin5 : CP7FP05Probe.fourierPartition β L hL N hE5 < ⊤)
    (m : ℕ) (G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ) :
    ∫ z, G (physicalSobolevEmbedding L hL m (fourierSmooth L hL.ne' N z))
        ∂(normalizedFourierCoordinateMeasure β L N hE hpos hfin) =
      ∫ u, G (physicalSobolevEmbedding L hL m u) ∂(CP7FP05Probe.fourierLaw β L hL N hE5 hpos5 hfin5) := by
  rw [← map_normalizedFourierCoordinateMeasure β L hL N hE hpos hfin hE5 hpos5 hfin5]
  have hGm : Measurable (fun u : SmoothPeriodic L => G (physicalSobolevEmbedding L hL m u)) := by
    letI : MeasurableSpace (PeriodicSobolev L m) := borel _
    haveI : BorelSpace (PeriodicSobolev L m) := ⟨rfl⟩
    exact G.continuous.measurable.comp
      (NlsGge.Signed.Periodic.ReferenceIndependence.measurable_physicalSobolevEmbedding L hL m)
  rw [integral_map (measurable_fourierSmooth L hL N).aemeasurable hGm.aestronglyMeasurable]

/-- IN-CONVEXIFICATION data as used by `proof:FP-01`. -/
theorem convexification_data {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ} (hβ : IsAdmissible p b β) :
    ∃ (a₀ a₂ : ℝ) (_ : IsConvexReference p b (physicalCorrection β a₀ a₂)),
      (fun j => physicalCorrection β a₀ a₂ j + (Finsupp.single 0 (-a₀) + Finsupp.single 1 (-a₂) : ℕ →₀ ℝ) j) = β := by
  obtain ⟨B, κ, R, hadm⟩ := hβ
  obtain ⟨a₀, a₂, η, -, -, -, hW, -⟩ := exists_convex_reference hp hb hadm
  refine ⟨a₀, a₂, ⟨_, _, hW⟩, ?_⟩
  funext j
  simp only [physicalCorrection, Finsupp.add_apply, Finsupp.single_apply]
  rcases j with _ | _ | j <;> simp

/-- Every convexifying reference: `β = S' + P` with `P = −a₀ − a₂ r²`. -/
theorem physicalCorrection_add_poly (β : ℕ → ℝ) (a₀ a₂ : ℝ) :
    (fun j => physicalCorrection β a₀ a₂ j + (Finsupp.single 0 (-a₀) + Finsupp.single 1 (-a₂) : ℕ →₀ ℝ) j) = β := by
  funext j
  simp only [physicalCorrection, Finsupp.add_apply, Finsupp.single_apply]
  rcases j with _ | _ | j <;> simp

/-- A law that is the Sobolev weak limit of FP-05's Fourier laws of `β` is a Fourier canonical limit (unconditional). -/
theorem canonical_of_fourierLaw_limit (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hEP : ∀ N, CP7FP05Probe.FourierEnergySummable β L hL N)
    (hPP : ∀ N, 0 < CP7FP05Probe.fourierPartition β L hL N (hEP N))
    (hFP : ∀ N, CP7FP05Probe.fourierPartition β L hL N (hEP N) < ⊤) (μ : Measure (SmoothPeriodic L))
    (hlim : ∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
      Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u)
          ∂(CP7FP05Probe.fourierLaw β L hL N (hEP N) (hPP N) (hFP N)))
        atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) :
    IsFourierCanonicalLimit β L hL μ := by
  have hE : ∀ N, FourierEnergySummable β L N := fun N => (energySummable_FP01_iff_FP05 β L hL N).2 (hEP N)
  have hpos : ∀ N, 0 < fourierPartition β L N (hE N) := fun N => by
    rw [fourierPartition_FP01_eq_FP05 β L hL N (hE N) (hEP N)]; exact hPP N
  have hfin : ∀ N, fourierPartition β L N (hE N) < ⊤ := fun N => by
    rw [fourierPartition_FP01_eq_FP05 β L hL N (hE N) (hEP N)]; exact hFP N
  refine ⟨hE, hpos, hfin, fun m _ G => ?_⟩
  simp_rw [integral_fourierSmooth_eq β L hL _ (hE _) (hpos _) (hfin _) (hEP _) (hPP _) (hFP _) m G]
  exact hlim m G

/-- CONDITIONAL on FP-05: the FP-05 law `μ_P` (for any convexifying reference) is a Fourier canonical limit of `β`. -/
theorem canonicalLimit_of_FP05 (hFP05 : FP05Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (a₀ a₂ : ℝ) (hσ : IsConvexReference p b (physicalCorrection β a₀ a₂)) (L : ℝ) (hL : 0 < L) :
    ∃ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ ∧ IsFourierCanonicalLimit β L hL μ := by
  have h := hFP05 p b hp hb (physicalCorrection β a₀ a₂) hσ L hL (Finsupp.single 0 (-a₀) + Finsupp.single 1 (-a₂))
  dsimp only at h
  rw [physicalCorrection_add_poly β a₀ a₂] at h
  obtain ⟨_, _, _, hEP, hPP, hFP, _, _, _, _, _, _, μS, μP, fS, fP, hr⟩ := h
  obtain ⟨-, hμP, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSob, -⟩ := hr
  exact ⟨μP, hμP, canonical_of_fourierLaw_limit β L hL hEP hPP hFP μP fun m H => (hSob m H).2.1⟩

end

end NlsGge.Signed.Periodic.CP7FP01Probe
