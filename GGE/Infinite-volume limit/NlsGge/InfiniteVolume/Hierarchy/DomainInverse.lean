import NlsGge.InfiniteVolume.Hierarchy.Trajectory
import NlsGge.InfiniteVolume.Hierarchy.BorelClass
import NlsGge.InfiniteVolume.Probability.BorelInverse
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers

/-!
# `thm:HI-03`, deterministic part (hard-chain, round 75)


"has canonical probability one" (the mass-one clause needs the concrete canonical law and HI-02, both unavailable; the
split mirrors NS-03's `borel_domain_and_trajectory_inverse_noMass`).

Proof (source route): PB-10 (Lusin–Souslin, `borel_image_and_inverse_of_injOn`) for the continuous `e₀` (HI-11) on the
Borel class `𝓗` (HI-12), injective on `𝓗` (HI-12); `𝒯` (Trajectory.lean, rev2) agrees with the PB-10 inverse by
injectivity; translation invariance from the deterministic shift invariance `Θ_{0,y} 𝓗 = 𝓗` (HI-12) and
`e₀ Θ_{0,y} f = τ_y e₀ f`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

open NlsGge.InfiniteVolume

theorem evaluateZero_shift_space (y : ℝ) (f : CompatiblePath) :
    evaluateZero (shift 0 y f) = SmoothField.translate y (evaluateZero f) := by
  ext x
  show ((shift 0 y f).val 0).toFun (0, x) = (f.val 0).toFun (0, x + y)
  rw [shift_level_apply]
  have h0 : shTime 0 0 (0 : Fin 1 → ℝ) = 0 := by
    funext i; simp [shTime]
  rw [h0, levelZero_eq]

theorem translate_translate_neg (y : ℝ) (v : SmoothLocal) :
    SmoothField.translate y (SmoothField.translate (-y) v) = v := by
  ext x
  show v.toFun (x + y + -y) = v.toFun x
  rw [add_neg_cancel_right]

theorem translate_mem_canonicalDomain (c : ℕ → ℝ≥0) (aH : ℝ) (y : ℝ) {v : SmoothLocal}
    (hv : v ∈ canonicalDomain c aH) : SmoothField.translate y v ∈ canonicalDomain c aH := by
  obtain ⟨f, hf, rfl⟩ := hv
  exact ⟨shift 0 y f, shift_mem_canonicalPathClass c aH 0 y hf, evaluateZero_shift_space y f⟩

/-- **`thm:HI-03` without the canonical-probability-one clause** -/
theorem borel_domain_and_trajectory_inverse_noMass :
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
      (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH),
      MeasurableSet (canonicalDomain c aH) ∧
      Measurable evaluateZero ∧
      Set.BijOn evaluateZero (canonicalPathClass c aH) (canonicalDomain c aH) ∧
      Measurable (trajectory c cminus cplus hcm hc aH haH) ∧
      (∀ v : canonicalDomain c aH, trajectory c cminus cplus hcm hc aH haH v ∈ canonicalPathClass c aH ∧
        evaluateZero (trajectory c cminus cplus hcm hc aH haH v) = v.val) ∧
      (∀ (f : CompatiblePath) (hf : f ∈ canonicalPathClass c aH),
        trajectory c cminus cplus hcm hc aH haH ⟨evaluateZero f, f, hf, rfl⟩ = f) ∧
      (∀ y : ℝ, SmoothField.translate y '' canonicalDomain c aH = canonicalDomain c aH) := by
  intro c cminus cplus hcm hc aH haH
  have hB := measurableSet_canonicalPathClass c aH
  have hinj := injOn_evaluateZero_canonicalPathClass c cminus cplus hcm hc aH haH
  obtain ⟨hD, g, hg, hg1, hg2⟩ := (NlsGge.InfiniteVolume.Probability.borel_image_and_inverse_of_injOn).1
    CompatiblePath SmoothLocal (canonicalPathClass c aH) hB evaluateZero continuous_evaluateZero hinj
  have htraj : trajectory c cminus cplus hcm hc aH haH = fun v => (g v).val := by
    funext v
    apply hinj (trajectory_mem c cminus cplus hcm hc aH haH v) (g v).property
    rw [evaluateZero_trajectory, hg2 v]
  refine ⟨hD, continuous_evaluateZero.measurable, ⟨fun f hf => ⟨f, hf, rfl⟩, hinj, fun v hv => hv⟩, ?_,
    fun v => ⟨trajectory_mem c cminus cplus hcm hc aH haH v, evaluateZero_trajectory c cminus cplus hcm hc aH haH v⟩,
    fun f hf => trajectory_evaluateZero c cminus cplus hcm hc aH haH f hf, fun y => ?_⟩
  · rw [htraj]; exact measurable_subtype_coe.comp hg
  · ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact translate_mem_canonicalDomain c aH y hw
    · intro hv
      exact ⟨SmoothField.translate (-y) v, translate_mem_canonicalDomain c aH (-y) hv, translate_translate_neg y v⟩

end NlsGge.InfiniteVolume.Hierarchy
