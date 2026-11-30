import NlsGge.InfiniteVolume.Hierarchy.DomainInverse

/-!
# `thm:HI-05`, deterministic part: path laws on `𝓗` are determined by their time-zero marginal (hard-chain, round 79)


concentrated on `𝓗` is determined by its time-zero marginal.  Proof: Lusin–Souslin (PB-10) for the Borel sets `A ∩ 𝓗`
and injectivity of `e₀` on `𝓗` (HI-12).  The canonical clauses (`(Φ_h)_# μ_β^∞ = μ_β^∞`, `Π = 𝒯_# μ_β^∞`) need the

-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace NlsGge.InfiniteVolume.Hierarchy

open NlsGge.InfiniteVolume

theorem measure_eq_map_evaluateZero_image (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (Λ : Measure CompatiblePath) (hΛ : Λ (canonicalPathClass c aH)ᶜ = 0) {A : Set CompatiblePath}
    (hA : MeasurableSet A) :
    MeasurableSet (evaluateZero '' (A ∩ canonicalPathClass c aH)) ∧
      Λ A = (Λ.map evaluateZero) (evaluateZero '' (A ∩ canonicalPathClass c aH)) := by
  have hinj := injOn_evaluateZero_canonicalPathClass c cminus cplus hcm hc aH haH
  have hB : MeasurableSet (A ∩ canonicalPathClass c aH) := hA.inter (measurableSet_canonicalPathClass c aH)
  obtain ⟨hS, -⟩ := (NlsGge.InfiniteVolume.Probability.borel_image_and_inverse_of_injOn).1
    CompatiblePath SmoothLocal (A ∩ canonicalPathClass c aH) hB evaluateZero continuous_evaluateZero
    (hinj.mono inter_subset_right)
  refine ⟨hS, ?_⟩
  rw [Measure.map_apply continuous_evaluateZero.measurable hS]
  have hpre : evaluateZero ⁻¹' (evaluateZero '' (A ∩ canonicalPathClass c aH)) ∩ canonicalPathClass c aH =
      A ∩ canonicalPathClass c aH := by
    ext f
    constructor
    · rintro ⟨⟨g, hg, hgf⟩, hf⟩
      have : g = f := hinj hg.2 hf hgf
      exact this ▸ hg
    · rintro ⟨hfA, hfH⟩
      exact ⟨⟨f, ⟨hfA, hfH⟩, rfl⟩, hfH⟩
  calc Λ A = Λ (A ∩ canonicalPathClass c aH) := (measure_inter_conull hΛ).symm
    _ = Λ (evaluateZero ⁻¹' (evaluateZero '' (A ∩ canonicalPathClass c aH)) ∩ canonicalPathClass c aH) := by
        rw [hpre]
    _ = Λ (evaluateZero ⁻¹' (evaluateZero '' (A ∩ canonicalPathClass c aH))) := measure_inter_conull hΛ

/-- **a law concentrated on `𝓗` is determined by its time-zero marginal** -/
theorem pathLaw_determined_by_zero_marginal (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (Λ₁ Λ₂ : Measure CompatiblePath) (h₁ : Λ₁ (canonicalPathClass c aH)ᶜ = 0)
    (h₂ : Λ₂ (canonicalPathClass c aH)ᶜ = 0) (he : Λ₁.map evaluateZero = Λ₂.map evaluateZero) :
    Λ₁ = Λ₂ := by
  ext A hA
  rw [(measure_eq_map_evaluateZero_image c cminus cplus hcm hc aH haH Λ₁ h₁ hA).2,
    (measure_eq_map_evaluateZero_image c cminus cplus hcm hc aH haH Λ₂ h₂ hA).2, he]

end NlsGge.InfiniteVolume.Hierarchy
