import NlsGge.InfiniteVolume.Hierarchy.Domain
import NlsGge.InfiniteVolume.Hierarchy.BorelClassInjective

/-!



image."  Accordingly `trajectory` is defined only on the domain subtype `𝒟_H`, under the standing hypotheses that HI-12's
injectivity needs, as the inverse of the bijection `𝓗 ≃ e₀(𝓗)` furnished by the PROVED injectivity
`injOn_evaluateZero_canonicalPathClass` (`Equiv.Set.imageOfInjOn`).  There is no off-domain branch.
-/

set_option autoImplicit false
noncomputable section
open scoped NNReal

namespace NlsGge.InfiniteVolume.Hierarchy

/-- `𝒯 : 𝒟_H → 𝒞`, the inverse of `e₀` on the image of `𝓗` -/
def trajectory (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH)
    (v : canonicalDomain c aH) : CompatiblePath :=
  ((Equiv.Set.imageOfInjOn evaluateZero (canonicalPathClass c aH)
    (injOn_evaluateZero_canonicalPathClass c cminus cplus hcm hc aH haH)).symm v).val

theorem trajectory_mem (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) (v : canonicalDomain c aH) :
    trajectory c cminus cplus hcm hc aH haH v ∈ canonicalPathClass c aH :=
  ((Equiv.Set.imageOfInjOn evaluateZero (canonicalPathClass c aH)
    (injOn_evaluateZero_canonicalPathClass c cminus cplus hcm hc aH haH)).symm v).property

theorem evaluateZero_trajectory (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) (v : canonicalDomain c aH) :
    evaluateZero (trajectory c cminus cplus hcm hc aH haH v) = v.val := by
  have h := (Equiv.Set.imageOfInjOn evaluateZero (canonicalPathClass c aH)
    (injOn_evaluateZero_canonicalPathClass c cminus cplus hcm hc aH haH)).apply_symm_apply v
  exact congrArg Subtype.val h

theorem trajectory_evaluateZero (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus)
    (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) (aH : ℝ) (haH : 2 < aH) (f : CompatiblePath)
    (hf : f ∈ canonicalPathClass c aH) :
    trajectory c cminus cplus hcm hc aH haH ⟨evaluateZero f, f, hf, rfl⟩ = f := by
  have h := (Equiv.Set.imageOfInjOn evaluateZero (canonicalPathClass c aH)
    (injOn_evaluateZero_canonicalPathClass c cminus cplus hcm hc aH haH)).symm_apply_apply ⟨f, hf⟩
  exact congrArg Subtype.val h

end NlsGge.InfiniteVolume.Hierarchy
