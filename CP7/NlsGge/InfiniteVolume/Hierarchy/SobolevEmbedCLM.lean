import NlsGge.Atomic.LIB.LIB035
import NlsGge.ThirdConsultation.Sobolev.Round5
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompatCore

/-!
# Continuous-linear packaging of the Sobolev embeddings (hard-chain, round 85; gate A, G1)

`sequenceSobolevEmbedCLM m : h^m →L[ℝ] ℓ²` and `physicalSobolevEmbedCLM m : H^m →L[ℝ] L²`, with
`…CLM_apply` equal to the existing `sequenceSobolevEmbed m` / `physicalSobolevEmbed m` (which are bare functions).
Built from the existing CLMs `carrierIncl38` and `LIB035.h0ToLp` (the unweighted `h⁰ → ℓ²` coefficient isometry), the
linear isometry `physicalSobolevFourierEquiv38` and `reflectedFourierL2`.  New file; integrated files untouched.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.InfiniteVolume.Hierarchy.SobolevEmbedCLM

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.Sobolev38 NlsGge.Atomic.Common

/-- `h^m → ℓ²` as a continuous ℝ-linear map -/
def sequenceSobolevEmbedCLM (m : ℕ) : SobolevCarrier38 (m : ℝ) →L[ℝ] lp (fun _ : ℤ => ℂ) 2 :=
  NlsGge.Atomic.LIB035.h0ToLp.comp (carrierIncl38 (r := 0) (s := (m : ℝ)) (Nat.cast_nonneg m))

theorem sequenceSobolevEmbedCLM_apply (m : ℕ) (z : SobolevCarrier38 (m : ℝ)) :
    sequenceSobolevEmbedCLM m z = sequenceSobolevEmbed m z := by
  apply lp.ext
  rfl

/-- `H^m → L²` as a continuous ℝ-linear map -/
def physicalSobolevEmbedCLM (m : ℕ) : PhysicalSobolev38 (m : ℝ) →L[ℝ] PhysicalL2 :=
  ((reflectedFourierL2.symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp
    ((sequenceSobolevEmbedCLM m).comp
      (physicalSobolevFourierEquiv38 (m : ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem physicalSobolevEmbedCLM_apply (m : ℕ) (u : PhysicalSobolev38 (m : ℝ)) :
    physicalSobolevEmbedCLM m u = physicalSobolevEmbed m u := by
  show reflectedFourierL2.symm (sequenceSobolevEmbedCLM m (physicalSobolevFourierEquiv38 (m : ℝ) u)) = _
  rw [sequenceSobolevEmbedCLM_apply]
  rfl

theorem sequenceSobolevEmbed_injective (m : ℕ) : Function.Injective (sequenceSobolevEmbed m) := by
  intro z w h
  apply carrierCoe38_injective
  have h1 := congrArg (fun x : lp (fun _ : ℤ => ℂ) 2 => (x : ℤ → ℂ)) h
  simpa only [NlsGge.GKDefinitionDesign.sequenceSobolevEmbed_coe] using h1

end NlsGge.InfiniteVolume.Hierarchy.SobolevEmbedCLM
