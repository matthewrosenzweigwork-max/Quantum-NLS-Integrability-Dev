import NlsGge.ThirdConsultation.PDE.OneSmoothing
import NlsGge.ThirdConsultation.PDE.ForwardSmoothingHeads
import NlsGge.ThirdConsultation.PDE.BirkhoffRealization
import NlsGge.ThirdConsultation.KST.KST066Host
import NlsGge.Atomic.KSN.KSN019
import NlsGge.Atomic.KSN.KSN021
import NlsGge.Atomic.KSN.KSN022Asm
import NlsGge.Atomic.G6.G6025SupCore

/-!


For every integer `m ≥ 1`, `Φ - 𝓕 : H^m → h^{m+1}` and `Φ⁻¹ - 𝓕⁻¹ : h^m → H^{m+1}` are real analytic and
bounded on bounded real sets, for the concrete Birkhoff map `Φ = physicalBirkhoff` of IN-BIRKHOFF.
Realized from the checked KSN-019 (forward) and KSN-021 (inverse) smoothing theorems; no new hypothesis.
-/

set_option autoImplicit false

open Set
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.Atomic.Common NlsGge.GKDefinitionDesign
open NlsGge.ThirdConsultation NlsGge.ThirdConsultation.KSN NlsGge.ThirdConsultation.G6024S

namespace NlsGge.Signed.Periodic

/-- Coordinates of `Φ - 𝓕` on `H^m` in terms of the forward smoothing `complexSmoothing`. -/
theorem forward_smoothing_coord (m : ℕ) (hm : 1 ≤ m) (u : PhysicalSobolev38 (m : ℝ)) (n : ℤ) :
    physicalBirkhoff (physicalSobolevEmbed m u) n - reflectedFourierL2 (physicalSobolevEmbed m u) n =
      fromSeqEq (m + 1) (complexSmoothing m (toPair m (physicalSobolevFourierEquiv38 (m : ℝ) u))) n := by
  set z : SobolevCarrier38 (m : ℝ) := physicalSobolevFourierEquiv38 (m : ℝ) u with hzdef
  have hSR := NlsGge.ThirdConsultation.KSN.KSN001Aux.scalarBirkhoff_realSlice
  have hcoord := birkhoff_coord m u hSR n
  have hF : reflectedFourierL2 (physicalSobolevEmbed m u) n = carrierCoe38 (m : ℝ) z n :=
    physicalSobolevEmbed_fourier m u n
  rw [hF]
  have hcoord' : (physicalBirkhoff (physicalSobolevEmbed m u) : ℤ → ℂ) n = _ := hcoord
  rw [show (physicalBirkhoff (physicalSobolevEmbed m u)) n =
      (physicalBirkhoff (physicalSobolevEmbed m u) : ℤ → ℂ) n from rfl, hcoord', add_sub_cancel_left]
  have hdom : toPair m z ∈ complexDomain (m : ℝ) (Nat.cast_nonneg m) := by
    have := toPair_mem_complexDomain m u
    rwa [← hzdef] at this
  have hmem := ((NlsGge.GKDefinitionDesign.KSN019_main m hm).2.1 _ hdom).1
  have hcs : complexSmoothing m (toPair m z) =
      ⟨storedSequence ((m : ℝ) + 1) (smoothingCoefficient m (toPair m z)), hmem⟩ := by
    unfold complexSmoothing sequenceLift
    rw [dif_pos hmem]
  have hw : ((scaleWeight ((m + 1 : ℕ) : ℝ) n : ℝ) : ℂ) ≠ 0 := by
    have : 0 < scaleWeight ((m + 1 : ℕ) : ℝ) n := by
      rw [sw_eq]; exact pow_pos (lt_of_lt_of_le one_pos (bracket_one_le _)) _
    exact_mod_cast this.ne'
  rw [hcs]
  show _ = storedSequence ((m : ℝ) + 1) (smoothingCoefficient m (toPair m z)) (true, n) / _
  unfold storedSequence
  rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
  field_simp
  rfl

/-- Forward direction at the exponent `((m+1 : ℕ) : ℝ)`. -/
theorem forward_smoothing_nat (m : ℕ) (hm : 1 ≤ m) :
    ∃ Δ : PhysicalSobolev38 (m : ℝ) → SobolevCarrier38 ((m + 1 : ℕ) : ℝ),
      (∀ (u : PhysicalSobolev38 (m : ℝ)) (n : ℤ),
        carrierCoe38 ((m + 1 : ℕ) : ℝ) (Δ u) n =
          physicalBirkhoff (physicalSobolevEmbed m u) n -
            reflectedFourierL2 (physicalSobolevEmbed m u) n) ∧
      AnalyticOnNhd ℝ Δ Set.univ ∧
      (∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PhysicalSobolev38 (m : ℝ), ‖u‖ ≤ B → ‖Δ u‖ ≤ C) := by
  have hK := NlsGge.GKDefinitionDesign.KSN019_main m hm
  let Δ : PhysicalSobolev38 (m : ℝ) → SobolevCarrier38 ((m + 1 : ℕ) : ℝ) := fun u =>
    fromPairEq (m + 1) (complexSmoothing m (toPair m (physicalSobolevFourierEquiv38 (m : ℝ) u)))
  refine ⟨Δ, ?_, ?_, ?_⟩
  · intro u n
    rw [forward_smoothing_coord m hm u n]
    rfl
  · intro u _
    set z := physicalSobolevFourierEquiv38 (m : ℝ) u with hzdef
    have hdom : toPair m z ∈ complexDomain (m : ℝ) (Nat.cast_nonneg m) := by
      have := toPair_mem_complexDomain m u
      rwa [← hzdef] at this
    have hC : AnalyticAt ℝ (complexSmoothing m) (toPair m z) := (hK.1 _ hdom).restrictScalars
    have hL : AnalyticAt ℝ (fun u => toPair m (physicalSobolevFourierEquiv38 (m : ℝ) u)) u :=
      (((toPair m).comp (physicalSobolevFourierEquiv38 (m : ℝ)).toLinearIsometry.toContinuousLinearMap)
        ).analyticAt u
    have hCL : AnalyticAt ℝ
        (fun u => complexSmoothing m (toPair m (physicalSobolevFourierEquiv38 (m : ℝ) u))) u :=
      AnalyticAt.comp (g := complexSmoothing m)
        (f := fun u => toPair m (physicalSobolevFourierEquiv38 (m : ℝ) u)) hC hL
    exact AnalyticAt.comp (g := fun y => fromPairEq (m + 1) y)
      (f := fun u => complexSmoothing m (toPair m (physicalSobolevFourierEquiv38 (m : ℝ) u)))
      ((fromPairEq (m + 1)).analyticAt _) hCL
  · intro B hB
    obtain ⟨C0, hC0, hbd⟩ := hK.2.2.2 (‖toPair m‖ * B) (by positivity)
    refine ⟨‖fromPairEq (m + 1)‖ * C0, by positivity, fun u hu => ?_⟩
    have h1 : ‖toPair m (physicalSobolevFourierEquiv38 (m : ℝ) u)‖ ≤ ‖toPair m‖ * B := by
      calc _ ≤ ‖toPair m‖ * ‖physicalSobolevFourierEquiv38 (m : ℝ) u‖ := (toPair m).le_opNorm _
        _ = ‖toPair m‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map]
        _ ≤ ‖toPair m‖ * B := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
    have h2 := hbd _ (NlsGge.ThirdConsultation.KSN022S.toPair_isReal m _) h1
    calc ‖Δ u‖ ≤ ‖fromPairEq (m + 1)‖ *
          ‖complexSmoothing m (toPair m (physicalSobolevFourierEquiv38 (m : ℝ) u))‖ :=
          (fromPairEq (m + 1)).le_opNorm _
      _ ≤ ‖fromPairEq (m + 1)‖ * C0 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- **IN-SOBOLEV-SMOOTHING** (`thm:IN-SOBOLEV-SMOOTHING`). -/
theorem actual_birkhoff_smoothing (m : ℕ) (hm : 1 ≤ m) :
    (∃ Δ : PhysicalSobolev38 (m : ℝ) → SobolevCarrier38 ((m : ℝ) + 1),
      (∀ (u : PhysicalSobolev38 (m : ℝ)) (n : ℤ),
        carrierCoe38 ((m : ℝ) + 1) (Δ u) n =
          physicalBirkhoff (physicalSobolevEmbed m u) n -
            reflectedFourierL2 (physicalSobolevEmbed m u) n) ∧
      AnalyticOnNhd ℝ Δ Set.univ ∧
      (∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PhysicalSobolev38 (m : ℝ), ‖u‖ ≤ B → ‖Δ u‖ ≤ C)) ∧
    (∃ Γ : SobolevCarrier38 (m : ℝ) → PhysicalSobolev38 ((m : ℝ) + 1),
      (∀ z : SobolevCarrier38 (m : ℝ),
        physicalSobolevEmbedRealExponent ((m : ℝ) + 1) (by positivity) (Γ z) =
          physicalInverseBirkhoff (sequenceSobolevEmbed m z) -
            reflectedFourierL2.symm (sequenceSobolevEmbed m z)) ∧
      AnalyticOnNhd ℝ Γ Set.univ ∧
      (∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : SobolevCarrier38 (m : ℝ), ‖z‖ ≤ B → ‖Γ z‖ ≤ C)) := by
  refine ⟨?_, ?_⟩
  · have key : ∀ s : ℝ, s = ((m + 1 : ℕ) : ℝ) →
        ∃ Δ : PhysicalSobolev38 (m : ℝ) → SobolevCarrier38 s,
          (∀ (u : PhysicalSobolev38 (m : ℝ)) (n : ℤ),
            carrierCoe38 s (Δ u) n =
              physicalBirkhoff (physicalSobolevEmbed m u) n -
                reflectedFourierL2 (physicalSobolevEmbed m u) n) ∧
          AnalyticOnNhd ℝ Δ Set.univ ∧
          (∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧
            ∀ u : PhysicalSobolev38 (m : ℝ), ‖u‖ ≤ B → ‖Δ u‖ ≤ C) := by
      rintro s rfl
      exact forward_smoothing_nat m hm
    exact key _ (by push_cast; ring)
  · obtain ⟨hA, hE, hBd⟩ := NlsGge.GKDefinitionDesign.KSN021_main m hm
    refine ⟨NlsGge.GKDefinitionDesign.inverseSmoothing m, fun z => (hE z).2, hA, hBd⟩

end NlsGge.Signed.Periodic
