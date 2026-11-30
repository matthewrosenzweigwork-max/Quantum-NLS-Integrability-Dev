import NlsGge.ThirdConsultation.G6.SobolevBirkhoff
import NlsGge.ThirdConsultation.G6.Round5
import NlsGge.ThirdConsultation.KO.Basic

import NlsGge.Signed.Retained.BirkhoffClauses

/-!
`NlsGge.Signed.Periodic.actual_birkhoff_interface`.  Statement verbatim from the approved probe

approved by Terra r25); proof = assembly of the clause lemmas `BirkhoffClauses.clauseB0..B7` about the same
concrete `physicalBirkhoff`.  CP7 hard-chain, round 25. -/

set_option autoImplicit false

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.SpectralFoundations

namespace NlsGge.Signed.Periodic

theorem actual_birkhoff_interface :
    -- one map Φ : L² → ℓ², a bijection with inverse Φ⁻¹ (order m = 0)
    (Function.LeftInverse physicalInverseBirkhoff physicalBirkhoff ∧
      Function.RightInverse physicalInverseBirkhoff physicalBirkhoff) ∧
    -- for every m ≥ 0: the restriction H^m → h^m is a real-analytic bijection with real-analytic
    -- inverse, and both restrictions are restrictions of the same Φ, Φ⁻¹ (orders agree)
    (∀ m : ℕ,
      AnalyticOnNhd ℝ (birkhoffSobolev m) Set.univ ∧
      AnalyticOnNhd ℝ (inverseBirkhoffSobolev m) Set.univ ∧
      Function.LeftInverse (inverseBirkhoffSobolev m) (birkhoffSobolev m) ∧
      Function.RightInverse (inverseBirkhoffSobolev m) (birkhoffSobolev m) ∧
      (∀ u : PhysicalSobolev38 (m : ℝ),
        sequenceSobolevEmbed m (birkhoffSobolev m u) =
          physicalBirkhoff (physicalSobolevEmbed m u)) ∧
      (∀ z : SobolevCarrier38 (m : ℝ),
        physicalSobolevEmbed m (inverseBirkhoffSobolev m z) =
          physicalInverseBirkhoff (sequenceSobolevEmbed m z))) ∧
    -- canonical: the real derivative preserves the symplectic form ω(ξ, η) = Im ⟪ξ, η⟫
    -- (the same convention on L² and ℓ²; Fourier/Parseval maps one to the other)
    (∀ u ξ η : PhysicalL2,
      (inner ℂ (fderiv ℝ physicalBirkhoff u ξ) (fderiv ℝ physicalBirkhoff u η)).im =
        (inner ℂ ξ η).im) ∧
    -- d₀Φ is the reflected signed Fourier map: (d₀Φ ξ)_n = -ξ̂(-n)
    (∀ (ξ : PhysicalL2) (n : ℤ),
      fderiv ℝ physicalBirkhoff 0 ξ n = -physicalFourier (ξ : PhysicalCircle → ℂ) (-n)) ∧
    -- Q₂ ∘ Φ⁻¹ depends only on (|z_n|²)_n (on h¹, where Q₂ is defined)
    (∀ z z' : SobolevCarrier38 ((1 : ℕ) : ℝ),
      (∀ n : ℤ, ‖sequenceSobolevEmbed 1 z n‖ = ‖sequenceSobolevEmbed 1 z' n‖) →
        nlsHamiltonian (inverseBirkhoffSobolev 1 z) = nlsHamiltonian (inverseBirkhoffSobolev 1 z')) ∧
    -- the mass is ∑ |z_n|²
    (∀ u : PhysicalL2,
      HasSum (fun n : ℤ => ‖physicalBirkhoff u n‖ ^ 2) (‖u‖ ^ 2)) ∧
    -- action normalization I_n = |Φ(u)_n|² (DEF-SPECTRAL-CONVENTION; consumed by IN-SPECTRAL-TRACE)
    (∀ (u : PhysicalL2) (n : ℤ),
      ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n) ∧
    -- a finitely supported sequence has a smooth finite-gap inverse image
    (∀ z : lp (fun _ : ℤ => ℂ) 2, (Function.support (z : ℤ → ℂ)).Finite →
      KO.SmoothPhysical (physicalInverseBirkhoff z) ∧ finiteGap (physicalInverseBirkhoff z)) := by
  obtain ⟨hl, hr⟩ := NlsGge.Signed.Retained.BirkhoffClauses.clauseB0
  exact ⟨⟨hl, hr⟩, NlsGge.Signed.Retained.BirkhoffClauses.clauseB1,
    NlsGge.Signed.Retained.BirkhoffClauses.clauseB2,
    NlsGge.Signed.Retained.BirkhoffClauses.clauseB3,
    NlsGge.Signed.Retained.BirkhoffClauses.clauseB4,
    NlsGge.Signed.Retained.BirkhoffClauses.clauseB5,
    NlsGge.Signed.Retained.BirkhoffClauses.clauseB6,
    NlsGge.Signed.Retained.BirkhoffClauses.clauseB7⟩

end NlsGge.Signed.Periodic
