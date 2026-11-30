import NlsGge.Signed.PhysicalPeriodSpectral
import NlsGge.Signed.PhysicalPeriodNormalizers

/-! Exact physical-period transport. Statement copied verbatim from the
independently approved probe (SHA256 155648f43b94006012db70866732aa58deab7f4c78c2314759144bdc88d15798).
Proof compilation and independent source/dependency acceptance are separate gates. -/
set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
noncomputable section
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe

theorem physical_period_transport :
    ∀ (L : ℝ) (hL : 0 < L),
      (∀ u : SmoothPeriodic L,
        (∀ j : ℕ, periodCharge j 1 (periodUnitize L u).val.toFun =
          L ^ (2 * j + 1) * periodCharge j L u.val.toFun) ∧
        (∀ n : ℤ, smoothFourierCoefficients 1 (periodUnitize L u) n =
          (Real.sqrt L : ℂ) * smoothFourierCoefficients L u n) ∧
        (∀ n : ℤ, physicalPhi L u n =
          (Real.sqrt L : ℂ)⁻¹ * physicalBirkhoff (unitL2 L u) n) ∧
        HasSum (physicalAction L u) (periodCharge 0 L u.val.toFun) ∧
        (∀ ζ : ℂ, (∀ i j : Fin 2,
          Summable (fun k : ℕ => actualComplexZsDysonTerm u.val.toFun ζ k L i j)) ∧
          physicalHalfTrace L u ζ =
            actualPhysicalUnitHalfTrace32 (unitL2 L u) ((L : ℂ) * ζ)) ∧
        (∀ lam : ℝ, actualGapHeightE02_38 (unitL2 L u) (L * lam) =
          L * physicalHeight L u lam) ∧
        (∀ n : ℤ,
          IntervalIntegrable (physicalHeight L u) volume (gapLower L u n) (gapUpper L u n) ∧
          physicalAction L u n = (2 * L / Real.pi) *
            ∫ lam in (gapLower L u n)..(gapUpper L u n), physicalHeight L u lam) ∧
        (∀ j : ℕ, Integrable (fun lam : ℝ => (2 * lam) ^ (2 * j) * physicalHeight L u lam) ∧
          periodCharge j L u.val.toFun = (2 * L / Real.pi) *
            ∫ lam : ℝ, (2 * lam) ^ (2 * j) * physicalHeight L u lam)) ∧
      (∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ),
        IsConvexReferenceWith p b σ B η →
        (∀ r : ℝ, evenSeries (scaledCoefficients L σ) r = L⁻¹ * evenSeries σ (r / L)) ∧
        IsConvexReferenceWith p (b / L) (scaledCoefficients L σ) (B / L) (η / L) ∧
        (∀ n : ℤ, L * evenSeries (scaledCoefficients L σ) (physicalFrequency 1 n) =
          evenSeries σ (physicalFrequency L n))) ∧
      (∀ N : ℕ,
        (volume : Measure (Plane N)).map (fun z => (Real.sqrt L) • z) =
          (ENNReal.ofReal (L ^ (2 * N + 1)))⁻¹ • volume ∧
        (volume : Measure (Fin (2 * N + 1) → ℝ)).map (fun I => L • I) =
          (ENNReal.ofReal (L ^ (2 * N + 1)))⁻¹ • volume) ∧
      (∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
        (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
        (P : ℕ →₀ ℝ) (N : ℕ),
        let β : ℕ → ℝ := fun j => σ j + P j
        ∃ hE : EnergySummable β L N,
        ∃ hE₁ : EnergySummable (scaledCoefficients L β) 1 N,
          0 < rawCanonical β L N hE ∧ rawCanonical β L N hE < ⊤ ∧
          0 < rawCanonical (scaledCoefficients L β) 1 N hE₁ ∧
          rawCanonical (scaledCoefficients L β) 1 N hE₁ < ⊤ ∧
          0 < rawFree (evenSeries σ) L N ∧ rawFree (evenSeries σ) L N < ⊤ ∧
          0 < rawFree (evenSeries (scaledCoefficients L σ)) 1 N ∧
          rawFree (evenSeries (scaledCoefficients L σ)) 1 N < ⊤ ∧
          rawCanonical (scaledCoefficients L β) 1 N hE₁ =
            ENNReal.ofReal (L ^ (2 * N + 1)) * rawCanonical β L N hE ∧
          rawFree (evenSeries (scaledCoefficients L σ)) 1 N =
            ENNReal.ofReal (L ^ (2 * N + 1)) * rawFree (evenSeries σ) L N ∧
          rawFree (evenSeries σ) L N =
            ENNReal.ofReal (∏ i : Fin (2 * N + 1),
              Real.pi / evenSeries σ (physicalFrequency L (mode N i))) ∧
          0 < (rawCanonical β L N hE).toReal / (rawFree (evenSeries σ) L N).toReal ∧
          (rawCanonical (scaledCoefficients L β) 1 N hE₁).toReal /
              (rawFree (evenSeries (scaledCoefficients L σ)) 1 N).toReal =
            (rawCanonical β L N hE).toReal / (rawFree (evenSeries σ) L N).toReal) := by
  intro L hL
  refine ⟨?_, convexReference_physical_period L hL, ?_, physical_period_normalizers L hL⟩
  · intro u
    exact ⟨periodCharge_periodUnitize L hL u,
      smoothFourierCoefficients_periodUnitize L hL u, fun n => rfl,
      physical_mass_hasSum L hL u,
      fun z => ⟨physical_dyson_summable L hL u z, physicalHalfTrace_period_scaling L hL u z⟩,
      physicalHeight_period_scaling L hL u, physical_gap_action L hL u,
      physical_spectral_moment L hL u⟩
  · intro N
    exact ⟨physical_plane_volume L hL N, physical_action_volume L hL N⟩

end NlsGge.Signed.Periodic
