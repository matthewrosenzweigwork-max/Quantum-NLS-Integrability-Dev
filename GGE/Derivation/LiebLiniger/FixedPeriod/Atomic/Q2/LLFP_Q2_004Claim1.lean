import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Generic

/-! LLFP-Q2-004, step 8b: claim 1.

For a positive bounded `ρ` on Fock(PH) with finite occupation trace and `f ∈ PH`,

  ∫ e^{2 i Re <f,z>} η_{ρ,ε}(dz) = e^{-ε ‖f‖²/2} Tr(ρ B_ε(f)),

with `η_{ρ,ε}` the Q2-003 Husimi measure `intrinsicPositiveHusimiMeasure` and `B_ε(f)` the
d-mode Weyl operator `q2004ModeWeyl` (the restriction to Fock(PH) of the accepted physical
`exponentialWeyl`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004C1NormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004C1InnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004C1Complete {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    CompleteSpace (IntrinsicFiniteModeFock μ e) := inferInstance

section Claim
variable {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε)
  (f : oneParticleModeSpace μ e)
  (ρ : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) (hρ : ρ.IsPositive)

include he hε hρ

/-- The Husimi characteristic integral, with the nonnegative density cast to `ℂ`. -/
theorem q2004_husimi_integral_eq :
    ∫ z : Fin d → ℂ, q2004Character μ e (f : Lp ℂ 2 μ) z ∂(intrinsicPositiveHusimiMeasure μ e ε ρ) =
      ∫ z : Fin d → ℂ, q2004Character μ e (f : Lp ℂ 2 μ) z *
        (((inner ℂ (intrinsicScaledCoherentVector μ e ε z)
          (ρ (intrinsicScaledCoherentVector μ e ε z))).re : ℝ) : ℂ) := by
  unfold intrinsicPositiveHusimiMeasure
  exact q2004_withDensity_char (volume : Measure (Fin d → ℂ))
    (intrinsicCoherentBornDensity μ e ε ρ)
    (fun z => intrinsicCoherentBornDensity_nonneg μ e ε ρ hρ z)
    (intrinsicCoherentBornDensity_aestronglyMeasurable μ e he ε hε ρ hρ)
    (fun z => q2004Character μ e (f : Lp ℂ 2 μ) z)

theorem q2004_characteristic_function
    (htr : intrinsicOccupationTraceENN μ e he ρ ≠ ⊤) :
    Summable (fun a : AllModeOccupation d => inner ℂ (intrinsicAllOccupationBasis μ e he a)
      (ρ (q2004ModeWeyl μ e ε f (intrinsicAllOccupationBasis μ e he a)))) ∧
    ∫ z : Fin d → ℂ, q2004Character μ e (f : Lp ℂ 2 μ) z ∂(intrinsicPositiveHusimiMeasure μ e ε ρ) =
      Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2) *
        q2004Trace μ e he ρ (q2004ModeWeyl μ e ε f) := by
  have hR := q2004_generic_sqrt_summable (intrinsicAllOccupationBasis μ e he) ρ hρ htr
  refine ⟨(q2004_generic_trace_symm (intrinsicAllOccupationBasis μ e he) ρ hρ hR
    (q2004ModeWeyl μ e ε f)).1, ?_⟩
  rw [q2004_husimi_integral_eq μ e he ε hε f ρ hρ]
  have hgen := q2004_generic_characteristic (Z := Fin d → ℂ) (volume : Measure (Fin d → ℂ))
    (intrinsicAllOccupationBasis μ e he)
    (c := fun z => intrinsicScaledCoherentVector μ e ε z)
    (g := fun z => q2004Character μ e (f : Lp ℂ 2 μ) z)
    (Bk := q2004ModeWeyl μ e ε f)
    (κ := Complex.exp (-(ε : ℂ) * (‖(f : Lp ℂ 2 μ)‖ : ℂ) ^ 2 / 2))
    (fun v => intrinsicCoherent_resolution μ e he ε hε v)
    (q2004_continuous_character μ e (f : Lp ℂ 2 μ)).aestronglyMeasurable
    (fun z => q2004_norm_character μ e (f : Lp ℂ 2 μ) z)
    (fun φ ψ => q2004_weak_identity μ e he ε hε f φ ψ) ρ hρ hR
  exact hgen

end Claim

end LiebLiniger.FixedPeriod.Quantum
end
