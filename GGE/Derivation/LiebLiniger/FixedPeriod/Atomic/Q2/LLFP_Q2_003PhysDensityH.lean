import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_003PhysDensity

/-! LLFP-Q2-003: transport of the normalized coherent density along a unitary
identification of an arbitrary Hilbert space with the intrinsic Fock space.
Each statement is an isolated leaf; no partial-trace or marginal premise. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

theorem llfpQ2003_vec_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (U : H ≃ₗᵢ[ℂ] IntrinsicFiniteModeFock μ e) (epsilon : ℝ) (v : (Fin d → ℂ) → H)
    (hv : ∀ z, v z = U.symm (llfpQ2003NormalizedCoherent μ e epsilon z)) (z : Fin d → ℂ) :
    ‖v z‖ = 1 := by
  rw [hv z]
  exact (U.symm.norm_map _).trans (llfpQ2003_normalizedCoherent_norm μ e epsilon z)

theorem llfpQ2003_scaled_eq_smul_U
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (U : H ≃ₗᵢ[ℂ] IntrinsicFiniteModeFock μ e) (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (v : (Fin d → ℂ) → H)
    (hv : ∀ z, v z = U.symm (llfpQ2003NormalizedCoherent μ e epsilon z)) (z : Fin d → ℂ) :
    intrinsicScaledCoherentVector μ e epsilon z =
      ((Real.sqrt ((Real.pi * epsilon)⁻¹) ^ d : ℝ) : ℂ) • U (v z) := by
  have h := llfpQ2003_scaledCoherent_eq μ e he epsilon hepsilon z
  have hU : U (v z) = llfpQ2003NormalizedCoherent μ e epsilon z :=
    (congrArg U (hv z)).trans (U.apply_symm_apply _)
  exact h.trans (congrArg (fun t => ((Real.sqrt ((Real.pi * epsilon)⁻¹) ^ d : ℝ) : ℂ) • t) hU.symm)

theorem llfpQ2003_husimi_measure_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (U : H ≃ₗᵢ[ℂ] IntrinsicFiniteModeFock μ e) (rho : H →L[ℂ] H)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (v : (Fin d → ℂ) → H)
    (hv : ∀ z, v z = U.symm (llfpQ2003NormalizedCoherent μ e epsilon z)) :
    intrinsicPositiveHusimiMeasure μ e epsilon (q2003UnitaryConjugate U rho) =
      (volume : Measure (Fin d → ℂ)).withDensity
        (fun z => ENNReal.ofReal (((Real.pi * epsilon)⁻¹) ^ d *
          (inner ℂ (v z) (rho (v z))).re)) := by
  unfold intrinsicPositiveHusimiMeasure
  congr 1
  funext z
  have hb := llfpQ2003_coherentBorn_eq μ e he epsilon hepsilon (q2003UnitaryConjugate U rho) z
  have hU : U (v z) = llfpQ2003NormalizedCoherent μ e epsilon z :=
    (congrArg U (hv z)).trans (U.apply_symm_apply _)
  have hq := q2003UnitaryConjugate_born U rho (v z)
  have hq' : inner ℂ (llfpQ2003NormalizedCoherent μ e epsilon z)
      (q2003UnitaryConjugate U rho (llfpQ2003NormalizedCoherent μ e epsilon z)) =
      inner ℂ (v z) (rho (v z)) := by
    have := hq
    rw [hU] at this
    exact this
  exact congrArg ENNReal.ofReal
    (hb.trans (congrArg (fun t : ℂ => ((Real.pi * epsilon)⁻¹) ^ d * t.re) hq'))

end LiebLiniger.FixedPeriod.Quantum
end
