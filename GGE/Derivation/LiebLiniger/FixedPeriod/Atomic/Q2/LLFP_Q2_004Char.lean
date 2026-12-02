import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Sesq
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004TraceComm
import LiebLiniger.FixedPeriod.Quantum.IntrinsicPositiveHusimi

/-! LLFP-Q2-004, step 7b: the characteristic function of the Husimi measure of a positive
finite-trace operator on Fock(PH):

  ∫ e^{2 i Re <f,z>} η_{ρ,ε}(dz) = e^{-ε ‖f‖²/2} Tr(ρ B_ε(f)).

Absolute domination: the integrand is dominated through the column decomposition
`<v_z, ρ v_z> = Σ_a |<v_z, ρ^{1/2} b_a>|²` of its nonnegative coherent density. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators ENNReal
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004CharNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004CharInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004CharComplete {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    CompleteSpace (IntrinsicFiniteModeFock μ e) := inferInstance

/-- The trace `Tr(ρ A) = Σ_a <b_a, ρ A b_a>` over the occupation basis of Fock(PH). -/
def q2004Trace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (ρ A : IntrinsicFiniteModeFock μ e →L[ℂ] IntrinsicFiniteModeFock μ e) : ℂ :=
  ∑' a : AllModeOccupation d, inner ℂ (intrinsicAllOccupationBasis μ e he a)
    (ρ (A (intrinsicAllOccupationBasis μ e he a)))

section
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (b : HilbertBasis ι ℂ H)

theorem q2004_summable_of_adjoint (T : H →L[ℂ] H)
    (hT : Summable (fun k : ι => ‖(ContinuousLinearMap.adjoint T) (b k)‖ ^ 2)) :
    Summable (fun i : ι => ‖T (b i)‖ ^ 2) := by
  apply q2004_summable_of_energy_ne_top b T
  rw [NlsGge.Pilot.complex_ennreal_basis_energy_eq_adjoint_basis T b b,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hT]
  exact ENNReal.ofReal_ne_top

theorem q2004_summable_comp (R B : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hS : Summable (fun k : ι => ‖R (b k)‖ ^ 2)) :
    Summable (fun i : ι => ‖(R.comp B) (b i)‖ ^ 2) := by
  apply q2004_summable_of_adjoint b
  have hadj : ContinuousLinearMap.adjoint (R.comp B) =
      (ContinuousLinearMap.adjoint B).comp R := by
    rw [ContinuousLinearMap.adjoint_comp, hR.adjoint_eq]
  rw [hadj]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    (hS.mul_left (‖ContinuousLinearMap.adjoint B‖ ^ 2))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint B) (R (b k))

end

end LiebLiniger.FixedPeriod.Quantum
end
