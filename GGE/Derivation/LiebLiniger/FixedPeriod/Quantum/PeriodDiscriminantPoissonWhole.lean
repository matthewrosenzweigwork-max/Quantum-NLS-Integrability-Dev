import LiebLiniger.FixedPeriod.Quantum.PeriodSymplecticAndDerivative
import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalPoissonPullback
import LiebLiniger.FixedPeriod.Quantum.PeriodDiscriminantPoisson

/-! Whole source F0-021: the SAME actual physical S_L, its canonical
symplectic scaling and physical bracket pullback, and the period-L actual
discriminant Poisson/real-analytic consequences. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot

/-- Exact same-period source contract, including the generic bracket factor,
the actual Δ bracket and continuous real derivatives. -/
theorem periodDiscriminant_poisson_transport_whole
    (L : ℝ) [Fact (0 < L)] :
    (∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)),
      periodPhysicalRescalingCLM L u = periodRescaledPhysicalPotential L u) ∧
    (∀ h k : Lp ℂ 2 (volume : Measure (AddCircle L)),
      2 * (inner ℂ (periodPhysicalRescalingCLM L h)
        (periodPhysicalRescalingCLM L k)).im = L * (2 * (inner ℂ h k).im)) ∧
    (∀ (f g : PhysicalL2 → ℂ) (u : Lp ℂ 2 (volume : Measure (AddCircle L))),
      DifferentiableAt ℝ f (periodPhysicalRescalingCLM L u) →
      DifferentiableAt ℝ g (periodPhysicalRescalingCLM L u) →
      q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (fun v => f (periodPhysicalRescalingCLM L v))
        (fun v => g (periodPhysicalRescalingCLM L v)) u =
        (L : ℂ) * q4001CanonicalRealPoisson spatialMeasure f g
          (periodPhysicalRescalingCLM L u)) ∧
    (∀ (u : Lp ℂ 2 (volume : Measure (AddCircle L))) (z w : ℂ),
      q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (fun v => periodRawDiscriminant L v z)
        (fun v => periodRawDiscriminant L v w) u = 0) ∧
    (∀ z : ℂ,
      AnalyticOnNhd ℝ (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        periodRawDiscriminant L u z) Set.univ ∧
      Continuous (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        fderiv ℝ (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
          periodRawDiscriminant L v z) u)) := by
  refine ⟨periodPhysicalRescalingCLM_apply L, periodPhysicalRescaling_symplectic L, ?_,
    periodRawDiscriminant_physicalPoisson_eq_zero L, ?_⟩
  · intro f g u hf hg
    exact periodPhysicalRescaling_poisson_pullback L f g u hf hg
  · intro z
    exact ⟨periodRawDiscriminant_analytic_real L z,
      periodRawDiscriminant_continuous_real_fderiv L z⟩
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
