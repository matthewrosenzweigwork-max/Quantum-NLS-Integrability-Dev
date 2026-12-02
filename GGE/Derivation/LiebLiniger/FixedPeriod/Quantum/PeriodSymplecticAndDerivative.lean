import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingCLM
import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalDiscriminantAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Exact source symplectic scaling and continuous real derivative on the
actual physical period-L field, without a model or regularity assumption. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Quantum NlsGge.Pilot

/-- For the manuscript convention {u,bar u}=1/i, the physical real
symplectic form is 2 Im⟨h,k⟩, with the conjugate-linear first slot.
The SAME S_L scales it by exactly L. -/
theorem periodPhysicalRescaling_symplectic
    (L : ℝ) [Fact (0 < L)]
    (h k : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    2 * (inner ℂ (periodPhysicalRescalingCLM L h)
      (periodPhysicalRescalingCLM L k)).im =
        L * (2 * (inner ℂ h k).im) := by
  have hinner := congrArg Complex.im (periodPhysicalRescalingCLM_inner L h k)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at hinner
  linarith

/-- The real Fréchet derivative of the SAME raw discriminant varies
continuously in the actual physical period-L field. -/
theorem periodRawDiscriminant_continuous_real_fderiv
    (L : ℝ) [Fact (0 < L)] (z : ℂ) :
    Continuous (fun u : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
      fderiv ℝ (fun v : Lp ℂ 2 (volume : Measure (AddCircle L)) =>
        periodRawDiscriminant L v z) u) := by
  exact continuousOn_univ.mp
    ((periodRawDiscriminant_analytic_real L z).fderiv.continuousOn)
end LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
end
