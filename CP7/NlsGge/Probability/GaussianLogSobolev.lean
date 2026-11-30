import NlsGge.Probability.GaussianLogSobolevCutoff
import NlsGge.Probability.GaussianLogSobolevIntegrability
import NlsGge.Probability.FourierCameronMartin

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace NlsGge.Probability

/-- PB-19: bounded C¹ Gaussian cylinders with their actual CM dual derivative. -/
theorem gaussian_log_sobolev {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Measure E) [IsGaussian Γ]
    (d : ℕ) (A : E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ 1 g)
    (hb : ∃ B : ℝ, ∀ x : E, |g (A x)| ≤ B)
    (hd : ∃ D : ℝ, ∀ x : E, ‖fderiv ℝ (fun y => g (A y)) x‖ ≤ D) :
    Integrable (fun x => g (A x) ^ 2) Γ ∧
    Integrable (fun x => g (A x) ^ 2 * Real.log (g (A x) ^ 2)) Γ ∧
    Integrable (fun x =>
      ‖(fderiv ℝ (fun y => g (A y)) x).comp (cameronMartinInclusion Γ)‖ ^ 2) Γ ∧
    (∫ x, g (A x) ^ 2 * Real.log (g (A x) ^ 2) ∂Γ) -
      (∫ x, g (A x) ^ 2 ∂Γ) * Real.log (∫ x, g (A x) ^ 2 ∂Γ) ≤
        2 * ∫ x,
          ‖(fderiv ℝ (fun y => g (A y)) x).comp (cameronMartinInclusion Γ)‖ ^ 2 ∂Γ := by
  obtain ⟨hi, hent, henergy⟩ := gaussian_cylinder_integrabilities Γ d A g hg hb hd
  refine ⟨hi, hent, henergy, ?_⟩
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let A' := e.toContinuousLinearMap.comp A
  let G : (Fin d → ℝ) → ℝ := fun z => g (e.symm z)
  have hG : ContDiff ℝ 1 G := hg.comp e.symm.contDiff
  have heq : (fun x => G (A' x)) = fun x => g (A x) := by
    funext x
    exact congrArg g (e.symm_apply_apply (A x))
  have hpoint (x : E) : G (A' x) = g (A x) := congrFun heq x
  have hb' : ∃ B : ℝ, ∀ x, |G (A' x)| ≤ B := by simpa only [hpoint] using hb
  have hd' : ∃ D : ℝ, ∀ x, ‖fderiv ℝ (fun y => G (A' y)) x‖ ≤ D := by
    simpa only [heq] using hd
  have h := gaussian_log_sobolev_bounded_observation Γ A' hG hb' hd'
  simpa only [SharpLSI.entR, heq, hpoint] using h

end NlsGge.Probability

