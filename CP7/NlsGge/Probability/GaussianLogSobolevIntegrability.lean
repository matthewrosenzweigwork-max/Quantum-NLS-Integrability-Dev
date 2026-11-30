import NlsGge.Probability.CameronMartin

open MeasureTheory ProbabilityTheory
open scoped ContDiff

noncomputable section
namespace NlsGge.Probability

/-- Bounded C¹ functions and their derivatives restricted along a bounded
linear inclusion have the finite entropy/energy integrals used in PB-19. -/
theorem boundedC1_integrabilities {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure E) [IsFiniteMeasure μ] (i : H →L[ℝ] E)
    (f : E → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    (hd : ∃ D : ℝ, ∀ x, ‖fderiv ℝ f x‖ ≤ D) :
    Integrable (fun x => f x ^ 2) μ ∧
    Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) μ ∧
    Integrable (fun x => ‖(fderiv ℝ f x).comp i‖ ^ 2) μ := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨D, hD⟩ := hd
  have hsq (x : E) : |f x ^ 2| ≤ B ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    simpa only [sq_abs] using this
  have hi : Integrable (fun x => f x ^ 2) μ :=
    Integrable.of_bound (hf.continuous.pow 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hsq x)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(B ^ 2)) (b := B ^ 2)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hent : Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2)) μ :=
    Integrable.of_bound (Real.continuous_mul_log.comp (hf.continuous.pow 2)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => hM _ (abs_le.mp (hsq x)))
  have hdc : Continuous (fun x => (fderiv ℝ f x).comp i) :=
    (hf.continuous_fderiv one_ne_zero).clm_comp continuous_const
  refine ⟨hi, hent, Integrable.of_bound (hdc.norm.pow 2).aestronglyMeasurable
    ((D * ‖i‖) ^ 2) (Filter.Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))

/-- Bounded C¹ cylinders have all three finite integrals occurring in PB-19. -/
theorem gaussian_cylinder_integrabilities {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Measure E) [IsGaussian Γ]
    (d : ℕ) (A : E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ 1 g)
    (hb : ∃ B : ℝ, ∀ x : E, |g (A x)| ≤ B)
    (hd : ∃ D : ℝ, ∀ x : E, ‖fderiv ℝ (fun y => g (A y)) x‖ ≤ D) :
    Integrable (fun x => g (A x) ^ 2) Γ ∧
    Integrable (fun x => g (A x) ^ 2 * Real.log (g (A x) ^ 2)) Γ ∧
    Integrable (fun x =>
      ‖(fderiv ℝ (fun y => g (A y)) x).comp (cameronMartinInclusion Γ)‖ ^ 2) Γ :=
  boundedC1_integrabilities Γ (cameronMartinInclusion Γ) (fun x => g (A x))
    (hg.comp A.contDiff) hb hd

end NlsGge.Probability
