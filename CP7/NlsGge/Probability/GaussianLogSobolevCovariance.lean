import NlsGge.Probability.NoncenteredCameronMartin
import Mathlib.Analysis.InnerProductSpace.GramMatrix

open MeasureTheory ProbabilityTheory

noncomputable section
namespace NlsGge.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] (Γ : Measure E) [IsGaussian Γ]

/-- The continuous dual of the same CM inclusion is the Riesz functional of
its centered first-chaos score, including for a nonzero Gaussian mean. -/
theorem cameronMartinInclusion_comp_eq_toDual (L : E →L[ℝ] ℝ) :
    L.comp (cameronMartinInclusion Γ) =
      InnerProductSpace.toDualMap ℝ (CameronMartinSpace Γ) (gaussianDualInFirstChaos Γ L) := by
  ext h
  exact cameronMartinInclusion_dual_noncentered Γ h L

/-- Covariance energy is the squared intrinsic CM dual norm. -/
theorem cameronMartinInclusion_comp_norm_sq (L : E →L[ℝ] ℝ) :
    ‖L.comp (cameronMartinInclusion Γ)‖ ^ 2 =
      ∫ x, (L x - ∫ y, L y ∂Γ) ^ 2 ∂Γ := by
  rw [cameronMartinInclusion_comp_eq_toDual, LinearIsometry.norm_map]
  exact gaussianCovarianceVector_normSq_noncentered Γ L

/-- The finite covariance block is a Gram matrix even for a degenerate Gaussian. -/
theorem gaussianDual_covariance_posSemidef {n : ℕ} (L : Fin n → E →L[ℝ] ℝ) :
    (Matrix.of fun i j => inner ℝ (gaussianDualToL2 Γ (L i))
      (gaussianDualToL2 Γ (L j))).PosSemidef :=
  Matrix.posSemidef_gram ℝ (fun i => gaussianDualToL2 Γ (L i))

end NlsGge.Probability
