import NlsGge.InfiniteVolume.PositiveEnergy.GaussianCovarianceDiagonalization
import NlsGge.InfiniteVolume.PositiveEnergy.GaussianFiniteIdentification

/-! The actual complex covariance operator, constructed by integrating rank-one
operators. Integrability is established before the operator identities are used.
This implements the covariance diagonalization step of proof:MO-17. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ComplexConjugate
noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] in
/-- Rank-one integrability follows from the actual second moment. -/
theorem integrable_covariance_rankOne (μ : Measure H)
    (hμ : Integrable (fun x : H => ‖x‖ ^ 2) μ) :
    Integrable (fun x : H => rankOne ℂ x x) μ := by
  apply hμ.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hc : Continuous (fun x : H => rankOne ℂ x x) := by
      simp only [rankOne_def]
      exact ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp
        (innerSL ℂ).continuous).clm_apply continuous_id
    exact hc.stronglyMeasurable.aestronglyMeasurable
  · simp only [norm_rankOne, pow_two, le_refl]

/-- The genuine covariance, without assuming diagonal coordinates. -/
def complexCovarianceOperator (μ : Measure H) : H →L[ℂ] H :=
  ∫ x : H, rankOne ℂ x x ∂μ

/-- The covariance is evaluated only after its Bochner integrability is known. -/
theorem complexCovarianceOperator_apply (μ : Measure H)
    (hμ : Integrable (fun x : H => ‖x‖ ^ 2) μ) (y : H) :
    complexCovarianceOperator μ y = ∫ x : H, inner ℂ x y • x ∂μ := by
  rw [complexCovarianceOperator, ContinuousLinearMap.integral_apply
    (integrable_covariance_rankOne μ hμ)]
  rfl

/-- Every matrix coefficient of the operator is the corresponding actual
complex covariance, in any pair of deterministic directions. -/
theorem inner_complexCovarianceOperator (μ : Measure H)
    (hμ : Integrable (fun x : H => ‖x‖ ^ 2) μ) (y z : H) :
    inner ℂ y (complexCovarianceOperator μ z) =
      ∫ x : H, inner ℂ y x * star (inner ℂ z x) ∂μ := by
  rw [complexCovarianceOperator_apply μ hμ]
  have hi : Integrable (fun x : H => inner ℂ x z • x) μ := by
    exact (ContinuousLinearMap.apply ℂ H z).integrable_comp (integrable_covariance_rankOne μ hμ)
  rw [← integral_inner hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [inner_smul_right, Complex.star_def, inner_conj_symm]
    ring

/-- Positivity is a consequence of the integrated rank-one construction. -/
theorem complexCovarianceOperator_isPositive (μ : Measure H)
    (hμ : Integrable (fun x : H => ‖x‖ ^ 2) μ) :
    (complexCovarianceOperator μ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro y
  have he : inner ℂ (complexCovarianceOperator μ y) y =
      Complex.ofReal (∫ x : H, ‖inner ℂ y x‖ ^ 2 ∂μ) := by
    rw [← inner_conj_symm, inner_complexCovarianceOperator μ hμ]
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal,
      Complex.conj_ofReal]
  rw [he]
  constructor
  · rfl
  · exact integral_nonneg fun x : H => sq_nonneg ‖inner ℂ y x‖

end NlsGge.InfiniteVolume.PositiveEnergy
