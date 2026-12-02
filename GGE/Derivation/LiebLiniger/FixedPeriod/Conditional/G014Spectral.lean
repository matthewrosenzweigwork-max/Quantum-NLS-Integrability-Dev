import LiebLiniger.FixedPeriod.Conditional.G014Integrability

/-! LLFP-G-014: absolutely convergent spectral coefficients and the mixed label sum.
Every sum identity below is accompanied by an integrability/summability proof. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open MeasureTheory NlsGge
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral
  LiebLiniger.FixedPeriod.S5003 LiebLiniger.FixedPeriod.S5005 LiebLiniger.FixedPeriod.G001
open scoped ENNReal
attribute [local instance] cfgMeasurableSpace cfgDiscreteMeasurableSpace

variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
  {c : ℕ → ℝ} (hc : CoefficientBounds c)

/-- Transport integrability by the already proved exact occupation-law identity. -/
theorem G014integrable_config {g : (ℤ →₀ ℕ) → ℂ}
    (hg : Integrable (fun E => (labelDensity L ε hε hc E : ℂ) *
      g (occupationConfig L ε hc E)) (fullWeightActionLaw hc L)) :
    Integrable g (quantumOccupationLaw L ε hε c) := by
  rw [← map_tilted_eq_quantumOccupationLaw L ε hε hc]
  apply (integrable_map_measure (measurable_of_countable g).aestronglyMeasurable
    (occupationConfig_measurable L ε hε hc).aemeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul' (tiltedDensity_measurable L ε hε hc)
    (Filter.Eventually.of_forall fun E => ENNReal.ofReal_lt_top)).mpr
  simpa only [Function.comp_def, tiltedDensity_toReal L ε hε hc, Complex.real_smul] using hg

/-- Exact expectation as the spectral sum, for integrable, possibly unbounded scalars. -/
theorem G014integral_eq_sum {g : (ℤ →₀ ℕ) → ℂ}
    (hg : Integrable (fun E => (labelDensity L ε hε hc E : ℂ) *
      g (occupationConfig L ε hc E)) (fullWeightActionLaw hc L)) :
    (∫ E, (labelDensity L ε hε hc E : ℂ) * g (occupationConfig L ε hc E)
      ∂fullWeightActionLaw hc L) =
    ∑' n : ℤ →₀ ℕ, (ggeSymbol L ε hε c (configLabel n) : ℂ) * g n := by
  have h1 : (∫ E, (labelDensity L ε hε hc E : ℂ) * g (occupationConfig L ε hc E)
      ∂fullWeightActionLaw hc L) =
    ∫ E, g (occupationConfig L ε hc E)
      ∂((fullWeightActionLaw hc L).withDensity (tiltedDensity L ε hε hc)) := by
    rw [integral_withDensity_eq_integral_toReal_smul (tiltedDensity_measurable L ε hε hc)
      (Filter.Eventually.of_forall fun E => ENNReal.ofReal_lt_top)]
    simp only [tiltedDensity_toReal L ε hε hc, Complex.real_smul]
  rw [h1, ← integral_map (occupationConfig_measurable L ε hε hc).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable,
    map_tilted_eq_quantumOccupationLaw L ε hε hc]
  have hint := G014integrable_config L ε hε hc hg
  unfold quantumOccupationLaw at hint ⊢
  rw [integral_sum_measure hint]
  refine tsum_congr fun n => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (ggeSymbol_nonneg L ε hε _), labelConfigEquiv_symm, Complex.real_smul]

variable (F : Finset ℕ) (P : MvPolynomial F ℂ)

include hc in
/-- Absolute summability of the literal coefficients of Gamma times the charge polynomial. -/
theorem G014spectral_norm_summable :
    Summable (fun n : ℤ →₀ ℕ => ‖(ggeSymbol L ε hε c (configLabel n) : ℂ) *
      G014configPolynomial L ε hε F P n‖) := by
  have hi := G014integrable_config L ε hε hc (g := G014configPolynomial L ε hε F P)
    (G014weightedPolynomial_integrable L ε hε hc F P)
  have hs := hi.summable_of_dirac
  simpa only [ENNReal.toReal_ofReal (ggeSymbol_nonneg L ε hε _),
    labelConfigEquiv_symm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (ggeSymbol_nonneg L ε hε _)] using hs

/-- The mixed expectation is the absolutely convergent diagonal spectral expansion. -/
theorem G014mixed_sum
    (A : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L))) :
    Summable (fun n : ℤ →₀ ℕ => (ggeSymbol L ε hε c (configLabel n) : ℂ) *
      G014configPolynomial L ε hε F P n * configDiagonal L ε hε A n) ∧
    (∫ E, (labelDensity L ε hε hc E : ℂ) * G014actionPolynomial L ε hε hc F P E *
      betheDiagonal L ε hε hc A E ∂fullWeightActionLaw hc L) =
      ∑' n : ℤ →₀ ℕ, (ggeSymbol L ε hε c (configLabel n) : ℂ) *
        G014configPolynomial L ε hε F P n * configDiagonal L ε hε A n := by
  refine ⟨?_, ?_⟩
  · apply Summable.of_norm_bounded ((G014spectral_norm_summable L ε hε hc F P).mul_right ‖A‖)
    intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_configDiagonal_le L ε hε A n) (norm_nonneg _)
  · have hi := G014mixed_integrable L ε hε hc F P A
    simp only [G014actionPolynomial, betheDiagonal_eq, mul_assoc] at hi ⊢
    exact G014integral_eq_sum L ε hε hc
      (g := fun n => G014configPolynomial L ε hε F P n * configDiagonal L ε hε A n) hi

end LiebLiniger.FixedPeriod.Conditional
