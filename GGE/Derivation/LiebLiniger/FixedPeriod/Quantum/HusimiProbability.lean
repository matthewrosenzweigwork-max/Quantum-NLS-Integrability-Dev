import LiebLiniger.FixedPeriod.Quantum.HusimiMatrix

/-! Actual finite-mode Husimi probabilities and their radial moments. -/

noncomputable section
open MeasureTheory Set Finset
open scoped ENNReal Real ComplexOrder

namespace LiebLiniger.FixedPeriod.Quantum

/-- The finite-mode Husimi law is the planar-volume measure with the actual matrix density. -/
def finiteOccupationHusimiMeasure {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ) : Measure (Fin d → ℂ) :=
  volume.withDensity (fun z => ENNReal.ofReal (finiteOccupationMatrixRealDensity ε α ρ z))

lemma continuous_finiteOccupationMatrixRealDensity {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ) :
    Continuous (finiteOccupationMatrixRealDensity ε α ρ) := by
  unfold finiteOccupationMatrixRealDensity finiteOccupationMatrixDensity
    occupationCrossKernel coherentCrossKernel
  fun_prop

lemma finiteOccupationMatrixRealDensity_nonneg {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (z : Fin d → ℂ) :
    0 ≤ finiteOccupationMatrixRealDensity ε α ρ z :=
  (Complex.nonneg_iff.mp (finiteOccupationMatrixDensity_nonneg ε hε α ρ hρ z)).1

lemma integrable_finiteOccupationMatrixRealDensity_radial {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ) (r : ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      (∑ j, ‖z j‖ ^ 2) ^ r * finiteOccupationMatrixRealDensity ε α ρ z) := by
  have h := (integrable_finiteOccupationMatrixDensity_radial ε hε α ρ r).re
  convert h using 1
  funext z
  simp only [RCLike.re_eq_complex_re, finiteOccupationMatrixRealDensity,
    Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

lemma integral_finiteOccupationMatrixRealDensity {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (hα : Function.Injective α)
    (ρ : Matrix ι ι ℂ) (htrace : Matrix.trace ρ = 1) :
    (∫ z : Fin d → ℂ, finiteOccupationMatrixRealDensity ε α ρ z) = 1 := by
  have hi : Integrable (finiteOccupationMatrixDensity ε α ρ) := by
    simpa only [pow_zero, Complex.ofReal_one, one_mul] using
      integrable_finiteOccupationMatrixDensity_radial ε hε α ρ 0
  change (∫ z : Fin d → ℂ, (finiteOccupationMatrixDensity ε α ρ z).re) = 1
  have hr : (∫ z : Fin d → ℂ, (finiteOccupationMatrixDensity ε α ρ z).re) =
      (∫ z : Fin d → ℂ, finiteOccupationMatrixDensity ε α ρ z).re :=
    Complex.reCLM.integral_comp_comm hi
  rw [hr, integral_finiteOccupationMatrixDensity ε hε α hα ρ, htrace]
  rfl

/-- Every positive trace-one finite occupation matrix gives an actual Borel probability. -/
theorem isProbabilityMeasure_finiteOccupationHusimiMeasure {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (hα : Function.Injective α)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1) :
    IsProbabilityMeasure (finiteOccupationHusimiMeasure ε α ρ) := by
  have hi : Integrable (finiteOccupationMatrixRealDensity ε α ρ) := by
    simpa only [pow_zero, one_mul] using
      integrable_finiteOccupationMatrixRealDensity_radial ε hε α ρ 0
  refine ⟨?_⟩
  unfold finiteOccupationHusimiMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (finiteOccupationMatrixRealDensity_nonneg ε hε α ρ hρ)),
    integral_finiteOccupationMatrixRealDensity ε hε α hα ρ htrace, ENNReal.ofReal_one]

/-- All radial powers are integrable under the actual Husimi probability. -/
theorem integrable_finiteOccupationHusimiMeasure_radial {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (r : ℕ) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r)
      (finiteOccupationHusimiMeasure ε α ρ) := by
  unfold finiteOccupationHusimiMeasure
  apply (integrable_withDensity_iff_integrable_smul'
    ((continuous_finiteOccupationMatrixRealDensity ε α ρ).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)).mpr
  simp only [ENNReal.toReal_ofReal (finiteOccupationMatrixRealDensity_nonneg ε hε α ρ hρ _),
    smul_eq_mul]
  have h := integrable_finiteOccupationMatrixRealDensity_radial ε hε α ρ r
  convert h using 1
  funext z
  ring

/-- Exact radial trace moment for the actual finite-mode Husimi probability. -/
theorem finiteOccupationHusimiMeasure_radial_moment {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (hα : Function.Injective α)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (r : ℕ) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r ∂finiteOccupationHusimiMeasure ε α ρ) =
      ∑ i, (ρ i i).re * (ε ^ r * (((∑ j, α i j) + d).ascFactorial r : ℝ)) := by
  have _hi := integrable_finiteOccupationHusimiMeasure_radial ε hε α ρ hρ r
  unfold finiteOccupationHusimiMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((continuous_finiteOccupationMatrixRealDensity ε α ρ).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (finiteOccupationMatrixRealDensity_nonneg ε hε α ρ hρ _),
    smul_eq_mul]
  have heq : (fun z : Fin d → ℂ => finiteOccupationMatrixRealDensity ε α ρ z *
      (∑ j, ‖z j‖ ^ 2) ^ r) =
      (fun z : Fin d → ℂ => (∑ j, ‖z j‖ ^ 2) ^ r *
        finiteOccupationMatrixRealDensity ε α ρ z) := by funext z; ring
  rw [heq, finiteOccupationMatrixRealDensity_radial_trace ε hε α hα]

/-- The source fixed-number bound, now against the actual finite-mode probability measure. -/
theorem finiteOccupationHusimiMeasure_radial_bound {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (hα : Function.Injective α)
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htrace : Matrix.trace ρ = 1)
    (N r : ℕ) (hd : 1 ≤ d) (hN : ∀ i, ∑ j, α i j ≤ N) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r ∂finiteOccupationHusimiMeasure ε α ρ) ≤
      (ε * ((N + d + r - 1 : ℕ) : ℝ)) ^ r := by
  rw [finiteOccupationHusimiMeasure_radial_moment ε hε α hα ρ hρ]
  rw [← finiteOccupationMatrixRealDensity_radial_trace ε hε α hα]
  exact finiteOccupationMatrixRealDensity_radial_bound ε hε α hα ρ hρ htrace N r hd hN

end LiebLiniger.FixedPeriod.Quantum
