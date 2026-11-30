import NlsGge.InfiniteVolume.Fields.LogGaussianSupportLocalization
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportCovarianceIndep

/-! ST-08 conditional covariance block (hard-chain): localized Fourier coefficients of random
continuous fields.  Everything is stated for an arbitrary measurable structure on the sample space
(used later both for the ambient Borel structure and, via explicit `@`, for the residual and the
observation σ-algebras).  No integral identity is used before integrability is proved. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace NlsGge.Thermodynamic.LogCovariance
open NlsGge.InfiniteVolume NlsGge.Thermodynamic.LogGaussianLocalization

/-- The integrand of a localized cell Fourier coefficient. -/
def coeffIntegrand (χ : ℝ → ℝ) (T h : ℝ) (n : ℤ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  localizedField χ h f x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))

theorem cellFourierCoeff_localized_eq (χ : ℝ → ℝ) (T h : ℝ) (n : ℤ) (f : ℝ → ℂ) :
    cellFourierCoeff T (localizedField χ h f) n =
      ((Real.sqrt T : ℝ) : ℂ)⁻¹ * ∫ x, coeffIntegrand χ T h n f x := rfl

theorem norm_coeffIntegrand (χ : ℝ → ℝ) (T h : ℝ) (n : ℤ) (f : ℝ → ℂ) (x : ℝ) :
    ‖coeffIntegrand χ T h n f x‖ₑ = ‖χ x‖ₑ * ‖f (x + h)‖ₑ := by
  have he : ‖Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℝ)))‖ₑ = 1 := by
    rw [← ofReal_norm]
    have : -(Complex.I * (freq T n : ℝ) * (x : ℝ)) = ((-(freq T n * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]; simp
  simp only [coeffIntegrand, localizedField, enorm_mul, he, mul_one]
  congr 1
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]

theorem continuous_coeffIntegrand {χ : ℝ → ℝ} (hχ : Continuous χ) (T h : ℝ) (n : ℤ)
    {f : ℝ → ℂ} (hf : Continuous f) : Continuous (coeffIntegrand χ T h n f) := by
  unfold coeffIntegrand localizedField
  fun_prop

theorem integrable_coeffIntegrand {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (T h : ℝ) (n : ℤ) {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable (coeffIntegrand χ T h n f) := by
  refine (continuous_coeffIntegrand hχ T h n hf).integrable_of_hasCompactSupport ?_
  unfold coeffIntegrand localizedField
  exact ((hχc.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right).mul_right

/-- Linearity of the localized coefficient on continuous fields (integrability proved first). -/
theorem cellFourierCoeff_localized_sub_add {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (T h : ℝ) (n : ℤ) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    cellFourierCoeff T (localizedField χ h (fun x => f x - g x)) n +
        cellFourierCoeff T (localizedField χ h g) n =
      cellFourierCoeff T (localizedField χ h f) n := by
  simp only [cellFourierCoeff_localized_eq]
  rw [← mul_add, ← integral_add (integrable_coeffIntegrand (f := fun x => f x - g x) hχ hχc T h n (hf.sub hg))
    (integrable_coeffIntegrand hχ hχc T h n hg)]
  congr 2
  funext x
  simp only [coeffIntegrand, localizedField]
  ring

/-- Carathéodory joint measurability: measurable in the sample for each point, continuous in the
point for each sample.  The sample σ-algebra is the instance in scope. -/
theorem measurable_field_uncurry {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ → ℂ)
    (hXm : ∀ x, Measurable fun ω => X ω x) (hXc : ∀ ω, Continuous (X ω)) :
    Measurable (fun p : ℝ × Ω => X p.2 p.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun x ω => X ω x) hXc hXm

theorem measurable_coeffIntegrand_uncurry {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ → ℂ)
    (hXm : ∀ x, Measurable fun ω => X ω x) (hXc : ∀ ω, Continuous (X ω))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (T h : ℝ) (n : ℤ) :
    Measurable (fun p : ℝ × Ω => coeffIntegrand χ T h n (X p.2) p.1) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun x ω => coeffIntegrand χ T h n (X ω) x)
    (fun ω => continuous_coeffIntegrand hχ T h n (hXc ω)) (fun x => ?_)
  have : Measurable fun ω => X ω (x + h) := hXm (x + h)
  unfold coeffIntegrand localizedField
  fun_prop

/-- The localized coefficient of a random continuous field is measurable for the sample
σ-algebra in scope. -/
theorem measurable_localizedCoeff {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ → ℂ)
    (hXm : ∀ x, Measurable fun ω => X ω x) (hXc : ∀ ω, Continuous (X ω))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (T h : ℝ) (n : ℤ) :
    Measurable fun ω => cellFourierCoeff T (localizedField χ h (X ω)) n := by
  simp only [cellFourierCoeff_localized_eq]
  have hs := (measurable_coeffIntegrand_uncurry X hXm hXc hχ T h n).stronglyMeasurable
  exact measurable_const.mul
    (hs.integral_prod_left' (μ := (volume : Measure ℝ))).measurable

/-- Weighted finite sums of extended coefficient series are measurable. -/
theorem measurable_weightedCoeffSum {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ → ℂ)
    (hXm : ∀ x, Measurable fun ω => X ω x) (hXc : ∀ ω, Continuous (X ω))
    {k : ℕ} (χ : Fin k → ℝ → ℝ) (hχ : ∀ i, Continuous (χ i)) (T h : Fin k → ℝ)
    (a : Fin k → ℤ → ℝ≥0∞) :
    Measurable fun ω => ∑ i : Fin k, ∑' n : ℤ, a i n *
      (‖cellFourierCoeff (T i) (localizedField (χ i) (h i) (X ω)) n‖₊ : ℝ≥0∞) ^ 2 := by
  refine Finset.measurable_sum _ fun i _ => Measurable.tsum fun n => ?_
  exact measurable_const.mul
    ((measurable_localizedCoeff X hXm hXc (hχ i) (T i) (h i) n).nnnorm.coe_nnreal_ennreal.pow_const 2)

/-- Integrability and vanishing mean of the localized coefficient of a centered random field
with finite local first moments.  Fubini is applied only after integrability on the product. -/
theorem localizedCoeff_integrable_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (D : Ω → ℝ → ℂ)
    (hDm : ∀ x, Measurable fun ω => D ω x) (hDc : ∀ ω, Continuous (D ω))
    (hD0 : ∀ y, ∫ ω, D ω y ∂μ = 0)
    (hDloc : ∀ K : Set ℝ, IsCompact K → ∀ h : ℝ, ∫⁻ ω, (∫⁻ x in K, ‖D ω (x + h)‖ₑ) ∂μ < ⊤)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (T h : ℝ) (n : ℤ) :
    Integrable (fun ω => cellFourierCoeff T (localizedField χ h (D ω)) n) μ ∧
      ∫ ω, cellFourierCoeff T (localizedField χ h (D ω)) n ∂μ = 0 := by
  set G : Ω → ℝ → ℂ := fun ω x => coeffIntegrand χ T h n (D ω) x with hG
  have hGm' := measurable_coeffIntegrand_uncurry D hDm hDc hχ T h n
  have hGm : Measurable (Function.uncurry G) :=
    hGm'.comp measurable_swap
  -- bound for the cutoff
  obtain ⟨B, hB⟩ := hχc.exists_bound_of_continuous hχ
  set K := tsupport χ with hK
  have hKc : IsCompact K := hχc
  have hbound : ∀ ω x, ‖G ω x‖ₑ ≤ ENNReal.ofReal B * K.indicator (fun x => ‖D ω (x + h)‖ₑ) x := by
    intro ω x
    rw [hG]; dsimp only
    rw [norm_coeffIntegrand]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      gcongr
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB x)
    · rw [Set.indicator_of_notMem hx, mul_zero]
      have : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [this]
  have hint : Integrable (Function.uncurry G) (μ.prod volume) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hGm.enorm.aemeasurable]
    calc ∫⁻ ω, ∫⁻ x, ‖Function.uncurry G (ω, x)‖ₑ ∂volume ∂μ
        ≤ ∫⁻ ω, ∫⁻ x, ENNReal.ofReal B * K.indicator (fun x => ‖D ω (x + h)‖ₑ) x ∂volume ∂μ :=
          lintegral_mono fun ω => lintegral_mono fun x => hbound ω x
      _ = ENNReal.ofReal B * ∫⁻ ω, (∫⁻ x in K, ‖D ω (x + h)‖ₑ) ∂μ := by
          have hmD : ∀ ω, Measurable fun x => ‖D ω (x + h)‖ₑ := fun ω =>
            ((hDc ω).comp (continuous_id.add continuous_const)).measurable.enorm
          simp_rw [lintegral_const_mul _ ((hmD _).indicator hKc.measurableSet),
            lintegral_indicator hKc.measurableSet]
          rw [lintegral_const_mul']
          · exact ENNReal.ofReal_ne_top
          -- measurability of ω ↦ ∫⁻ over K is handled by `lintegral_const_mul'`
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hDloc K hKc h)
  have hfun : ∀ ω, cellFourierCoeff T (localizedField χ h (D ω)) n =
      ((Real.sqrt T : ℝ) : ℂ)⁻¹ * ∫ x, G ω x := fun ω => rfl
  simp_rw [hfun]
  refine ⟨hint.integral_prod_left.const_mul _, ?_⟩
  rw [integral_const_mul, integral_integral_swap hint]
  have hinner : ∀ x, ∫ ω, G ω x ∂μ = 0 := by
    intro x
    rw [hG]; dsimp only
    simp only [coeffIntegrand, localizedField]
    rw [integral_mul_const, integral_const_mul, hD0, mul_zero, zero_mul]
  simp [hinner]

end NlsGge.Thermodynamic.LogCovariance
