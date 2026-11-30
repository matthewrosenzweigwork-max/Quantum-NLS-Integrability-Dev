import Mathlib
import NlsGge.Probability.TotalVariationDefinitions
import NlsGge.Probability.GaussianLogSobolev
import NlsGge.Probability.GaussianLogSobolevCovariance
import NlsGge.Probability.CameronMartin

/-! ===== round-9 helper modules GaussianReplacementAux{Cutoff,Weight,Entropy}.lean copied VERBATIM (imports stripped) ===== -/
section HelperInline1

/-! Smooth Hilbert-image norm cutoffs for the SP-09 approximation. These are
independent of a physical local-kernel implementation. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable section
namespace NlsGge.Specification

/-- The fixed scalar profile has inner radius one and outer radius four. -/
def replacementCutoffProfile : ContDiffBump (0 : ℝ) :=
  ⟨1, 4, by norm_num, by norm_num⟩

/-- The source's cutoff, formed from the squared Hilbert norm. -/
def replacementNormCutoff {H : Type*} [NormedAddCommGroup H]
    (R : ℝ) (y : H) : ℝ := replacementCutoffProfile (‖y‖ ^ 2 / R ^ 2)

theorem replacementNormCutoff_nonneg {H : Type*} [NormedAddCommGroup H]
    (R : ℝ) (y : H) : 0 ≤ replacementNormCutoff R y :=
  replacementCutoffProfile.nonneg

theorem replacementNormCutoff_le_one {H : Type*} [NormedAddCommGroup H]
    (R : ℝ) (y : H) : replacementNormCutoff R y ≤ 1 :=
  replacementCutoffProfile.le_one

theorem replacementNormCutoff_eq_one {H : Type*} [NormedAddCommGroup H]
    {R : ℝ} (hR : 0 < R) {y : H} (hy : ‖y‖ ≤ R) :
    replacementNormCutoff R y = 1 := by
  apply replacementCutoffProfile.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  change ‖y‖ ^ 2 / R ^ 2 ≤ 1
  rw [div_le_one (sq_pos_of_pos hR)]
  exact pow_le_pow_left₀ (norm_nonneg _) hy 2

theorem replacementNormCutoff_eq_zero {H : Type*} [NormedAddCommGroup H]
    {R : ℝ} (hR : 0 < R) {y : H} (hy : 2 * R ≤ ‖y‖) :
    replacementNormCutoff R y = 0 := by
  apply replacementCutoffProfile.zero_of_le_dist
  rw [dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  change 4 ≤ ‖y‖ ^ 2 / R ^ 2
  rw [le_div_iff₀ (sq_pos_of_pos hR)]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * R) hy 2
  nlinarith only [hs]

theorem contDiff_replacementNormCutoff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (R : ℝ) : ContDiff ℝ ∞ (replacementNormCutoff (H := H) R) := by
  exact replacementCutoffProfile.contDiff.comp ((contDiff_norm_sq ℝ).div_const (R ^ 2))

/-- At every fixed Hilbert vector the cutoff is eventually identically one. -/
theorem replacementNormCutoff_eventually_one {H : Type*} [NormedAddCommGroup H]
    (y : H) : ∀ᶠ R : ℝ in atTop, replacementNormCutoff R y = 1 := by
  filter_upwards [eventually_ge_atTop (max 1 ‖y‖)] with R hR
  exact replacementNormCutoff_eq_one (lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR))
    ((le_max_right _ _).trans hR)

/-- The integral mass of any [0,1]-valued cutoff is between zero and one. -/
theorem cutoff_mass_mem_unit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g P) (h0 : ∀ x, 0 ≤ g x) (h1 : ∀ x, g x ≤ 1) :
    0 ≤ (∫ x, g x ^ 2 ∂P) ∧ (∫ x, g x ^ 2 ∂P) ≤ 1 := by
  have hi : Integrable (fun x => g x ^ 2) P :=
    (integrable_const (1 : ℝ)).mono' (hg.pow 2) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith only [h0 x, h1 x, mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x))])
  refine ⟨integral_nonneg (fun x => sq_nonneg _), ?_⟩
  calc
    (∫ x, g x ^ 2 ∂P) ≤ ∫ _, (1 : ℝ) ∂P := integral_mono hi (integrable_const _) fun x => by
      nlinarith only [h0 x, h1 x, mul_nonneg (h0 x) (sub_nonneg.mpr (h1 x))]
    _ = 1 := by simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The mass lost by cutting off the image norm is bounded by its original tail. -/
theorem norm_cutoff_mass_loss_le_tail {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → H) (hY : Measurable Y)
    {R : ℝ} (hR : 0 < R) :
    1 - (∫ x, replacementNormCutoff R (Y x) ^ 2 ∂P) ≤ P.real {x | R < ‖Y x‖} := by
  let g := fun x => replacementNormCutoff R (Y x)
  have hg : Measurable g := (contDiff_replacementNormCutoff R).continuous.measurable.comp hY
  have hg0 := fun x => replacementNormCutoff_nonneg R (Y x)
  have hg1 := fun x => replacementNormCutoff_le_one R (Y x)
  have hi : Integrable (fun x => g x ^ 2) P :=
    (integrable_const (1 : ℝ)).mono' (hg.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith only [hg0 x, hg1 x, mul_nonneg (hg0 x) (sub_nonneg.mpr (hg1 x))])
  have ht : MeasurableSet {x | R < ‖Y x‖} := measurableSet_lt measurable_const hY.norm
  have hb : ∀ x, 1 - g x ^ 2 ≤ ({x | R < ‖Y x‖}.indicator (fun _ => (1 : ℝ))) x := by
    intro x
    by_cases hx : R < ‖Y x‖
    · rw [indicator_of_mem (show x ∈ {x | R < ‖Y x‖} from hx)]; nlinarith only [sq_nonneg (g x)]
    · rw [indicator_of_notMem (show x ∉ {x | R < ‖Y x‖} from hx), show g x = 1 from replacementNormCutoff_eq_one hR (le_of_not_gt hx)]
      norm_num
  have h := integral_mono ((integrable_const (1 : ℝ)).sub hi)
    ((integrable_const (1 : ℝ)).indicator ht) hb
  change (∫ x, 1 - g x ^ 2 ∂P) ≤ _ at h
  rw [integral_sub (integrable_const (1 : ℝ)) hi, integral_indicator ht,
    setIntegral_const] at h
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one] using h

end NlsGge.Specification

end
end HelperInline1
section HelperInline2

/-! The actual truncated relative square-root weight is globally bounded C1,
using only the source's local bounds for F and DF. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable section
namespace NlsGge.Specification

/-- A scalar constant for the derivative of the fixed smooth profile. -/
theorem replacementCutoffProfile_derivative_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖fderiv ℝ replacementCutoffProfile t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (replacementCutoffProfile.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((replacementCutoffProfile.contDiff : ContDiff ℝ 1 replacementCutoffProfile).continuous_fderiv one_ne_zero)
  exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩

/-- The norm cutoff is locally zero outside its outer ball, including its derivative. -/
theorem replacementNormCutoff_fderiv_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {R : ℝ} (hR : 0 < R) {y : H} (hy : 2 * R < ‖y‖) :
    fderiv ℝ (replacementNormCutoff (H := H) R) y = 0 := by
  have he : replacementNormCutoff (H := H) R =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hy] with z hz
    exact replacementNormCutoff_eq_zero hR hz.le
  exact he.fderiv_eq.trans (fderiv_const_apply _)

/-- A global derivative bound for the Hilbert norm cutoff. The bound is independent
of the Hilbert space and of the vector. -/
theorem replacementNormCutoff_derivative_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hprofile : ∀ t : ℝ, ‖fderiv ℝ replacementCutoffProfile t‖ ≤ C) (y : H) :
    ‖fderiv ℝ (replacementNormCutoff (H := H) R) y‖ ≤
      C * ((R ^ 2)⁻¹ * (2 * (2 * R))) := by
  by_cases hy : ‖y‖ ≤ 2 * R
  · have ht : HasFDerivAt (fun z : H => ‖z‖ ^ 2 / R ^ 2)
        ((R ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ y)) y := by
      convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_smul ((R ^ 2)⁻¹) using 1
      · funext z
        simp only [Pi.smul_apply, div_eq_inv_mul, smul_eq_mul]
      · simp only [two_smul]
    have hd := ((replacementCutoffProfile.contDiff : ContDiff ℝ 1 replacementCutoffProfile).differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp y ht
    change ‖fderiv ℝ ((replacementCutoffProfile : ℝ → ℝ) ∘ (fun z : H => ‖z‖ ^ 2 / R ^ 2)) y‖ ≤ _
    rw [hd.fderiv]
    calc
      _ ≤ ‖fderiv ℝ replacementCutoffProfile (‖y‖ ^ 2 / R ^ 2)‖ *
          ‖(R ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * ((R ^ 2)⁻¹ * (2 * (2 * R))) := by
        rw [norm_smul, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 2)⁻¹),
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        gcongr
        exact hprofile _
  · rw [replacementNormCutoff_fderiv_eq_zero hR (lt_of_not_ge hy), norm_zero]
    positivity

/-- The scalar C/R derivative bound used by the source, with fixed C=4Cψ. -/
theorem replacementNormCutoff_derivative_bound_div {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hprofile : ∀ t : ℝ, ‖fderiv ℝ replacementCutoffProfile t‖ ≤ C) (y : H) :
    ‖fderiv ℝ (replacementNormCutoff (H := H) R) y‖ ≤ 4 * C / R := by
  convert replacementNormCutoff_derivative_bound hR hC hprofile y using 1
  field_simp
  ring

/-- B_R(y)=g_R(y) exp(-F(y)/2), whose square is the cutoff relative weight. -/
def replacementTruncatedWeight {H : Type*} [NormedAddCommGroup H]
    (R : ℝ) (F : H → ℝ) (y : H) : ℝ :=
  replacementNormCutoff R y * Real.exp (-(F y) / 2)

/-- Squaring the truncated square-root weight gives the exact relative density. -/
theorem replacementTruncatedWeight_sq {H : Type*} [NormedAddCommGroup H]
    (R : ℝ) (F : H → ℝ) (y : H) :
    replacementTruncatedWeight R F y ^ 2 =
      replacementNormCutoff R y ^ 2 * Real.exp (-F y) := by
  unfold replacementTruncatedWeight
  rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem contDiff_replacementTruncatedWeight {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → ℝ} (hF : ContDiff ℝ 1 F) (R : ℝ) :
    ContDiff ℝ 1 (replacementTruncatedWeight R F) :=
  ((contDiff_replacementNormCutoff R).of_le (by exact_mod_cast le_top)).mul (hF.neg.div_const 2).exp

theorem replacementTruncatedWeight_nonneg {H : Type*} [NormedAddCommGroup H]
    (R : ℝ) (F : H → ℝ) (y : H) : 0 ≤ replacementTruncatedWeight R F y :=
  mul_nonneg (replacementNormCutoff_nonneg R y) (Real.exp_pos _).le

/-- Local boundedness of F supplies the global function bound after cutoff. -/
theorem replacementTruncatedWeight_bound {H : Type*} [NormedAddCommGroup H]
    {R M : ℝ} (hR : 0 < R) {F : H → ℝ}
    (hF : ∀ y, ‖y‖ ≤ 2 * R → |F y| ≤ M) (y : H) :
    |replacementTruncatedWeight R F y| ≤ Real.exp (M / 2) := by
  rw [abs_of_nonneg (replacementTruncatedWeight_nonneg R F y)]
  by_cases hy : ‖y‖ ≤ 2 * R
  · have he : Real.exp (-F y / 2) ≤ Real.exp (M / 2) := by
      apply Real.exp_le_exp.mpr
      linarith only [(abs_le.mp (hF y hy)).1]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (replacementNormCutoff_le_one R y)).trans he
  · change replacementNormCutoff R y * _ ≤ _
    rw [replacementNormCutoff_eq_zero hR (le_of_not_ge hy), zero_mul]
    exact (Real.exp_pos _).le

/-- Global boundedness of the derivative, obtained from local bounds for F and DF. -/
theorem replacementTruncatedWeight_derivative_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {R M N C : ℝ} (hR : 0 < R) (hN : 0 ≤ N) (hC : 0 ≤ C)
    {F : H → ℝ} (hF : ContDiff ℝ 1 F)
    (hlocal : ∀ y, ‖y‖ ≤ 2 * R → |F y| ≤ M ∧ ‖fderiv ℝ F y‖ ≤ N)
    (hcutoff : ∀ y : H, ‖fderiv ℝ (replacementNormCutoff (H := H) R) y‖ ≤ C) (y : H) :
    ‖fderiv ℝ (replacementTruncatedWeight R F) y‖ ≤ Real.exp (M / 2) * (N / 2 + C) := by
  by_cases hy : ‖y‖ ≤ 2 * R
  · have hc : DifferentiableAt ℝ (replacementNormCutoff (H := H) R) y :=
      ((contDiff_replacementNormCutoff R).of_le (by exact_mod_cast le_top) :
        ContDiff ℝ 1 _).differentiable one_ne_zero |>.differentiableAt
    have hf : HasFDerivAt (fun z => -(F z) / 2) ((-(1 / 2 : ℝ)) • fderiv ℝ F y) y := by
      convert ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt.const_smul (-(1 / 2 : ℝ))) using 1
      funext z
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have he := hf.exp
    change ‖fderiv ℝ (fun z => replacementNormCutoff R z * Real.exp (-F z / 2)) y‖ ≤ _
    rw [fderiv_fun_mul hc he.differentiableAt, he.fderiv]
    have hexp : Real.exp (-F y / 2) ≤ Real.exp (M / 2) := by
      apply Real.exp_le_exp.mpr
      linarith only [(abs_le.mp (hlocal y hy).1).1]
    calc
      _ ≤ ‖replacementNormCutoff R y • (Real.exp (-F y / 2) •
          (-(1 / 2 : ℝ) • fderiv ℝ F y))‖ +
          ‖Real.exp (-F y / 2) • fderiv ℝ (replacementNormCutoff (H := H) R) y‖ := norm_add_le _ _
      _ = replacementNormCutoff R y * (Real.exp (-F y / 2) * ((1 / 2) * ‖fderiv ℝ F y‖)) +
          Real.exp (-F y / 2) * ‖fderiv ℝ (replacementNormCutoff (H := H) R) y‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (replacementNormCutoff_nonneg R y),
          abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ 1 * (Real.exp (M / 2) * ((1 / 2) * N)) + Real.exp (M / 2) * C := by
        gcongr
        · exact replacementNormCutoff_le_one R y
        · exact (hlocal y hy).2
        · exact hcutoff y
      _ = _ := by ring
  · have he : replacementTruncatedWeight R F =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (lt_of_not_ge hy)] with z hz
      change replacementNormCutoff R z * _ = 0
      rw [replacementNormCutoff_eq_zero hR hz.le, zero_mul]
    rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
    positivity

end NlsGge.Specification

end
end HelperInline2
section HelperInline3

/-! Generic normalized-entropy algebra and bounded-convergence steps for SP-09.
The explicit cylinder LSI premise below is exactly the approved PB-19 interface;
this module does not claim to prove or import the unintegrated PB-19 theorem. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ContDiff

noncomputable section
namespace NlsGge.Specification

/-- Normalizing a nonnegative weight of positive mass preserves entropy integrability
and gives the exact raw-entropy formula, including at zeros of the weight. -/
theorem normalized_weight_entropy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {w : Ω → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : Integrable w μ) (hlog : Integrable (fun x => w x * Real.log (w x)) μ)
    (hJ : 0 < ∫ x, w x ∂μ) :
    Integrable (fun x => w x / (∫ y, w y ∂μ) * Real.log (w x / (∫ y, w y ∂μ))) μ ∧
    (∫ x, w x / (∫ y, w y ∂μ) * Real.log (w x / (∫ y, w y ∂μ)) ∂μ) =
      ((∫ x, w x * Real.log (w x) ∂μ) -
        (∫ x, w x ∂μ) * Real.log (∫ x, w x ∂μ)) / (∫ x, w x ∂μ) := by
  let J := ∫ x, w x ∂μ
  have heq : (fun x => w x / J * Real.log (w x / J)) =
      (fun x => (w x * Real.log (w x)) / J - (Real.log J / J) * w x) := by
    funext x
    by_cases hx : w x = 0
    · simp only [hx, zero_div, zero_mul, mul_zero, sub_self]
    · rw [Real.log_div (ne_of_gt (lt_of_le_of_ne (hw0 x) (Ne.symm hx))) hJ.ne']
      ring
  have hi := (hlog.div_const J).sub (hw.const_mul (Real.log J / J))
  refine ⟨by change Integrable (fun x => w x / J * Real.log (w x / J)) μ; rw [heq]; exact hi, ?_⟩
  change (∫ x, w x / J * Real.log (w x / J) ∂μ) = _
  rw [heq, integral_sub (hlog.div_const J) (hw.const_mul _), integral_div,
    integral_const_mul]
  change (∫ x, w x * Real.log (w x) ∂μ) / J - (Real.log J / J) * J = _
  ring

/-- The raw LSI estimate becomes the normalized conditional entropy estimate. -/
theorem normalized_weight_entropy_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {w : Ω → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw : Integrable w μ) (hlog : Integrable (fun x => w x * Real.log (w x)) μ)
    (hJ : 0 < ∫ x, w x ∂μ) {I : ℝ}
    (hLSI : (∫ x, w x * Real.log (w x) ∂μ) -
      (∫ x, w x ∂μ) * Real.log (∫ x, w x ∂μ) ≤ 2 * I) :
    Integrable (fun x => w x / (∫ y, w y ∂μ) * Real.log (w x / (∫ y, w y ∂μ))) μ ∧
    (∫ x, w x / (∫ y, w y ∂μ) * Real.log (w x / (∫ y, w y ∂μ)) ∂μ) ≤
      2 / (∫ x, w x ∂μ) * I := by
  obtain ⟨hi, he⟩ := normalized_weight_entropy μ hw0 hw hlog hJ
  refine ⟨hi, he.trans_le ?_⟩
  calc
    _ ≤ (2 * I) / (∫ x, w x ∂μ) := div_le_div_of_nonneg_right hLSI hJ.le
    _ = _ := by ring

/-- Actual bounded convergence for any continuous real scalar observable. This
handles both the square and t log t, with no nonzero lower bound required. -/
theorem bounded_continuous_integral_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    {M : ℝ} (hMf : ∀ n x, |f n x| ≤ M) (hMg : ∀ x, |g x| ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => φ (g x)) μ ∧
    Tendsto (fun n => ∫ x, φ (f n x) ∂μ) atTop (𝓝 (∫ x, φ (g x) ∂μ)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-M) M)).exists_bound_of_continuousOn
    hφ.continuousOn
  have hbound : ∀ n x, ‖φ (f n x)‖ ≤ C := fun n x => hC _ (abs_le.mp (hMf n x))
  have hgbound : ∀ x, ‖φ (g x)‖ ≤ C := fun x => hC _ (abs_le.mp (hMg x))
  refine ⟨(integrable_const C).mono' (hφ.measurable.comp hg).aestronglyMeasurable
    (Eventually.of_forall hgbound), ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hφ.measurable.comp (hf n)).aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall (hbound n))
  filter_upwards [hlim] with x hx
  exact (hφ.tendsto (g x)).comp hx

/-- Passing a bounded sequence of LSI inequalities to its limit. The scalar
energy functions are norms of the actual CM derivatives in the application. -/
theorem bounded_lsi_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {b d : ℕ → Ω → ℝ} {B D : Ω → ℝ}
    (hb : ∀ n, Measurable (b n)) (hd : ∀ n, Measurable (d n))
    (hB : Measurable B) (hD : Measurable D)
    {M N : ℝ} (hmb : ∀ n x, |b n x| ≤ M) (hmB : ∀ x, |B x| ≤ M)
    (hnd : ∀ n x, |d n x| ≤ N) (hnD : ∀ x, |D x| ≤ N)
    (hblim : ∀ᵐ x ∂μ, Tendsto (fun n => b n x) atTop (𝓝 (B x)))
    (hdlim : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 (D x)))
    (hLSI : ∀ n, (∫ x, b n x ^ 2 * Real.log (b n x ^ 2) ∂μ) -
      (∫ x, b n x ^ 2 ∂μ) * Real.log (∫ x, b n x ^ 2 ∂μ) ≤ 2 * ∫ x, d n x ^ 2 ∂μ) :
    Integrable (fun x => B x ^ 2) μ ∧
    Integrable (fun x => B x ^ 2 * Real.log (B x ^ 2)) μ ∧
    Integrable (fun x => D x ^ 2) μ ∧
    (∫ x, B x ^ 2 * Real.log (B x ^ 2) ∂μ) -
      (∫ x, B x ^ 2 ∂μ) * Real.log (∫ x, B x ^ 2 ∂μ) ≤ 2 * ∫ x, D x ^ 2 ∂μ := by
  have hsquare : Continuous (fun t : ℝ => t ^ 2) := continuous_id.pow 2
  have hentropy : Continuous (fun t : ℝ => t ^ 2 * Real.log (t ^ 2)) :=
    Real.continuous_mul_log.comp hsquare
  obtain ⟨hiB, htB⟩ := bounded_continuous_integral_tendsto μ hb hB hmb hmB hblim hsquare
  obtain ⟨hiE, htE⟩ := bounded_continuous_integral_tendsto μ hb hB hmb hmB hblim hentropy
  obtain ⟨hiD, htD⟩ := bounded_continuous_integral_tendsto μ hd hD hnd hnD hdlim hsquare
  refine ⟨hiB, hiE, hiD, ?_⟩
  exact le_of_tendsto_of_tendsto
    (htE.sub (Real.continuous_mul_log.tendsto _ |>.comp htB))
    (tendsto_const_nhds.mul htD) (Eventually.of_forall hLSI)

/-- A positive-mass bounded cylinder can be normalized using precisely the
approved PB-19 conclusion. This is a generic conditional helper, not PB-19. -/
theorem normalized_cylinder_entropy_of_lsi
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Measure E) [IsGaussian Γ]
    (hLSI : ∀ (d : ℕ) (A : E →L[ℝ] EuclideanSpace ℝ (Fin d))
      (g : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 1 g →
      (∃ B : ℝ, ∀ x : E, |g (A x)| ≤ B) →
      (∃ D : ℝ, ∀ x : E, ‖fderiv ℝ (fun y => g (A y)) x‖ ≤ D) →
      Integrable (fun x => g (A x) ^ 2) Γ ∧
      Integrable (fun x => g (A x) ^ 2 * Real.log (g (A x) ^ 2)) Γ ∧
      Integrable (fun x =>
        ‖(fderiv ℝ (fun y => g (A y)) x).comp (NlsGge.Probability.cameronMartinInclusion Γ)‖ ^ 2) Γ ∧
      (∫ x, g (A x) ^ 2 * Real.log (g (A x) ^ 2) ∂Γ) -
        (∫ x, g (A x) ^ 2 ∂Γ) * Real.log (∫ x, g (A x) ^ 2 ∂Γ) ≤
          2 * ∫ x, ‖(fderiv ℝ (fun y => g (A y)) x).comp
            (NlsGge.Probability.cameronMartinInclusion Γ)‖ ^ 2 ∂Γ)
    (d : ℕ) (A : E →L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ 1 g)
    (hb : ∃ B : ℝ, ∀ x : E, |g (A x)| ≤ B)
    (hd : ∃ D : ℝ, ∀ x : E, ‖fderiv ℝ (fun y => g (A y)) x‖ ≤ D)
    (hJ : 0 < ∫ x, g (A x) ^ 2 ∂Γ) :
    (∫ x, (g (A x) ^ 2 / (∫ y, g (A y) ^ 2 ∂Γ)) *
      Real.log (g (A x) ^ 2 / (∫ y, g (A y) ^ 2 ∂Γ)) ∂Γ) ≤
        2 / (∫ x, g (A x) ^ 2 ∂Γ) * ∫ x,
          ‖(fderiv ℝ (fun y => g (A y)) x).comp
            (NlsGge.Probability.cameronMartinInclusion Γ)‖ ^ 2 ∂Γ := by
  obtain ⟨hi, hlog, _, hbound⟩ := hLSI d A g hg hb hd
  exact (normalized_weight_entropy_le Γ (fun x => sq_nonneg _) hi hlog hJ hbound).2

end NlsGge.Specification

end
end HelperInline3

/-! Formal statement. -/
set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace NlsGge.Specification.SP09R1

/-- The conditional image `Γ^e ∘ Y(e,·)⁻¹` of the fibre law under `Y` (source :597-598, "its conditional image under `Γ^e`"). -/
noncomputable def conditionalImage {E V H : Type*} [MeasurableSpace E] [MeasurableSpace V] [MeasurableSpace H]
    (Γ : Kernel E V) (Y : E × V → H) (e : E) : Measure H :=
  (Γ e).map (fun v => Y (e, v))

/-- The mean `m(e)` of the conditional image (source :598 "with mean `m(e)`"; proof :626-627: the mean is the Bochner integral of the
Hilbert-valued Gaussian image against the kernel, and zero where that integral does not exist). -/
noncomputable def conditionalMean {E V H : Type*} [MeasurableSpace E] [MeasurableSpace V] [MeasurableSpace H]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Γ : Kernel E V) (Y : E × V → H) (e : E) : H :=
  ∫ h, h ∂(conditionalImage Γ Y e)

/-- The CENTERED image `h ↦ h - m(e)`: Mathlib's `covarianceOperator` is the uncentered second-moment operator, so the covariance
`C_e` of the source is that of the centered image (the Mathlib bilinear form `covarianceBilin` is centered). -/
noncomputable def centeredImage {E V H : Type*} [MeasurableSpace E] [MeasurableSpace V] [MeasurableSpace H]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Γ : Kernel E V) (Y : E × V → H) (e : E) : Measure H :=
  (conditionalImage Γ Y e).map (fun h => h - conditionalMean Γ Y e)

/-- The unnormalized weight integral `Z(e) = ∫ e^{-F(Y(e,v))} Γ^e(dv)` as a NONNEGATIVE EXTENDED integral (the integrand is positive,
so `Z(e) < ∞` is exactly integrability; the real integral is used only after this, per AGENTS.md). -/
noncomputable def normalizer {E V H : Type*} [MeasurableSpace E] [MeasurableSpace V]
    (Γ : Kernel E V) (Y : E × V → H) (F : H → ℝ) (e : E) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (Real.exp (-F (Y (e, v)))) ∂(Γ e)

/-- `Λ(de,dv) = π(de) Γ^e(dv)` (source :613). -/
noncomputable def replacementJoint {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]
    (π : Measure E) (Γ : Kernel E V) : Measure (E × V) :=
  π.compProd Γ

/-- `P(de,dv) = π(de) Z(e)⁻¹ e^{-F(Y(e,v))} Γ^e(dv)` (source :614), with `Z` the extended normalizer.  The division is the extended
division; it is only ever applied off the exceptional `π`-null set where `0 < Z < ∞`. -/
noncomputable def normalizedJoint {E V H : Type*} [MeasurableSpace E] [MeasurableSpace V]
    (π : Measure E) (Γ : Kernel E V) (Y : E × V → H) (F : H → ℝ) : Measure (E × V) :=
  (π.compProd Γ).withDensity
    (fun z => ENNReal.ofReal (Real.exp (-F (Y z))) / normalizer Γ Y F z.1)

/-- Formal statement. -/
def uniformMutualACWithProbabilityProofs {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (P Q : ∀ i, Measure (α i))
    (hP : ∀ i, IsProbabilityMeasure (P i)) (hQ : ∀ i, IsProbabilityMeasure (Q i))
    (modulus : ℝ → ℝ) : Prop :=
  letI : ∀ i, IsProbabilityMeasure (P i) := hP
  letI : ∀ i, IsProbabilityMeasure (Q i) := hQ
  NlsGge.Probability.UniformMutualAC P Q modulus


end NlsGge.Specification.SP09R1

open MeasureTheory Filter Set Topology

namespace NlsGge.Specification.SP09R1

/-- the modulus built from the affine constants `c` -/
noncomputable def affineModulus (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  min 1 (⨅ ε : {ε : ℝ // 0 < ε}, c ε.1 * x + ε.1)

section
variable (c : ℝ → ℝ) (hc : ∀ ε, 0 < ε → 0 ≤ c ε)

theorem affine_term_nonneg (hc : ∀ ε, 0 < ε → 0 ≤ c ε) {x : ℝ} (hx : 0 ≤ x) (ε : {ε : ℝ // 0 < ε}) :
    0 ≤ c ε.1 * x + ε.1 :=
  add_nonneg (mul_nonneg (hc _ ε.2) hx) ε.2.le

theorem affine_bddBelow (hc : ∀ ε, 0 < ε → 0 ≤ c ε) {x : ℝ} (hx : 0 ≤ x) :
    BddBelow (Set.range fun ε : {ε : ℝ // 0 < ε} => c ε.1 * x + ε.1) :=
  ⟨0, by rintro _ ⟨e, rfl⟩; exact affine_term_nonneg c hc hx e⟩

theorem affineModulus_nonneg (hc : ∀ ε, 0 < ε → 0 ≤ c ε) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ affineModulus c x :=
  le_min zero_le_one (le_ciInf fun ε => affine_term_nonneg c hc hx ε)

theorem affineModulus_le_one (x : ℝ) : affineModulus c x ≤ 1 := min_le_left _ _

theorem affineModulus_le_term (hc : ∀ ε, 0 < ε → 0 ≤ c ε) {x : ℝ} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    affineModulus c x ≤ c ε * x + ε :=
  (min_le_right _ _).trans (ciInf_le (affine_bddBelow c hc hx) ⟨ε, hε⟩)

/-- any `v ≤ 1` which is below every affine term is below the modulus. -/
theorem le_affineModulus {x v : ℝ} (hv1 : v ≤ 1) (h : ∀ ε : ℝ, 0 < ε → v ≤ c ε * x + ε) :
    v ≤ affineModulus c x :=
  le_min hv1 (le_ciInf fun ε => h ε.1 ε.2)

theorem isMutualACModulus_affine (hc : ∀ ε, 0 < ε → 0 ≤ c ε) :
    NlsGge.Probability.IsMutualACModulus (affineModulus c) where
  mono := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    refine min_le_min_left _ ?_
    exact ciInf_mono (affine_bddBelow c hc hx0) fun ε =>
      add_le_add_left (mul_le_mul_of_nonneg_left hxy (hc _ ε.2)) _
  mem := fun t ht => ⟨affineModulus_nonneg c hc ht.1, affineModulus_le_one c t⟩
  zero := by
    refine le_antisymm ?_ (affineModulus_nonneg c hc le_rfl)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := affineModulus_le_term c hc (le_refl (0 : ℝ)) hδ
    simpa using this
  tendsto_zero := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact lt_of_lt_of_le ha (affineModulus_nonneg c hc (le_of_lt (mem_Ioi.mp hx)))
    · have hu : 0 < a / (2 * (c (a / 2) + 1)) := by
        have := hc (a / 2) (by linarith)
        positivity
      filter_upwards [Ioo_mem_nhdsGT hu] with x hx
      have hx0 : 0 ≤ x := hx.1.le
      refine lt_of_le_of_lt (affineModulus_le_term c hc hx0 (show 0 < a / 2 by linarith)) ?_
      have hcp := hc (a / 2) (by linarith)
      have h1 : x * (2 * (c (a / 2) + 1)) < a := by
        have := hx.2
        rwa [lt_div_iff₀ (by positivity)] at this
      nlinarith [mul_nonneg hcp hx0]

end

/-- MODQ: a uniform mutual absolute-continuity modulus from affine two-sided bounds. -/
theorem exists_uniformMutualAC_of_affine {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (P Q : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (c : ℝ → ℝ) (hc : ∀ ε, 0 < ε → 0 ≤ c ε)
    (hPQ : ∀ ε, 0 < ε → ∀ i (D : Set (α i)), MeasurableSet D → (P i).real D ≤ c ε * (Q i).real D + ε)
    (hQP : ∀ ε, 0 < ε → ∀ i (D : Set (α i)), MeasurableSet D → (Q i).real D ≤ c ε * (P i).real D + ε) :
    NlsGge.Probability.UniformMutualAC P Q (affineModulus c) := by
  refine ⟨isMutualACModulus_affine c hc, fun i D hD => ⟨?_, ?_⟩⟩
  · exact le_affineModulus c (measureReal_le_one) fun ε hε => hPQ ε hε i D hD
  · exact le_affineModulus c (measureReal_le_one) fun ε hε => hQP ε hε i D hD

end NlsGge.Specification.SP09R1


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NlsGge.Specification.SP09R1

section Ratio
variable {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]

/-- fiber normalizer -/
noncomputable def fibZ (Γ : Kernel E V) (w : E × V → ℝ≥0∞) (e : E) : ℝ≥0∞ := ∫⁻ v, w (e, v) ∂(Γ e)

variable (π : Measure E) [IsProbabilityMeasure π] (Γ : Kernel E V) [IsMarkovKernel Γ]
  (w : E × V → ℝ≥0∞)

theorem measurable_fibZ (hw : Measurable w) : Measurable (fibZ Γ w) :=
  hw.lintegral_kernel_prod_right'

/-- fiber normalization of the normalized density -/
theorem fiber_norm (hZ : ∀ᵐ e ∂π, 0 < fibZ Γ w e ∧ fibZ Γ w e < ⊤) :
    ∀ᵐ e ∂π, ∫⁻ v, w (e, v) / fibZ Γ w e ∂(Γ e) = 1 := by
  filter_upwards [hZ] with e he
  have : ∫⁻ v, w (e, v) / fibZ Γ w e ∂(Γ e) = (∫⁻ v, w (e, v) ∂(Γ e)) / fibZ Γ w e := by
    simp only [div_eq_mul_inv]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr he.1.ne')
  rw [this]
  exact ENNReal.div_self he.1.ne' he.2.ne


/-- the normalized joint law -/
noncomputable def normJoint : Measure (E × V) :=
  (π.compProd Γ).withDensity (fun z => w z / fibZ Γ w z.1)

theorem compProd_fst_preimage {S : Set E} (hS : MeasurableSet S) :
    (π.compProd Γ) (Prod.fst ⁻¹' S) = π S := by
  have : (Prod.fst ⁻¹' S : Set (E × V)) = S ×ˢ Set.univ := by ext; simp
  rw [this, Measure.compProd_apply_prod hS MeasurableSet.univ]
  simp

theorem normJoint_fst_preimage (hw : Measurable w) (hZ : ∀ᵐ e ∂π, 0 < fibZ Γ w e ∧ fibZ Γ w e < ⊤)
    {S : Set E} (hS : MeasurableSet S) : normJoint π Γ w (Prod.fst ⁻¹' S) = π S := by
  have hgm : Measurable (fun z : E × V => w z / fibZ Γ w z.1) :=
    hw.div (measurable_fibZ Γ w hw |>.comp measurable_fst)
  unfold normJoint
  rw [withDensity_apply _ (measurable_fst hS), ← lintegral_indicator (measurable_fst hS),
    Measure.lintegral_compProd (hgm.indicator (measurable_fst hS))]
  have hae := fiber_norm π Γ w hZ
  have : ∀ᵐ a ∂π, ∫⁻ b, (Prod.fst ⁻¹' S).indicator (fun z => w z / fibZ Γ w z.1) (a, b) ∂(Γ a)
      = S.indicator 1 a := by
    filter_upwards [hae] with a ha
    by_cases haS : a ∈ S
    · have hind : ∀ b, (Prod.fst ⁻¹' S).indicator (fun z => w z / fibZ Γ w z.1) (a, b)
          = w (a, b) / fibZ Γ w a := fun b => Set.indicator_of_mem (show (a, b) ∈ Prod.fst ⁻¹' S from haS) _
      simp only [hind, Set.indicator_of_mem haS, Pi.one_apply]
      exact ha
    · have hind : ∀ b, (Prod.fst ⁻¹' S).indicator (fun z => w z / fibZ Γ w z.1) (a, b) = 0 :=
        fun b => Set.indicator_of_notMem (show (a, b) ∉ Prod.fst ⁻¹' S from haS) _
      simp only [hind, lintegral_zero, Set.indicator_of_notMem haS]
  rw [lintegral_congr_ae this, lintegral_indicator_one hS]

theorem isProbabilityMeasure_normJoint (hw : Measurable w)
    (hZ : ∀ᵐ e ∂π, 0 < fibZ Γ w e ∧ fibZ Γ w e < ⊤) : IsProbabilityMeasure (normJoint π Γ w) := by
  refine ⟨?_⟩
  have := normJoint_fst_preimage π Γ w hw hZ (S := Set.univ) MeasurableSet.univ
  simpa using this

/-- section function measurability -/
theorem measurable_section {α : Type*} [MeasurableSpace α] {f : E × V → α} (hf : Measurable f) (e : E) :
    Measurable fun v => f (e, v) := hf.comp measurable_prodMk_left

theorem le_two_mul_of_inv {a c : ℝ≥0∞} (h : 2⁻¹ * a ≤ c) : a ≤ 2 * c := by
  calc a = 2 * (2⁻¹ * a) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * c := by gcongr

/-- `Z = I + J` for a measurable splitting set. -/
theorem fibZ_split (hw : Measurable w) {B : Set (E × V)} (hB : MeasurableSet B) (e : E) :
    fibZ Γ w e = (∫⁻ v, B.indicator w (e, v) ∂(Γ e)) + ∫⁻ v, Bᶜ.indicator w (e, v) ∂(Γ e) := by
  unfold fibZ
  rw [← lintegral_add_left (measurable_section (hw.indicator hB) e)]
  refine lintegral_congr fun v => ?_
  by_cases h : (e, v) ∈ B
  · simp [Set.indicator_of_mem h, h]
  · simp [Set.indicator_of_notMem h, h]

/-- the P-fibre mass of the complement of `B` -/
noncomputable def inP (B : Set (E × V)) (e : E) : ℝ≥0∞ :=
  ∫⁻ v, Bᶜ.indicator (fun z => w z / fibZ Γ w z.1) (e, v) ∂(Γ e)

theorem inP_eq (hw : Measurable w) {B : Set (E × V)} (hB : MeasurableSet B) (e : E) :
    inP Γ w B e = (∫⁻ v, Bᶜ.indicator w (e, v) ∂(Γ e)) / fibZ Γ w e := by
  unfold inP
  have : ∀ v, Bᶜ.indicator (fun z => w z / fibZ Γ w z.1) (e, v) = Bᶜ.indicator w (e, v) * (fibZ Γ w e)⁻¹ := by
    intro v
    by_cases h : (e, v) ∈ Bᶜ
    · simp [Set.indicator_of_mem h, div_eq_mul_inv]
    · simp [Set.indicator_of_notMem h]
  simp_rw [this]
  rw [div_eq_mul_inv]
  exact lintegral_mul_const _ (measurable_section (hw.indicator hB.compl) e)

theorem measurable_inP (hw : Measurable w) {B : Set (E × V)} (hB : MeasurableSet B) :
    Measurable (inP Γ w B) := by
  have hgm : Measurable (fun z : E × V => w z / fibZ Γ w z.1) :=
    hw.div (measurable_fibZ Γ w hw |>.comp measurable_fst)
  exact (hgm.indicator hB.compl).lintegral_kernel_prod_right'

theorem normJoint_compl (hw : Measurable w) {B : Set (E × V)} (hB : MeasurableSet B) :
    normJoint π Γ w Bᶜ = ∫⁻ e, inP Γ w B e ∂π := by
  have hgm : Measurable (fun z : E × V => w z / fibZ Γ w z.1) :=
    hw.div (measurable_fibZ Γ w hw |>.comp measurable_fst)
  unfold normJoint
  rw [withDensity_apply _ hB.compl, ← lintegral_indicator hB.compl,
    Measure.lintegral_compProd (hgm.indicator hB.compl)]
  rfl

theorem compProd_compl {B : Set (E × V)} (hB : MeasurableSet B) :
    (π.compProd Γ) Bᶜ = ∫⁻ e, Γ e (Prod.mk e ⁻¹' Bᶜ) ∂π :=
  Measure.compProd_apply hB.compl

theorem measurable_secMeas {B : Set (E × V)} (hB : MeasurableSet B) :
    Measurable fun e => Γ e (Prod.mk e ⁻¹' B) := Kernel.measurable_kernel_prodMk_left hB

theorem markov_two (f : E → ℝ≥0∞) (hf : Measurable f) :
    π {e | 2⁻¹ ≤ f e} ≤ 2 * ∫⁻ e, f e ∂π :=
  le_two_mul_of_inv (mul_meas_ge_le_lintegral₀ hf.aemeasurable 2⁻¹)

/-- pointwise consequences of the two "good exterior" conditions (source :765-775) -/
theorem good_exterior_bounds (hw : Measurable w) {B : Set (E × V)} (hB : MeasurableSet B)
    {lo hi : ℝ≥0∞} (hlo : lo ≠ 0) (hlo' : lo ≠ ⊤) (hhi : hi ≠ ⊤)
    (hwB : ∀ z ∈ B, lo ≤ w z ∧ w z ≤ hi) (e : E) (hZ0 : 0 < fibZ Γ w e) (hZt : fibZ Γ w e < ⊤)
    (hP : inP Γ w B e < 2⁻¹) (hG : Γ e (Prod.mk e ⁻¹' Bᶜ) < 2⁻¹) :
    lo ≤ 2 * fibZ Γ w e ∧ fibZ Γ w e ≤ 2 * hi := by
  set Z := fibZ Γ w e with hZdef
  set Ib := ∫⁻ v, B.indicator w (e, v) ∂(Γ e) with hIb
  set Jb := ∫⁻ v, Bᶜ.indicator w (e, v) ∂(Γ e) with hJb
  have hsplit : Z = Ib + Jb := fibZ_split Γ w hw hB e
  have hsecB : MeasurableSet (Prod.mk e ⁻¹' B) := measurable_prodMk_left hB
  have hcompl : Prod.mk e ⁻¹' Bᶜ = (Prod.mk e ⁻¹' B)ᶜ := Set.preimage_compl
  have hone : Γ e (Prod.mk e ⁻¹' B) + Γ e (Prod.mk e ⁻¹' Bᶜ) = 1 := by
    rw [hcompl, measure_add_measure_compl hsecB, measure_univ]
  have hbB : 2⁻¹ < Γ e (Prod.mk e ⁻¹' B) := by
    by_contra hcon
    push Not at hcon
    have : Γ e (Prod.mk e ⁻¹' B) + Γ e (Prod.mk e ⁻¹' Bᶜ) < 2⁻¹ + 2⁻¹ :=
      ENNReal.add_lt_add_of_le_of_lt (by simp) hcon hG
    rw [hone, ENNReal.inv_two_add_inv_two] at this
    exact lt_irrefl _ this
  -- lower and upper bounds for Ib
  have hIb_lo : lo * Γ e (Prod.mk e ⁻¹' B) ≤ Ib := by
    calc lo * Γ e (Prod.mk e ⁻¹' B) = ∫⁻ v, (Prod.mk e ⁻¹' B).indicator (fun _ => lo) v ∂(Γ e) := by
          rw [lintegral_indicator_const hsecB]
      _ ≤ Ib := by
          refine lintegral_mono fun v => ?_
          by_cases h : v ∈ Prod.mk e ⁻¹' B
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (e, v) ∈ B from h)]
            exact (hwB _ h).1
          · simp [Set.indicator_of_notMem h]
  have hIb_hi : Ib ≤ hi := by
    calc Ib ≤ ∫⁻ v, (Prod.mk e ⁻¹' B).indicator (fun _ => hi) v ∂(Γ e) := by
          refine lintegral_mono fun v => ?_
          by_cases h : v ∈ Prod.mk e ⁻¹' B
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (e, v) ∈ B from h)]
            exact (hwB _ h).2
          · simp [Set.indicator_of_notMem (show (e, v) ∉ B from h)]
      _ = hi * Γ e (Prod.mk e ⁻¹' B) := by rw [lintegral_indicator_const hsecB]
      _ ≤ hi * 1 := by gcongr; exact prob_le_one
      _ = hi := mul_one _
  have hJlt : Jb < 2⁻¹ * Z := by
    rw [inP_eq Γ w hw hB, ENNReal.div_lt_iff (Or.inl hZ0.ne') (Or.inl hZt.ne)] at hP
    simpa [mul_comm] using hP
  have hZlt : Z < 2 * Ib := by
    by_contra hcon
    push Not at hcon
    have hIle : Ib ≤ 2⁻¹ * Z := by
      have : 2⁻¹ * (2 * Ib) ≤ 2⁻¹ * Z := by gcongr
      rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at this
    have hIbt : Ib ≠ ⊤ := ne_top_of_le_ne_top hhi hIb_hi
    have := ENNReal.add_lt_add_of_le_of_lt hIbt hIle hJlt
    rw [← hsplit, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul] at this
    exact lt_irrefl _ this
  constructor
  · have h1 : lo * 2⁻¹ ≤ Z := by
      calc lo * 2⁻¹ ≤ lo * Γ e (Prod.mk e ⁻¹' B) := by gcongr
        _ ≤ Ib := hIb_lo
        _ ≤ Z := by rw [hsplit]; exact le_self_add
    have : lo = 2 * (lo * 2⁻¹) := by
      rw [mul_comm lo, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [this]; gcongr
  · calc Z ≤ 2 * Ib := hZlt.le
      _ ≤ 2 * hi := by gcongr

/-- THE RATIO LEMMA (source :749-790): on the ball `B` the weight `w` is between `lo` and `hi`; then both laws
dominate each other up to the constant `C = 2 hi / lo` and an additive error `3 (P Bᶜ + Λ Bᶜ)`. -/
theorem ratio_affine (hw : Measurable w) (hZ : ∀ᵐ e ∂π, 0 < fibZ Γ w e ∧ fibZ Γ w e < ⊤)
    {B : Set (E × V)} (hB : MeasurableSet B) {lo hi : ℝ≥0∞} (hlo : lo ≠ 0) (hlo' : lo ≠ ⊤) (hhi : hi ≠ ⊤)
    (hwB : ∀ z ∈ B, lo ≤ w z ∧ w z ≤ hi) (D : Set (E × V)) (hD : MeasurableSet D) :
    normJoint π Γ w D ≤ (2 * hi / lo) * (π.compProd Γ) D
        + 3 * (normJoint π Γ w Bᶜ + (π.compProd Γ) Bᶜ) ∧
    (π.compProd Γ) D ≤ (2 * hi / lo) * normJoint π Γ w D
        + 3 * (normJoint π Γ w Bᶜ + (π.compProd Γ) Bᶜ) := by
  set C : ℝ≥0∞ := 2 * hi / lo with hC
  have hCt : C ≠ ⊤ := by
    rw [hC]; exact ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) hhi) hlo
  have hrm : Measurable (fun z : E × V => w z / fibZ Γ w z.1) :=
    hw.div (measurable_fibZ Γ w hw |>.comp measurable_fst)
  set T : Set E := {e | 2⁻¹ ≤ inP Γ w B e} ∪ {e | 2⁻¹ ≤ Γ e (Prod.mk e ⁻¹' Bᶜ)} with hTdef
  have hT : MeasurableSet T :=
    (measurableSet_le measurable_const (measurable_inP Γ w hw hB)).union
      (measurableSet_le measurable_const (measurable_secMeas Γ hB.compl))
  set N : Set E := {e | ¬ (0 < fibZ Γ w e ∧ fibZ Γ w e < ⊤)} with hNdef
  have hNm : MeasurableSet N := by
    have := measurable_fibZ Γ w hw
    exact (((measurableSet_lt measurable_const this).inter
      (measurableSet_lt this measurable_const))).compl
  have hN0 : π N = 0 := ae_iff.mp hZ
  set S : Set E := T ∪ N with hS
  have hSm : MeasurableSet S := hT.union hNm
  set Good : Set (E × V) := B ∩ Prod.fst ⁻¹' Sᶜ with hGood
  have hGm : MeasurableSet Good := hB.inter (measurable_fst hSm.compl)
  -- pointwise bounds on Good
  have hgood : ∀ z ∈ Good, w z / fibZ Γ w z.1 ≤ C ∧ 1 ≤ C * (w z / fibZ Γ w z.1) := by
    intro z hz
    obtain ⟨hzB, hzS⟩ := hz
    have hzS' : z.1 ∉ T ∪ N := hzS
    have hzT : z.1 ∉ T := fun h => hzS' (Or.inl h)
    have hzN : z.1 ∉ N := fun h => hzS' (Or.inr h)
    have hZ0 : 0 < fibZ Γ w z.1 := by
      by_contra h; exact hzN (fun h2 => h h2.1)
    have hZt : fibZ Γ w z.1 < ⊤ := by
      by_contra h; exact hzN (fun h2 => h h2.2)
    have hP : inP Γ w B z.1 < 2⁻¹ := by
      by_contra h; exact hzT (Or.inl (not_lt.mp h))
    have hG : Γ z.1 (Prod.mk z.1 ⁻¹' Bᶜ) < 2⁻¹ := by
      by_contra h; exact hzT (Or.inr (not_lt.mp h))
    obtain ⟨hlZ, hZh⟩ := good_exterior_bounds Γ w hw hB hlo hlo' hhi hwB z.1 hZ0 hZt hP hG
    obtain ⟨hlw, hwh⟩ := hwB z hzB
    set r := w z / fibZ Γ w z.1 with hr
    have hrZ : r * fibZ Γ w z.1 = w z := ENNReal.div_mul_cancel hZ0.ne' hZt.ne
    constructor
    · rw [hC]
      refine (ENNReal.le_div_iff_mul_le (Or.inl hlo) (Or.inl hlo')).2 ?_
      calc r * lo ≤ r * (2 * fibZ Γ w z.1) := by gcongr
        _ = 2 * (r * fibZ Γ w z.1) := by ring
        _ = 2 * w z := by rw [hrZ]
        _ ≤ 2 * hi := by gcongr
    · have h1 : lo ≤ 2 * hi * r := by
        calc lo ≤ w z := hlw
          _ = r * fibZ Γ w z.1 := hrZ.symm
          _ ≤ r * (2 * hi) := by gcongr
          _ = 2 * hi * r := mul_comm _ _
      calc (1 : ℝ≥0∞) = lo / lo := (ENNReal.div_self hlo hlo').symm
        _ ≤ (2 * hi * r) / lo := ENNReal.div_le_div_right h1 lo
        _ = C * r := by rw [hC, div_eq_mul_inv, div_eq_mul_inv]; ring
  -- masses of the bad parts
  have hπT : π T ≤ 2 * (normJoint π Γ w Bᶜ + (π.compProd Γ) Bᶜ) := by
    have h1 : π {e | 2⁻¹ ≤ inP Γ w B e} ≤ 2 * normJoint π Γ w Bᶜ := by
      rw [normJoint_compl π Γ w hw hB]
      exact markov_two π _ (measurable_inP Γ w hw hB)
    have h2 : π {e | 2⁻¹ ≤ Γ e (Prod.mk e ⁻¹' Bᶜ)} ≤ 2 * (π.compProd Γ) Bᶜ := by
      rw [compProd_compl π Γ hB]
      exact markov_two π _ (measurable_secMeas Γ hB.compl)
    calc π T ≤ π {e | 2⁻¹ ≤ inP Γ w B e} + π {e | 2⁻¹ ≤ Γ e (Prod.mk e ⁻¹' Bᶜ)} := measure_union_le _ _
      _ ≤ 2 * normJoint π Γ w Bᶜ + 2 * (π.compProd Γ) Bᶜ := add_le_add h1 h2
      _ = 2 * (normJoint π Γ w Bᶜ + (π.compProd Γ) Bᶜ) := by ring
  have hπS : π S ≤ π T := by
    calc π S ≤ π T + π N := measure_union_le _ _
      _ = π T := by rw [hN0, add_zero]
  have hbadsub : Goodᶜ ⊆ Bᶜ ∪ Prod.fst ⁻¹' S := by
    intro z hz
    by_cases hzB : z ∈ B
    · right
      by_contra hcon
      exact hz ⟨hzB, fun h => hcon h⟩
    · left; exact hzB
  have hPbad : normJoint π Γ w Goodᶜ ≤ normJoint π Γ w Bᶜ + π T := by
    calc normJoint π Γ w Goodᶜ ≤ normJoint π Γ w (Bᶜ ∪ Prod.fst ⁻¹' S) := measure_mono hbadsub
      _ ≤ normJoint π Γ w Bᶜ + normJoint π Γ w (Prod.fst ⁻¹' S) := measure_union_le _ _
      _ = normJoint π Γ w Bᶜ + π S := by rw [normJoint_fst_preimage π Γ w hw hZ hSm]
      _ ≤ normJoint π Γ w Bᶜ + π T := by gcongr
  have hΛbad : (π.compProd Γ) Goodᶜ ≤ (π.compProd Γ) Bᶜ + π T := by
    calc (π.compProd Γ) Goodᶜ ≤ (π.compProd Γ) (Bᶜ ∪ Prod.fst ⁻¹' S) := measure_mono hbadsub
      _ ≤ (π.compProd Γ) Bᶜ + (π.compProd Γ) (Prod.fst ⁻¹' S) := measure_union_le _ _
      _ = (π.compProd Γ) Bᶜ + π S := by rw [compProd_fst_preimage π Γ hSm]
      _ ≤ (π.compProd Γ) Bᶜ + π T := by gcongr
  -- the two good-part comparisons
  have hDG : MeasurableSet (D ∩ Good) := hD.inter hGm
  have hPgood : normJoint π Γ w (D ∩ Good) ≤ C * (π.compProd Γ) D := by
    unfold normJoint
    rw [withDensity_apply _ hDG]
    calc ∫⁻ z in D ∩ Good, w z / fibZ Γ w z.1 ∂(π.compProd Γ)
        ≤ ∫⁻ z in D ∩ Good, C ∂(π.compProd Γ) :=
          setLIntegral_mono' hDG fun z hz => (hgood z hz.2).1
      _ = C * (π.compProd Γ) (D ∩ Good) := by rw [setLIntegral_const, mul_comm]
      _ ≤ C * (π.compProd Γ) D := by gcongr; exact Set.inter_subset_left
  have hΛgood : (π.compProd Γ) (D ∩ Good) ≤ C * normJoint π Γ w D := by
    have h1 : (π.compProd Γ) (D ∩ Good) = ∫⁻ z in D ∩ Good, 1 ∂(π.compProd Γ) := by
      rw [setLIntegral_const, one_mul]
    rw [h1]
    calc ∫⁻ z in D ∩ Good, 1 ∂(π.compProd Γ)
        ≤ ∫⁻ z in D ∩ Good, C * (w z / fibZ Γ w z.1) ∂(π.compProd Γ) :=
          setLIntegral_mono' hDG fun z hz => (hgood z hz.2).2
      _ = C * ∫⁻ z in D ∩ Good, w z / fibZ Γ w z.1 ∂(π.compProd Γ) :=
          lintegral_const_mul' _ _ hCt
      _ = C * normJoint π Γ w (D ∩ Good) := by
          unfold normJoint; rw [withDensity_apply _ hDG]
      _ ≤ C * normJoint π Γ w D := by gcongr; exact Set.inter_subset_left
  have hsplitP : normJoint π Γ w D ≤ normJoint π Γ w (D ∩ Good) + normJoint π Γ w Goodᶜ := by
    calc normJoint π Γ w D ≤ normJoint π Γ w ((D ∩ Good) ∪ Goodᶜ) := by
          refine measure_mono fun z hz => ?_
          by_cases h : z ∈ Good
          · left; exact ⟨hz, h⟩
          · right; exact h
      _ ≤ _ := measure_union_le _ _
  have hsplitΛ : (π.compProd Γ) D ≤ (π.compProd Γ) (D ∩ Good) + (π.compProd Γ) Goodᶜ := by
    calc (π.compProd Γ) D ≤ (π.compProd Γ) ((D ∩ Good) ∪ Goodᶜ) := by
          refine measure_mono fun z hz => ?_
          by_cases h : z ∈ Good
          · left; exact ⟨hz, h⟩
          · right; exact h
      _ ≤ _ := measure_union_le _ _
  set X := normJoint π Γ w Bᶜ with hX
  set Y := (π.compProd Γ) Bᶜ with hY
  constructor
  · calc normJoint π Γ w D ≤ C * (π.compProd Γ) D + (X + π T) := by
          calc _ ≤ _ := hsplitP
            _ ≤ C * (π.compProd Γ) D + (X + π T) := add_le_add hPgood hPbad
      _ ≤ C * (π.compProd Γ) D + 3 * (X + Y) := by
          gcongr
          calc X + π T ≤ X + 2 * (X + Y) := by gcongr
            _ ≤ 3 * (X + Y) := by
              calc X + 2 * (X + Y) ≤ (X + Y) + 2 * (X + Y) := by gcongr; exact le_self_add
                _ = 3 * (X + Y) := by ring
  · calc (π.compProd Γ) D ≤ C * normJoint π Γ w D + (Y + π T) := by
          calc _ ≤ _ := hsplitΛ
            _ ≤ C * normJoint π Γ w D + (Y + π T) := add_le_add hΛgood hΛbad
      _ ≤ C * normJoint π Γ w D + 3 * (X + Y) := by
          gcongr
          calc Y + π T ≤ Y + 2 * (X + Y) := by gcongr
            _ ≤ 3 * (X + Y) := by
              calc Y + 2 * (X + Y) ≤ (X + Y) + 2 * (X + Y) := by gcongr; exact le_add_self
                _ = 3 * (X + Y) := by ring

end Ratio

end NlsGge.Specification.SP09R1

namespace NlsGge.Specification.SP09R1
open scoped NNReal

/-- real constant `2 exp(2M)` from the ENNReal ratio constant -/
theorem ratio_const_toReal (M : ℝ) :
    (2 * ENNReal.ofReal (Real.exp M) / ENNReal.ofReal (Real.exp (-M))).toReal = 2 * Real.exp (2 * M) := by
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.exp_pos M).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have : Real.exp (2 * M) = Real.exp M / Real.exp (-M) := by
    rw [Real.exp_neg, div_inv_eq_mul, ← Real.exp_add]; ring_nf
  rw [this]; ring

theorem toReal_affine {a b c d C : ℝ≥0∞} {ε : ℝ} (hCt : C ≠ ⊤) (hb : b ≠ ⊤)
    (hc : c < ENNReal.ofReal ε) (hd : d < ENNReal.ofReal ε)
    (h : a ≤ C * b + 3 * (c + d)) : a.toReal ≤ C.toReal * b.toReal + 6 * ε := by
  have hct : c ≠ ⊤ := hc.ne_top
  have hdt : d ≠ ⊤ := hd.ne_top
  have h3 : (3 : ℝ≥0∞) * (c + d) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hct, hdt⟩)
  have hrt : C * b + 3 * (c + d) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hCt hb, h3⟩
  have h1 := ENNReal.toReal_mono hrt h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hCt hb) h3, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add hct hdt, ENNReal.toReal_ofNat] at h1
  have hcr : c.toReal < ε := ENNReal.toReal_lt_of_lt_ofReal hc
  have hdr : d.toReal < ε := ENNReal.toReal_lt_of_lt_ofReal hd
  nlinarith

section Single
variable {E V H : Type*} [MeasurableSpace E] [MeasurableSpace V] [NormedAddCommGroup H]
  [MeasurableSpace H] [BorelSpace H]
  (π : Measure E) [IsProbabilityMeasure π] (Γ : Kernel E V) [IsMarkovKernel Γ]
  (Y : E × V → H) (hY : Measurable Y) (F : H → ℝ) (hF : Continuous F)

theorem normalizedJoint_eq_normJoint :
    normalizedJoint π Γ Y F = normJoint π Γ (fun z => ENNReal.ofReal (Real.exp (-F (Y z)))) := rfl

include hY hF

theorem measurable_weight : Measurable (fun z : E × V => ENNReal.ofReal (Real.exp (-F (Y z)))) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hF.measurable.comp hY).neg))

theorem isProbabilityMeasure_normalizedJoint
    (hZ : ∀ᵐ e ∂π, 0 < normalizer Γ Y F e ∧ normalizer Γ Y F e < ⊤) :
    IsProbabilityMeasure (normalizedJoint π Γ Y F) :=
  isProbabilityMeasure_normJoint π Γ _ (measurable_weight Y hY F hF) hZ

/-- SINGLE-INDEX AFFINE BOUNDS from tightness of `‖Y‖` under both laws at the same radius (source :749-790). -/
theorem affine_real (hZ : ∀ᵐ e ∂π, 0 < normalizer Γ Y F e ∧ normalizer Γ Y F e < ⊤)
    (R M ε : ℝ) (hbd : ∀ y : H, ‖y‖ ≤ R → |F y| ≤ M)
    (hP : normalizedJoint π Γ Y F {z | R < ‖Y z‖} < ENNReal.ofReal ε)
    (hΛ : replacementJoint π Γ {z | R < ‖Y z‖} < ENNReal.ofReal ε)
    (D : Set (E × V)) (hD : MeasurableSet D) :
    (normalizedJoint π Γ Y F D).toReal ≤ 2 * Real.exp (2 * M) * (replacementJoint π Γ D).toReal + 6 * ε ∧
    (replacementJoint π Γ D).toReal ≤ 2 * Real.exp (2 * M) * (normalizedJoint π Γ Y F D).toReal + 6 * ε := by
  set w : E × V → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-F (Y z))) with hwdef
  have hw : Measurable w := measurable_weight Y hY F hF
  have hB : MeasurableSet {z : E × V | ‖Y z‖ ≤ R} := measurableSet_le (hY.norm) measurable_const
  have hBc : ({z : E × V | ‖Y z‖ ≤ R})ᶜ = {z | R < ‖Y z‖} := by ext z; simp
  have hwB : ∀ z ∈ {z : E × V | ‖Y z‖ ≤ R},
      ENNReal.ofReal (Real.exp (-M)) ≤ w z ∧ w z ≤ ENNReal.ofReal (Real.exp M) := by
    intro z hz
    have h := hbd _ hz
    have h1 := abs_le.mp h
    refine ⟨ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h1.2])),
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h1.1]))⟩
  have hlo : ENNReal.ofReal (Real.exp (-M)) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hlo' : ENNReal.ofReal (Real.exp (-M)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hhi : ENNReal.ofReal (Real.exp M) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hZ' : ∀ᵐ e ∂π, 0 < fibZ Γ w e ∧ fibZ Γ w e < ⊤ := hZ
  obtain ⟨h1, h2⟩ := ratio_affine π Γ w hw hZ' hB hlo hlo' hhi hwB D hD
  rw [hBc] at h1 h2
  have hPe : normJoint π Γ w {z | R < ‖Y z‖} < ENNReal.ofReal ε := hP
  have hΛe : (π.compProd Γ) {z | R < ‖Y z‖} < ENNReal.ofReal ε := hΛ
  have hCt : 2 * ENNReal.ofReal (Real.exp M) / ENNReal.ofReal (Real.exp (-M)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (by norm_num) hhi) hlo
  haveI : IsProbabilityMeasure (normJoint π Γ w) := isProbabilityMeasure_normalizedJoint π Γ Y hY F hF hZ
  have hC := ratio_const_toReal M
  constructor
  · have := toReal_affine hCt (measure_ne_top (π.compProd Γ) D) hPe hΛe h1
    rwa [hC] at this
  · have := toReal_affine hCt (measure_ne_top (normJoint π Γ w) D) hPe hΛe
      (by simpa [add_comm] using h2)
    rwa [hC] at this

end Single

section Family
open scoped RealInnerProductSpace

/-- CONCLUSION 3 of SP-09 from conclusion 1 (tightness of `‖Y‖` under `Λ`) and the hypotheses (b), (c), (d). -/
theorem sp09_conclusion3
    (Bd : ℝ → ℝ)
    {ι : Type*} {E V H : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (V i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (Γ : ∀ i, Kernel (E i) (V i)) [∀ i, IsMarkovKernel (Γ i)]
    (Y : ∀ i, E i × V i → H i) (hY : ∀ i, Measurable (Y i))
    (F : ∀ i, H i → ℝ) (hFc : ∀ i, Continuous (F i))
    (hBd : ∀ (R : ℝ) (i : ι) (y : H i), ‖y‖ ≤ R → |F i y| ≤ Bd R)
    (hZ : ∀ i, ∀ᵐ e ∂(π i), 0 < normalizer (Γ i) (Y i) (F i) e ∧ normalizer (Γ i) (Y i) (F i) e < ⊤)
    (hP : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      normalizedJoint (π i) (Γ i) (Y i) (F i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε)
    (hΛ : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      replacementJoint (π i) (Γ i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε) :
    ∃ (hPprob : ∀ i, IsProbabilityMeasure (normalizedJoint (π i) (Γ i) (Y i) (F i)))
       (hΛprob : ∀ i, IsProbabilityMeasure (replacementJoint (π i) (Γ i)))
       (ω : ℝ → ℝ),
      uniformMutualACWithProbabilityProofs
        (fun i => normalizedJoint (π i) (Γ i) (Y i) (F i)) (fun i => replacementJoint (π i) (Γ i))
        hPprob hΛprob ω := by
  classical
  have hPprob : ∀ i, IsProbabilityMeasure (normalizedJoint (π i) (Γ i) (Y i) (F i)) :=
    fun i => isProbabilityMeasure_normalizedJoint (π i) (Γ i) (Y i) (hY i) (F i) (hFc i) (hZ i)
  have hΛprob : ∀ i, IsProbabilityMeasure (replacementJoint (π i) (Γ i)) :=
    fun i => by unfold replacementJoint; infer_instance
  -- radius function
  let Rf : ℝ → ℝ := fun ε =>
    if h : 0 < ε then max (Classical.choose (hP (ε / 6) (by linarith))) (Classical.choose (hΛ (ε / 6) (by linarith)))
    else 0
  have hRf : ∀ ε : ℝ, 0 < ε → ∀ i,
      normalizedJoint (π i) (Γ i) (Y i) (F i) {z | Rf ε < ‖Y i z‖} < ENNReal.ofReal (ε / 6) ∧
      replacementJoint (π i) (Γ i) {z | Rf ε < ‖Y i z‖} < ENNReal.ofReal (ε / 6) := by
    intro ε hε i
    have hRfε : Rf ε = max (Classical.choose (hP (ε / 6) (by linarith)))
        (Classical.choose (hΛ (ε / 6) (by linarith))) := by simp only [Rf, dif_pos hε]
    rw [hRfε]
    refine ⟨lt_of_le_of_lt (measure_mono ?_) (Classical.choose_spec (hP (ε / 6) (by linarith)) i),
      lt_of_le_of_lt (measure_mono ?_) (Classical.choose_spec (hΛ (ε / 6) (by linarith)) i)⟩
    · intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hz
    · intro z hz
      simp only [Set.mem_setOf_eq] at hz ⊢
      exact lt_of_le_of_lt (le_max_right _ _) hz
  let c : ℝ → ℝ := fun ε => 2 * Real.exp (2 * Bd (Rf ε))
  have hc : ∀ ε, 0 < ε → 0 ≤ c ε := fun ε _ => by positivity
  have hb : ∀ ε : ℝ, 0 < ε → ∀ i (D : Set (E i × V i)), MeasurableSet D →
      (normalizedJoint (π i) (Γ i) (Y i) (F i)).real D ≤ c ε * (replacementJoint (π i) (Γ i)).real D + ε ∧
      (replacementJoint (π i) (Γ i)).real D ≤ c ε * (normalizedJoint (π i) (Γ i) (Y i) (F i)).real D + ε := by
    intro ε hε i D hD
    obtain ⟨h1, h2⟩ := hRf ε hε i
    have := affine_real (π i) (Γ i) (Y i) (hY i) (F i) (hFc i) (hZ i) (Rf ε) (Bd (Rf ε)) (ε / 6)
      (hBd (Rf ε) i) h1 h2 D hD
    simp only [Measure.real]
    constructor <;> [have h := this.1; have h := this.2] <;> (simp only [c]; linarith)
  refine ⟨hPprob, hΛprob, affineModulus c, ?_⟩
  unfold uniformMutualACWithProbabilityProofs
  letI : ∀ i, IsProbabilityMeasure (normalizedJoint (π i) (Γ i) (Y i) (F i)) := hPprob
  letI : ∀ i, IsProbabilityMeasure (replacementJoint (π i) (Γ i)) := hΛprob
  exact exists_uniformMutualAC_of_affine _ _ c hc
    (fun ε hε i D hD => (hb ε hε i D hD).1) (fun ε hε i D hD => (hb ε hε i D hD).2)

end Family

end NlsGge.Specification.SP09R1

namespace NlsGge.Specification.SP09R1
open scoped RealInnerProductSpace

section Gauss
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

theorem integrable_inner_sub_sq (μ : Measure H) [IsGaussian μ] (x m : H) :
    Integrable (fun h => ⟪x, h - m⟫ ^ 2) μ := by
  have h1 : MemLp (fun h : H => h - m) 2 μ := (IsGaussian.memLp_two_id (μ := μ)).sub (memLp_const m)
  have h2 : MemLp (fun h : H => ⟪x, h - m⟫) 2 μ :=
    (innerSL ℝ x).comp_memLp' h1
  exact h2.integrable_sq

theorem cov_centered (μ : Measure H) [IsGaussian μ] (x : H) :
    covarianceBilin (μ.map (fun h => h - ∫ h, h ∂μ)) x x = ∫ h, ⟪x, h - ∫ h, h ∂μ⟫ ^ 2 ∂μ := by
  have hfun : (fun h : H => h - ∫ h, h ∂μ) = fun h => (-(∫ h, h ∂μ)) + h := by
    funext h; abel
  rw [hfun, covarianceBilin_map_const_add (μ := μ), covarianceBilin_apply (IsGaussian.memLp_two_id (μ := μ))]
  simp only [id, sq]

/-- a Hilbert basis of a second countable space is countable -/
theorem countable_hilbertBasis {κ : Type*} (b : HilbertBasis κ ℝ H) : Countable κ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have hex : ∀ k, ∃ d ∈ D, dist (b k) d < 1 / 2 := fun k => hDd.exists_dist_lt (b k) (by norm_num)
  choose f hfD hf using hex
  have hinj : Function.Injective fun k => (⟨f k, hfD k⟩ : D) := by
    intro k l hkl
    by_contra hne
    have hfe : f k = f l := congrArg Subtype.val hkl
    have horth := b.orthonormal
    have hn : ‖b k - b l‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, horth.1 k, horth.1 l, horth.2 hne]; norm_num
    have hd : dist (b k) (b l) < 1 := by
      calc dist (b k) (b l) ≤ dist (b k) (f k) + dist (f k) (b l) := dist_triangle _ _ _
        _ = dist (b k) (f k) + dist (b l) (f l) := by rw [hfe, dist_comm (f l) (b l)]
        _ < 1 / 2 + 1 / 2 := add_lt_add (hf k) (hf l)
        _ = 1 := by norm_num
    rw [dist_eq_norm] at hd
    nlinarith [norm_nonneg (b k - b l)]
  haveI : Countable D := hDc.to_subtype
  exact hinj.countable

/-- `∫⁻ ‖h - m‖² dμ = ∑_k Var⟨b_k, ·⟩` for a Gaussian `μ` and any Hilbert basis. -/
theorem lintegral_norm_sq_sub_mean {κ : Type*} (b : HilbertBasis κ ℝ H) (μ : Measure H) [IsGaussian μ] :
    ∫⁻ h, ENNReal.ofReal (‖h - ∫ h, h ∂μ‖ ^ 2) ∂μ =
      ∑' k, ENNReal.ofReal (covarianceBilin (μ.map (fun h => h - ∫ h, h ∂μ)) (b k) (b k)) := by
  haveI := countable_hilbertBasis b
  set m := ∫ h, h ∂μ with hm
  have hpt : ∀ h : H, ENNReal.ofReal (‖h - m‖ ^ 2) = ∑' k, ENNReal.ofReal (⟪b k, h - m⟫ ^ 2) := by
    intro h
    have hs := b.hasSum_inner_mul_inner (h - m) (h - m)
    have hnn : ∀ k, 0 ≤ ⟪b k, h - m⟫ ^ 2 := fun k => sq_nonneg _
    have hform : (fun k => ⟪h - m, b k⟫ * ⟪b k, h - m⟫) = fun k => ⟪b k, h - m⟫ ^ 2 := by
      funext k; rw [real_inner_comm, sq]
    rw [hform, real_inner_self_eq_norm_sq] at hs
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
  simp_rw [hpt]
  rw [lintegral_tsum fun k => ?_]
  · refine tsum_congr fun k => ?_
    rw [cov_centered μ (b k), ← ofReal_integral_eq_lintegral_ofReal (integrable_inner_sub_sq μ (b k) m)
      (Filter.Eventually.of_forall fun h => sq_nonneg _)]
  · exact (ENNReal.measurable_ofReal.comp
      (((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).measurable)).aemeasurable

end Gauss

end NlsGge.Specification.SP09R1

namespace NlsGge.Specification.SP09R1
open scoped RealInnerProductSpace

section Mean
variable {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- Chebyshev for a Gaussian with centred-covariance trace `≤ T₀` -/
theorem chebyshev_gauss (ν : Measure H) [IsGaussian ν] (T₀ : ℝ) {κ : Type} (b : HilbertBasis κ ℝ H)
    (hb : ∑' k, ENNReal.ofReal (covarianceBilin (ν.map (fun h => h - ∫ h, h ∂ν)) (b k) (b k)) ≤
      ENNReal.ofReal T₀) {M : ℝ} (hM : 0 < M) :
    ν {h | M / 2 < ‖h - ∫ h, h ∂ν‖} ≤ (ENNReal.ofReal ((M / 2) ^ 2))⁻¹ * ENNReal.ofReal T₀ := by
  have hint : ∫⁻ h, ENNReal.ofReal (‖h - ∫ h, h ∂ν‖ ^ 2) ∂ν ≤ ENNReal.ofReal T₀ := by
    rw [lintegral_norm_sq_sub_mean b ν]
    exact hb
  have hr : 0 < (M / 2) ^ 2 := by positivity
  have hmeas : Measurable (fun h : H => ENNReal.ofReal (‖h - ∫ h, h ∂ν‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).measurable
  have hmark := mul_meas_ge_le_lintegral₀ (μ := ν) hmeas.aemeasurable (ENNReal.ofReal ((M / 2) ^ 2))
  have hsub : {h : H | M / 2 < ‖h - ∫ h, h ∂ν‖} ⊆
      {h | ENNReal.ofReal ((M / 2) ^ 2) ≤ ENNReal.ofReal (‖h - ∫ h, h ∂ν‖ ^ 2)} := by
    intro h hh
    simp only [Set.mem_setOf_eq] at hh ⊢
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (h - ∫ h, h ∂ν)])
  have hε0 : ENNReal.ofReal ((M / 2) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  set x := ν {h | ENNReal.ofReal ((M / 2) ^ 2) ≤ ENNReal.ofReal (‖h - ∫ h, h ∂ν‖ ^ 2)} with hx
  have h1 : ν {h | M / 2 < ‖h - ∫ h, h ∂ν‖} ≤ x := measure_mono hsub
  have h2 : ENNReal.ofReal ((M / 2) ^ 2) * x ≤ ENNReal.ofReal T₀ := hmark.trans hint
  calc ν {h | M / 2 < ‖h - ∫ h, h ∂ν‖} ≤ x := h1
    _ = (ENNReal.ofReal ((M / 2) ^ 2))⁻¹ * (ENNReal.ofReal ((M / 2) ^ 2) * x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal ((M / 2) ^ 2))⁻¹ * ENNReal.ofReal T₀ := by gcongr

end Mean

/-- choice of the threshold `M` -/
theorem exists_threshold (T₀ ε R₀ : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 2 * R₀ ≤ M ∧ 0 < M ∧
      (ENNReal.ofReal ((M / 2) ^ 2))⁻¹ * ENNReal.ofReal T₀ < ENNReal.ofReal (ε / 2) := by
  set M : ℝ := max (2 * |R₀|) (8 * (|T₀| + 1) / ε + 1) with hMdef
  have hM1 : 8 * (|T₀| + 1) / ε + 1 ≤ M := le_max_right _ _
  have hMpos : 1 ≤ M := by
    have : 0 ≤ 8 * (|T₀| + 1) / ε := by positivity
    linarith
  refine ⟨M, ?_, by linarith, ?_⟩
  · have := le_max_left (2 * |R₀|) (8 * (|T₀| + 1) / ε + 1)
    have h2 : R₀ ≤ |R₀| := le_abs_self R₀
    linarith
  · have hr : 0 < (M / 2) ^ 2 := by positivity
    rw [← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 ?_
    have hT : T₀ ≤ |T₀| := le_abs_self T₀
    have hq : 8 * (|T₀| + 1) / ε ≤ M - 1 := by linarith
    have h8 : 8 * (|T₀| + 1) ≤ (M - 1) * ε := by
      rwa [div_le_iff₀ hε] at hq
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have e : ((M / 2) ^ 2)⁻¹ = 4 / M ^ 2 := by
      rw [div_pow, inv_div]; norm_num
    have : ((M / 2) ^ 2)⁻¹ * T₀ ≤ 4 * |T₀| / M ^ 2 := by
      rw [e, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg T₀]) (by positivity)
    refine lt_of_le_of_lt this ?_
    rw [div_lt_iff₀ (by positivity)]
    have habs := abs_nonneg T₀
    nlinarith [mul_pos hε (show (0:ℝ) < |T₀| + 1 by linarith)]

section Concl2
variable {E V H : Type*} [MeasurableSpace E] [MeasurableSpace V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (π : Measure E) [IsProbabilityMeasure π] (Γ : Kernel E V) [IsMarkovKernel Γ]
  (Y : E × V → H)

/-- SINGLE-INDEX conditional-mean bound (source :740-745):
`π{‖m‖ > M} ≤ Λ{‖Y‖ > M/2} + (ofReal((M/2)²))⁻¹ T₀`. -/
theorem mean_tail (hY : Measurable Y) (T₀ : ℝ)
    (hGauss : ∀ᵐ e ∂π, IsGaussian (conditionalImage Γ Y e) ∧
      (∃ (κ : Type) (b : HilbertBasis κ ℝ H),
        ∑' k, ENNReal.ofReal (covarianceBilin (centeredImage Γ Y e) (b k) (b k)) ≤ ENNReal.ofReal T₀))
    {M : ℝ} (hM : 0 < M) :
    π {e | M < ‖conditionalMean Γ Y e‖} ≤
      replacementJoint π Γ {z | M / 2 < ‖Y z‖} + (ENNReal.ofReal ((M / 2) ^ 2))⁻¹ * ENNReal.ofReal T₀ := by
  set A : Set (E × V) := {z | M / 2 < ‖Y z‖} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hY.norm
  set t : ℝ≥0∞ := (ENNReal.ofReal ((M / 2) ^ 2))⁻¹ * ENNReal.ofReal T₀ with ht
  set a : E → ℝ≥0∞ := fun e => Γ e (Prod.mk e ⁻¹' A) with ha
  have ham : Measurable a := measurable_secMeas Γ hAm
  set S' : Set E := {e | 1 ≤ a e + t} with hS'
  set Nb : Set E := {e | ¬ (IsGaussian (conditionalImage Γ Y e) ∧
      (∃ (κ : Type) (b : HilbertBasis κ ℝ H),
        ∑' k, ENNReal.ofReal (covarianceBilin (centeredImage Γ Y e) (b k) (b k)) ≤ ENNReal.ofReal T₀))} with hNb
  have hNb0 : π Nb = 0 := ae_iff.mp hGauss
  have hsub : {e | M < ‖conditionalMean Γ Y e‖} ⊆ S' ∪ Nb := by
    intro e he
    by_cases hn : e ∈ Nb
    · exact Or.inr hn
    · left
      have hg : IsGaussian (conditionalImage Γ Y e) ∧
          (∃ (κ : Type) (b : HilbertBasis κ ℝ H),
            ∑' k, ENNReal.ofReal (covarianceBilin (centeredImage Γ Y e) (b k) (b k)) ≤ ENNReal.ofReal T₀) :=
        not_not.mp hn
      obtain ⟨hGe, κ, b, hb⟩ := hg
      simp only [Set.mem_setOf_eq] at he
      have hcheb := chebyshev_gauss (conditionalImage Γ Y e) T₀ b hb hM
      set m := conditionalMean Γ Y e with hm
      have hsecm : Measurable fun v => Y (e, v) := measurable_section hY e
      have hBm : MeasurableSet {v | M / 2 < ‖Y (e, v) - m‖} :=
        measurableSet_lt measurable_const (hsecm.sub_const m).norm
      have hmap : Γ e {v | M / 2 < ‖Y (e, v) - m‖} ≤ t := by
        have hset : MeasurableSet {h : H | M / 2 < ‖h - ∫ h, h ∂(conditionalImage Γ Y e)‖} :=
          measurableSet_lt measurable_const
            (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
        have : conditionalImage Γ Y e {h | M / 2 < ‖h - ∫ h, h ∂(conditionalImage Γ Y e)‖} =
            Γ e {v | M / 2 < ‖Y (e, v) - m‖} :=
          Measure.map_apply (μ := Γ e) hsecm hset
        rw [← this]; exact hcheb
      have hcover : (Set.univ : Set V) ⊆ Prod.mk e ⁻¹' A ∪ {v | M / 2 < ‖Y (e, v) - m‖} := by
        intro v _
        by_contra hv
        simp only [Set.mem_union, Set.mem_preimage, hA, Set.mem_setOf_eq, not_or, not_lt] at hv
        have : ‖m‖ ≤ ‖Y (e, v)‖ + ‖Y (e, v) - m‖ := by
          calc ‖m‖ = ‖Y (e, v) - (Y (e, v) - m)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖Y (e, v)‖ + ‖Y (e, v) - m‖ := norm_sub_le _ _
        linarith [hv.1, hv.2]
      calc (1 : ℝ≥0∞) = Γ e Set.univ := (measure_univ).symm
        _ ≤ Γ e (Prod.mk e ⁻¹' A ∪ {v | M / 2 < ‖Y (e, v) - m‖}) := measure_mono hcover
        _ ≤ a e + t := (measure_union_le _ _).trans (add_le_add le_rfl hmap)
  have hS'm : MeasurableSet S' := measurableSet_le measurable_const (ham.add measurable_const)
  have hmark : π S' ≤ replacementJoint π Γ A + t := by
    have hfm : Measurable (fun e => a e + t) := ham.add measurable_const
    have h1 := mul_meas_ge_le_lintegral₀ (μ := π) (f := fun e => a e + t) hfm.aemeasurable (1 : ℝ≥0∞)
    rw [one_mul] at h1
    refine h1.trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    have : replacementJoint π Γ A = ∫⁻ e, a e ∂π := Measure.compProd_apply hAm
    rw [this]
  calc π {e | M < ‖conditionalMean Γ Y e‖} ≤ π (S' ∪ Nb) := measure_mono hsub
    _ ≤ π S' + π Nb := measure_union_le _ _
    _ = π S' := by rw [hNb0, add_zero]
    _ ≤ _ := hmark

end Concl2

section Family2
open scoped RealInnerProductSpace

/-- CONCLUSION 2 of SP-09 from conclusion 1 and hypothesis (a) (Gaussian images with trace bound). -/
theorem sp09_conclusion2
    (T₀ : ℝ)
    {ι : Type*} {E V H : ι → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (V i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (Γ : ∀ i, Kernel (E i) (V i)) [∀ i, IsMarkovKernel (Γ i)]
    (Y : ∀ i, E i × V i → H i) (hY : ∀ i, Measurable (Y i))
    (hGauss : ∀ i, ∀ᵐ e ∂(π i), IsGaussian (conditionalImage (Γ i) (Y i) e) ∧
      (∃ (κ : Type) (b : HilbertBasis κ ℝ (H i)),
        ∑' k, ENNReal.ofReal (covarianceBilin (centeredImage (Γ i) (Y i) e) (b k) (b k)) ≤ ENNReal.ofReal T₀))
    (hΛ : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      replacementJoint (π i) (Γ i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      π i {e | R < ‖conditionalMean (Γ i) (Y i) e‖} < ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hΛ (ε / 2) (by linarith)
  obtain ⟨M, hM1, hM0, hMt⟩ := exists_threshold T₀ ε R₀ hε
  refine ⟨M, fun i => ?_⟩
  have h1 := mean_tail (π i) (Γ i) (Y i) (hY i) T₀ (hGauss i) hM0
  have h2 : replacementJoint (π i) (Γ i) {z | M / 2 < ‖Y i z‖} < ENNReal.ofReal (ε / 2) :=
    lt_of_le_of_lt (measure_mono fun z hz => by
      simp only [Set.mem_setOf_eq] at hz ⊢; linarith) (hR₀ i)
  calc π i {e | M < ‖conditionalMean (Γ i) (Y i) e‖} ≤ _ := h1
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add h2 hMt
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

end Family2

end NlsGge.Specification.SP09R1

namespace NlsGge.Specification.SP09R1
open scoped RealInnerProductSpace NNReal

universe u_1 u_2 u_3 u_4

/-! ## the exact SP-09 statement as an explicit Prop and its core -/

def SP09Statement : Prop :=
  ∀ (T₀ K : ℝ)
    (Bd : ℝ → ℝ)
    {ι : Type u_1} {E : ι → Type u_2} {V : ι → Type u_3} {H : ι → Type u_4}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, StandardBorelSpace (V i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (Γ : ∀ i, Kernel (E i) (V i)) [∀ i, IsMarkovKernel (Γ i)]
    (Y : ∀ i, E i × V i → H i) (hY : ∀ i, Measurable (Y i))
    (F : ∀ i, H i → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    -- (a) conditional Gaussian image with trace and root-covariance bounds, π-a.e. exterior
    (hGauss : ∀ i, ∀ᵐ e ∂(π i),
      IsGaussian (conditionalImage (Γ i) (Y i) e) ∧
      (∃ (κ : Type) (b : HilbertBasis κ ℝ (H i)),
        ∑' k, ENNReal.ofReal (covarianceBilin (centeredImage (Γ i) (Y i) e) (b k) (b k)) ≤ ENNReal.ofReal T₀) ∧
      (∀ h : H i, ‖h‖ ≤ 1 → covarianceBilin (centeredImage (Γ i) (Y i) e) h h ≤ K ^ 2))
    -- (b) common finite bounds on |F| and ‖DF‖ on every radius-R ball, throughout the family
    (hBd : ∀ (R : ℝ) (i : ι) (y : H i), ‖y‖ ≤ R → |F i y| ≤ Bd R ∧ ‖fderiv ℝ (F i) y‖ ≤ Bd R)
    -- (c) 0 < Z(e) < ∞ π-almost surely
    (hZ : ∀ i, ∀ᵐ e ∂(π i), 0 < normalizer (Γ i) (Y i) (F i) e ∧ normalizer (Γ i) (Y i) (F i) e < ⊤)
    -- (d) ‖Y‖ uniformly bounded in probability under P
    (hP : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      normalizedJoint (π i) (Γ i) (Y i) (F i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε),
    -- ‖Y‖ uniformly bounded in probability under Λ = π ⊗ Γ
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      replacementJoint (π i) (Γ i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε) ∧
    -- ‖m(e)‖ uniformly bounded in probability under π
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      π i {e | R < ‖conditionalMean (Γ i) (Y i) e‖} < ENNReal.ofReal ε) ∧
    -- (P, Λ) have a uniform mutual absolute-continuity modulus
    (∃ (hPprob : ∀ i, IsProbabilityMeasure (normalizedJoint (π i) (Γ i) (Y i) (F i)))
       (hΛprob : ∀ i, IsProbabilityMeasure (replacementJoint (π i) (Γ i)))
       (ω : ℝ → ℝ),
      uniformMutualACWithProbabilityProofs
        (fun i => normalizedJoint (π i) (Γ i) (Y i) (F i)) (fun i => replacementJoint (π i) (Γ i))
        hPprob hΛprob ω)

/-- The CORE: conclusion (1) (uniform tightness of `‖Y‖` under `Λ`) with exactly the binders and hypotheses of the
approved statement.  This is the only part of SP-09 that is not proved in this file (source :641-711, :727-731:
cylinder logarithmic Sobolev limit, entropy variational mean bound, second-moment formula, total-variation mixture). -/
def SP09Core : Prop :=
  ∀ (T₀ K : ℝ)
    (Bd : ℝ → ℝ)
    {ι : Type u_1} {E : ι → Type u_2} {V : ι → Type u_3} {H : ι → Type u_4}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, StandardBorelSpace (V i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [∀ i, CompleteSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    (π : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (π i)]
    (Γ : ∀ i, Kernel (E i) (V i)) [∀ i, IsMarkovKernel (Γ i)]
    (Y : ∀ i, E i × V i → H i) (hY : ∀ i, Measurable (Y i))
    (F : ∀ i, H i → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    -- (a) conditional Gaussian image with trace and root-covariance bounds, π-a.e. exterior
    (hGauss : ∀ i, ∀ᵐ e ∂(π i),
      IsGaussian (conditionalImage (Γ i) (Y i) e) ∧
      (∃ (κ : Type) (b : HilbertBasis κ ℝ (H i)),
        ∑' k, ENNReal.ofReal (covarianceBilin (centeredImage (Γ i) (Y i) e) (b k) (b k)) ≤ ENNReal.ofReal T₀) ∧
      (∀ h : H i, ‖h‖ ≤ 1 → covarianceBilin (centeredImage (Γ i) (Y i) e) h h ≤ K ^ 2))
    -- (b) common finite bounds on |F| and ‖DF‖ on every radius-R ball, throughout the family
    (hBd : ∀ (R : ℝ) (i : ι) (y : H i), ‖y‖ ≤ R → |F i y| ≤ Bd R ∧ ‖fderiv ℝ (F i) y‖ ≤ Bd R)
    -- (c) 0 < Z(e) < ∞ π-almost surely
    (hZ : ∀ i, ∀ᵐ e ∂(π i), 0 < normalizer (Γ i) (Y i) (F i) e ∧ normalizer (Γ i) (Y i) (F i) e < ⊤)
    -- (d) ‖Y‖ uniformly bounded in probability under P
    (hP : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      normalizedJoint (π i) (Γ i) (Y i) (F i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε),
    -- ‖Y‖ uniformly bounded in probability under Λ = π ⊗ Γ
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i,
      replacementJoint (π i) (Γ i) {z | R < ‖Y i z‖} < ENNReal.ofReal ε)

/-- SP-09 (the exact approved statement), conditional on its conclusion (1). -/
theorem sp09_of_core (hcore : SP09Core.{u_1, u_2, u_3, u_4}) : SP09Statement.{u_1, u_2, u_3, u_4} := by
  intro T₀ K Bd ι E V H i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 π i11 Γ i12 Y hY F hF hGauss hBd hZ hP
  have h1 := hcore T₀ K Bd π Γ Y hY F hF hGauss hBd hZ hP
  refine ⟨h1, ?_, ?_⟩
  · exact sp09_conclusion2 T₀ π Γ Y hY (fun i => (hGauss i).mono fun e h => ⟨h.1, h.2.1⟩) h1
  · exact sp09_conclusion3 Bd π Γ Y hY F (fun i => (hF i).continuous) (fun R i y hy => (hBd R i y hy).1) hZ hP h1

end NlsGge.Specification.SP09R1

#print axioms NlsGge.Specification.SP09R1.sp09_of_core
#print axioms NlsGge.Specification.SP09R1.sp09_conclusion2
#print axioms NlsGge.Specification.SP09R1.sp09_conclusion3
#print axioms NlsGge.Specification.SP09R1.ratio_affine
#print axioms NlsGge.Specification.SP09R1.lintegral_norm_sq_sub_mean


open scoped RealInnerProductSpace

namespace NlsGge.Specification.SP09R1

/-- Gibbs/Young pointwise: `t log t ≥ t log ρ + t - ρ` for `t ≥ 0`, `ρ > 0`. -/
theorem mul_log_ge (t ρ : ℝ) (ht : 0 ≤ t) (hρ : 0 < ρ) :
    t * Real.log ρ + t - ρ ≤ t * Real.log t := by
  rcases ht.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; exact hρ.le
  · have h1 : Real.log (ρ / t) ≤ ρ / t - 1 := Real.log_le_sub_one_of_pos (div_pos hρ hpos)
    rw [Real.log_div hρ.ne' hpos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ht
    have h3 : t * (ρ / t - 1) = ρ - t := by field_simp
    nlinarith [h2, h3]

section Gibbs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

theorem cov_centered_eq (ν : Measure H) [IsGaussian ν] (x : H) :
    covarianceBilin (ν.map (fun y => y - ∫ y, y ∂ν)) x x = covarianceBilin ν x x := by
  have hfun : (fun h : H => h - ∫ h, h ∂ν) = fun h => (-(∫ h, h ∂ν)) + h := by
    funext h; abel
  rw [hfun, covarianceBilin_map_const_add (μ := ν)]

/-- exponential moment of a continuous linear functional of a Gaussian -/
theorem gaussian_exp_moment (ν : Measure H) [IsGaussian ν] (v : H) :
    Integrable (fun y => Real.exp (⟪v, y - ∫ y, y ∂ν⟫)) ν ∧
    ∫ y, Real.exp (⟪v, y - ∫ y, y ∂ν⟫) ∂ν = Real.exp (covarianceBilin ν v v / 2) := by
  set L : StrongDual ℝ H := innerSL ℝ v with hL
  have hLy : ∀ y, ⟪v, y - ∫ y, y ∂ν⟫ = L y - ⟪v, ∫ y, y ∂ν⟫ := by
    intro y; simp [hL, inner_sub_right]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := ν) L
  have hmean : ν[L] = ⟪v, ∫ y, y ∂ν⟫ := by
    rw [IsGaussian.integral_dual]; simp [hL]
  have hvar : (Var[L; ν]) = covarianceBilin ν v v := by
    rw [covarianceBilin_self (IsGaussian.memLp_two_id (μ := ν))]; rfl
  set c : ℝ := ⟪v, ∫ y, y ∂ν⟫ with hc
  have hexpm : AEStronglyMeasurable (fun x : ℝ => Real.exp (1 * x)) (ν.map L) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hint1 : Integrable (fun y => Real.exp (1 * L y)) ν := by
    have h := integrable_exp_mul_gaussianReal (μ := ν[L]) (v := (Var[L; ν]).toNNReal) 1
    rw [← hmap] at h
    exact (integrable_map_measure hexpm L.continuous.aemeasurable).1 h
  simp_rw [hLy]
  have hexp : ∀ y, Real.exp (L y - c) = Real.exp (-c) * Real.exp (1 * L y) := by
    intro y; rw [← Real.exp_add]; ring_nf
  simp_rw [hexp]
  refine ⟨hint1.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hmgf : ∫ y, Real.exp (1 * L y) ∂ν = Real.exp (ν[L] * 1 + ((Var[L; ν]).toNNReal : ℝ) * 1 ^ 2 / 2) := by
    have h1 : ∫ y, Real.exp (1 * L y) ∂ν = ∫ x, Real.exp (1 * x) ∂(ν.map L) :=
      (integral_map L.continuous.aemeasurable hexpm).symm
    rw [h1, hmap]
    have := mgf_fun_id_gaussianReal (μ := ν[L]) (v := (Var[L; ν]).toNNReal)
    have h2 := congrFun this 1
    simpa [mgf] using h2
  rw [hmgf, ← Real.exp_add, hmean, hvar, Real.coe_toNNReal _ (covarianceBilin_self_nonneg (μ := ν) v)]
  congr 1; ring

/-- Gibbs variational inequality against a Gaussian reference (source :704-716). -/
theorem gibbs_mean_bound (ν : Measure H) [IsGaussian ν] (q : H → ℝ) (hqm : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hqb : ∃ M, ∀ y, q y ≤ M) (hq1 : ∫ y, q y ∂ν = 1)
    (hlog : Integrable (fun y => q y * Real.log (q y)) ν) (v : H) :
    ⟪v, (∫ y, q y • y ∂ν) - ∫ y, y ∂ν⟫ - covarianceBilin ν v v / 2 ≤ ∫ y, q y * Real.log (q y) ∂ν := by
  obtain ⟨M, hM⟩ := hqb
  set m : H := ∫ y, y ∂ν with hm
  set c : ℝ := covarianceBilin ν v v with hc
  have hy : Integrable (fun y : H => y) ν := (IsGaussian.memLp_two_id (μ := ν)).integrable one_le_two
  have hqi : Integrable q ν := by
    by_contra h
    rw [integral_undef h] at hq1
    exact absurd hq1 (by norm_num)
  have hqy : Integrable (fun y => q y • y) ν := by
    refine Integrable.mono' (hy.norm.const_mul M) (hqm.aestronglyMeasurable.smul hy.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq0 y)]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  obtain ⟨hρi, hρ1⟩ := gaussian_exp_moment ν v
  set φ : H → ℝ := fun y => ⟪v, y - m⟫ with hφ
  have hφi : Integrable φ ν := by
    have : Integrable (fun y : H => y - m) ν := hy.sub (integrable_const m)
    exact (innerSL ℝ v).integrable_comp this
  set ρ : H → ℝ := fun y => Real.exp (φ y - c / 2) with hρ
  have hρeq : ρ = fun y => Real.exp (-(c / 2)) * Real.exp (φ y) := by
    funext y; simp only [hρ]; rw [← Real.exp_add]; ring_nf
  have hρint : Integrable ρ ν := by rw [hρeq]; exact hρi.const_mul _
  have hρI : ∫ y, ρ y ∂ν = 1 := by
    rw [hρeq, integral_const_mul, hρ1, ← Real.exp_add]
    have : -(c / 2) + covarianceBilin ν v v / 2 = 0 := by rw [hc]; ring
    rw [this, Real.exp_zero]
  have hqφ : Integrable (fun y => q y * φ y) ν := by
    refine Integrable.mono' (hφi.norm.const_mul M) (hqm.aestronglyMeasurable.mul hφi.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hq0 y)]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  have h1 : Integrable (fun y => q y * φ y - c / 2 * q y) ν := hqφ.sub (hqi.const_mul (c / 2))
  have h2 : Integrable (fun y => q y * φ y - c / 2 * q y + q y) ν := h1.add hqi
  have h3 : Integrable (fun y => q y * φ y - c / 2 * q y + q y - ρ y) ν := h2.sub hρint
  have hpt : ∀ y, q y * φ y - c / 2 * q y + q y - ρ y ≤ q y * Real.log (q y) := by
    intro y
    have := mul_log_ge (q y) (ρ y) (hq0 y) (Real.exp_pos _)
    rw [hρ, Real.log_exp] at this
    have e : q y * (φ y - c / 2) = q y * φ y - c / 2 * q y := by ring
    rw [e] at this
    exact this
  have hint := integral_mono h3 hlog hpt
  have hsplit : ∫ y, (q y * φ y - c / 2 * q y + q y - ρ y) ∂ν = (∫ y, q y * φ y ∂ν) - c / 2 := by
    rw [integral_sub h2 hρint, integral_add h1 hqi, integral_sub hqφ (hqi.const_mul (c / 2)),
      integral_const_mul, hq1, hρI]
    ring
  have hqφeq : ∫ y, q y * φ y ∂ν = ⟪v, (∫ y, q y • y ∂ν) - m⟫ := by
    have e : ∀ y, q y * φ y = ⟪v, q y • y - q y • m⟫ := by
      intro y; simp only [hφ, inner_sub_right, inner_smul_right, smul_eq_mul, mul_sub]
    simp_rw [e]
    have hqm' : Integrable (fun y => q y • y - q y • m) ν :=
      hqy.sub (hqi.smul_const m)
    have h := (innerSL ℝ v).integral_comp_comm hqm'
    simp only [innerSL_apply_apply] at h
    rw [h, integral_sub hqy (hqi.smul_const m), integral_smul_const, hq1, one_smul]
  rw [hsplit, hqφeq] at hint
  exact hint

/-- unit-ball bound to full quadratic bound for a bilinear form -/
theorem cov_le_of_unit (B : H →L[ℝ] H →L[ℝ] ℝ) {K : ℝ} (hK : ∀ h : H, ‖h‖ ≤ 1 → B h h ≤ K ^ 2) (v : H) :
    B v v ≤ K ^ 2 * ‖v‖ ^ 2 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 := hK ((‖v‖⁻¹) • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
    have h2 : ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) ≤ K ^ 2 := h1
    have h3 : B v v ≤ K ^ 2 * ‖v‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖v‖)
      have e : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) = B v v := by field_simp
      rw [e] at this; linarith [this]
    exact h3

/-- nonnegativity of entropy and the mean bound `‖a - m‖² ≤ 2 S Ent`. -/
theorem gibbs_norm_bound (ν : Measure H) [IsGaussian ν] (q : H → ℝ) (hqm : Measurable q)
    (hq0 : ∀ y, 0 ≤ q y) (hqb : ∃ M, ∀ y, q y ≤ M) (hq1 : ∫ y, q y ∂ν = 1)
    (hlog : Integrable (fun y => q y * Real.log (q y)) ν) {S : ℝ} (hS : 0 < S)
    (hC : ∀ v : H, covarianceBilin ν v v ≤ S * ‖v‖ ^ 2) :
    0 ≤ ∫ y, q y * Real.log (q y) ∂ν ∧
    ‖(∫ y, q y • y ∂ν) - ∫ y, y ∂ν‖ ^ 2 ≤ 2 * S * ∫ y, q y * Real.log (q y) ∂ν := by
  have h0 := gibbs_mean_bound ν q hqm hq0 hqb hq1 hlog 0
  simp at h0
  refine ⟨h0, ?_⟩
  set d : H := (∫ y, q y • y ∂ν) - ∫ y, y ∂ν with hd
  have h1 := gibbs_mean_bound ν q hqm hq0 hqb hq1 hlog (S⁻¹ • d)
  rw [← hd] at h1
  have h2 := hC (S⁻¹ • d)
  have e1 : ⟪S⁻¹ • d, d⟫ = S⁻¹ * ‖d‖ ^ 2 := by
    rw [inner_smul_left]; simp [real_inner_self_eq_norm_sq]
  have e2 : ‖S⁻¹ • d‖ ^ 2 = S⁻¹ ^ 2 * ‖d‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hS)]
  rw [e1] at h1
  rw [e2] at h2
  have h3 : S * (S⁻¹ ^ 2 * ‖d‖ ^ 2) = S⁻¹ * ‖d‖ ^ 2 := by field_simp
  have h4 : S⁻¹ * ‖d‖ ^ 2 - covarianceBilin ν (S⁻¹ • d) (S⁻¹ • d) / 2 ≥ S⁻¹ * ‖d‖ ^ 2 / 2 := by
    rw [h3] at h2; linarith
  have h5 : S⁻¹ * ‖d‖ ^ 2 / 2 ≤ ∫ y, q y * Real.log (q y) ∂ν := le_trans h4 h1
  have h6 : ‖d‖ ^ 2 ≤ 2 * S * ∫ y, q y * Real.log (q y) ∂ν := by
    have := mul_le_mul_of_nonneg_left h5 hS.le
    have e : S * (S⁻¹ * ‖d‖ ^ 2 / 2) = ‖d‖ ^ 2 / 2 := by field_simp
    rw [e] at this; linarith
  exact h6

end Gibbs


universe u_4

section Fibre
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/--
bounded C¹ functions with bounded derivative, in terms of the root-covariance bound `K`
(`‖C^{1/2}‖ ≤ K`, i.e. `C(h,h) ≤ K²` on the unit ball).  PB-19 gives it for finite cylinders; the spectral-cylinder limit
(source :641-690) is the content not proved here. -/
def GaussianHilbertLSI : Prop :=
  ∀ {H : Type u_4} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsGaussian ν] (K : ℝ),
    (∀ h : H, ‖h‖ ≤ 1 → covarianceBilin (ν.map (fun y => y - ∫ y, y ∂ν)) h h ≤ K ^ 2) →
    ∀ B : H → ℝ, ContDiff ℝ 1 B → (∃ M : ℝ, ∀ y, |B y| ≤ M) → (∃ D : ℝ, ∀ y, ‖fderiv ℝ B y‖ ≤ D) →
      Integrable (fun y => B y ^ 2) ν ∧ Integrable (fun y => B y ^ 2 * Real.log (B y ^ 2)) ν ∧
      (∫ y, B y ^ 2 * Real.log (B y ^ 2) ∂ν) - (∫ y, B y ^ 2 ∂ν) * Real.log (∫ y, B y ^ 2 ∂ν) ≤
        2 * K ^ 2 * ∫ y, ‖fderiv ℝ B y‖ ^ 2 ∂ν

open NlsGge.Specification in
/-- FIBRE MEAN BOUND (source :691-711): `J ‖m‖² ≤ 8R² J + 8 (K²+1) K² ∫‖DB‖²`. -/
theorem fibre_mean_bound (hLSI : GaussianHilbertLSI.{u_4}) {H : Type u_4} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [IsGaussian ν] (K : ℝ)
    (hK : ∀ h : H, ‖h‖ ≤ 1 → covarianceBilin (ν.map (fun y => y - ∫ y, y ∂ν)) h h ≤ K ^ 2)
    (B : H → ℝ) (hB : ContDiff ℝ 1 B) (hBb : ∃ M : ℝ, ∀ y, |B y| ≤ M) (hDb : ∃ D : ℝ, ∀ y, ‖fderiv ℝ B y‖ ≤ D)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ y, 2 * R ≤ ‖y‖ → B y = 0)
    (hJ : 0 < ∫ y, B y ^ 2 ∂ν) :
    (∫ y, B y ^ 2 ∂ν) * ‖∫ y, y ∂ν‖ ^ 2 ≤
      8 * R ^ 2 * (∫ y, B y ^ 2 ∂ν) + 8 * (K ^ 2 + 1) * K ^ 2 * ∫ y, ‖fderiv ℝ B y‖ ^ 2 ∂ν := by
  obtain ⟨hi, hlog, hlsi⟩ := hLSI ν K hK B hB hBb hDb
  obtain ⟨M, hM⟩ := hBb
  set J : ℝ := ∫ y, B y ^ 2 ∂ν with hJdef
  set m : H := ∫ y, y ∂ν with hm
  set I : ℝ := ∫ y, ‖fderiv ℝ B y‖ ^ 2 ∂ν with hI
  set S : ℝ := K ^ 2 + 1 with hS
  have hSpos : 0 < S := by positivity
  set q : H → ℝ := fun y => B y ^ 2 / J with hq
  have hqm : Measurable q := ((hB.continuous.pow 2).measurable).div_const J
  have hq0 : ∀ y, 0 ≤ q y := fun y => div_nonneg (sq_nonneg _) hJ.le
  have hqb : ∃ C, ∀ y, q y ≤ C := ⟨M ^ 2 / J, fun y => by
    have : B y ^ 2 ≤ M ^ 2 := by
      have := abs_le.mp (hM y)
      nlinarith [this.1, this.2]
    exact div_le_div_of_nonneg_right this hJ.le⟩
  have hq1 : ∫ y, q y ∂ν = 1 := by
    simp only [hq]; rw [integral_div, ← hJdef, div_self hJ.ne']
  obtain ⟨hqlog, hent⟩ := normalized_weight_entropy ν (fun y => sq_nonneg (B y)) hi hlog hJ
  have hlogq : Integrable (fun y => q y * Real.log (q y)) ν := hqlog
  have hentq : ∫ y, q y * Real.log (q y) ∂ν = ((∫ y, B y ^ 2 * Real.log (B y ^ 2) ∂ν) - J * Real.log J) / J := hent
  have hC : ∀ v : H, covarianceBilin ν v v ≤ S * ‖v‖ ^ 2 := by
    intro v
    have h1 := cov_le_of_unit (covarianceBilin (ν.map (fun y => y - ∫ y, y ∂ν))) hK v
    rw [cov_centered_eq ν v] at h1
    have : K ^ 2 * ‖v‖ ^ 2 ≤ S * ‖v‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right (by simp [hS]) (sq_nonneg _)
    linarith
  obtain ⟨hEnt0, hmean⟩ := gibbs_norm_bound ν q hqm hq0 hqb hq1 hlogq hSpos hC
  -- the mean of the normalized law has norm at most 2R
  have hy : Integrable (fun y : H => y) ν := (IsGaussian.memLp_two_id (μ := ν)).integrable one_le_two
  have hqy : Integrable (fun y => q y • y) ν := by
    obtain ⟨Cq, hCq⟩ := hqb
    refine Integrable.mono' (hy.norm.const_mul Cq) (hqm.aestronglyMeasurable.smul hy.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq0 y)]
    exact mul_le_mul_of_nonneg_right (hCq y) (norm_nonneg _)
  have hqi : Integrable q ν := by
    by_contra h; rw [integral_undef h] at hq1; exact absurd hq1 (by norm_num)
  have ha : ‖∫ y, q y • y ∂ν‖ ≤ 2 * R := by
    calc ‖∫ y, q y • y ∂ν‖ ≤ ∫ y, ‖q y • y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y, 2 * R * q y ∂ν := by
          refine integral_mono hqy.norm (hqi.const_mul _) fun y => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq0 y)]
          by_cases hy2 : 2 * R ≤ ‖y‖
          · have : q y = 0 := by simp only [hq, hsupp y hy2]; simp
            rw [this]; simp
          · push Not at hy2
            nlinarith [hq0 y, norm_nonneg y]
      _ = 2 * R := by rw [integral_const_mul, hq1, mul_one]
  set a : H := ∫ y, q y • y ∂ν with hadef
  -- entropy bound
  have hEnt : ∫ y, q y * Real.log (q y) ∂ν ≤ 2 * K ^ 2 * I / J := by
    rw [hentq]
    exact div_le_div_of_nonneg_right hlsi hJ.le
  have hmn : ‖m‖ ≤ ‖a‖ + ‖a - m‖ := by
    calc ‖m‖ = ‖a - (a - m)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - m‖ := norm_sub_le _ _
  have hsq : ‖m‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖a - m‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖a - m‖), norm_nonneg m, norm_nonneg a, norm_nonneg (a - m)]
  have hm2 : ‖m‖ ^ 2 ≤ 8 * R ^ 2 + 4 * S * (2 * K ^ 2 * I / J) := by
    have h1 : ‖a‖ ^ 2 ≤ (2 * R) ^ 2 := by
      have := norm_nonneg a
      nlinarith
    have h2 : ‖a - m‖ ^ 2 ≤ 2 * S * (2 * K ^ 2 * I / J) :=
      hmean.trans (mul_le_mul_of_nonneg_left hEnt (by positivity))
    nlinarith
  have := mul_le_mul_of_nonneg_left hm2 hJ.le
  calc J * ‖m‖ ^ 2 ≤ J * (8 * R ^ 2 + 4 * S * (2 * K ^ 2 * I / J)) := this
    _ = 8 * R ^ 2 * J + 8 * S * K ^ 2 * I := by field_simp; ring
    _ = _ := by simp only [hS]

end Fibre

end NlsGge.Specification.SP09R1

namespace NlsGge.Specification.SP09R1
open NlsGge.Specification

theorem truncatedWeight_deriv_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R N C : ℝ} (hR : 0 < R) (hN : 0 ≤ N) (hC : 0 ≤ C) {F : H → ℝ} (hF : ContDiff ℝ 1 F)
    (hlocal : ∀ y : H, ‖y‖ ≤ 2 * R → ‖fderiv ℝ F y‖ ≤ N)
    (hcutoff : ∀ y : H, ‖fderiv ℝ (replacementNormCutoff (H := H) R) y‖ ≤ C) (y : H) :
    ‖fderiv ℝ (replacementTruncatedWeight R F) y‖ ^ 2 ≤ (N / 2 + C) ^ 2 * Real.exp (-F y) := by
  by_cases hy : ‖y‖ ≤ 2 * R
  · have hc : DifferentiableAt ℝ (replacementNormCutoff (H := H) R) y :=
      ((contDiff_replacementNormCutoff R).of_le (by exact_mod_cast le_top) :
        ContDiff ℝ 1 _).differentiable one_ne_zero |>.differentiableAt
    have hf : HasFDerivAt (fun z => -(F z) / 2) ((-(1 / 2 : ℝ)) • fderiv ℝ F y) y := by
      convert ((hF.differentiable one_ne_zero).differentiableAt.hasFDerivAt.const_smul (-(1 / 2 : ℝ))) using 1
      funext z
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have he := hf.exp
    have hbound : ‖fderiv ℝ (replacementTruncatedWeight R F) y‖ ≤ Real.exp (-F y / 2) * (N / 2 + C) := by
      change ‖fderiv ℝ (fun z => replacementNormCutoff R z * Real.exp (-F z / 2)) y‖ ≤ _
      rw [fderiv_fun_mul hc he.differentiableAt, he.fderiv]
      calc
        _ ≤ ‖replacementNormCutoff R y • (Real.exp (-F y / 2) •
            (-(1 / 2 : ℝ) • fderiv ℝ F y))‖ +
            ‖Real.exp (-F y / 2) • fderiv ℝ (replacementNormCutoff (H := H) R) y‖ := norm_add_le _ _
        _ = replacementNormCutoff R y * (Real.exp (-F y / 2) * ((1 / 2) * ‖fderiv ℝ F y‖)) +
            Real.exp (-F y / 2) * ‖fderiv ℝ (replacementNormCutoff (H := H) R) y‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (replacementNormCutoff_nonneg R y),
            abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        _ ≤ 1 * (Real.exp (-F y / 2) * ((1 / 2) * N)) + Real.exp (-F y / 2) * C := by
          gcongr
          · exact replacementNormCutoff_le_one R y
          · exact hlocal y hy
          · exact hcutoff y
        _ = _ := by ring
    calc ‖fderiv ℝ (replacementTruncatedWeight R F) y‖ ^ 2
        ≤ (Real.exp (-F y / 2) * (N / 2 + C)) ^ 2 := by
          gcongr
      _ = (N / 2 + C) ^ 2 * Real.exp (-F y) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          have : ((2 : ℕ) : ℝ) * (-F y / 2) = -F y := by push_cast; ring
          rw [this]; ring
  · have he : replacementTruncatedWeight R F =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (lt_of_not_ge hy)] with z hz
      change replacementNormCutoff R z * _ = 0
      rw [replacementNormCutoff_eq_zero hR hz.le, zero_mul]
    rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
    simpa using mul_nonneg (sq_nonneg (N / 2 + C)) (Real.exp_pos (-F y)).le

end NlsGge.Specification.SP09R1

namespace NlsGge.Specification.SP09R1
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal
open NlsGge.Specification

universe u_4

section AssemblyA
variable {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]
variable (Γ : Kernel E V) [IsMarkovKernel Γ] (w : E × V → ℝ≥0∞)

theorem Z_lt_two_Ib (hw : Measurable w) {B : Set (E × V)} (hB : MeasurableSet B) (e : E)
    (hZ0 : 0 < fibZ Γ w e) (hZt : fibZ Γ w e < ⊤) (hP : inP Γ w B e < 2⁻¹) :
    fibZ Γ w e < 2 * ∫⁻ v, B.indicator w (e, v) ∂(Γ e) := by
  set Z := fibZ Γ w e with hZdef
  set Ib := ∫⁻ v, B.indicator w (e, v) ∂(Γ e) with hIb
  set Jb := ∫⁻ v, Bᶜ.indicator w (e, v) ∂(Γ e) with hJb
  have hsplit : Z = Ib + Jb := fibZ_split Γ w hw hB e
  have hJlt : Jb < 2⁻¹ * Z := by
    rw [inP_eq Γ w hw hB, ENNReal.div_lt_iff (Or.inl hZ0.ne') (Or.inl hZt.ne)] at hP
    simpa [mul_comm] using hP
  by_contra hcon
  push Not at hcon
  have hIle : Ib ≤ 2⁻¹ * Z := by
    have : 2⁻¹ * (2 * Ib) ≤ 2⁻¹ * Z := by gcongr
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at this
  have hIbt : Ib ≠ ⊤ := ne_top_of_le_ne_top hZt.ne (by rw [hsplit]; exact le_self_add)
  have := ENNReal.add_lt_add_of_le_of_lt hIbt hIle hJlt
  rw [← hsplit, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul] at this
  exact lt_irrefl _ this

end AssemblyA

section AssemblyB
variable {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]
variable {H : Type u_4} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- the real fibre normalizer is the real part of the extended one -/
theorem normalizer_toReal (Γ : Kernel E V) (Y : E × V → H) (hY : Measurable Y) (F : H → ℝ)
    (hFc : Continuous F) (e : E) :
    (normalizer Γ Y F e).toReal = ∫ v, Real.exp (-F (Y (e, v))) ∂(Γ e) := by
  have hm : Measurable fun v => Real.exp (-F (Y (e, v))) :=
    Real.measurable_exp.comp ((hFc.measurable.comp (measurable_section hY e)).neg)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun v => (Real.exp_pos _).le) hm.aestronglyMeasurable]
  rfl

/-- FIBRE NORM BOUND (source :691-711, with the half-mass exterior of :765-775): at an exterior `e` with Gaussian image,
`0 < Z(e) < ∞` and `inP e < 1/2`, the conditional mean is bounded by a constant depending only on `R, K, N, C`. -/
theorem fibre_norm_le (hLSI : GaussianHilbertLSI.{u_4})
    (Γ : Kernel E V) [IsMarkovKernel Γ] (Y : E × V → H) (hY : Measurable Y) (F : H → ℝ) (hF : ContDiff ℝ 1 F)
    (e : E) [hG : IsGaussian (conditionalImage Γ Y e)] (K : ℝ)
    (hK : ∀ h : H, ‖h‖ ≤ 1 → covarianceBilin (centeredImage Γ Y e) h h ≤ K ^ 2)
    {R M N Cψ : ℝ} (hR : 0 < R) (hCψ : 0 ≤ Cψ)
    (hprof : ∀ t : ℝ, ‖fderiv ℝ replacementCutoffProfile t‖ ≤ Cψ)
    (hlocal : ∀ y : H, ‖y‖ ≤ 2 * R → |F y| ≤ M ∧ ‖fderiv ℝ F y‖ ≤ N)
    (hZ0 : 0 < normalizer Γ Y F e) (hZt : normalizer Γ Y F e < ⊤)
    (hP : inP Γ (fun z => ENNReal.ofReal (Real.exp (-F (Y z)))) {z | ‖Y z‖ ≤ R} e < 2⁻¹) :
    ‖conditionalMean Γ Y e‖ ^ 2 ≤ 8 * R ^ 2 + 16 * (K ^ 2 + 1) * K ^ 2 * (N / 2 + 4 * Cψ / R) ^ 2 := by
  classical
  set ν := conditionalImage Γ Y e with hν
  have hYs : Measurable fun v => Y (e, v) := measurable_section hY e
  have hFc : Continuous F := hF.continuous
  have hMloc : ∀ y : H, ‖y‖ ≤ 2 * R → |F y| ≤ M := fun y hy => (hlocal y hy).1
  have hNloc : ∀ y : H, ‖y‖ ≤ 2 * R → ‖fderiv ℝ F y‖ ≤ N := fun y hy => (hlocal y hy).2
  have hN : 0 ≤ N := (norm_nonneg _).trans (hNloc 0 (by simp; positivity))
  set C : ℝ := 4 * Cψ / R with hCdef
  have hC : 0 ≤ C := by positivity
  have hcutoff : ∀ y : H, ‖fderiv ℝ (replacementNormCutoff (H := H) R) y‖ ≤ C :=
    fun y => replacementNormCutoff_derivative_bound_div hR hCψ hprof y
  set B : H → ℝ := replacementTruncatedWeight R F with hBdef
  have hBc : ContDiff ℝ 1 B := contDiff_replacementTruncatedWeight hF R
  have hBb : ∃ M' : ℝ, ∀ y, |B y| ≤ M' := ⟨Real.exp (M / 2), replacementTruncatedWeight_bound hR hMloc⟩
  have hDb : ∃ D : ℝ, ∀ y, ‖fderiv ℝ B y‖ ≤ D :=
    ⟨Real.exp (M / 2) * (N / 2 + C), replacementTruncatedWeight_derivative_bound hR hN hC hF hlocal hcutoff⟩
  have hsupp : ∀ y, 2 * R ≤ ‖y‖ → B y = 0 := fun y hy => by
    simp only [hBdef, replacementTruncatedWeight]; rw [replacementNormCutoff_eq_zero hR hy, zero_mul]
  set w : E × V → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-F (Y z))) with hw
  have hwm : Measurable w := measurable_weight Y hY F hFc
  have hBset : MeasurableSet {z : E × V | ‖Y z‖ ≤ R} := measurableSet_le hY.norm measurable_const
  have hZ0' : 0 < fibZ Γ w e := hZ0
  have hZt' : fibZ Γ w e < ⊤ := hZt
  have hZIb := Z_lt_two_Ib Γ w hwm hBset e hZ0' hZt' hP
  set φ : V → ℝ := fun v => Real.exp (-F (Y (e, v))) with hφ
  have hφm : Measurable φ := Real.measurable_exp.comp ((hFc.measurable.comp hYs).neg)
  set Bs : Set V := {v | ‖Y (e, v)‖ ≤ R} with hBs
  have hBsm : MeasurableSet Bs := measurableSet_le (hYs.norm) measurable_const
  -- real quantities
  have hZr : (normalizer Γ Y F e).toReal = ∫ v, φ v ∂(Γ e) := normalizer_toReal Γ Y hY F hFc e
  have hφint : Integrable φ (Γ e) := by
    have h1 : Integrable (fun v => (ENNReal.ofReal (φ v)).toReal) (Γ e) :=
      integrable_toReal_of_lintegral_ne_top (hφm.ennreal_ofReal.aemeasurable) hZt.ne
    refine h1.congr (Filter.Eventually.of_forall fun v => ?_)
    exact ENNReal.toReal_ofReal (Real.exp_pos _).le
  have hIb_eq : ∫⁻ v, {z : E × V | ‖Y z‖ ≤ R}.indicator w (e, v) ∂(Γ e) =
      ∫⁻ v, ENNReal.ofReal (Bs.indicator φ v) ∂(Γ e) := by
    refine lintegral_congr fun v => ?_
    by_cases h : v ∈ Bs
    · rw [Set.indicator_of_mem (show (e, v) ∈ {z : E × V | ‖Y z‖ ≤ R} from h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show (e, v) ∉ {z : E × V | ‖Y z‖ ≤ R} from h), Set.indicator_of_notMem h]
      simp
  have hIbR : (∫⁻ v, {z : E × V | ‖Y z‖ ≤ R}.indicator w (e, v) ∂(Γ e)).toReal = ∫ v, Bs.indicator φ v ∂(Γ e) := by
    rw [hIb_eq, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun v => Set.indicator_nonneg (fun v _ => (Real.exp_pos _).le) v)
      (hφm.indicator hBsm).aestronglyMeasurable]
  have hIbfin : (∫⁻ v, {z : E × V | ‖Y z‖ ≤ R}.indicator w (e, v) ∂(Γ e)) ≠ ⊤ := by
    have hle : (∫⁻ v, {z : E × V | ‖Y z‖ ≤ R}.indicator w (e, v) ∂(Γ e)) ≤ fibZ Γ w e := by
      rw [fibZ_split Γ w hwm hBset e]; exact le_self_add
    exact ne_top_of_le_ne_top hZt.ne hle
  have hZlt : (normalizer Γ Y F e).toReal < 2 * (∫ v, Bs.indicator φ v ∂(Γ e)) := by
    rw [← hIbR]
    have h2 := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top (by norm_num) hIbfin) hZIb
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
  -- B² integrals
  have hBsqm : Measurable fun y => B y ^ 2 := (hBc.continuous.pow 2).measurable
  have hBY : Integrable (fun v => B (Y (e, v)) ^ 2) (Γ e) := by
    obtain ⟨M', hM'⟩ := hBb
    refine Integrable.of_bound ((hBsqm.comp hYs).aestronglyMeasurable) (M' ^ 2) (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := abs_le.mp (hM' (Y (e, v)))
    nlinarith [this.1, this.2]
  have hJν : ∫ y, B y ^ 2 ∂ν = ∫ v, B (Y (e, v)) ^ 2 ∂(Γ e) :=
    integral_map hYs.aemeasurable hBsqm.aestronglyMeasurable
  have hJge : ∫ v, Bs.indicator φ v ∂(Γ e) ≤ ∫ v, B (Y (e, v)) ^ 2 ∂(Γ e) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v =>
      Set.indicator_nonneg (fun v _ => (Real.exp_pos _).le) v) hBY (Filter.Eventually.of_forall fun v => ?_)
    by_cases h : v ∈ Bs
    · rw [Set.indicator_of_mem h]
      have hg : replacementNormCutoff R (Y (e, v)) = 1 := replacementNormCutoff_eq_one hR h
      have := replacementTruncatedWeight_sq R F (Y (e, v))
      rw [hg] at this
      simp only [hBdef, hφ]
      rw [this]; simp
    · rw [Set.indicator_of_notMem h]; exact sq_nonneg _
  have hZpos : 0 < (normalizer Γ Y F e).toReal := ENNReal.toReal_pos hZ0.ne' hZt.ne
  have hJpos : 0 < ∫ y, B y ^ 2 ∂ν := by rw [hJν]; linarith
  have hZJ : (normalizer Γ Y F e).toReal ≤ 2 * ∫ y, B y ^ 2 ∂ν := by
    rw [hJν]; linarith
  -- derivative energy
  set h : ℝ := (N / 2 + C) ^ 2 with hh
  have hDm : Measurable fun y => ‖fderiv ℝ B y‖ ^ 2 :=
    ((hBc.continuous_fderiv one_ne_zero).norm.pow 2).measurable
  have hIν : ∫ y, ‖fderiv ℝ B y‖ ^ 2 ∂ν = ∫ v, ‖fderiv ℝ B (Y (e, v))‖ ^ 2 ∂(Γ e) :=
    integral_map hYs.aemeasurable hDm.aestronglyMeasurable
  have hIle : ∫ y, ‖fderiv ℝ B y‖ ^ 2 ∂ν ≤ h * (normalizer Γ Y F e).toReal := by
    rw [hIν, hZr, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => sq_nonneg _)
      (hφint.const_mul h) (Filter.Eventually.of_forall fun v => ?_)
    exact truncatedWeight_deriv_sq_le hR hN hC hF hNloc hcutoff (Y (e, v))
  have hfib := fibre_mean_bound hLSI ν K hK B hBc hBb hDb hR hsupp hJpos
  set J := ∫ y, B y ^ 2 ∂ν with hJ
  have hm : ‖conditionalMean Γ Y e‖ = ‖∫ y, y ∂ν‖ := rfl
  rw [hm]
  set S : ℝ := K ^ 2 + 1 with hS
  have hSK : 0 ≤ S * K ^ 2 := by positivity
  have hI2 : ∫ y, ‖fderiv ℝ B y‖ ^ 2 ∂ν ≤ h * (2 * J) :=
    hIle.trans (mul_le_mul_of_nonneg_left hZJ (sq_nonneg _))
  have h3 : J * ‖∫ y, y ∂ν‖ ^ 2 ≤ J * (8 * R ^ 2 + 16 * S * K ^ 2 * h) := by
    calc J * ‖∫ y, y ∂ν‖ ^ 2 ≤ 8 * R ^ 2 * J + 8 * S * K ^ 2 * ∫ y, ‖fderiv ℝ B y‖ ^ 2 ∂ν := hfib
      _ ≤ 8 * R ^ 2 * J + 8 * S * K ^ 2 * (h * (2 * J)) := by gcongr
      _ = J * (8 * R ^ 2 + 16 * S * K ^ 2 * h) := by ring
  exact le_of_mul_le_mul_left h3 hJpos


/-- SINGLE-INDEX TAIL (source :727-745, simplified by the half-mass exterior): for `M'` with `Bm ≤ (M'/2)²`,
`Λ{‖Y‖ > M'} ≤ 2 P{‖Y‖ > R} + (ofReal((M'/2)²))⁻¹ T₀`. -/
theorem lambda_tail (hLSI : GaussianHilbertLSI.{u_4})
    (π : Measure E) [IsProbabilityMeasure π] (Γ : Kernel E V) [IsMarkovKernel Γ]
    (Y : E × V → H) (hY : Measurable Y) (F : H → ℝ) (hF : ContDiff ℝ 1 F) (T₀ K : ℝ)
    (hGauss : ∀ᵐ e ∂π, IsGaussian (conditionalImage Γ Y e) ∧
      (∃ (κ : Type) (b : HilbertBasis κ ℝ H),
        ∑' k, ENNReal.ofReal (covarianceBilin (centeredImage Γ Y e) (b k) (b k)) ≤ ENNReal.ofReal T₀) ∧
      (∀ h : H, ‖h‖ ≤ 1 → covarianceBilin (centeredImage Γ Y e) h h ≤ K ^ 2))
    (hZ : ∀ᵐ e ∂π, 0 < normalizer Γ Y F e ∧ normalizer Γ Y F e < ⊤)
    {R M N Cψ : ℝ} (hR : 0 < R) (hCψ : 0 ≤ Cψ)
    (hprof : ∀ t : ℝ, ‖fderiv ℝ replacementCutoffProfile t‖ ≤ Cψ)
    (hlocal : ∀ y : H, ‖y‖ ≤ 2 * R → |F y| ≤ M ∧ ‖fderiv ℝ F y‖ ≤ N)
    {M' : ℝ} (hM' : 0 < M')
    (hBm : 8 * R ^ 2 + 16 * (K ^ 2 + 1) * K ^ 2 * (N / 2 + 4 * Cψ / R) ^ 2 ≤ (M' / 2) ^ 2) :
    replacementJoint π Γ {z | M' < ‖Y z‖} ≤
      2 * normalizedJoint π Γ Y F {z | R < ‖Y z‖} + (ENNReal.ofReal ((M' / 2) ^ 2))⁻¹ * ENNReal.ofReal T₀ := by
  classical
  have hFc : Continuous F := hF.continuous
  set w : E × V → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-F (Y z))) with hw
  have hwm : Measurable w := measurable_weight Y hY F hFc
  set Bset : Set (E × V) := {z | ‖Y z‖ ≤ R} with hBsetdef
  have hBset : MeasurableSet Bset := measurableSet_le hY.norm measurable_const
  have hBc : Bsetᶜ = {z | R < ‖Y z‖} := by ext z; simp [hBsetdef]
  set Sset : Set (E × V) := {z | M' < ‖Y z‖} with hSdef
  have hSm : MeasurableSet Sset := measurableSet_lt measurable_const hY.norm
  set t : ℝ≥0∞ := (ENNReal.ofReal ((M' / 2) ^ 2))⁻¹ * ENNReal.ofReal T₀ with ht
  set a : E → ℝ≥0∞ := fun e => Γ e (Prod.mk e ⁻¹' Sset) with ha
  have ham : Measurable a := measurable_secMeas Γ hSm
  set Tset : Set E := {e | 2⁻¹ ≤ inP Γ w Bset e} with hT
  have hTm : MeasurableSet Tset := measurableSet_le measurable_const (measurable_inP Γ w hwm hBset)
  have hae : ∀ᵐ e ∂π, a e ≤ Tset.indicator (fun _ => (1 : ℝ≥0∞)) e + t := by
    filter_upwards [hGauss, hZ] with e hGe hZe
    obtain ⟨hGa, ⟨κ, b, hb⟩, hK⟩ := hGe
    by_cases hTe : e ∈ Tset
    · rw [Set.indicator_of_mem hTe]
      exact (prob_le_one).trans le_self_add
    · rw [Set.indicator_of_notMem hTe, zero_add]
      have hP : inP Γ w Bset e < 2⁻¹ := lt_of_not_ge hTe
      have hm2 := fibre_norm_le hLSI Γ Y hY F hF e K hK hR hCψ hprof hlocal hZe.1 hZe.2 hP
      have hmn : ‖conditionalMean Γ Y e‖ ≤ M' / 2 := by
        have : ‖conditionalMean Γ Y e‖ ^ 2 ≤ (M' / 2) ^ 2 := hm2.trans hBm
        exact le_of_sq_le_sq (by simpa using this) (by positivity)
      have hcheb := chebyshev_gauss (conditionalImage Γ Y e) T₀ b hb hM'
      have hsecm : Measurable fun v => Y (e, v) := measurable_section hY e
      have hset : MeasurableSet {h : H | M' / 2 < ‖h - ∫ h, h ∂(conditionalImage Γ Y e)‖} :=
        measurableSet_lt measurable_const (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
      have hpre : conditionalImage Γ Y e {h | M' / 2 < ‖h - ∫ h, h ∂(conditionalImage Γ Y e)‖} =
          Γ e {v | M' / 2 < ‖Y (e, v) - conditionalMean Γ Y e‖} :=
        Measure.map_apply (μ := Γ e) hsecm hset
      calc a e ≤ Γ e {v | M' / 2 < ‖Y (e, v) - conditionalMean Γ Y e‖} := by
            refine measure_mono fun v hv => ?_
            simp only [Set.mem_preimage, hSdef, Set.mem_setOf_eq] at hv ⊢
            have : ‖Y (e, v)‖ - ‖conditionalMean Γ Y e‖ ≤ ‖Y (e, v) - conditionalMean Γ Y e‖ :=
              norm_sub_norm_le _ _
            linarith
        _ = _ := hpre.symm
        _ ≤ t := hcheb
  have hΛ : replacementJoint π Γ Sset = ∫⁻ e, a e ∂π := Measure.compProd_apply hSm
  have hπT : π Tset ≤ 2 * normalizedJoint π Γ Y F {z | R < ‖Y z‖} := by
    have h1 : π Tset ≤ 2 * ∫⁻ e, inP Γ w Bset e ∂π := markov_two π _ (measurable_inP Γ w hwm hBset)
    rw [← normJoint_compl π Γ w hwm hBset, hBc] at h1
    exact h1
  calc replacementJoint π Γ Sset = ∫⁻ e, a e ∂π := hΛ
    _ ≤ ∫⁻ e, (Tset.indicator (fun _ => (1 : ℝ≥0∞)) e + t) ∂π := lintegral_mono_ae hae
    _ = π Tset + t := by
        rw [lintegral_add_right _ measurable_const, lintegral_indicator_const hTm, lintegral_const, measure_univ, mul_one, one_mul]
    _ ≤ _ := by gcongr

end AssemblyB

section CoreFamily
universe u_1 u_2 u_3

/-- THE CORE FROM THE HILBERT-SPACE GAUSSIAN LSI (G1): conclusion (1) of SP-09. -/
theorem sp09_core_of_lsi (hLSI : GaussianHilbertLSI.{u_4}) : SP09Core.{u_1, u_2, u_3, u_4} := by
  intro T₀ K Bd ι E V H i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 π i11 Γ i12 Y hY F hF hGauss hBd hZ hP ε hε
  obtain ⟨Cψ, hCψ, hprof⟩ := replacementCutoffProfile_derivative_bounded
  obtain ⟨R₁, hR₁⟩ := hP (ε / 6) (by linarith)
  set R : ℝ := max R₁ 1 with hRdef
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set Bm : ℝ := 8 * R ^ 2 + 16 * (K ^ 2 + 1) * K ^ 2 * (Bd (2 * R) / 2 + 4 * Cψ / R) ^ 2 with hBmdef
  have hBm0 : 0 ≤ Bm := by positivity
  obtain ⟨M', hM'1, hM'0, hMt⟩ := exists_threshold T₀ ε (Real.sqrt Bm) hε
  refine ⟨M', fun i => ?_⟩
  have hBmM : Bm ≤ (M' / 2) ^ 2 := by
    have h1 : Real.sqrt Bm ≤ M' / 2 := by linarith
    calc Bm = Real.sqrt Bm ^ 2 := (Real.sq_sqrt hBm0).symm
      _ ≤ (M' / 2) ^ 2 := by gcongr
  have hlocal : ∀ y : H i, ‖y‖ ≤ 2 * R → |F i y| ≤ Bd (2 * R) ∧ ‖fderiv ℝ (F i) y‖ ≤ Bd (2 * R) :=
    fun y hy => hBd (2 * R) i y hy
  have hb := lambda_tail hLSI (π i) (Γ i) (Y i) (hY i) (F i) (hF i) T₀ K (hGauss i) (hZ i)
    hR hCψ hprof hlocal hM'0 hBmM
  have hPR : normalizedJoint (π i) (Γ i) (Y i) (F i) {z | R < ‖Y i z‖} < ENNReal.ofReal (ε / 6) :=
    lt_of_le_of_lt (measure_mono fun z hz => by
      simp only [Set.mem_setOf_eq] at hz ⊢
      exact lt_of_le_of_lt (le_max_left _ _) hz) (hR₁ i)
  have h2 : 2 * normalizedJoint (π i) (Γ i) (Y i) (F i) {z | R < ‖Y i z‖} < ENNReal.ofReal (ε / 3) := by
    calc 2 * normalizedJoint (π i) (Γ i) (Y i) (F i) {z | R < ‖Y i z‖}
        = normalizedJoint (π i) (Γ i) (Y i) (F i) {z | R < ‖Y i z‖} * 2 := mul_comm _ _
      _ < ENNReal.ofReal (ε / 6) * 2 := ENNReal.mul_lt_mul_left (by norm_num) (by norm_num) hPR
      _ = ENNReal.ofReal (ε / 3) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
  calc replacementJoint (π i) (Γ i) {z | M' < ‖Y i z‖}
      ≤ _ := hb
    _ < ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add h2 hMt
    _ = ENNReal.ofReal (ε / 3 + ε / 2) := (ENNReal.ofReal_add (by linarith) (by linarith)).symm
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

/-- SP-09, the exact approved statement, conditional ONLY on the Hilbert-space Gaussian LSI (G1). -/
theorem sp09_of_lsi (hLSI : GaussianHilbertLSI.{u_4}) : SP09Statement.{u_1, u_2, u_3, u_4} :=
  sp09_of_core (sp09_core_of_lsi hLSI)

end CoreFamily

end NlsGge.Specification.SP09R1

#print axioms NlsGge.Specification.SP09R1.sp09_of_lsi
#print axioms NlsGge.Specification.SP09R1.fibre_norm_le
#print axioms NlsGge.Specification.SP09R1.lambda_tail
#print axioms NlsGge.Specification.SP09R1.gibbs_norm_bound

/-! ===== G1 proved from certified PB-19 ===== -/
namespace NlsGge.Specification.SP09R1
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology ContDiff
open NlsGge.Specification
universe u_4

section LSI
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- the Cameron-Martin dual norm is dominated by the root-covariance bound -/
theorem comp_iota_norm_le (ν : Measure H) [IsGaussian ν] (K : ℝ)
    (hK : ∀ h : H, ‖h‖ ≤ 1 → covarianceBilin (ν.map (fun y => y - ∫ y, y ∂ν)) h h ≤ K ^ 2)
    (L : H →L[ℝ] ℝ) : ‖L.comp (NlsGge.Probability.cameronMartinInclusion ν)‖ ≤ |K| * ‖L‖ := by
  set ℓ : H := (InnerProductSpace.toDual ℝ H).symm L with hℓ
  have hLx : ∀ x, L x = ⟪ℓ, x⟫ := fun x => by
    rw [hℓ, InnerProductSpace.toDual_symm_apply]
  have hnorm : ‖ℓ‖ = ‖L‖ := by rw [hℓ, LinearIsometryEquiv.norm_map]
  have h1 := NlsGge.Probability.cameronMartinInclusion_comp_norm_sq ν L
  have hmem : MemLp id 2 ν := IsGaussian.memLp_two_id
  have hv : ∫ x, (L x - ∫ y, L y ∂ν) ^ 2 ∂ν = covarianceBilin ν ℓ ℓ := by
    rw [covarianceBilin_self hmem, variance_eq_integral (by fun_prop)]
    simp only [hLx]
  have h2 := cov_le_of_unit (covarianceBilin (ν.map (fun y => y - ∫ y, y ∂ν))) hK ℓ
  rw [cov_centered_eq ν ℓ] at h2
  have h3 : ‖L.comp (NlsGge.Probability.cameronMartinInclusion ν)‖ ^ 2 ≤ (|K| * ‖L‖) ^ 2 := by
    rw [h1, hv, mul_pow, sq_abs, ← hnorm]
    exact h2
  exact le_of_sq_le_sq h3 (by positivity)

/-- the finite-dimensional spans of the first `d` elements of a dense sequence -/
def projSpan [Nonempty H] (d : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun i : Fin d => TopologicalSpace.denseSeq H i)

instance projSpan_fd [Nonempty H] (d : ℕ) : FiniteDimensional ℝ (projSpan (H := H) d) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem projSpan_tendsto [Nonempty H] (y : H) :
    Tendsto (fun d => (projSpan (H := H) d).starProjection y) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_dist_lt y hε
  refine ⟨n + 1, fun d hd => ?_⟩
  have hmem : TopologicalSpace.denseSeq H n ∈ projSpan (H := H) d := by
    refine Submodule.subset_span ⟨⟨n, by omega⟩, rfl⟩
  have h1 := Submodule.starProjection_minimal (U := projSpan (H := H) d) y
  have h2 : ‖y - (projSpan (H := H) d).starProjection y‖ ≤ ‖y - TopologicalSpace.denseSeq H n‖ := by
    rw [h1]
    exact ciInf_le (⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ : BddBelow (Set.range fun x : projSpan (H := H) d => ‖y - x‖))
      ⟨_, hmem⟩
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖y - (projSpan (H := H) d).starProjection y‖ ≤ ‖y - TopologicalSpace.denseSeq H n‖ := h2
    _ < ε := by rwa [dist_eq_norm] at hn

theorem exists_cylinder (V : Submodule ℝ H) [FiniteDimensional ℝ V] (B : H → ℝ) (hB : ContDiff ℝ 1 B) (m : H) :
    ∃ (r : ℕ) (A : H →L[ℝ] EuclideanSpace ℝ (Fin r)) (g : EuclideanSpace ℝ (Fin r) → ℝ),
      ContDiff ℝ 1 g ∧ ∀ x, g (A x) = B (m + V.starProjection (x - m)) := by
  set bV := stdOrthonormalBasis ℝ V with hbV
  set e : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := bV.repr with he
  set A : H →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    (e.toContinuousLinearEquiv : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))).comp
      V.orthogonalProjectionOnto with hA
  refine ⟨Module.finrank ℝ V, A, fun c => B (m + (e.symm (c - A m) : V)), ?_, ?_⟩
  · refine hB.comp (contDiff_const.add ?_)
    exact (V.subtypeL.contDiff).comp ((e.symm.contDiff).comp (contDiff_id.sub contDiff_const))
  · intro x
    simp only
    congr 2
    have : A x - A m = A (x - m) := (map_sub A x m).symm
    rw [this]
    simp only [hA, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply]
    rfl

end LSI

/-- THE HILBERT-SPACE GAUSSIAN LSI, from certified PB-19. -/
theorem gaussianHilbertLSI : GaussianHilbertLSI.{u_4} := by
  intro H _ _ _ _ _ _ ν _ K hK B hB hBb hDb
  haveI : Nonempty H := ⟨0⟩
  obtain ⟨M, hM⟩ := hBb
  obtain ⟨D, hD⟩ := hDb
  set m : H := ∫ y, y ∂ν with hm
  set P : ℕ → H →L[ℝ] H := fun d => (projSpan (H := H) d).starProjection with hP
  have hPn : ∀ d (y : H), ‖P d y‖ ≤ ‖y‖ := fun d y => Submodule.norm_starProjection_apply_le _ y
  have hPnorm : ∀ d, ‖P d‖ ≤ 1 := fun d =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by simpa using hPn d y)
  set Yd : ℕ → H → H := fun d x => m + P d (x - m) with hYd
  have hYdc : ∀ d, Continuous (Yd d) := fun d => by
    simp only [hYd]; exact continuous_const.add ((P d).continuous.comp (continuous_id.sub continuous_const))
  have hYlim : ∀ x, Tendsto (fun d => Yd d x) atTop (𝓝 x) := by
    intro x
    have h := (tendsto_const_nhds (x := m)).add (projSpan_tendsto (H := H) (x - m))
    simpa [hYd, hP] using h
  have hDBc : Continuous (fderiv ℝ B) := hB.continuous_fderiv one_ne_zero
  set b : ℕ → H → ℝ := fun d x => B (Yd d x) with hb
  set dd : ℕ → H → ℝ := fun d x => K * ‖fderiv ℝ B (Yd d x)‖ with hdd
  have hLSId : ∀ d, (∫ x, b d x ^ 2 * Real.log (b d x ^ 2) ∂ν) -
      (∫ x, b d x ^ 2 ∂ν) * Real.log (∫ x, b d x ^ 2 ∂ν) ≤ 2 * ∫ x, dd d x ^ 2 ∂ν := by
    intro d
    obtain ⟨r, A, g, hg, hgA⟩ := exists_cylinder (projSpan (H := H) d) B hB m
    have hpt : ∀ x, g (A x) = b d x := hgA
    have hbb : ∃ B' : ℝ, ∀ x, |g (A x)| ≤ B' := ⟨M, fun x => by rw [hpt]; exact hM _⟩
    have hfd : ∀ x, fderiv ℝ (fun y => g (A y)) x = (fderiv ℝ B (Yd d x)).comp (P d) := by
      intro x
      have hY : HasFDerivAt (Yd d) (P d) x := by
        have h1 : HasFDerivAt (fun y : H => y - m) (ContinuousLinearMap.id ℝ H) x :=
          (hasFDerivAt_id x).sub_const m
        have h2 := (P d).hasFDerivAt.comp x h1
        have h3 := h2.const_add m
        simpa [hYd] using h3
      have hh := (hB.differentiable one_ne_zero (Yd d x)).hasFDerivAt.comp x hY
      have hfun : (fun y => g (A y)) = fun y => B (Yd d y) := funext hpt
      rw [hfun]
      exact hh.fderiv
    have hderiv : ∀ x, ‖fderiv ℝ (fun y => g (A y)) x‖ ≤ ‖fderiv ℝ B (Yd d x)‖ := by
      intro x
      rw [hfd x]
      calc _ ≤ ‖fderiv ℝ B (Yd d x)‖ * ‖P d‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ B (Yd d x)‖ * 1 := by gcongr; exact hPnorm d
        _ = _ := mul_one _
    obtain ⟨h1, h2, h3, h4⟩ := NlsGge.Probability.gaussian_log_sobolev ν r A g hg hbb
      ⟨D, fun x => (hderiv x).trans (hD _)⟩
    have hbound : ∀ x, ‖(fderiv ℝ (fun y => g (A y)) x).comp (NlsGge.Probability.cameronMartinInclusion ν)‖ ^ 2 ≤
        dd d x ^ 2 := by
      intro x
      have h5 := comp_iota_norm_le ν K hK (fderiv ℝ (fun y => g (A y)) x)
      have h6 : ‖(fderiv ℝ (fun y => g (A y)) x).comp (NlsGge.Probability.cameronMartinInclusion ν)‖ ≤
          |K| * ‖fderiv ℝ B (Yd d x)‖ := h5.trans (mul_le_mul_of_nonneg_left (hderiv x) (abs_nonneg _))
      calc _ ≤ (|K| * ‖fderiv ℝ B (Yd d x)‖) ^ 2 := by gcongr
        _ = dd d x ^ 2 := by simp only [hdd, mul_pow, sq_abs]
    have hddint : Integrable (fun x => dd d x ^ 2) ν := by
      refine Integrable.of_bound (C := (|K| * D) ^ 2)
        (((continuous_const.mul ((hDBc.comp (hYdc d)).norm)).pow 2).measurable.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have : |dd d x| ≤ |K| * D := by
        simp only [hdd, abs_mul, abs_norm]
        exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
      calc dd d x ^ 2 = |dd d x| ^ 2 := (sq_abs _).symm
        _ ≤ (|K| * D) ^ 2 := by gcongr
    have hmono : ∫ x, ‖(fderiv ℝ (fun y => g (A y)) x).comp (NlsGge.Probability.cameronMartinInclusion ν)‖ ^ 2 ∂ν ≤
        ∫ x, dd d x ^ 2 ∂ν := integral_mono h3 hddint hbound
    have hl : (∫ x, g (A x) ^ 2 * Real.log (g (A x) ^ 2) ∂ν) -
        (∫ x, g (A x) ^ 2 ∂ν) * Real.log (∫ x, g (A x) ^ 2 ∂ν) =
        (∫ x, b d x ^ 2 * Real.log (b d x ^ 2) ∂ν) -
          (∫ x, b d x ^ 2 ∂ν) * Real.log (∫ x, b d x ^ 2 ∂ν) := by simp only [hpt]
    rw [← hl]
    exact h4.trans (by gcongr)
  have hmb : ∀ n x, |b n x| ≤ M := fun n x => hM _
  have hnd : ∀ n x, |dd n x| ≤ |K| * D := fun n x => by
    simp only [hdd, abs_mul, abs_norm]; exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _)
  obtain ⟨hiB, hiE, hiD, hfin⟩ := bounded_lsi_limit ν
    (b := b) (d := dd) (B := B) (D := fun x => K * ‖fderiv ℝ B x‖)
    (fun n => (hB.continuous.comp (hYdc n)).measurable)
    (fun n => (continuous_const.mul ((hDBc.comp (hYdc n)).norm)).measurable)
    hB.continuous.measurable (continuous_const.mul hDBc.norm).measurable
    hmb hM hnd (fun x => by
      simp only [abs_mul, abs_norm]; exact mul_le_mul_of_nonneg_left (hD _) (abs_nonneg _))
    (Filter.Eventually.of_forall fun x => (hB.continuous.tendsto x).comp (hYlim x))
    (Filter.Eventually.of_forall fun x => ((continuous_const.mul hDBc.norm).tendsto x).comp (hYlim x))
    hLSId
  refine ⟨hiB, hiE, ?_⟩
  have e : ∫ x, (K * ‖fderiv ℝ B x‖) ^ 2 ∂ν = K ^ 2 * ∫ x, ‖fderiv ℝ B x‖ ^ 2 ∂ν := by
    simp only [mul_pow]; exact integral_const_mul _ _
  rw [e] at hfin
  linarith

end NlsGge.Specification.SP09R1

namespace NlsGge.Specification.SP09R1
universe u_1 u_2 u_3 u_4

/-- SP-09, the exact approved statement, UNCONDITIONAL (modulo certified PB-19 and the vendored DGPS inputs it uses). -/
theorem sp09_unconditional : SP09Statement.{u_1, u_2, u_3, u_4} := sp09_of_lsi gaussianHilbertLSI

end NlsGge.Specification.SP09R1

#print axioms NlsGge.Specification.SP09R1.sp09_unconditional
#print axioms NlsGge.Specification.SP09R1.gaussianHilbertLSI
