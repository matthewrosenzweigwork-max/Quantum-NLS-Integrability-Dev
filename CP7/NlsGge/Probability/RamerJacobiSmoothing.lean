import NlsGge.Probability.RamerJacobiCutoffDensity
import NlsGge.Ramer.LocalBump
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Gaussian smoothing along the canonical Cameron--Martin space

The ambient space is Banach, with no smooth norm assumption. The derivative
comes from the proved L² derivative of the actual translation density.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace NlsGge.Probability.RamerJacobiSmoothing

open RamerJacobiCutoffDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Translate the argument of the bounded function before Gaussian averaging. -/
def translated (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) : BoundedContinuousFunction E ℝ :=
  f.compContinuous ⟨fun y => x + ε • y, by fun_prop⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem translated_apply (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x y : E) :
    translated f ε x y = f (x + ε • y) := rfl

variable (γ : Measure E) [IsGaussian γ]

/-- This L² vector is defined using the established bounded-function map. -/
def translatedL2 (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) : Lp ℝ 2 γ :=
  BoundedContinuousFunction.toLp 2 γ ℝ (translated f ε x)

theorem translatedL2_ae (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) :
    (translatedL2 γ f ε x : E → ℝ) =ᵐ[γ] fun y => f (x + ε • y) :=
  BoundedContinuousFunction.coeFn_toLp 2 γ ℝ (translated f ε x)

/-- Integrability is known before the smoothing integral is used. -/
theorem integrable_translated (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) :
    Integrable (fun y => f (x + ε • y)) γ :=
  (translated f ε x).integrable γ

def smoothing (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) : ℝ :=
  ∫ y, f (x + ε • y) ∂γ

theorem norm_translatedL2_le (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) :
    ‖translatedL2 γ f ε x‖ ≤ ‖f‖ := by
  have h := Lp.norm_le_of_ae_bound (norm_nonneg f)
    ((translatedL2_ae γ f ε x).mono fun y hy => by
      rw [hy]; exact f.norm_coe_le_norm _)
  simpa only [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one,
    NNReal.coe_one, Real.one_rpow, one_mul] using h

omit [MeasurableSpace E] [BorelSpace E] in
/-- A Lipschitz function remains Lipschitz as a family of bounded translated
functions, uniformly in the smoothing scale. -/
theorem lipschitzWith_translated (f : BoundedContinuousFunction E ℝ) {c : ℝ≥0}
    (hf : LipschitzWith c f) (ε : ℝ) : LipschitzWith c (translated f ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  apply (BoundedContinuousFunction.dist_le (mul_nonneg c.coe_nonneg dist_nonneg)).mpr
  intro y
  change dist (f (x + ε • y)) (f (z + ε • y)) ≤ _
  exact (hf.dist_le_mul _ _).trans_eq (by rw [dist_add_right])

theorem continuous_translatedL2 (f : BoundedContinuousFunction E ℝ) {c : ℝ≥0}
    (hf : LipschitzWith c f) (ε : ℝ) : Continuous (translatedL2 γ f ε) :=
  (BoundedContinuousFunction.toLp 2 γ ℝ).continuous.comp
    (lipschitzWith_translated f hf ε).continuous

/-- The H derivative, expressed by pairing against the SAME score isometry. -/
def smoothingDerivative (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) :
    CameronMartinSpace γ →L[ℝ] ℝ :=
  ε⁻¹ • (innerSL ℝ (translatedL2 γ f ε x)).comp
    (cameronMartinScoreIsometry γ).toContinuousLinearMap

theorem continuous_smoothingDerivative (f : BoundedContinuousFunction E ℝ) {c : ℝ≥0}
    (hf : LipschitzWith c f) (ε : ℝ) : Continuous (smoothingDerivative γ f ε) := by
  unfold smoothingDerivative
  exact (((innerSL ℝ).continuous.comp (continuous_translatedL2 γ f hf ε)).clm_comp
    continuous_const).const_smul ε⁻¹

theorem norm_smoothingDerivative_le (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) :
    ‖smoothingDerivative γ f ε x‖ ≤ |ε⁻¹| * ‖f‖ := by
  apply (smoothingDerivative γ f ε x).opNorm_le_bound (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  intro h
  change ‖ε⁻¹ * inner ℝ (translatedL2 γ f ε x)
    ((cameronMartinScoreIsometry γ) h)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs]
  calc
    |ε⁻¹| * ‖inner ℝ (translatedL2 γ f ε x) ((cameronMartinScoreIsometry γ) h)‖
      ≤ |ε⁻¹| * (‖translatedL2 γ f ε x‖ * ‖(cameronMartinScoreIsometry γ) h‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
    _ ≤ |ε⁻¹| * (‖f‖ * ‖h‖) := by
      rw [LinearIsometry.norm_map]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (norm_translatedL2_le γ f ε x) (norm_nonneg _)) (abs_nonneg _)
    _ = (|ε⁻¹| * ‖f‖) * ‖h‖ := (mul_assoc _ _ _).symm

/-- The convolution is a true L² pairing with the constant-one vector. -/
theorem smoothing_eq_inner_oneL2 (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E) :
    smoothing γ f ε x = inner ℝ (translatedL2 γ f ε x) (oneL2 γ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [translatedL2_ae γ f ε x, oneL2_ae γ] with y hy ho
  simp only [Real.inner_apply, hy, ho, mul_one]

theorem continuous_smoothing (f : BoundedContinuousFunction E ℝ) {c : ℝ≥0}
    (hf : LipschitzWith c f) (ε : ℝ) : Continuous (smoothing γ f ε) := by
  have heq : smoothing γ f ε = fun x => inner ℝ (translatedL2 γ f ε x) (oneL2 γ) :=
    funext (smoothing_eq_inner_oneL2 γ f ε)
  rw [heq]
  exact (continuous_translatedL2 γ f hf ε).inner continuous_const


variable [CompleteSpace E] [SecondCountableTopology E]
  (hcenter : ∀ L : E →L[ℝ] ℝ, (∫ x, L x ∂γ) = 0)

omit [CompleteSpace E] in
include hcenter in
/-- Both factors are in L², so the tilted integrand is integrable before
change of variables. -/
theorem integrable_translated_mul_density (f : BoundedContinuousFunction E ℝ) (ε : ℝ) (x : E)
    (h : CameronMartinSpace γ) :
    Integrable (fun y => f (x + ε • y) * translationDensity γ h y) γ := by
  have hf : MemLp (fun y => f (x + ε • y)) 2 γ :=
    MemLp.of_bound (by fun_prop) ‖f‖ (Eventually.of_forall fun y => f.norm_coe_le_norm _)
  exact hf.integrable_mul (cameronMartin_expScore_moments γ hcenter h).2.2.1

/-- Actual Cameron--Martin change of variables identifies the smoothed
increment with the L² pairing against the forward translation density. -/
theorem smoothing_add_inclusion (f : BoundedContinuousFunction E ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x : E) (h : CameronMartinSpace γ) :
    smoothing γ f ε (x + cameronMartinInclusion γ h) =
      inner ℝ (translatedL2 γ f ε x) (densityL2 γ hcenter (ε⁻¹ • h)) := by
  have hm : Measurable (fun y => y + cameronMartinInclusion γ (ε⁻¹ • h)) := by fun_prop
  have hf : AEStronglyMeasurable (fun y => f (x + ε • y))
      (γ.map (fun y => y + cameronMartinInclusion γ (ε⁻¹ • h))) := by fun_prop
  have hi := integrable_translated γ f ε (x + cameronMartinInclusion γ h)
  have ht := integrable_translated_mul_density γ hcenter f ε x (ε⁻¹ • h)
  have heq (y : E) : x + ε • (y + cameronMartinInclusion γ (ε⁻¹ • h)) =
      (x + cameronMartinInclusion γ h) + ε • y := by
    rw [smul_add, map_smul, smul_smul, mul_inv_cancel₀ hε, one_smul]
    abel
  rw [smoothing, ← integral_congr_ae (Eventually.of_forall fun y => congrArg f (heq y)),
    ← integral_map hm.aemeasurable hf, cameronMartin_map_add_eq_withDensity γ hcenter]
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [translatedL2_ae γ f ε x, densityL2_ae γ hcenter (ε⁻¹ • h)] with y hy hz
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [smul_eq_mul, Real.inner_apply, hy, hz, translationDensity, mul_comm]

include hcenter in
/-- H-Fréchet differentiability follows by composing the L² density derivative
with a bounded pairing. No ambient differentiability of f is required. -/
theorem hasFDerivAt_smoothing (f : BoundedContinuousFunction E ℝ) {ε : ℝ} (hε : ε ≠ 0) (x : E) :
    HasFDerivAt (fun h : CameronMartinSpace γ =>
      smoothing γ f ε (x + cameronMartinInclusion γ h))
      (smoothingDerivative γ f ε x) 0 := by
  let S : CameronMartinSpace γ →L[ℝ] CameronMartinSpace γ :=
    ε⁻¹ • ContinuousLinearMap.id ℝ _
  have hd : HasFDerivAt (fun h : CameronMartinSpace γ => densityL2 γ hcenter (S h))
      ((cameronMartinScoreIsometry γ).toContinuousLinearMap.comp S) 0 := by
    have hd0 : HasFDerivAt (densityL2 γ hcenter)
        (cameronMartinScoreIsometry γ).toContinuousLinearMap (S 0) := by
      rw [map_zero]; exact hasFDerivAt_densityL2_zero γ hcenter
    exact hd0.comp 0 S.hasFDerivAt
  have hp := (innerSL ℝ (translatedL2 γ f ε x)).hasFDerivAt.comp 0 hd
  have heq : (fun h : CameronMartinSpace γ =>
      smoothing γ f ε (x + cameronMartinInclusion γ h)) =
      fun h => inner ℝ (translatedL2 γ f ε x) (densityL2 γ hcenter (S h)) :=
    funext (smoothing_add_inclusion γ hcenter f hε x)
  rw [heq]
  have hmaps : smoothingDerivative γ f ε x =
      (innerSL ℝ (translatedL2 γ f ε x)).comp
        ((cameronMartinScoreIsometry γ).toContinuousLinearMap.comp S) := by
    ext h
    simp only [smoothingDerivative, S, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [hmaps]
  exact hp
/-- Gaussian first-moment control gives UNIFORM approximation, without
compactness or an ambient smooth norm. -/
theorem norm_smoothing_sub_le (f : BoundedContinuousFunction E ℝ) {c : ℝ≥0}
    (hf : LipschitzWith c f) (ε : ℝ) (x : E) :
    ‖smoothing γ f ε x - f x‖ ≤ c * |ε| * (∫ y : E, ‖y‖ ∂γ) := by
  have hi := integrable_translated γ f ε x
  have hbound : Integrable (fun y : E => (c : ℝ) * |ε| * ‖y‖) γ :=
    (IsGaussian.integrable_fun_id (μ := γ)).norm.const_mul _
  have hb (y : E) : ‖f (x + ε • y) - f x‖ ≤ (c : ℝ) * |ε| * ‖y‖ := by
    have hd : dist (x + ε • y) x = |ε| * ‖y‖ := by
      rw [dist_eq_norm, show x + ε • y - x = ε • y by abel,
        norm_smul, Real.norm_eq_abs]
    simpa only [Real.dist_eq, ← Real.norm_eq_abs, hd, mul_assoc] using hf.dist_le_mul (x + ε • y) x
  calc
    ‖smoothing γ f ε x - f x‖ = ‖∫ y, f (x + ε • y) - f x ∂γ‖ := by
      rw [integral_sub hi (integrable_const _)]; simp only [smoothing, integral_const,
        probReal_univ, one_smul]
    _ ≤ ∫ y : E, (c : ℝ) * |ε| * ‖y‖ ∂γ :=
      norm_integral_le_of_norm_le hbound (Eventually.of_forall hb)
    _ = _ := integral_const_mul _ _

/-- A literal bounded Lipschitz ramp on a Banach ball. -/
def radialRamp (x₀ : E) (r : ℝ) (x : E) : ℝ :=
  max 0 (min 1 ((2 * r - dist x x₀) / r))

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
theorem lipschitzWith_radialRamp (x₀ : E) (r : ℝ) :
    LipschitzWith ‖r⁻¹‖₊ (radialRamp x₀ r) := by
  have h : LipschitzWith ‖r⁻¹‖₊ (fun x : E => (2 * r - dist x x₀) / r) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [Real.dist_eq, ← sub_div,
      show 2 * r - dist x x₀ - (2 * r - dist z x₀) = -(dist x x₀ - dist z x₀) by ring,
      abs_div, abs_neg]
    change |dist x x₀ - dist z x₀| / |r| ≤ ‖r⁻¹‖ * dist x z
    rw [Real.norm_eq_abs, abs_inv, div_eq_mul_inv, mul_comm _ |r|⁻¹]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le x z x₀) (inv_nonneg.mpr (abs_nonneg _))
  exact (h.const_min 1).const_max 0

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
theorem radialRamp_mem_Icc (x₀ : E) (r : ℝ) (x : E) :
    radialRamp x₀ r x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Bounded continuous packaging of the actual radial ramp. -/
def radialRampBCF (x₀ : E) (r : ℝ) : BoundedContinuousFunction E ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (radialRamp x₀ r)
    (lipschitzWith_radialRamp x₀ r).continuous 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (radialRamp_mem_Icc x₀ r x).1]
      exact (radialRamp_mem_Icc x₀ r x).2)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
theorem radialRamp_eq_one (x₀ : E) {r : ℝ} (hr : 0 < r)
    {x : E} (hx : x ∈ Metric.ball x₀ r) : radialRamp x₀ r x = 1 := by
  have hdist : dist x x₀ < r := hx
  have hratio : 1 ≤ (2 * r - dist x x₀) / r :=
    (le_div_iff₀ hr).mpr (by linarith only [hdist])
  rw [radialRamp, min_eq_left hratio, max_eq_right zero_le_one]

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E] in
theorem radialRamp_eq_zero (x₀ : E) {r : ℝ} (hr : 0 < r)
    {x : E} (hx : x ∉ Metric.ball x₀ (2 * r)) : radialRamp x₀ r x = 0 := by
  have hdist : 2 * r ≤ dist x x₀ := not_lt.mp hx
  have hratio : (2 * r - dist x x₀) / r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdist) hr.le
  exact max_eq_left ((min_le_right _ _).trans hratio)

/-- Every bounded Lipschitz function has a uniformly close Gaussian smoothing
with nonzero scale. The scale is actually constructed from the first moment. -/
theorem exists_smoothing_uniform_approx (f : BoundedContinuousFunction E ℝ)
    {c : ℝ≥0} (hf : LipschitzWith c f) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖smoothing γ f ε x - f x‖ < η := by
  let M : ℝ := ∫ y : E, ‖y‖ ∂γ
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hden : 0 < (c : ℝ) * M + 1 := by positivity
  let ε : ℝ := η / ((c : ℝ) * M + 1)
  have hε : 0 < ε := div_pos hη hden
  refine ⟨ε, hε, fun x => (norm_smoothing_sub_le γ f hf ε x).trans_lt ?_⟩
  rw [abs_of_pos hε]
  calc
    (c : ℝ) * ε * (∫ y : E, ‖y‖ ∂γ) = η * ((c : ℝ) * M) / ((c : ℝ) * M + 1) := by
      dsimp only [ε, M]; ring
    _ < η := (div_lt_iff₀ hden).mpr (by nlinarith only [hη])

include hcenter in
/-- Actual bounded H-C¹ cutoffs on the arbitrary Banach AWS. Exact plateaus
follow from a scalar smooth clamp after uniform Gaussian approximation. -/
theorem exists_bounded_hC1_cutoff (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ (χ : E → ℝ) (A : E → (CameronMartinSpace γ →L[ℝ] ℝ)),
      Continuous χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      EqOn χ (fun _ => 1) (Metric.ball x₀ r) ∧
      EqOn χ (fun _ => 0) (Metric.ball x₀ (2 * r))ᶜ ∧
      Continuous A ∧ (∃ M : ℝ, ∀ x, ‖A x‖ ≤ M) ∧
      ∀ x, HasFDerivAt (fun h : CameronMartinSpace γ =>
        χ (x + cameronMartinInclusion γ h)) (A x) 0 := by
  let f := radialRampBCF x₀ r
  have hf : LipschitzWith ‖r⁻¹‖₊ f := lipschitzWith_radialRamp x₀ r
  obtain ⟨ε, hε, happ⟩ := exists_smoothing_uniform_approx γ f hf (show (0 : ℝ) < 1 / 8 by norm_num)
  let v : E → ℝ := fun x => 2 * smoothing γ f ε x - 1 / 2
  let χ : E → ℝ := fun x => Real.smoothTransition (v x)
  let A : E → (CameronMartinSpace γ →L[ℝ] ℝ) := fun x =>
    deriv Real.smoothTransition (v x) • ((2 : ℝ) • smoothingDerivative γ f ε x)
  have hv : Continuous v := ((continuous_smoothing γ f hf ε).const_mul 2).sub continuous_const
  have hder : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := NlsGge.Ramer.smoothTransition_deriv_bounded
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨χ, A, Real.smoothTransition.continuous.comp hv,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ?_, ?_, (hder.comp hv).smul ((continuous_smoothingDerivative γ f hf ε).const_smul (2 : ℝ)),
    ⟨M * (2 * (|ε⁻¹| * ‖f‖)), ?_⟩, ?_⟩
  · intro x hx
    have hf1 : f x = 1 := radialRamp_eq_one x₀ hr hx
    have hh := happ x
    rw [hf1, Real.norm_eq_abs] at hh
    exact Real.smoothTransition.one_of_one_le (by dsimp only [v]; linarith only [(abs_lt.mp hh).1])
  · intro x hx
    have hf0 : f x = 0 := radialRamp_eq_zero x₀ hr hx
    have hh := happ x
    rw [hf0, sub_zero, Real.norm_eq_abs] at hh
    exact Real.smoothTransition.zero_of_nonpos (by dsimp only [v]; linarith only [(abs_lt.mp hh).2])
  · intro x
    calc
      ‖A x‖ ≤ ‖deriv Real.smoothTransition (v x)‖ * ‖(2 : ℝ) • smoothingDerivative γ f ε x‖ :=
        ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ M * (2 * (|ε⁻¹| * ‖f‖)) := by
        apply mul_le_mul (hM (v x)) _
          (ContinuousLinearMap.opNorm_nonneg ((2 : ℝ) • smoothingDerivative γ f ε x)) hM0
        calc
          ‖(2 : ℝ) • smoothingDerivative γ f ε x‖ ≤ ‖(2 : ℝ)‖ * ‖smoothingDerivative γ f ε x‖ :=
            ContinuousLinearMap.opNorm_smul_le _ _
          _ ≤ 2 * (|ε⁻¹| * ‖f‖) := by
            norm_num only [Real.norm_ofNat]
            exact mul_le_mul_of_nonneg_left (norm_smoothingDerivative_le γ f ε x) (by norm_num)
  · intro x
    have hd := ((hasFDerivAt_smoothing γ hcenter f hε.ne' x).const_mul 2).sub_const (1 / 2)
    have hφ := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (v x)
    have hv0 : (fun h : CameronMartinSpace γ =>
        2 * smoothing γ f ε (x + cameronMartinInclusion γ h) - 1 / 2) 0 = v x := by
      simp only [map_zero, add_zero, v]
    have hφ0 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (v x))
        ((fun h : CameronMartinSpace γ =>
          2 * smoothing γ f ε (x + cameronMartinInclusion γ h) - 1 / 2) 0) :=
      hv0.symm ▸ hφ.hasDerivAt
    exact hφ0.comp_hasFDerivAt 0 hd

end NlsGge.Probability.RamerJacobiSmoothing
