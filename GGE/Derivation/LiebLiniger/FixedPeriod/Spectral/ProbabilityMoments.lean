import LiebLiniger.FixedPeriod.Spectral.GGEWeights
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Concrete exponential moments for the source independent action law.
Finiteness is proved through nonnegative integrals before Bochner expectations.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

open NlsGge NlsGge.Weights MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {c : ℕ → ℝ}

/-- Exponential tilting of one genuine exponential density changes its rate. -/
lemma exponential_tilted_density (a t x : ℝ) (ha : 0 < a) (ht : t < a) :
    gammaPDF 1 a x * ENNReal.ofReal (Real.exp (t * x)) =
      ENNReal.ofReal (a / (a - t)) * gammaPDF 1 (a - t) x := by
  have hat : 0 < a - t := sub_pos.mpr ht
  by_cases hx : 0 ≤ x
  · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (div_nonneg ha.le hat.le)]
    congr 1
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, Real.Gamma_one, div_one, mul_one]
    rw [mul_assoc, ← Real.exp_add,
      show -(a * x) + t * x = -((a - t) * x) by ring]
    field_simp [hat.ne']
  · rw [gammaPDF_of_neg (not_le.mp hx), gammaPDF_of_neg (not_le.mp hx), zero_mul, mul_zero]

lemma exponential_mgf_lintegral (a t : ℝ) (ha : 0 < a) (ht : t < a) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (t * x)) ∂expMeasure a) =
      ENNReal.ofReal ((1 - t / a)⁻¹) := by
  have hat : 0 < a - t := sub_pos.mpr ht
  unfold expMeasure gammaMeasure
  rw [lintegral_withDensity_eq_lintegral_mul volume (f := gammaPDF 1 a)
    (measurable_gammaPDFReal 1 a).ennreal_ofReal (by fun_prop)]
  simp_rw [Pi.mul_apply, exponential_tilted_density a t _ ha ht]
  rw [lintegral_const_mul (f := gammaPDF 1 (a - t)) _
      (measurable_gammaPDFReal 1 (a - t)).ennreal_ofReal,
    lintegral_gammaPDF_eq_one zero_lt_one hat, mul_one]
  congr 1
  field_simp [ha.ne', hat.ne']

/-- The scalar Bochner expectation is used only after its nonnegative
integral is proved finite. -/
theorem exponential_mgf (a t : ℝ) (ha : 0 < a) (ht : t < a) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (expMeasure a) ∧
      (∫ x : ℝ, Real.exp (t * x) ∂expMeasure a) = (1 - t / a)⁻¹ := by
  have hm : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x)) (expMeasure a) := by fun_prop
  have hn : ∀ᵐ x ∂expMeasure a, 0 ≤ Real.exp (t * x) :=
    Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
  have hi : Integrable (fun x : ℝ => Real.exp (t * x)) (expMeasure a) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm hn).1
    rw [exponential_mgf_lintegral a t ha ht]
    exact ENNReal.ofReal_ne_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable,
    exponential_mgf_lintegral a t ha ht, ENNReal.toReal_ofReal]
  exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one ha).2 ht.le))

/-- The full product action law has the exact finite-set exponential
moment formula, including the empty set and zero coefficients. -/
theorem exponential_actions_finite_mgf (b : CoefficientBounds c) (L : ℝ)
    (F : Finset ℤ) (d : ℤ → ℝ≥0) (η : ℝ≥0)
    (h : ∀ m ∈ F, (η : ℝ) * (d m : ℝ) < weight c (2 * Real.pi * (m : ℝ) / L)) :
    Integrable (fun E : ℤ → ℝ => Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m))
      (fullWeightActionLaw b L) ∧
    (∫ E : ℤ → ℝ, Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m)
      ∂fullWeightActionLaw b L) =
      ∏ m ∈ F, (1 - (η : ℝ) * (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L))⁻¹ := by
  letI (m : ℤ) : IsProbabilityMeasure
      (expMeasure (weight c (2 * Real.pi * (m : ℝ) / L))) :=
    isProbabilityMeasure_expMeasure
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)
  let X : ℤ → (ℤ → ℝ) → ℝ≥0∞ := fun m E =>
    ENNReal.ofReal (Real.exp ((η : ℝ) * (d m : ℝ) * E m))
  have hX : iIndepFun X (fullWeightActionLaw b L) := by
    exact iIndepFun_infinitePi (X := fun (m : ℤ) (x : ℝ) =>
      ENNReal.ofReal (Real.exp ((η : ℝ) * (d m : ℝ) * x))) (fun m => by fun_prop)
  have hmX (m : ℤ) : Measurable (X m) := by fun_prop
  have hratio (m : ℤ) (hm : m ∈ F) :
      0 ≤ (1 - (η : ℝ) * (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L))⁻¹ := by
    apply inv_nonneg.mpr
    apply sub_nonneg.mpr
    exact (div_le_one (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)).2
      (h m hm).le
  have hcoord (m : ℤ) (hm : m ∈ F) :
      (∫⁻ E : ℤ → ℝ, X m E ∂fullWeightActionLaw b L) =
        ENNReal.ofReal ((1 - (η : ℝ) * (d m : ℝ) /
          weight c (2 * Real.pi * (m : ℝ) / L))⁻¹) := by
    have hh := exponential_mgf_lintegral
      (weight c (2 * Real.pi * (m : ℝ) / L)) ((η : ℝ) * (d m : ℝ))
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _) (h m hm)
    rw [← fullWeightActionLaw_map_eval b L m,
      lintegral_map (by fun_prop) (measurable_pi_apply m)] at hh
    exact hh
  have hexp (E : ℤ → ℝ) :
      ENNReal.ofReal (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m)) =
        ∏ m ∈ F, X m E := by
    have heq : (η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m =
        ∑ m ∈ F, (η : ℝ) * (d m : ℝ) * E m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    rw [heq, Real.exp_sum]
    exact ENNReal.ofReal_prod_of_nonneg (fun m hm => (Real.exp_pos _).le)
  have hlin : (∫⁻ E : ℤ → ℝ,
      ENNReal.ofReal (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m))
      ∂fullWeightActionLaw b L) = ENNReal.ofReal
      (∏ m ∈ F, (1 - (η : ℝ) * (d m : ℝ) /
        weight c (2 * Real.pi * (m : ℝ) / L))⁻¹) := by
    simp_rw [hexp]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun F X hX hmX]
    calc
      (∏ m ∈ F, ∫⁻ E : ℤ → ℝ, X m E ∂fullWeightActionLaw b L) =
          ∏ m ∈ F, ENNReal.ofReal ((1 - (η : ℝ) * (d m : ℝ) /
            weight c (2 * Real.pi * (m : ℝ) / L))⁻¹) := Finset.prod_congr rfl hcoord
      _ = _ := (ENNReal.ofReal_prod_of_nonneg hratio).symm
  have hsumMeas : Measurable (fun E : ℤ → ℝ => ∑ m ∈ F, (d m : ℝ) * E m) :=
    Finset.measurable_fun_sum F
      (fun m hm => ((measurable_pi_apply m : Measurable (fun E : ℤ → ℝ => E m)).const_mul
        (d m : ℝ)))
  have hm : AEStronglyMeasurable
      (fun E : ℤ → ℝ => Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m))
      (fullWeightActionLaw b L) := (hsumMeas.const_mul (η : ℝ)).exp.aestronglyMeasurable
  have hn : ∀ᵐ E ∂fullWeightActionLaw b L,
      0 ≤ Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m) :=
    Filter.Eventually.of_forall (fun E => (Real.exp_pos _).le)
  have hi : Integrable
      (fun E : ℤ → ℝ => Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m))
      (fullWeightActionLaw b L) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm hn).1
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable, hlin,
    ENNReal.toReal_ofReal (Finset.prod_nonneg hratio)]

/-- LLFP-S4-021. The quarter-power exponential is absorbed by every
positive linear exponential, with a constant independent of x. -/
theorem quarter_power_exponential_bound {b η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 0,
      Real.exp (b * x ^ (1 / 4 : ℝ)) ≤ C * Real.exp (η * x) := by
  let T : ℝ := max 1 (b / η)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  refine ⟨Real.exp (b * T), Real.exp_pos _, ?_⟩
  intro x hx
  let y : ℝ := x ^ (1 / 4 : ℝ)
  have hy : 0 ≤ y := Real.rpow_nonneg hx _
  have hy4 : y ^ 4 = x := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hbound : b * y ≤ b * T + η * x := by
    by_cases hyT : y ≤ T
    · have hs := mul_le_mul_of_nonneg_left hyT hb.le
      have hηx := mul_nonneg hη.le hx
      linarith only [hs, hηx]
    · have hTy : T ≤ y := (not_le.mp hyT).le
      have hy1 : 1 ≤ y := hT1.trans hTy
      have hby : b ≤ η * y := by
        have hdiv := (le_max_right 1 (b / η)).trans hTy
        simpa only [mul_comm] using (div_le_iff₀ hη).1 hdiv
      have hy24 : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ hy1 (by norm_num : 2 ≤ 4)
      have hby2 := mul_le_mul_of_nonneg_right hby hy
      have hηy := mul_le_mul_of_nonneg_left hy24 hη.le
      have hbT := mul_nonneg hb.le hT0
      rw [hy4] at hηy
      nlinarith only [hby2, hηy, hbT]
  calc
    Real.exp (b * x ^ (1 / 4 : ℝ)) ≤ Real.exp (b * T + η * x) :=
      Real.exp_le_exp.mpr hbound
    _ = Real.exp (b * T) * Real.exp (η * x) := Real.exp_add _ _

/-- The source logarithmic bound, with its exact half-unit range. -/
lemma negative_log_one_sub_bound (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 1 / 2) :
    0 ≤ -Real.log (1 - t) ∧ -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith only [htop]
  have hlo : Real.log (1 - t) ≤ 0 := Real.log_nonpos hpos.le (by linarith only [ht])
  have hbase := Real.one_sub_inv_le_log_of_pos hpos
  have hinv : (1 - t)⁻¹ - 1 = t / (1 - t) := by
    field_simp [hpos.ne']
    ring
  have hfrac : t / (1 - t) ≤ 2 * t := by
    apply (div_le_iff₀ hpos).2
    have hp : 0 ≤ t * (1 - 2 * t) := mul_nonneg ht (by linarith only [htop])
    nlinarith only [hp]
  constructor
  · linarith only [hlo]
  · linarith only [hbase, hinv, hfrac]

/-- The infinite reciprocal product in S4-019 converges with the exact
source bound. The countable expectation identity is a separate obligation. -/
theorem reciprocal_product_multipliable (q : ℤ → ℝ) (hq : ∀ m, 0 ≤ q m)
    (hhalf : ∀ m, q m ≤ 1 / 2) (hs : Summable q) :
    Multipliable (fun m : ℤ => (1 - q m)⁻¹) ∧
      (∏' m : ℤ, (1 - q m)⁻¹) ≤ Real.exp (2 * ∑' m : ℤ, q m) := by
  have hpos (m : ℤ) : 0 < 1 - q m := by linarith only [hhalf m]
  have hlog : Summable (fun m : ℤ => -Real.log (1 - q m)) :=
    (hs.mul_left 2).of_nonneg_of_le
      (fun m => (negative_log_one_sub_bound (q m) (hq m) (hhalf m)).1)
      (fun m => (negative_log_one_sub_bound (q m) (hq m) (hhalf m)).2)
  have hprod : HasProd (fun m : ℤ => (1 - q m)⁻¹)
      (Real.exp (∑' m : ℤ, -Real.log (1 - q m))) := by
    apply Real.hasProd_of_hasSum_log (fun m => inv_pos.mpr (hpos m))
    simpa only [Real.log_inv] using hlog.hasSum
  refine ⟨hprod.multipliable, ?_⟩
  rw [hprod.tprod_eq]
  apply Real.exp_le_exp.mpr
  calc
    (∑' m : ℤ, -Real.log (1 - q m)) ≤ ∑' m : ℤ, 2 * q m :=
      hlog.tsum_le_tsum
        (fun m => (negative_log_one_sub_bound (q m) (hq m) (hhalf m)).2) (hs.mul_left 2)
    _ = 2 * ∑' m : ℤ, q m := hs.tsum_mul_left 2

/-- A general nonnegative action sum, prior to proving its finiteness. -/
def weightedActionSum (d : ℤ → ℝ≥0) (E : ℤ → ℝ) : ℝ≥0∞ :=
  ∑' m : ℤ, ENNReal.ofReal ((d m : ℝ) * E m)

lemma weightedActionSum_measurable (d : ℤ → ℝ≥0) : Measurable (weightedActionSum d) := by
  exact Measurable.tsum (fun m => by fun_prop)

/-- Exact first moment for every nonnegative source action weight. -/
theorem weighted_actions_first_moment (b : CoefficientBounds c) (L : ℝ) (d : ℤ → ℝ≥0) :
    (∫⁻ E : ℤ → ℝ, weightedActionSum d E ∂fullWeightActionLaw b L) =
      ∑' m : ℤ, ENNReal.ofReal
        ((d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L)) := by
  unfold weightedActionSum
  rw [lintegral_tsum (fun m => (by fun_prop : Measurable
    (fun E : ℤ → ℝ => ENNReal.ofReal ((d m : ℝ) * E m))).aemeasurable)]
  apply tsum_congr
  intro m
  let a : ℝ := weight c (2 * Real.pi * (m : ℝ) / L)
  have ha : 0 < a := weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _
  have hmean : (∫⁻ E : ℤ → ℝ, ENNReal.ofReal (a * E m) ∂fullWeightActionLaw b L) = 1 := by
    have hh := exponential_normalized_mean a ha
    rw [← fullWeightActionLaw_map_eval b L m,
      lintegral_map (by fun_prop) (measurable_pi_apply m)] at hh
    exact hh
  have heq (E : ℤ → ℝ) : ENNReal.ofReal ((d m : ℝ) * E m) =
      ENNReal.ofReal ((d m : ℝ) / a) * ENNReal.ofReal (a * E m) := by
    rw [← ENNReal.ofReal_mul (div_nonneg (d m).coe_nonneg ha.le)]
    congr 1
    field_simp [ha.ne']
  simp_rw [heq]
  rw [lintegral_const_mul _ (by fun_prop), hmean, mul_one]

/-- Summable rate-normalized coefficients imply finiteness of the
nonnegative random sum, before the real sum is interpreted. -/
theorem weighted_actions_summable_ae (b : CoefficientBounds c) (L : ℝ) (d : ℤ → ℝ≥0)
    (hd : Summable (fun m : ℤ =>
      (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L))) :
    ∀ᵐ E ∂fullWeightActionLaw b L, Summable (fun m : ℤ => (d m : ℝ) * E m) := by
  have hfinite : ∀ᵐ E ∂fullWeightActionLaw b L, weightedActionSum d E < ⊤ := by
    apply ae_lt_top (weightedActionSum_measurable d)
    rw [weighted_actions_first_moment b L d]
    exact hd.tsum_ofReal_ne_top
  filter_upwards [hfinite, fullWeightActionLaw_nonnegative_ae b L] with E hfin hE
  have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp
    (show (∑' m : ℤ, (((d m : ℝ) * E m).toNNReal : ℝ≥0∞)) ≠ ⊤ from hfin.ne)
  exact hs.congr (fun m => Real.coe_toNNReal _ (mul_nonneg (d m).coe_nonneg (hE m)))

/-- The countable moment formula at any fixed nonnegative parameter whose
rate-normalized coefficients are uniformly at most one half. This pointwise
uniform condition is the source condition η sup(dₘ/aₘ)≤1/2. -/
theorem weighted_actions_countable_mgf (b : CoefficientBounds c) (L : ℝ)
    (d : ℤ → ℝ≥0) (η : ℝ≥0)
    (hd : Summable (fun m : ℤ =>
      (d m : ℝ) / weight c (2 * Real.pi * (m : ℝ) / L)))
    (hsmall : ∀ m : ℤ, (η : ℝ) * (d m : ℝ) /
      weight c (2 * Real.pi * (m : ℝ) / L) ≤ 1 / 2) :
    Integrable (fun E : ℤ → ℝ => Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m))
      (fullWeightActionLaw b L) ∧
    (∫ E : ℤ → ℝ, Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m)
      ∂fullWeightActionLaw b L) =
      ∏' m : ℤ, (1 - (η : ℝ) * (d m : ℝ) /
        weight c (2 * Real.pi * (m : ℝ) / L))⁻¹ ∧
    Multipliable (fun m : ℤ => (1 - (η : ℝ) * (d m : ℝ) /
      weight c (2 * Real.pi * (m : ℝ) / L))⁻¹) := by
  let q : ℤ → ℝ := fun m => (η : ℝ) * (d m : ℝ) /
    weight c (2 * Real.pi * (m : ℝ) / L)
  have hq (m : ℤ) : 0 ≤ q m :=
    div_nonneg (mul_nonneg η.coe_nonneg (d m).coe_nonneg)
      (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _).le
  have hqs : Summable q := by
    exact (hd.mul_left (η : ℝ)).congr (fun m => by dsimp [q]; ring)
  have hprod := reciprocal_product_multipliable q hq hsmall hqs
  let P : ℝ := ∏' m : ℤ, (1 - q m)⁻¹
  have hP : 0 ≤ P := tprod_nonneg (fun m => inv_nonneg.mpr (by linarith only [hsmall m]))
  have hprT : Filter.Tendsto (fun F : Finset ℤ => ∏ m ∈ F, (1 - q m)⁻¹)
      Filter.atTop (nhds P) := hprod.1.hasProd
  have hlinF (F : Finset ℤ) :
      (∫⁻ E : ℤ → ℝ, ENNReal.ofReal
        (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m)) ∂fullWeightActionLaw b L) =
        ENNReal.ofReal (∏ m ∈ F, (1 - q m)⁻¹) := by
    have hlt (m : ℤ) (hm : m ∈ F) :
        (η : ℝ) * (d m : ℝ) < weight c (2 * Real.pi * (m : ℝ) / L) := by
      apply (div_lt_one (weight_pos b.lower b.upper c b.lower_pos b.lower_le b.le_upper _)).1
      exact (hsmall m).trans_lt (by norm_num)
    have hh := exponential_actions_finite_mgf b L F d η hlt
    rw [← ofReal_integral_eq_lintegral_ofReal hh.1
      (Filter.Eventually.of_forall (fun E => (Real.exp_pos _).le)), hh.2]
  have hlinT : Filter.Tendsto
      (fun F : Finset ℤ => ∫⁻ E : ℤ → ℝ, ENNReal.ofReal
        (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m)) ∂fullWeightActionLaw b L)
      Filter.atTop (nhds (ENNReal.ofReal P)) := by
    have heq : (fun F : Finset ℤ => ∫⁻ E : ℤ → ℝ, ENNReal.ofReal
        (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m)) ∂fullWeightActionLaw b L) =
        (fun F : Finset ℤ => ENNReal.ofReal (∏ m ∈ F, (1 - q m)⁻¹)) := funext hlinF
    rw [heq]
    exact ENNReal.tendsto_ofReal hprT
  have hsumAE := weighted_actions_summable_ae b L d hd
  have hpoint : ∀ᵐ E ∂fullWeightActionLaw b L,
      Filter.Tendsto (fun F : Finset ℤ => ENNReal.ofReal
        (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m))) Filter.atTop
      (nhds (ENNReal.ofReal (Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m)))) := by
    filter_upwards [hsumAE] with E hs
    have ht : Filter.Tendsto (fun F : Finset ℤ => ∑ m ∈ F, (d m : ℝ) * E m)
        Filter.atTop (nhds (∑' m : ℤ, (d m : ℝ) * E m)) := hs.hasSum
    exact ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp (ht.const_mul (η : ℝ)))
  have hmF (F : Finset ℤ) : Measurable (fun E : ℤ → ℝ => ENNReal.ofReal
      (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m))) := by fun_prop
  have hUpper : (∫⁻ E : ℤ → ℝ, ENNReal.ofReal
      (Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m)) ∂fullWeightActionLaw b L) ≤
      ENNReal.ofReal P := by
    calc
      _ = ∫⁻ E : ℤ → ℝ, Filter.liminf (fun F : Finset ℤ => ENNReal.ofReal
          (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m))) Filter.atTop
          ∂fullWeightActionLaw b L :=
        lintegral_congr_ae (hpoint.mono (fun E ht => ht.liminf_eq.symm))
      _ ≤ Filter.liminf (fun F : Finset ℤ => ∫⁻ E : ℤ → ℝ, ENNReal.ofReal
          (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m)) ∂fullWeightActionLaw b L)
          Filter.atTop := lintegral_liminf_le hmF
      _ = ENNReal.ofReal P := hlinT.liminf_eq
  have hLowerF (F : Finset ℤ) :
      (∫⁻ E : ℤ → ℝ, ENNReal.ofReal
        (Real.exp ((η : ℝ) * ∑ m ∈ F, (d m : ℝ) * E m)) ∂fullWeightActionLaw b L) ≤
      ∫⁻ E : ℤ → ℝ, ENNReal.ofReal
        (Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m)) ∂fullWeightActionLaw b L := by
    apply lintegral_mono_ae
    filter_upwards [hsumAE, fullWeightActionLaw_nonnegative_ae b L] with E hs hE
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum F (fun m hm => mul_nonneg (d m).coe_nonneg (hE m))) η.coe_nonneg
  have hEq : (∫⁻ E : ℤ → ℝ, ENNReal.ofReal
      (Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m)) ∂fullWeightActionLaw b L) =
      ENNReal.ofReal P :=
    le_antisymm hUpper (le_of_tendsto' hlinT hLowerF)
  have hsumMeas : Measurable (fun E : ℤ → ℝ => ∑' m : ℤ, (d m : ℝ) * E m) :=
    Measurable.tsum (fun m => by fun_prop)
  have hm : AEStronglyMeasurable
      (fun E : ℤ → ℝ => Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m))
      (fullWeightActionLaw b L) := (hsumMeas.const_mul (η : ℝ)).exp.aestronglyMeasurable
  have hn : ∀ᵐ E ∂fullWeightActionLaw b L,
      0 ≤ Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m) :=
    Filter.Eventually.of_forall (fun E => (Real.exp_pos _).le)
  have hi : Integrable
      (fun E : ℤ → ℝ => Real.exp ((η : ℝ) * ∑' m : ℤ, (d m : ℝ) * E m))
      (fullWeightActionLaw b L) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm hn).1
    rw [hEq]
    exact ENNReal.ofReal_ne_top
  refine ⟨hi, ?_, hprod.1⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable, hEq,
    ENNReal.toReal_ofReal hP]

end LiebLiniger.FixedPeriod.Spectral
