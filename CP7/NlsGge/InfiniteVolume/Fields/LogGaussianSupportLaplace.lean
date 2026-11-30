import NlsGge.Measure.CountableGaussian
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! Finite negative Laplace products and almost-sure divergence of the actual
countable proper-complex Gaussian energy. Infinite energy stays extended. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NlsGge.Thermodynamic.LogLaplace
open NlsGge.Measure

/-- The one-coordinate negative Laplace integral, at the actual precision a.
The Lebesgue Gaussian kernel is proved integrable before evaluation. -/
theorem complexGaussian_lintegral_exp_neg (a w : ℝ) (ha : 0 < a) (hw : 0 ≤ w) :
    (∫⁻ z : ℂ, ENNReal.ofReal (Real.exp (-w * ‖z‖ ^ 2)) ∂complexGaussian a) =
      ENNReal.ofReal ((1 + w / a)⁻¹) := by
  have haw : 0 < a + w := add_pos_of_pos_of_nonneg ha hw
  have hi := (integrable_complexGaussianKernel (a + w) haw).const_mul (a / Real.pi)
  rw [complexGaussian_density a ha,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have heq : ∀ z : ℂ,
      ENNReal.ofReal ((a / Real.pi) * Real.exp (-a * ‖z‖ ^ 2)) *
        ENNReal.ofReal (Real.exp (-w * ‖z‖ ^ 2)) =
      ENNReal.ofReal ((a / Real.pi) * Real.exp (-(a + w) * ‖z‖ ^ 2)) := by
    intro z
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  simp_rw [Pi.mul_apply, heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => by positivity)),
    integral_const_mul, integral_complexGaussianKernel (a + w) haw]
  congr 1
  field_simp [ha.ne', haw.ne', Real.pi_ne_zero]

/-- Independence is derived from the countable product, for every finite set
of signed integer coordinates, including zero and the empty set. -/
theorem finite_laplace (a w : ℤ → ℝ) (ha : ∀ n, 0 < a n) (hw : ∀ n, 0 ≤ w n)
    (F : Finset ℤ) :
    (∫⁻ z : ℤ → ℂ, ENNReal.ofReal (Real.exp (-(∑ n ∈ F, w n * ‖z n‖ ^ 2)))
      ∂countableComplexGaussian a) =
      ENNReal.ofReal (∏ n ∈ F, (1 + w n / a n)⁻¹) := by
  let X : ℤ → (ℤ → ℂ) → ℝ≥0∞ :=
    fun n z => ENNReal.ofReal (Real.exp (-w n * ‖z n‖ ^ 2))
  have hX : iIndepFun X (countableComplexGaussian a) := by
    exact (iIndepFun_infinitePi (P := fun n : ℤ => complexGaussian (a n))
      (X := fun (_ : ℤ) (z : ℂ) => z) (fun _ => measurable_id)).comp
        (fun n z => ENNReal.ofReal (Real.exp (-w n * ‖z‖ ^ 2))) (fun _ => by fun_prop)
  have hpoint : ∀ z : ℤ → ℂ,
      ENNReal.ofReal (Real.exp (-(∑ n ∈ F, w n * ‖z n‖ ^ 2))) = ∏ n ∈ F, X n z := by
    intro z
    rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg
      (fun _ _ => (Real.exp_pos _).le)]
    apply Finset.prod_congr rfl
    intro n _
    simp only [X, neg_mul]
  simp_rw [hpoint]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun F X hX (fun _ => by fun_prop)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun n _ => inv_nonneg.mpr (add_nonneg zero_le_one (div_nonneg (hw n) (ha n).le)))]
  apply Finset.prod_congr rfl
  intro n _
  dsimp only [X]
  rw [← lintegral_map (f := fun z : ℂ => ENNReal.ofReal (Real.exp (-w n * ‖z‖ ^ 2)))
    (by fun_prop) (measurable_pi_apply n), countableComplexGaussian_map_eval]
  exact complexGaussian_lintegral_exp_neg (a n) (w n) (ha n) (hw n)

/-- Expanding nonnegative factors bounds the finite negative Laplace product. -/
theorem finite_product_le (d : ℤ → ℝ) (hd : ∀ n, 0 ≤ d n) (F : Finset ℤ) :
    (∏ n ∈ F, (1 + d n)⁻¹) ≤ (1 + ∑ n ∈ F, d n)⁻¹ := by
  classical
  have hsum : 0 ≤ ∑ n ∈ F, d n := Finset.sum_nonneg (fun n _ => hd n)
  rw [Finset.prod_inv_distrib]
  apply (inv_le_inv₀ (Finset.prod_pos (fun n _ => by linarith [hd n]))
    (by linarith)).mpr
  induction F using Finset.induction_on with
  | empty => simp
  | @insert n F hn ih =>
    rw [Finset.sum_insert hn, Finset.prod_insert hn]
    have hF : 0 ≤ ∑ k ∈ F, d k := Finset.sum_nonneg (fun k _ => hd k)
    calc
      1 + (d n + ∑ k ∈ F, d k) ≤ (1 + d n) * (1 + ∑ k ∈ F, d k) := by
        nlinarith [hd n, mul_nonneg (hd n) hF]
      _ ≤ (1 + d n) * ∏ k ∈ F, (1 + d k) :=
        mul_le_mul_of_nonneg_left (ih hF) (by linarith [hd n])

/-- The full extended-energy negative exponential is bounded by every finite
Laplace product. This also treats points of infinite energy, where it is zero. -/
theorem full_laplace_le (a w : ℤ → ℝ) (ha : ∀ n, 0 < a n) (hw : ∀ n, 0 ≤ w n)
    (F : Finset ℤ) :
    (∫⁻ z : ℤ → ℂ, EReal.exp (-(sequenceEnergy w z : EReal))
      ∂countableComplexGaussian a) ≤
      ENNReal.ofReal ((1 + ∑ n ∈ F, w n / a n)⁻¹) := by
  calc
    _ ≤ ∫⁻ z : ℤ → ℂ,
        ENNReal.ofReal (Real.exp (-(∑ n ∈ F, w n * ‖z n‖ ^ 2)))
          ∂countableComplexGaussian a := by
      apply lintegral_mono
      intro z
      have hs := ENNReal.sum_le_tsum (s := F)
        (f := fun n => ENNReal.ofReal (w n * ‖z n‖ ^ 2))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (hw n) (sq_nonneg _))] at hs
      have he := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hs
      rw [EReal.coe_ennreal_ofReal,
        max_eq_left (Finset.sum_nonneg (fun n _ => mul_nonneg (hw n) (sq_nonneg _)))] at he
      exact EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr he)
    _ = ENNReal.ofReal (∏ n ∈ F, (1 + w n / a n)⁻¹) := finite_laplace a w ha hw F
    _ ≤ _ := ENNReal.ofReal_le_ofReal (finite_product_le (fun n => w n / a n)
      (fun n => div_nonneg (hw n) (ha n).le) F)

/-- Divergent deterministic trace forces infinite Gaussian energy almost surely.
No expectation-to-almost-sure converse or zero-one law is assumed. -/
theorem ae_sequenceEnergy_eq_top (a w : ℤ → ℝ)
    (ha : ∀ n, 0 < a n) (hw : ∀ n, 0 ≤ w n)
    (htrace : (∑' n : ℤ, ENNReal.ofReal (w n / a n)) = ⊤) :
    ∀ᵐ z ∂countableComplexGaussian a, sequenceEnergy w z = ⊤ := by
  let I := ∫⁻ z : ℤ → ℂ, EReal.exp (-(sequenceEnergy w z : EReal))
    ∂countableComplexGaussian a
  have hbound : ∀ F : Finset ℤ, (∑ n ∈ F, ENNReal.ofReal (w n / a n)) ≤ I⁻¹ := by
    intro F
    apply ENNReal.le_inv_iff_le_inv.mp
    have hpos : 0 < 1 + ∑ n ∈ F, w n / a n :=
      add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg
        (fun n _ => div_nonneg (hw n) (ha n).le))
    calc
      I ≤ ENNReal.ofReal ((1 + ∑ n ∈ F, w n / a n)⁻¹) := full_laplace_le a w ha hw F
      _ = (ENNReal.ofReal (1 + ∑ n ∈ F, w n / a n))⁻¹ := ENNReal.ofReal_inv_of_pos hpos
      _ ≤ (∑ n ∈ F, ENNReal.ofReal (w n / a n))⁻¹ := by
        apply ENNReal.inv_le_inv.mpr
        rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => div_nonneg (hw n) (ha n).le)]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)
  have hI : I = 0 := by
    have ht : ⊤ ≤ I⁻¹ := by
      rw [← htrace, ENNReal.tsum_eq_iSup_sum]
      exact iSup_le hbound
    simpa only [top_le_iff, ENNReal.inv_eq_top] using ht
  have hm : Measurable (fun z : ℤ → ℂ => EReal.exp (-(sequenceEnergy w z : EReal))) := by
    exact ((measurable_sequenceEnergy w).coe_ereal_ennreal.neg).ereal_exp
  have hae := (lintegral_eq_zero_iff hm).mp hI
  filter_upwards [hae] with z hz
  simpa only [Pi.zero_apply, EReal.exp_eq_zero_iff, EReal.neg_eq_bot_iff,
    EReal.coe_ennreal_eq_top_iff] using hz

end NlsGge.Thermodynamic.LogLaplace
