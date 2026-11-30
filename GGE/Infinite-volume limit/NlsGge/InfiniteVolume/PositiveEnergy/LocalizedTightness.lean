import NlsGge.InfiniteVolume.Fields.Weighted
import NlsGge.InfiniteVolume.PositiveEnergy.RiccatiInverse
import NlsGge.InfiniteVolume.Nls.Localization
import NlsGge.InfiniteVolume.Nls.PathSpacesTopology

/-!
# ST-09 localized weighted norm tightness

Supporting lemmas for the independently approved statement, source

The cutoff radius remains exactly b and the physical exponent is every p>2.
-/
set_option autoImplicit false
noncomputable section
open NlsGge.Signed
open Filter MeasureTheory NlsGge.InfiniteVolume NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal NNReal ContDiff Topology

namespace NlsGge.Thermodynamic
namespace LocalizedTightness
open NlsGge.InfiniteVolume.Nls

/-- Square root of the unchanged-radius factorial weight. -/
def sw (p a b : ℝ) (m : ℕ) : ℝ := b ^ m * Nls.sw p a m

lemma sw_pos {b : ℝ} (hb : 0 < b) (p a : ℝ) (m : ℕ) : 0 < sw p a b m :=
  mul_pos (pow_pos hb _) (Nls.sw_pos p a m)

lemma kernel_ineq {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 < b)
    {j k : ℕ} (hk : k ≤ j) :
    (j.choose k : ℝ) * sw p a b j ≤
      (b ^ k * ((k.factorial : ℝ) ^ (p / 2))⁻¹) * sw p a b (j - k) := by
  have heq : b ^ j = b ^ k * b ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hh := mul_le_mul_of_nonneg_left (Nls.kernel_ineq hp ha hk) (pow_nonneg hb.le j)
  dsimp only [sw]
  rw [heq] at hh ⊢
  convert hh using 1 <;> ring

lemma term_bound {p a b σ Cη A : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (_hA : 0 ≤ A) (_hC : 0 ≤ Cη)
    (j k : ℕ) (hk : k ≤ j) (ηk : ℝ) (hηk : |ηk| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ) (V : ℝ)
    (hV : 0 ≤ V) :
    sw p a b j * ((j.choose k : ℝ) * |ηk| * V) ≤
      Cη * (((b * A) ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) * (sw p a b (j - k) * V)) := by
  have hk0 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hker := kernel_ineq hp ha hb hk
  have hsw := (sw_pos hb p a j).le
  have hid : ((k.factorial : ℝ) ^ σ) * (((k.factorial : ℝ) ^ (p / 2))⁻¹) =
      1 / (k.factorial : ℝ) ^ (p / 2 - σ) := by
    rw [Real.rpow_sub hk0]; field_simp
  have hpos : 0 ≤ ((k.factorial : ℝ) ^ (p / 2))⁻¹ := by positivity
  have h2 : 0 ≤ (b ^ k * ((k.factorial : ℝ) ^ (p / 2))⁻¹) * sw p a b (j - k) :=
    mul_nonneg (mul_nonneg (pow_nonneg hb.le _) hpos) (sw_pos hb p a (j - k)).le
  calc sw p a b j * ((j.choose k : ℝ) * |ηk| * V)
      = ((j.choose k : ℝ) * sw p a b j) * |ηk| * V := by ring
    _ ≤ ((b ^ k * ((k.factorial : ℝ) ^ (p / 2))⁻¹) * sw p a b (j - k)) * (Cη * A ^ k * (k.factorial : ℝ) ^ σ) * V := by
        gcongr
    _ = Cη * ((b * A) ^ k * (((k.factorial : ℝ) ^ σ) * (((k.factorial : ℝ) ^ (p / 2))⁻¹))) *
          (sw p a b (j - k) * V) := by rw [mul_pow]; ring
    _ = _ := by rw [hid]; ring

lemma pointwise_bound {p a b σ Cη A : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (hA : 0 ≤ A) (hC : 0 ≤ Cη)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hd : ∀ k x, |iteratedDeriv k η x| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ)
    (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) (x : ℝ) (j : ℕ) :
    sw p a b j * ‖iteratedDeriv j (fun y => ((η y : ℝ) : ℂ) * v y) x‖ ≤
      Cη * ∑ k ∈ Finset.range (j + 1),
        ((b * A) ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) * (sw p a b (j - k) * ‖iteratedDeriv (j - k) v x‖) := by
  have hl := leibniz_norm_le η hη v hv j x
  have hsw := (sw_pos hb p a j).le
  calc sw p a b j * ‖iteratedDeriv j (fun y => ((η y : ℝ) : ℂ) * v y) x‖
      ≤ sw p a b j * ∑ k ∈ Finset.range (j + 1),
        (j.choose k : ℝ) * |iteratedDeriv k η x| * ‖iteratedDeriv (j - k) v x‖ :=
        mul_le_mul_of_nonneg_left hl hsw
    _ = ∑ k ∈ Finset.range (j + 1),
        sw p a b j * ((j.choose k : ℝ) * |iteratedDeriv k η x| * ‖iteratedDeriv (j - k) v x‖) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range (j + 1), Cη * (((b * A) ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) *
        (sw p a b (j - k) * ‖iteratedDeriv (j - k) v x‖)) :=
        Finset.sum_le_sum fun k hk =>
          term_bound hp ha hb hA hC j k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
            _ (hd k x) _ (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]

lemma weight_eq_sw_sq {b : ℝ} (hb : 0 < b) (p a : ℝ) (j : ℕ) :
    weight p a b j = ENNReal.ofReal (sw p a b j ^ 2) := by
  rw [show weight p a b j = ENNReal.ofReal (b ^ (2 * j)) * weight p a 1 j by
    unfold weight; rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ (2 * j))]
    simp only [one_pow]; congr 1; ring]
  rw [Nls.weight_eq_sw_sq, ← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ (2 * j))]
  congr 1
  dsimp only [sw]
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 2]

lemma norm_sq_mul_le {p a b σ Cη A : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (hA : 0 ≤ A) (hC : 0 ≤ Cη)
    (hσ : σ < p / 2) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hd : ∀ k x, |iteratedDeriv k η x| ≤ Cη * A ^ k * (k.factorial : ℝ) ^ σ)
    (I : Set ℝ) (_hI : MeasurableSet I) (hoc : I.OrdConnected) (hsupp : Function.support η ⊆ I)
    (v : SmoothLocal) :
    factorialDerivativeNormSq p a b Set.univ (multiplyField η hη v) ≤
      ENNReal.ofReal (Cη ^ 2 * (∑' k : ℕ, (b * A) ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) ^ 2) *
        factorialDerivativeNormSq p a b I v := by
  have hv := smoothLocal_contDiff v
  have hpos : 0 < p / 2 - σ := by linarith
  have hcs : Summable (fun k : ℕ => (b * A) ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) :=
    NlsGge.Signed.summable_pow_div_factorial_rpow hpos (b * A)
  set c : ℕ → ℝ := fun k => (b * A) ^ k / (k.factorial : ℝ) ^ (p / 2 - σ) with hc
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    have : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    simp only [hc]; positivity
  set S := ∑' k, c k with hS
  set F : ℝ → ℂ := fun y => ((η y : ℝ) : ℂ) * v.toFun y with hF
  have hFsm : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hη).mul hv
  have hmv : (multiplyField η hη v).toFun = F := rfl
  unfold factorialDerivativeNormSq
  rw [hmv]
  -- vanishing off I
  have hoff : ∀ j x, x ∉ I → ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) = 0 := by
    intro j x hx
    have hl := leibniz_norm_le η hη v.toFun hv j x
    have : ∀ k, iteratedDeriv k η x = 0 := fun k => iteratedDeriv_eq_zero_off hη hoc hsupp hx k
    simp only [this, abs_zero, mul_zero, zero_mul, Finset.sum_const_zero] at hl
    have h0 : ‖iteratedDeriv j F x‖ = 0 := le_antisymm hl (norm_nonneg _)
    simp [h0]
  have hUniv : ∀ j, ∫⁻ x in Set.univ, ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) =
      ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) := by
    intro j
    rw [MeasureTheory.Measure.restrict_univ]
    exact (setLIntegral_eq_of_support_subset (fun x hx => by
      by_contra h; exact hx (hoff j x h))).symm
  simp_rw [hUniv, weight_eq_sw_sq hb]
  -- exchange sum and integral on both sides
  have hmF : ∀ j, Measurable (fun x => ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2)) :=
    fun j => measurable_ofReal_norm_sq hFsm j
  have hmv' : ∀ j, Measurable (fun x => ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2)) :=
    fun j => measurable_ofReal_norm_sq hv j
  have lhs : ∑' j : ℕ, ENNReal.ofReal (sw p a b j ^ 2) *
      ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) =
      ∫⁻ x in I, ∑' j : ℕ, ENNReal.ofReal (sw p a b j ^ 2) *
        ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2) := by
    rw [lintegral_tsum fun j => ((hmF j).const_mul _).aemeasurable]
    exact tsum_congr fun j => (lintegral_const_mul _ (hmF j)).symm
  have rhs : ∑' j : ℕ, ENNReal.ofReal (sw p a b j ^ 2) *
      ∫⁻ x in I, ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) =
      ∫⁻ x in I, ∑' j : ℕ, ENNReal.ofReal (sw p a b j ^ 2) *
        ENNReal.ofReal (‖iteratedDeriv j v.toFun x‖ ^ 2) := by
    rw [lintegral_tsum fun j => ((hmv' j).const_mul _).aemeasurable]
    exact tsum_congr fun j => (lintegral_const_mul _ (hmv' j)).symm
  rw [lhs, rhs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  -- pointwise inequality
  set u : ℕ → ℝ := fun m => sw p a b m * ‖iteratedDeriv m v.toFun x‖ with hu
  have hu0 : ∀ m, 0 ≤ u m := fun m => mul_nonneg (sw_pos hb p a m).le (norm_nonneg _)
  have hpb : ∀ j, sw p a b j * ‖iteratedDeriv j F x‖ ≤
      Cη * ∑ k ∈ Finset.range (j + 1), c k * u (j - k) := fun j =>
    pointwise_bound hp ha hb hA hC η hη hd v.toFun hv x j
  have hy := Nls.young_ennreal c u hc0 hu0 hcs
  calc ∑' j : ℕ, ENNReal.ofReal (sw p a b j ^ 2) * ENNReal.ofReal (‖iteratedDeriv j F x‖ ^ 2)
      ≤ ∑' j : ℕ, ENNReal.ofReal (Cη ^ 2) *
          ENNReal.ofReal ((∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hpb j
        have h2 : 0 ≤ sw p a b j * ‖iteratedDeriv j F x‖ := mul_nonneg (sw_pos hb p a j).le (norm_nonneg _)
        calc sw p a b j ^ 2 * ‖iteratedDeriv j F x‖ ^ 2
            = (sw p a b j * ‖iteratedDeriv j F x‖) ^ 2 := by ring
          _ ≤ (Cη * ∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2 :=
              pow_le_pow_left₀ h2 h1 2
          _ = _ := by ring
    _ = ENNReal.ofReal (Cη ^ 2) * ∑' j : ℕ,
          ENNReal.ofReal ((∑ k ∈ Finset.range (j + 1), c k * u (j - k)) ^ 2) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Cη ^ 2) * (ENNReal.ofReal (S ^ 2) * ∑' m, ENNReal.ofReal (u m ^ 2)) := by
        gcongr
    _ = ENNReal.ofReal (Cη ^ 2 * S ^ 2) * ∑' m : ℕ, ENNReal.ofReal (sw p a b m ^ 2) *
          ENNReal.ofReal (‖iteratedDeriv m v.toFun x‖ ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        refine tsum_congr fun m => ?_
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        simp only [hu]; ring



/-- Convergence is established before forming the real-valued majorant. -/
lemma majorant_summable {d : ℝ} (hd : 0 < d) (t : ℝ≥0) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * (t : ℝ) ^ k / (k.factorial : ℝ) ^ d) := by
  set f : ℕ → ℝ := fun k => ((k : ℝ) + 1) * (t : ℝ) ^ k / (k.factorial : ℝ) ^ d with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by positivity
  rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with ht | ht
  · subst ht
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [f, hk0]
  · have htr : (0 : ℝ) < t := by exact_mod_cast ht
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
      (Eventually.of_forall fun k => (by positivity : 0 < f k).ne') ?_
    have hratio : ∀ k : ℕ, ‖f (k + 1)‖ / ‖f k‖ =
        (t : ℝ) * (1 + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ (-d) := by
      intro k
      rw [Real.norm_of_nonneg (hf0 _), Real.norm_of_nonneg (hf0 _)]
      simp only [f, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
      have : (0 : ℝ) < (k.factorial : ℝ) ^ d := by positivity
      have : (0 : ℝ) < ((k : ℝ) + 1) ^ d := by positivity
      field_simp
      ring
    simp_rw [hratio]
    have h1 : Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-d)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hd).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds.mul h1).mul h2

/-- Finite nonnegative value of the source inverse series. -/
def majorantValue (d : ℝ) (_hd : 0 < d) (t : ℝ≥0) : ℝ≥0 :=
  ⟨∑' k : ℕ, ((k : ℝ) + 1) * (t : ℝ) ^ k / (k.factorial : ℝ) ^ d,
    tsum_nonneg fun k => by positivity⟩

lemma coe_majorantValue {d : ℝ} (hd : 0 < d) (t : ℝ≥0) :
    (majorantValue d hd t : ℝ≥0∞) = inverseMajorant d t := by
  unfold majorantValue inverseMajorant
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (majorant_summable hd t)]
  exact (ENNReal.ofReal_eq_coe_nnreal (tsum_nonneg fun k => by positivity)).symm

lemma continuous_majorantValue {d : ℝ} (hd : 0 < d) : Continuous (majorantValue d hd) := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro t
  let B : ℝ≥0 := t + 1
  have hcont : ContinuousOn
      (fun t : ℝ≥0 => ∑' k : ℕ, ((k : ℝ) + 1) * (t : ℝ) ^ k / (k.factorial : ℝ) ^ d)
      (Set.Iio B) := by
    apply continuousOn_tsum (fun (k : ℕ) => (by fun_prop : Continuous (fun t : ℝ≥0 =>
      ((k : ℝ) + 1) * (t : ℝ) ^ k / (k.factorial : ℝ) ^ d)).continuousOn)
      (majorant_summable hd B)
    intro k x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have hx' : (x : ℝ) ≤ B := by exact_mod_cast hx.le
    gcongr
  exact hcont.continuousAt (isOpen_Iio.mem_nhds (by dsimp [B]; simp))

lemma monotone_majorantValue {d : ℝ} (hd : 0 < d) : Monotone (majorantValue d hd) := by
  intro x y hxy
  apply ENNReal.coe_le_coe.mp
  rw [coe_majorantValue hd, coe_majorantValue hd]
  exact RiccatiInverse.inverseMajorant_mono d hxy

/-- The explicit scalar source bound is finite, continuous and nondecreasing. -/
lemma source_bound_function {d : ℝ} (hd : 0 < d) (C : ℝ≥0) :
    ∃ Ψ : ℝ≥0 → ℝ≥0, Continuous Ψ ∧ Monotone Ψ ∧
      ∀ t : ℝ≥0, (Ψ t : ℝ≥0∞) = C * t * inverseMajorant d (C * NNReal.sqrt t) ^ 2 := by
  let Ψ : ℝ≥0 → ℝ≥0 := fun t => C * t * majorantValue d hd (C * NNReal.sqrt t) ^ 2
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · exact ((continuous_const.mul continuous_id).mul
      (((continuous_majorantValue hd).comp (continuous_const.mul NNReal.continuous_sqrt)).pow 2))
  · intro x y hxy
    dsimp [Ψ]
    exact mul_le_mul' (mul_le_mul' le_rfl hxy)
      (pow_le_pow_left₀ (by positivity)
        (monotone_majorantValue hd (mul_le_mul' le_rfl (NNReal.sqrt_le_sqrt.mpr hxy))) 2)
  · intro t
    simp only [Ψ, ENNReal.coe_mul, ENNReal.coe_pow, coe_majorantValue hd]

/-- The all-line, orthonormal cell coefficient agrees with Mathlib's
interval coefficient after its exact square-root-of-period normalization. -/
lemma cellFourierCoeff_eq (T γ : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    (hs : Function.support f ⊆ Set.Ioo γ (γ + T)) (n : ℤ) :
    cellFourierCoeff T f n = (Real.sqrt T : ℂ) *
      fourierCoeffOn (by linarith : γ < γ + T) f n := by
  let ht : γ < γ + T := by linarith
  have he (x : ℝ) : fourier (-n) (x : AddCircle ((γ + T) - γ)) =
      Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℂ))) := by
    rw [fourier_coe_apply]
    congr 1
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast, Int.cast_neg, freq]
    ring
  have hint : (∫ x in γ..γ + T, f x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℂ)))) =
      ∫ x : ℝ, f x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℂ))) :=
    intervalIntegral.integral_eq_integral_of_support_subset (fun x hx =>
      let hx' := hs (Function.support_mul_subset_left _ _ hx)
      ⟨hx'.1, hx'.2.le⟩)
  rw [fourierCoeffOn_eq_integral]
  simp_rw [he, smul_eq_mul, mul_comm (Complex.exp _) (f _)]
  rw [hint]
  unfold cellFourierCoeff
  simp only [add_sub_cancel_left, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  have hsqrt : ((Real.sqrt T : ℝ) : ℂ) ^ 2 = T := by exact_mod_cast Real.sq_sqrt hT.le
  have hne : ((Real.sqrt T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hT).ne'
  have hTc : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
  linear_combination -(∫ x : ℝ, f x * Complex.exp (-(Complex.I * (freq T n : ℝ) * (x : ℂ)))) * hsqrt

/-- Parseval for a compact smooth patch on any containing period cell,
with Lebesgue (rather than probability-Haar) normalization. -/
lemma cellFourierCoeff_parseval (T γ : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (hs : Function.support f ⊆ Set.Ioo γ (γ + T)) :
    (∑' n : ℤ, (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2) =
      ∫⁻ x : ℝ, ENNReal.ofReal (‖f x‖ ^ 2) := by
  have hmem : MemLp f 2 := hf.continuous.memLp_of_hasCompactSupport hcs
  have hi : Integrable (fun x => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hcell : γ < γ + T := by linarith
  have hsum := (hasSum_sq_fourierCoeffOn hcell (hmem.restrict (Set.Ioc γ (γ + T)))).mul_left T
  have hcoeff (n : ℤ) : ‖cellFourierCoeff T f n‖ ^ 2 =
      T * ‖fourierCoeffOn hcell f n‖ ^ 2 := by
    rw [cellFourierCoeff_eq T γ hT f hs n, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg T), Real.sq_sqrt hT.le]
  have hright : T * (((γ + T) - γ)⁻¹ • ∫ x in γ..γ + T, ‖f x‖ ^ 2) =
      ∫ x : ℝ, ‖f x‖ ^ 2 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset (fun x hx => ?_)]
    · simp only [add_sub_cancel_left, smul_eq_mul]
      field_simp
    · have hx' : f x ≠ 0 := by simpa only [Function.mem_support, ne_eq, sq_eq_zero_iff,
        norm_eq_zero] using hx
      exact ⟨(hs hx').1, (hs hx').2.le⟩
  rw [hright] at hsum
  have hsum' : HasSum (fun n : ℤ => ‖cellFourierCoeff T f n‖ ^ 2) (∫ x : ℝ, ‖f x‖ ^ 2) :=
    hsum.congr_fun hcoeff
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun x => sq_nonneg _),
    ← hsum'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) hsum'.summable]
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  exact (ENNReal.ofReal_coe_nnreal (p := ‖cellFourierCoeff T f n‖₊)).symm

lemma tsupport_iteratedDeriv_subset (f : ℝ → ℂ) (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp only [iteratedDeriv_zero]; exact Set.Subset.rfl
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- One Fourier differentiation step with vanishing endpoints, including n=0. -/
lemma cellFourierCoeff_deriv (T γ : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Set.Ioo γ (γ + T)) (n : ℤ) :
    cellFourierCoeff T (deriv f) n = (Complex.I * (freq T n : ℝ)) * cellFourierCoeff T f n := by
  have hcell : γ < γ + T := by linarith
  have hzero : ∀ x, x ∉ Set.Ioo γ (γ + T) → f x = 0 := by
    intro x hx
    by_contra hn
    exact hx (hs (subset_closure hn))
  have hleft : f γ = 0 := hzero _ (by simp)
  have hright : f (γ + T) = 0 := hzero _ (by simp)
  rw [cellFourierCoeff_eq T γ hT _ (support_deriv_subset.trans hs),
    cellFourierCoeff_eq T γ hT _ (fun x hx => hs (subset_closure hx))]
  suffices hh : fourierCoeffOn hcell (deriv f) n =
      (Complex.I * (freq T n : ℝ)) * fourierCoeffOn hcell f n by rw [hh]; ring
  have hd : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x => ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
  have hdi : IntervalIntegrable (deriv f) volume γ (γ + T) :=
    (hf.continuous_deriv (by simp)).intervalIntegrable γ (γ + T)
  by_cases hn : n = 0
  · subst n
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hdi,
      hleft, hright]
    simp [freq]
  · have hh := fourierCoeffOn_of_hasDerivAt_Ioo hcell hn hf.continuous.continuousOn
      (fun x _ => hd x) hdi
    rw [hleft, hright] at hh
    simp only [sub_self, mul_zero, zero_sub] at hh
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hden : (-2 * Real.pi * Complex.I * (n : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) hnC
    simp only [freq, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_intCast]
    simp only [Complex.ofReal_add] at hh
    field_simp [hden, hT.ne'] at hh ⊢
    linear_combination -hh

lemma cellFourierCoeff_iteratedDeriv (T γ : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Set.Ioo γ (γ + T)) (j : ℕ) (n : ℤ) :
    cellFourierCoeff T (iteratedDeriv j f) n =
      (Complex.I * (freq T n : ℝ)) ^ j * cellFourierCoeff T f n := by
  induction j with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ j ih =>
      rw [iteratedDeriv_succ, cellFourierCoeff_deriv T γ hT _
        (by simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv j)
        ((tsupport_iteratedDeriv_subset f j).trans hs), ih, pow_succ]
      ring

/-- The Fourier weight of a convex reference is controlled by the exact
same-radius damped factorial symbol. -/
lemma convex_weight_le_factorial_symbol {p b a : ℝ} (hp : 2 < p) (hb : 0 < b)
    (ha : 0 ≤ a) (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ r : ℝ,
      ENNReal.ofReal ((convexSobolevWeight (by linarith : 0 < p) hsc (a / p)).toFun r) ≤
        (K : ℝ≥0∞) * ∑' j : ℕ, weight p a b j * ENNReal.ofReal (r ^ (2 * j)) := by
  have hscCopy := hsc
  obtain ⟨B, η, hB, hη, hbd, hzero, hconv⟩ := hscCopy
  obtain ⟨c, _, hc, _, hlow⟩ := NlsGge.Signed.damping_two_sided hp hb ha
  let K : ℝ≥0 := ⟨B / c, by positivity⟩
  refine ⟨K, by change (0 : ℝ) < B / c; positivity, fun r => ?_⟩
  have hp0 : 0 < p := by linarith only [hp]
  have hsumF := NlsGge.Signed.factorialSymbol_summable hp0 b r
  have hsumS := NlsGge.Signed.evenSeries_summable_of_bound hp0 hbd r
  have hupper : NlsGge.Signed.evenSeries sc r ≤ B * NlsGge.Signed.factorialSymbol p b r := by
    simp only [NlsGge.Signed.factorialSymbol, NlsGge.Signed.evenSeries]
    rw [← tsum_mul_left]
    exact hsumS.tsum_le_tsum (fun j => by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (hbd j))
          (by rw [pow_mul]; positivity : 0 ≤ r ^ (2 * j))) (hsumF.mul_left B)
  let Z : ℕ → ℝ := fun j => NlsGge.Signed.factorialWeight p b j * r ^ (2 * j) / ((j : ℝ) + 1) ^ a
  have hZ0 : ∀ j, 0 ≤ Z j := fun j => by
    exact div_nonneg (mul_nonneg (NlsGge.Signed.factorialWeight_nonneg p b j)
      (by rw [pow_mul]; positivity)) (by positivity)
  have hsumZ : Summable Z := by
    apply Summable.of_nonneg_of_le hZ0 _ hsumF
    intro j
    have hd : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ a := Real.one_le_rpow (by have hh := Nat.cast_nonneg j (α := ℝ); linarith only [hh]) ha
    exact div_le_self (mul_nonneg (NlsGge.Signed.factorialWeight_nonneg p b j)
      (by rw [pow_mul]; positivity)) hd
  have hZ : (∑' j : ℕ, weight p a b j * ENNReal.ofReal (r ^ (2 * j))) =
      ENNReal.ofReal (∑' j, Z j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hZ0 hsumZ]
    apply tsum_congr
    intro j
    unfold weight Z NlsGge.Signed.factorialWeight
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hsqrt : Real.sqrt (1 + r ^ 2) ^ (-(2 * a / p)) = (1 + r ^ 2) ^ (-(a / p)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hlo := (hlow r).1
  rw [hsqrt] at hlo
  have hr : (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)).toFun r ≤
      (B / c) * ∑' j, Z j := by
    change NlsGge.Signed.evenSeries sc r * (1 + r ^ 2) ^ (-(a / p)) ≤ _
    have hh := mul_le_mul_of_nonneg_right hupper
      (Real.rpow_nonneg (by positivity : 0 ≤ 1 + r ^ 2) (-(a / p)))
    have hB0 : 0 ≤ B := hB.le
    have hlo' := mul_le_mul_of_nonneg_left hlo hB0
    calc _ ≤ B * (NlsGge.Signed.factorialSymbol p b r * (1 + r ^ 2) ^ (-(a / p))) := by
            nlinarith only [hh]
      _ ≤ (B * ∑' j, Z j) / c := (le_div_iff₀ hc).mpr (by nlinarith only [hlo'])
      _ = _ := by ring
  rw [hZ, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal hr

lemma ofReal_norm_sq (z : ℂ) : ENNReal.ofReal (‖z‖ ^ 2) = (‖z‖₊ : ℝ≥0∞) ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  exact ENNReal.ofReal_coe_nnreal (p := ‖z‖₊)

/-- Parseval and Tonelli identify the factorial derivative series on the same
containing circle; the zero frequency is retained throughout. -/
lemma factorial_fourier_parseval (p a b T γ : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (hs : tsupport f ⊆ Set.Ioo γ (γ + T)) :
    (∑' n : ℤ, (∑' j : ℕ, weight p a b j * ENNReal.ofReal ((freq T n) ^ (2 * j))) *
      (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2) =
      factorialDerivativeNormSq p a b Set.univ (SmoothField.ofContDiff f hf) := by
  have hder (j : ℕ) : HasCompactSupport (iteratedDeriv j f) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hcs
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hcoeff (j : ℕ) (n : ℤ) :
      ENNReal.ofReal ((freq T n) ^ (2 * j)) * (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2 =
      (‖cellFourierCoeff T (iteratedDeriv j f) n‖₊ : ℝ≥0∞) ^ 2 := by
    rw [← ofReal_norm_sq (cellFourierCoeff T f n),
      ← ofReal_norm_sq (cellFourierCoeff T (iteratedDeriv j f) n),
      ← ENNReal.ofReal_mul (by rw [pow_mul]; positivity : 0 ≤ (freq T n) ^ (2 * j))]
    congr 1
    rw [cellFourierCoeff_iteratedDeriv T γ hT f hf hs, norm_mul, norm_pow,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      ← pow_mul, Nat.mul_comm j 2, ← abs_pow, abs_of_nonneg (by rw [pow_mul]; positivity)]
  simp_rw [← ENNReal.tsum_mul_right, mul_assoc, hcoeff]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  unfold factorialDerivativeNormSq
  apply tsum_congr
  intro j
  rw [cellFourierCoeff_parseval T γ hT _
    (by simpa only [iteratedDeriv_eq_iterate] using hf.iterate_deriv j) (hder j)
    (fun x hx => hs ((tsupport_iteratedDeriv_subset f j) (subset_closure hx)))]
  simp only [Measure.restrict_univ, SmoothField.ofContDiff]

lemma cellWeightedNormSq_le_factorial {p a b : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (T γ : ℝ), 0 < T → ∀ (f : ℝ → ℂ)
      (hf : ContDiff ℝ ∞ f), HasCompactSupport f → tsupport f ⊆ Set.Ioo γ (γ + T) →
      cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T f ≤
        (K : ℝ≥0∞) * factorialDerivativeNormSq p a b Set.univ (SmoothField.ofContDiff f hf) := by
  obtain ⟨K, hK, hw⟩ := convex_weight_le_factorial_symbol hp hb ha sc hsc
  refine ⟨K, hK, fun T γ hT f hf hcs hs => ?_⟩
  unfold cellWeightedNormSq coeffNormSq
  calc
    _ ≤ ∑' n : ℤ, ((K : ℝ≥0∞) * ∑' j : ℕ, weight p a b j *
        ENNReal.ofReal ((freq T n) ^ (2 * j))) * (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2 := by
      exact ENNReal.tsum_le_tsum fun n => mul_le_mul' (hw _) le_rfl
    _ = (K : ℝ≥0∞) * ∑' n : ℤ, (∑' j : ℕ, weight p a b j *
        ENNReal.ofReal ((freq T n) ^ (2 * j))) * (‖cellFourierCoeff T f n‖₊ : ℝ≥0∞) ^ 2 := by
      simp only [mul_assoc, ENNReal.tsum_mul_left]
    _ = _ := by rw [factorial_fourier_parseval p a b T γ hT f hf hcs hs]

lemma gradedComponent_translate (y : ℝ) (u : ℝ → ℂ) (j m : ℕ) (x : ℝ) :
    NlsGge.Hierarchy.Positive.gradedComponent j m (fun z => u (z + y)) x =
      NlsGge.Hierarchy.Positive.gradedComponent j m u (x + y) := by
  open NlsGge.Hierarchy.Positive in
  induction j generalizing m x with
  | zero =>
      by_cases hm : m = 1
      · subst m; simp only [gradedComponent_zero_one]
      · simp only [gradedComponent_zero_of_ne _ _ hm]
  | succ j ih =>
      by_cases hm : m = 0
      · subst m; simp only [gradedComponent_grade_zero]
      · rw [gradedComponent_succ j m (by omega), gradedComponent_succ j m (by omega)]
        have heq : (fun z => gradedComponent j m (fun z => u (z + y)) z) =
            fun z => gradedComponent j m u (z + y) := funext (ih m)
        rw [heq, deriv_comp_add_const]
        simp only [ih]

lemma energy_translate (p a b y : ℝ) (u : SmoothLocal) (x : ℝ) :
    energy p a b (SmoothField.translate y u) x = energy p a b u (x + y) := by
  unfold energy NlsGge.Hierarchy.Positive.density
  simp only [SmoothField.translate, gradedComponent_translate]

lemma integrated_energy_translate (p a b α β y : ℝ) (u : SmoothLocal) :
    (∫⁻ x in Set.Icc α β, energy p a b (SmoothField.translate y u) x) =
      ∫⁻ x in Set.Icc (α + y) (β + y), energy p a b u x := by
  simp_rw [energy_translate]
  have hh := (measurePreserving_add_right volume y).setLIntegral_comp_emb
    (Homeomorph.addRight y).toMeasurableEquiv.measurableEmbedding (energy p a b u) (Set.Icc α β)
  have himage : (fun x : ℝ => x + y) '' Set.Icc α β = Set.Icc (α + y) (β + y) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; constructor <;> linarith [hz.1, hz.2]
    · intro hx
      exact ⟨x - y, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by ring⟩
  simpa only [himage] using hh

/-- Deterministic, unchanged-radius localization, with the source majorant. -/
lemma localization_bound {p b a : ℝ} (hp : 2 < p) (hb : 0 < b) (ha : 0 ≤ a)
    (sc : ℕ → ℝ) (hsc : NlsGge.Signed.IsConvexReference p b sc)
    (σ : ℝ) (hσp : σ < p / 2) (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχcompact : HasCompactSupport χ) (hχG : Analysis.IsGevrey σ χ)
    (α β : ℝ) (hαβ : α ≤ β) (hχI : tsupport χ ⊆ Set.Icc α β)
    (T : ℝ) (hT : 0 < T) (hχT : ∃ γ : ℝ, tsupport χ ⊆ Set.Ioo γ (γ + T)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (u : SmoothLocal) (y : ℝ),
      let E := ∫⁻ x in Set.Icc (α + y) (β + y), energy p a b u x
      E < ⊤ → cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
        (fun x => (χ x : ℂ) * u.toFun (x + y)) ≤
          (C : ℝ≥0∞) * E * inverseMajorant (p / 2 - 1) (C * NNReal.sqrt E.toNNReal) ^ 2 := by
  by_cases hlen : α < β
  · obtain ⟨C₁, hC₁, hinv⟩ := (riccati_inverse_bound hp ha hb).2.2.2 α β hlen
    obtain ⟨C₂, hC₂, hfour⟩ := cellWeightedNormSq_le_factorial hp ha hb sc hsc
    obtain ⟨Cχ, hCχ, hGχ⟩ := hχG.2
    have hCχ0 : 0 ≤ Cχ := zero_le_one.trans hCχ
    let A : ℝ := Cχ
    have hA : 0 ≤ A := hCχ0
    have hSsum : Summable (fun k : ℕ => (b * A) ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)) :=
      NlsGge.Signed.summable_pow_div_factorial_rpow (by linarith only [hσp]) (b * A)
    let S : ℝ := ∑' k : ℕ, (b * A) ^ k / (k.factorial : ℝ) ^ (p / 2 - σ)
    let D : ℝ≥0 := ⟨Cχ ^ 2 * S ^ 2, by positivity⟩
    let C : ℝ≥0 := 1 + C₁ + C₂ * D * C₁
    have hC : 0 < C := by dsimp [C]; positivity
    have hCC₁ : C₁ ≤ C := by dsimp [C]; exact (le_add_self).trans (le_self_add)
    have hCD : C₂ * D * C₁ ≤ C := by dsimp [C]; exact le_add_self
    refine ⟨C, hC, fun u y hE => ?_⟩
    let v := SmoothField.translate y u
    let E := ∫⁻ x in Set.Icc (α + y) (β + y), energy p a b u x
    have he : (∫⁻ x in Set.Icc α β, energy p a b v x) = E := integrated_energy_translate p a b α β y u
    have hv : ContDiff ℝ ∞ v.toFun := smoothLocal_contDiff v
    have hf : ContDiff ℝ ∞ (fun x => (χ x : ℂ) * v.toFun x) :=
      (Complex.ofRealCLM.contDiff.comp hχ).mul hv
    have hcχC : HasCompactSupport (fun x : ℝ => (χ x : ℂ)) :=
      hχcompact.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    have hcs : HasCompactSupport (fun x => (χ x : ℂ) * v.toFun x) := hcχC.mul_right
    have hs : tsupport (fun x => (χ x : ℂ) * v.toFun x) ⊆ tsupport χ := by
      apply closure_minimal _ isClosed_closure
      intro x hx
      have hχx : χ x ≠ 0 := fun hh => hx (by simp [hh])
      exact subset_closure hχx
    obtain ⟨γ, hγ⟩ := hχT
    have hcut := norm_sq_mul_le (p := p) (a := a) (b := b) (σ := σ)
      hp.le ha hb hA hCχ0 hσp χ hχ (fun k x => by
        simpa only [A, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hGχ k x)
      (Set.Icc α β) measurableSet_Icc Set.ordConnected_Icc
      (fun x hx => hχI (subset_closure hx)) v
    have hnorm := hinv v (by rw [he]; exact hE.ne)
    rw [he] at hnorm
    have hbase := (hfour T γ hT _ hf hcs (hs.trans hγ)).trans
      (mul_le_mul' le_rfl hcut)
    change cellWeightedNormSq _ T (fun x => (χ x : ℂ) * v.toFun x) ≤ _
    calc _ ≤ (C₂ : ℝ≥0∞) * (D : ℝ≥0∞) * factorialDerivativeNormSq p a b (Set.Icc α β) v := by
          have hD : ENNReal.ofReal (Cχ ^ 2 * S ^ 2) = (D : ℝ≥0∞) :=
            ENNReal.ofReal_eq_coe_nnreal (by positivity)
          simpa only [mul_assoc, ← hD] using hbase
      _ ≤ ((C₂ : ℝ≥0∞) * D * C₁) * E *
          inverseMajorant (p / 2 - 1) (C₁ * NNReal.sqrt E.toNNReal) ^ 2 := by
          have hh := mul_le_mul' (le_rfl : (C₂ : ℝ≥0∞) * D ≤ (C₂ : ℝ≥0∞) * D) hnorm
          simpa only [mul_assoc] using hh
      _ ≤ _ := mul_le_mul' (mul_le_mul' (by exact_mod_cast hCD) le_rfl)
        (pow_le_pow_left₀ (by positivity) (RiccatiInverse.inverseMajorant_mono _
          (mul_le_mul' hCC₁ le_rfl)) 2)
  · have hab : α = β := le_antisymm hαβ (not_lt.mp hlen)
    have hzero : χ = 0 := by
      apply Measure.eq_of_ae_eq (μ := volume) _ hχ.continuous continuous_const
      have hnull : ∀ᵐ x : ℝ, x ∉ Set.Icc α β := by
        rw [ae_iff]
        simp [← hab]
      filter_upwards [hnull] with x hx
      by_contra hn
      exact hx (hχI (subset_closure hn))
    refine ⟨1, zero_lt_one, fun u y hE => ?_⟩
    simp only [hzero, Pi.zero_apply, Complex.ofReal_zero, zero_mul, cellWeightedNormSq,
      cellFourierCoeff, integral_zero, mul_zero, coeffNormSq, nnnorm_zero, ENNReal.coe_zero,
      zero_pow (by decide : 2 ≠ 0), tsum_zero, zero_le]

/-- Joint field/space evaluation is Borel for every actual derivative jet. -/
lemma continuous_derivative_eval (k : ℕ) :
    Continuous (fun z : SmoothLocal × ℝ => iteratedDeriv k z.1.toFun z.2) := by
  have hc : Continuous (fun z : SmoothLocal × ℝ =>
      (z.1, (⟨z.2, Set.mem_univ z.2⟩ : (⊤ : TopologicalSpace.Opens ℝ)))) :=
    continuous_fst.prodMk (continuous_snd.subtype_mk _)
  exact (SmoothField.continuous_jet_apply k).comp hc

lemma continuous_density_eval (j : ℕ) :
    Continuous (fun z : SmoothLocal × ℝ => NlsGge.Hierarchy.Positive.density j z.1.toFun z.2) := by
  have heq : (fun z : SmoothLocal × ℝ => NlsGge.Hierarchy.Positive.density j z.1.toFun z.2) =
      fun z => MvPolynomial.eval (NlsGge.Hierarchy.Positive.realJet j z.1.toFun z.2)
        (NlsGge.Hierarchy.Positive.rhoPoly j) := funext fun z =>
    NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly (smoothLocal_contDiff z.1) j z.2
  rw [heq]
  apply (MvPolynomial.continuous_eval (NlsGge.Hierarchy.Positive.rhoPoly j)).comp
  apply continuous_pi
  intro k
  dsimp only [NlsGge.Hierarchy.Positive.realJet]
  split_ifs
  · exact Complex.continuous_im.comp (continuous_derivative_eval k.1)
  · exact Complex.continuous_re.comp (continuous_derivative_eval k.1)

lemma measurable_energy_eval (p a b : ℝ) :
    Measurable (fun z : SmoothLocal × ℝ => energy p a b z.1 z.2) := by
  unfold energy
  exact Measurable.tsum fun j => ((continuous_density_eval j).measurable.ennreal_ofReal).const_mul _

lemma measurable_integrated_energy (p a b : ℝ) (I : Set ℝ) :
    Measurable (fun u : SmoothLocal => ∫⁻ x in I, energy p a b u x) :=
  (measurable_energy_eval p a b).lintegral_prod_right

/-- Every translated bounded interval is covered by the source's number of
integer unit cells. Endpoints are included and only subadditivity is used. -/
lemma interval_unit_cell_cover (α β y : ℝ) (_hαβ : α ≤ β) :
    Set.Icc (α + y) (β + y) ⊆
      ⋃ k : Fin (Nat.ceil (β - α) + 2),
        Set.Icc ((Int.floor (α + y) : ℝ) + k) ((Int.floor (α + y) : ℝ) + k + 1) := by
  intro x hx
  let n : ℤ := Int.floor (α + y)
  let k : ℕ := (Int.floor x - n).toNat
  have hd : 0 ≤ Int.floor x - n := sub_nonneg.mpr (Int.floor_mono hx.1)
  have hkz : (k : ℤ) = Int.floor x - n := Int.toNat_of_nonneg hd
  have hkr : (k : ℝ) = (Int.floor x : ℝ) - n := by exact_mod_cast hkz
  have hn : (α + y) - 1 < (n : ℝ) := by
    have hh := Int.lt_floor_add_one (α + y)
    dsimp only [n]
    linarith only [hh]
  have hceil : β - α ≤ (Nat.ceil (β - α) : ℝ) := Nat.le_ceil _
  have hfloor : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hkR : (k : ℝ) < ((Nat.ceil (β - α) + 2 : ℕ) : ℝ) := by
    push_cast
    linarith only [hkr, hn, hceil, hfloor, hx.2]
  have hk : k < Nat.ceil (β - α) + 2 := by exact_mod_cast hkR
  apply Set.mem_iUnion.mpr
  refine ⟨⟨k, hk⟩, ?_⟩
  constructor
  · change (n : ℝ) + (k : ℝ) ≤ x
    linarith only [hkr, hfloor]
  · change x ≤ (n : ℝ) + (k : ℝ) + 1
    have hh := Int.lt_floor_add_one x
    linarith only [hkr, hh]

lemma expected_interval_energy_le {p a b α β : ℝ} (hαβ : α ≤ β)
    (P : ProbabilityMeasure SmoothLocal) (M : ℝ≥0)
    (hM : ∀ n : ℤ, (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
      energy p a b u x) ∂(P : Measure SmoothLocal)) ≤ M) (y : ℝ) :
    (∫⁻ u, (∫⁻ x in Set.Icc (α + y) (β + y), energy p a b u x) ∂(P : Measure SmoothLocal)) ≤
      ENNReal.ofReal (↑(Nat.ceil (β - α)) + 2) * M := by
  let N := Nat.ceil (β - α) + 2
  let n : ℤ := Int.floor (α + y)
  have hpoint (u : SmoothLocal) : (∫⁻ x in Set.Icc (α + y) (β + y), energy p a b u x) ≤
      ∑ k : Fin N, ∫⁻ x in Set.Icc ((n : ℝ) + k) ((n : ℝ) + k + 1), energy p a b u x := by
    exact (lintegral_mono_set (interval_unit_cell_cover α β y hαβ)).trans
      ((lintegral_iUnion_le _ _).trans_eq (tsum_fintype _))
  have hN : (N : ℝ≥0∞) = ENNReal.ofReal (↑(Nat.ceil (β - α)) + 2) := by
    simp only [N, Nat.cast_add, Nat.cast_ofNat, ENNReal.ofReal_add (Nat.cast_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  calc
    _ ≤ ∫⁻ u, (∑ k : Fin N, (∫⁻ x in Set.Icc ((n : ℝ) + (k : ℕ))
        ((n : ℝ) + (k : ℕ) + 1), energy p a b u x)) ∂(P : Measure SmoothLocal) := lintegral_mono hpoint
    _ = ∑ k : Fin N, ∫⁻ u, (∫⁻ x in Set.Icc ((n : ℝ) + (k : ℕ))
        ((n : ℝ) + (k : ℕ) + 1), energy p a b u x) ∂(P : Measure SmoothLocal) := by
      exact lintegral_finsetSum _ (fun k hk => measurable_integrated_energy _ _ _ _)
    _ ≤ ∑ _k : Fin N, (M : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [Int.cast_add, Int.cast_natCast] using hM (n + (k : ℕ))
    _ = (N : ℝ≥0∞) * M := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by rw [hN]
/-- All endpoint conventions for a bounded real interval give exactly the
same extended energy integral. This covers the source's interval notation. -/
lemma integrated_energy_endpoint_invariance (p a b α β : ℝ) (u : SmoothLocal)
    (J : Set ℝ) (hinner : Set.Ioo α β ⊆ J) (houter : J ⊆ Set.Icc α β) :
    (∫⁻ x in J, energy p a b u x) = ∫⁻ x in Set.Icc α β, energy p a b u x := by
  have hJ : J =ᵐ[volume] Set.Icc α β := by
    filter_upwards [Ioo_ae_eq_Icc (μ := volume) (a := α) (b := β)] with x hx
    exact propext ⟨fun h => houter h, fun h => hinner (hx.symm ▸ h)⟩
  rw [Measure.restrict_congr_set hJ]

end LocalizedTightness

/-- ST-09: finite expected positive energy gives uniform translated
localized weighted norm tightness, at the original radius. -/
theorem localized_norm_tightness_of_completed_energy
    (p b a : ℝ) (hp : 2 < p) (hb : 0 < b) (ha : 0 ≤ a)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (σ : ℝ) (hσ : 1 < σ) (hσp : σ < p / 2)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχcompact : HasCompactSupport χ)
    (hχG : NlsGge.InfiniteVolume.Analysis.IsGevrey σ χ)
    (α β : ℝ) (hαβ : α ≤ β) (hχI : tsupport χ ⊆ Set.Icc α β)
    (T : ℝ) (hT : 0 < T)
    (hχT : ∃ γ : ℝ, tsupport χ ⊆ Set.Ioo γ (γ + T)) :
    ∃ (C : ℝ≥0) (Ψ : ℝ≥0 → ℝ≥0), 0 < C ∧ Continuous Ψ ∧ Monotone Ψ ∧
      (∀ t : ℝ≥0,
        (Ψ t : ℝ≥0∞) = C * t *
          PositiveEnergy.inverseMajorant (p / 2 - 1) (C * NNReal.sqrt t) ^ 2) ∧
      (∀ (u : SmoothLocal) (y : ℝ),
        let E := ∫⁻ x in Set.Icc (α + y) (β + y), PositiveEnergy.energy p a b u x
        E < ⊤ →
          cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
            (fun x => (χ x : ℂ) * u.toFun (x + y)) ≤ Ψ E.toNNReal) ∧
      (∀ (Ps : Set (ProbabilityMeasure SmoothLocal)) (M : ℝ≥0),
        (∀ P ∈ Ps, ∀ n : ℤ,
          (∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
            PositiveEnergy.energy p a b u x) ∂(P : Measure SmoothLocal)) ≤ M) →
        (∀ R : ℝ≥0, 0 < R → ∀ P ∈ Ps, ∀ y : ℝ,
          (P : Measure SmoothLocal)
            {u | (Ψ R : ℝ≥0∞) <
              cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
                (fun x => (χ x : ℂ) * u.toFun (x + y))} ≤
            (ENNReal.ofReal (↑(Nat.ceil (β - α)) + 2) * M) / R) ∧
        (∀ ε : ℝ≥0, 0 < ε → ∃ K : ℝ≥0, ∀ P ∈ Ps, ∀ y : ℝ,
          (P : Measure SmoothLocal)
            {u | (K : ℝ≥0∞) <
              cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
                (fun x => (χ x : ℂ) * u.toFun (x + y))} ≤ ε)) := by
  obtain ⟨C, hC, hdet⟩ := LocalizedTightness.localization_bound hp hb ha sc hsc σ hσp
    χ hχ hχcompact hχG α β hαβ hχI T hT hχT
  obtain ⟨Ψ, hcont, hmono, hformula⟩ := LocalizedTightness.source_bound_function
    (by linarith only [hp] : 0 < p / 2 - 1) C
  have hdetΨ : ∀ (u : SmoothLocal) (y : ℝ),
      let E := ∫⁻ x in Set.Icc (α + y) (β + y), PositiveEnergy.energy p a b u x
      E < ⊤ → cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
        (fun x => (χ x : ℂ) * u.toFun (x + y)) ≤ Ψ E.toNNReal := by
    intro u y
    dsimp only
    intro hE
    rw [hformula, ENNReal.coe_toNNReal hE.ne]
    exact hdet u y hE
  refine ⟨C, Ψ, hC, hcont, hmono, hformula, hdetΨ, fun Ps M hM => ?_⟩
  have hmarkov : ∀ R : ℝ≥0, 0 < R → ∀ P ∈ Ps, ∀ y : ℝ,
      (P : Measure SmoothLocal) {u | (Ψ R : ℝ≥0∞) <
        cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
          (fun x => (χ x : ℂ) * u.toFun (x + y))} ≤
        (ENNReal.ofReal (↑(Nat.ceil (β - α)) + 2) * M) / R := by
    intro R hR P hP y
    let E : SmoothLocal → ℝ≥0∞ := fun u =>
      ∫⁻ x in Set.Icc (α + y) (β + y), PositiveEnergy.energy p a b u x
    have hinc : {u | (Ψ R : ℝ≥0∞) <
        cellWeightedNormSq (convexSobolevWeight (by linarith : 0 < p) hsc (a / p)) T
          (fun x => (χ x : ℂ) * u.toFun (x + y))} ⊆ {u | (R : ℝ≥0∞) ≤ E u} := by
      intro u hu
      by_contra hn
      have hER : E u < (R : ℝ≥0∞) := lt_of_not_ge hn
      have hE : E u < ⊤ := hER.trans ENNReal.coe_lt_top
      have hNN : (E u).toNNReal ≤ R := by
        simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hER.le
      exact not_lt_of_ge ((hdetΨ u y hE).trans (ENNReal.coe_le_coe.mpr (hmono hNN))) hu
    calc _ ≤ (P : Measure SmoothLocal) {u | (R : ℝ≥0∞) ≤ E u} := measure_mono hinc
      _ ≤ (∫⁻ u, E u ∂(P : Measure SmoothLocal)) / R :=
        meas_ge_le_lintegral_div (LocalizedTightness.measurable_integrated_energy p a b _).aemeasurable
          (by exact_mod_cast hR.ne') ENNReal.coe_ne_top
      _ ≤ _ := ENNReal.div_le_div_right (LocalizedTightness.expected_interval_energy_le hαβ P M (hM P hP) y) _
  refine ⟨hmarkov, fun ε hε => ?_⟩
  let N : ℝ≥0 := (Nat.ceil (β - α) + 2 : ℕ)
  let D : ℝ≥0 := N * M
  let R : ℝ≥0 := D / ε + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hrat : D / R ≤ ε := by
    apply (div_le_iff₀ hR).mpr
    have hEq : ε * R = D + ε := by dsimp [R]; field_simp
    rw [hEq]
    exact le_self_add
  refine ⟨Ψ R, fun P hP y => (hmarkov R hR P hP y).trans ?_⟩
  have hD : ENNReal.ofReal (↑(Nat.ceil (β - α)) + 2) * M = (D : ℝ≥0∞) := by
    simp only [D, N, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_ofNat, Nat.cast_add, Nat.cast_ofNat,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [hD, ← ENNReal.coe_div hR.ne']
  exact ENNReal.coe_le_coe.mpr hrat

end NlsGge.Thermodynamic
