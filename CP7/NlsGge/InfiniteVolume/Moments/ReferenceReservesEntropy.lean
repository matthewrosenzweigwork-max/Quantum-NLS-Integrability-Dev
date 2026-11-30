import NlsGge.InfiniteVolume.Moments.ReferenceReservesMoments
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Finite-tilt entropy estimates

The generic probability calculation in proof:MO-13, lines 92–112 of

supplies the exponential-moment hypothesis is a separate obligation.
All integrability guards are proved before their real integral identities.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- The precise integrable form of exponential Jensen used by the source. -/
theorem integral_le_log_exp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ)
    (hf : Integrable f μ) (he : Integrable (fun x => Real.exp (f x)) μ) :
    (∫ x, f x ∂μ) ≤ Real.log (∫ x, Real.exp (f x) ∂μ) := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all μ (fun _ => Set.mem_univ _)) hf he
  have ht := Real.log_le_log (Real.exp_pos _) hj
  rwa [Real.log_exp] at ht

/-- A measurable function dominated in absolute value by an integrable
nonnegative exponential is integrable before Jensen is applied. -/
theorem integrable_of_exp_abs {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f)
    (he : Integrable (fun x => Real.exp (|f x|)) μ) : Integrable f μ := by
  apply he.mono' hf.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_right zero_le_one).trans
    (by simpa only [add_comm] using Real.add_one_le_exp (|f x|))

/-- An integrable exp(2|F|) controls the tilted normalizer with the exact
half-exponent constants in MO-13. E denotes the extensive quantity D L. -/
theorem tilt_normalizer_bounds {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ) (hF : Measurable F)
    (h2 : Integrable (fun x => Real.exp (2 * |F x|)) μ)
    (E : ℝ) (hlog : Real.log (∫ x, Real.exp (2 * |F x|) ∂μ) ≤ E) :
    Integrable F μ ∧ Integrable (fun x => |F x|) μ ∧
    Integrable (fun x => Real.exp (F x)) μ ∧
    0 < ∫ x, Real.exp (F x) ∂μ ∧
    Real.exp (-E / 2) ≤ (∫ x, Real.exp (F x) ∂μ) ∧
    (∫ x, Real.exp (F x) ∂μ) ≤ Real.exp (E / 2) := by
  have habsexp : Integrable (fun x => Real.exp (|F x|)) μ := by
    apply h2.mono' (Real.measurable_exp.comp hF.abs).aestronglyMeasurable
    filter_upwards [] with x
    dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith only [abs_nonneg (F x)]
  have hFi := integrable_of_exp_abs μ F hF habsexp
  have he : Integrable (fun x => Real.exp (F x)) μ := by
    apply habsexp.mono' (Real.measurable_exp.comp hF).aestronglyMeasurable
    filter_upwards [] with x
    dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have hmean : (∫ x, |F x| ∂μ) ≤ E / 2 := by
    have h := (integral_le_log_exp μ (fun x => 2 * |F x|) (hFi.abs.const_mul 2) h2).trans hlog
    rw [integral_const_mul] at h
    linarith only [h]
  have hbelow : -E / 2 ≤ ∫ x, F x ∂μ := by
    have h := integral_mono hFi.abs.neg hFi (fun x => neg_abs_le (F x))
    change (∫ x, -|F x| ∂μ) ≤ _ at h
    rw [integral_neg] at h
    linarith only [h, hmean]
  have hj := integral_le_log_exp μ F hFi he
  have hlower : Real.exp (-E / 2) ≤ ∫ x, Real.exp (F x) ∂μ := by
    rw [← Real.exp_log (integral_exp_pos he)]
    exact Real.exp_le_exp.mpr (hbelow.trans hj)
  have hsqi : Integrable (fun x => (Real.exp (F x)) ^ 2) μ := by
    apply h2.mono' ((Real.measurable_exp.comp hF).pow_const 2).aestronglyMeasurable
    filter_upwards [] with x
    dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hsqle : (∫ x, (Real.exp (F x)) ^ 2 ∂μ) ≤ ∫ x, Real.exp (2 * |F x|) ∂μ := by
    apply integral_mono hsqi h2
    intro x
    change Real.exp (F x) ^ 2 ≤ Real.exp (2 * |F x|)
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hsq := (Even.convexOn_pow (by decide : Even 2) :
    ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2)).map_integral_le
      (by fun_prop) isClosed_univ (ae_of_all μ (fun _ => Set.mem_univ _)) he hsqi
  have hsqbound : (∫ x, Real.exp (F x) ∂μ) ^ 2 ≤ Real.exp E := by
    refine (hsq.trans hsqle).trans ?_
    rw [← Real.exp_log (integral_exp_pos h2)]
    exact Real.exp_le_exp.mpr hlog
  have heq : (Real.exp (E / 2)) ^ 2 = Real.exp E := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  refine ⟨hFi, hFi.abs, he, integral_exp_pos he, hlower, ?_⟩
  nlinarith only [hsqbound, heq, integral_exp_pos he, Real.exp_pos (E / 2)]

/-- The exponential moment under the normalized tilt and finite relative
entropy, with every term of the exact entropy identity integrable. This is
an analytic lemma about an actual probability measure, not a physical input. -/
theorem tilt_entropy_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (F : X → ℝ) (hF : Measurable F)
    (h2 : Integrable (fun x => Real.exp (2 * |F x|)) μ)
    (E : ℝ) (hlog : Real.log (∫ x, Real.exp (2 * |F x|) ∂μ) ≤ E) :
    let ν := μ.tilted F
    let M := ∫ x, Real.exp (F x) ∂μ
    IsProbabilityMeasure ν ∧
      Integrable (fun x => Real.exp (|F x|)) ν ∧
      (∫ x, Real.exp (|F x|) ∂ν) ≤ Real.exp (3 * E / 2) ∧
      Integrable F ν ∧ Integrable (fun x => |F x|) ν ∧ ν ≪ μ ∧
      Integrable (llr ν μ) ν ∧
      (∀ᵐ x ∂ν, llr ν μ x = F x - Real.log M) ∧
      InformationTheory.klDiv ν μ < ⊤ ∧
      (InformationTheory.klDiv ν μ).toReal = (∫ x, F x ∂ν) - Real.log M ∧
      0 ≤ (∫ x, F x ∂ν) - Real.log M ∧
      (∫ x, F x ∂ν) - Real.log M ≤ 2 * E := by
  intro ν M
  obtain ⟨-, -, he, hM, hlower, -⟩ := tilt_normalizer_bounds μ F hF h2 E hlog
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted he
  have hac : ν ≪ μ := tilted_absolutelyContinuous μ F
  have hsum : Integrable (fun x => Real.exp (F x + |F x|)) μ := by
    apply h2.mono' (Real.measurable_exp.comp (hF.add hF.abs)).aestronglyMeasurable
    filter_upwards [] with x
    dsimp only [Function.comp_def, Pi.add_apply, Pi.pow_apply]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    linarith only [le_abs_self (F x)]
  have hexpν : Integrable (fun x => Real.exp (|F x|)) ν := by
    rw [integrable_tilted_iff he]
    simpa only [smul_eq_mul, ← Real.exp_add] using hsum
  have hexpbound : (∫ x, Real.exp (|F x|) ∂ν) ≤ Real.exp (3 * E / 2) := by
    rw [integral_exp_tilted]
    have hnum : (∫ x, Real.exp ((F + fun x => |F x|) x) ∂μ) ≤
        ∫ x, Real.exp (2 * |F x|) ∂μ := by
      apply integral_mono hsum h2
      intro x
      apply Real.exp_le_exp.mpr
      linarith only [le_abs_self (F x)]
    have hnum' : (∫ x, Real.exp ((F + fun x => |F x|) x) ∂μ) ≤ Real.exp E := by
      refine hnum.trans ?_
      rw [← Real.exp_log (integral_exp_pos h2)]
      exact Real.exp_le_exp.mpr hlog
    calc (∫ x, Real.exp ((F + fun x => |F x|) x) ∂μ) / M ≤ Real.exp E / M :=
        div_le_div_of_nonneg_right hnum' hM.le
      _ ≤ Real.exp E / Real.exp (-E / 2) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg E) (Real.exp_pos _) hlower
      _ = Real.exp (3 * E / 2) := by rw [← Real.exp_sub]; congr 1; ring
  have hFi := integrable_of_exp_abs ν F hF hexpν
  have hllr : llr ν μ =ᵐ[ν] fun x => F x - Real.log M :=
    hac.ae_le (log_rnDeriv_tilted_left_self he)
  have hllri : Integrable (llr ν μ) ν :=
    (integrable_congr hllr).mpr (hFi.sub (integrable_const _))
  have hid : (∫ x, llr ν μ x ∂ν) = (∫ x, F x ∂ν) - Real.log M := by
    rw [integral_congr_ae hllr, integral_sub hFi (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hnonneg : 0 ≤ (∫ x, F x ∂ν) - Real.log M := by
    have h := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hllri
    simpa only [probReal_univ, add_sub_cancel_right, hid] using h
  have htoReal : (InformationTheory.klDiv ν μ).toReal =
      (∫ x, F x ∂ν) - Real.log M := by
    simpa only [probReal_univ, add_sub_cancel_right, hid] using
      InformationTheory.toReal_klDiv hac hllri
  have habsmean : (∫ x, |F x| ∂ν) ≤ 3 * E / 2 := by
    have h := integral_le_log_exp ν (fun x => |F x|) hFi.abs hexpν
    have hb := Real.log_le_log (integral_exp_pos hexpν) hexpbound
    rw [Real.log_exp] at hb
    exact h.trans hb
  have hlogM : -E / 2 ≤ Real.log M := by
    have h := Real.log_le_log (Real.exp_pos _) hlower
    rwa [Real.log_exp] at h
  refine ⟨inferInstance, hexpν, hexpbound, hFi, hFi.abs, hac, hllri, hllr,
    lt_top_iff_ne_top.mpr (InformationTheory.klDiv_ne_top hac hllri), htoReal, hnonneg, ?_⟩
  have hmean := integral_mono hFi hFi.abs (fun x => le_abs_self (F x))
  linarith only [hmean, habsmean, hlogM]

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
