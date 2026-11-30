import Mathlib

/-! ST-08 conditional covariance block (hard-chain), generic part.

Orthogonal (Pythagoras) comparison for independent summands: if `Y` is integrable and centered and
`Y, Z` are measurable for independent sub-σ-algebras, then `E‖Y‖² ≤ E‖Y + Z‖²` in `ℝ≥0∞`
(no integrability of `Z` or of the squares is assumed; infinite values are allowed).
This is the scalar form of "the conditional covariance is bounded by the original covariance"
used in proof:ST-08 (Gaussian orthogonal projection argument of Lemma ST-07). -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section
namespace NlsGge.Thermodynamic.LogCovariance

/-- One fixed shift: `∫‖y‖² ≤ ∫‖y+z‖²` for a centered integrable complex law. -/
theorem lintegral_sq_le_shift (ν : Measure ℂ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun y : ℂ => y) ν) (hmean : ∫ y, y ∂ν = 0) (z : ℂ) :
    ∫⁻ y, ‖y‖ₑ ^ 2 ∂ν ≤ ∫⁻ y, ‖y + z‖ₑ ^ 2 ∂ν := by
  by_cases htop : ∫⁻ y, ‖y + z‖ₑ ^ 2 ∂ν = ⊤
  · rw [htop]; exact le_top
  have hmeas : Measurable (fun y : ℂ => y + z) := by fun_prop
  have hsz : MemLp (fun y : ℂ => y + z) 2 ν := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    all_goals first
      | exact hmeas.aestronglyMeasurable
      | simpa using lt_top_iff_ne_top.mpr htop
  have hs : MemLp (fun y : ℂ => y) 2 ν := by
    have := hsz.sub (memLp_const (μ := ν) z)
    convert this using 1
    funext y
    simp
  have hi1 : Integrable (fun y : ℂ => ‖y‖ ^ 2) ν := hs.integrable_norm_pow (by norm_num)
  have hi2 : Integrable (fun y : ℂ => ‖y + z‖ ^ 2) ν := hsz.integrable_norm_pow (by norm_num)
  have e1 : ∫⁻ y, ‖y‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ y, ‖y‖ ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have e2 : ∫⁻ y, ‖y + z‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ y, ‖y + z‖ ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e1, e2]
  apply ENNReal.ofReal_le_ofReal
  have hinner : Integrable (fun y : ℂ => (inner ℝ z y : ℝ)) ν :=
    ((innerSL ℝ z).integrable_comp hint)
  have hexp : (fun y : ℂ => ‖y + z‖ ^ 2) =
      fun y => (‖y‖ ^ 2 + 2 * inner ℝ z y) + ‖z‖ ^ 2 := by
    funext y
    rw [norm_add_sq_real, real_inner_comm]
  have hsum : ∫ y, (‖y‖ ^ 2 + 2 * inner ℝ z y) + ‖z‖ ^ 2 ∂ν =
      ∫ y, ‖y‖ ^ 2 ∂ν + ‖z‖ ^ 2 := by
    rw [integral_add (f := fun y => ‖y‖ ^ 2 + 2 * inner ℝ z y) (g := fun _ => ‖z‖ ^ 2)
      (hi1.add (hinner.const_mul 2)) (integrable_const _),
      integral_add (f := fun y => ‖y‖ ^ 2) (g := fun y => 2 * inner ℝ z y) hi1
        (hinner.const_mul 2), integral_const_mul, integral_inner hint, hmean,
      inner_zero_right]
    simp
  rw [hexp, hsum]
  have : 0 ≤ ‖z‖ ^ 2 := by positivity
  linarith

/-- Pythagoras for independent complex random variables (ambient σ-algebra only). -/
theorem lintegral_sq_le_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y Z : Ω → ℂ}
    (hYm : Measurable Y) (hZm : Measurable Z) (hfun : IndepFun Y Z μ)
    (hYi : Integrable Y μ) (hY0 : ∫ ω, Y ω ∂μ = 0) :
    ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ‖Y ω + Z ω‖ₑ ^ 2 ∂μ := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hZm.aemeasurable).mp hfun
  have hFm : Measurable (fun p : ℂ × ℂ => ‖p.1 + p.2‖ₑ ^ 2) := by fun_prop
  have hGm : Measurable (fun y : ℂ => ‖y‖ₑ ^ 2) := by fun_prop
  have lhs : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖y‖ₑ ^ 2 ∂(μ.map Y) := by
    rw [lintegral_map hGm hYm]
  have rhs : ∫⁻ ω, ‖Y ω + Z ω‖ₑ ^ 2 ∂μ =
      ∫⁻ z, ∫⁻ y, ‖y + z‖ₑ ^ 2 ∂(μ.map Y) ∂(μ.map Z) := by
    have := lintegral_map hFm (hYm.prodMk hZm) (μ := μ)
    rw [← this, hprod, lintegral_prod_symm _ hFm.aemeasurable]
  rw [lhs, rhs]
  have hintY : Integrable (fun y : ℂ => y) (μ.map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hYm.aemeasurable).mpr hYi
  have hmeanY : ∫ y, y ∂(μ.map Y) = 0 := by
    exact (integral_map (f := fun y : ℂ => y) hYm.aemeasurable aestronglyMeasurable_id).trans hY0
  calc ∫⁻ y, ‖y‖ₑ ^ 2 ∂(μ.map Y)
      = ∫⁻ _z, ∫⁻ y, ‖y‖ₑ ^ 2 ∂(μ.map Y) ∂(μ.map Z) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ _ := lintegral_mono fun z => lintegral_sq_le_shift _ hintY hmeanY z

/-- Pythagoras for independent sub-σ-algebras. All measurable structures are explicit:
`m₁, m₂` are sub-σ-algebras of the ambient `mΩ` carried by `μ`. -/
theorem lintegral_sq_le_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : @Measure Ω mΩ) [@IsProbabilityMeasure Ω mΩ μ] {m₁ m₂ : MeasurableSpace Ω}
    (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (hind : @Indep Ω m₁ m₂ mΩ μ)
    {Y Z : Ω → ℂ} (hY : Measurable[m₁] Y) (hZ : Measurable[m₂] Z)
    (hYi : Integrable Y μ) (hY0 : ∫ ω, Y ω ∂μ = 0) :
    ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂μ ≤ ∫⁻ ω, ‖Y ω + Z ω‖ₑ ^ 2 ∂μ :=
  @lintegral_sq_le_of_indepFun Ω mΩ μ _ Y Z (hY.mono h₁ le_rfl) (hZ.mono h₂ le_rfl)
    (by
      rw [@IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hY.comap_le)
        hZ.comap_le)
    hYi hY0

end NlsGge.Thermodynamic.LogCovariance
