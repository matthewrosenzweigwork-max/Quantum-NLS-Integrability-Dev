/-
CONDITIONAL `LLFP-S2-025` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Integrate the logarithmic tangent inequality".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.488-495 (`sp:prop:minimizer`) and the atomic record
`LLFP-S2-025`: for finite-energy nondecreasing `f`,

  `∬ log|f(t)-f(s)| - ∬ log|q(t)-q(s)| ≤ (L/M) ∫ (f-q)(q-p)`.

This file is CONTRACT-FREE: the scalar tangent inequality (`LLFPS2025_log_tangent`, the content of S2-024), the pointwise
inequality with the ordered-difference sign argument, the consequences of finite energy (`f(t) != f(s)` almost everywhere, absolute
integrability of `log|f(t)-f(s)|`), the agreement `p = LLFPS2010P = LLFPS2011P`, and the generic integration step.
Aux names `LLFPCond_aux_S2025_*`, headlines `LLFPS2025_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2011Conditional
import LiebLiniger.FixedPeriod.Conditional.S2023Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal

/-! ### The scalar inequality (content of S2-024) and the pointwise step -/

/-- **Scalar logarithmic tangent inequality** (`log b - log a ≤ b/a - 1` for `a, b > 0`). -/
theorem LLFPS2025_log_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log b - Real.log a ≤ b / a - 1 := by
  rw [← Real.log_div hb.ne' ha.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hb ha)

/-- Pointwise inequality for ordered differences: if `a - b` and `c - d` are nonzero and have the same sign
(`(a-b)(c-d) ≥ 0`) then `log|a-b| - log|c-d| ≤ (a-b)/(c-d) - 1`. -/
theorem LLFPS2025_pointwise {a b c d : ℝ} (hfq : 0 ≤ (a - b) * (c - d)) (hf0 : a - b ≠ 0) (hq0 : c - d ≠ 0) :
    Real.log |a - b| - Real.log |c - d| ≤ (a - b) / (c - d) - 1 := by
  have hprod : 0 < (a - b) * (c - d) := lt_of_le_of_ne hfq (Ne.symm (mul_ne_zero hf0 hq0))
  have hsq : 0 < (c - d) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hq0))
  have hpos : 0 < (a - b) / (c - d) := by
    have h2 : (a - b) / (c - d) = (a - b) * (c - d) / (c - d) ^ 2 := by field_simp
    rw [h2]
    exact div_pos hprod hsq
  have habs : (a - b) / (c - d) = |a - b| / |c - d| := by
    rw [← abs_div, abs_of_pos hpos]
  rw [habs]
  exact LLFPS2025_log_tangent (abs_pos.2 hq0) (abs_pos.2 hf0)

/-- Both coordinates of a point of the unit square lie in `(0,1)` almost everywhere. -/
theorem LLFPCond_aux_S2025_unitSquare_mem :
    ∀ᵐ ts ∂LLFPS2005UnitSquare, ts.1 ∈ Ioo (0 : ℝ) 1 ∧ ts.2 ∈ Ioo (0 : ℝ) 1 := by
  unfold LLFPS2005UnitSquare
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

/-- Two functions nondecreasing on `(0,1)` have differences of the same sign at points of `(0,1)^2`. -/
theorem LLFPCond_aux_S2025_sign {f q : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1))
    (hq : MonotoneOn q (Ioo (0 : ℝ) 1)) {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 ≤ (f t - f s) * (q t - q s) := by
  rcases le_total t s with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf ht hs h)) (sub_nonpos.2 (hq ht hs h))
  · exact mul_nonneg (sub_nonneg.2 (hf hs ht h)) (sub_nonneg.2 (hq hs ht h))

/-! ### Finite energy -/

section FiniteEnergy

variable {f : ℝ → ℝ}

/-- Finite energy forces `f(t) != f(s)` almost everywhere on the unit square (the extended negative logarithm is `+oo`
on the diagonal `{f(t) = f(s)}`). -/
theorem LLFPS2025_ne_zero_ae (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hN : LLFPS2011NegLog f ≠ ⊤) : ∀ᵐ ts ∂LLFPS2005UnitSquare, f ts.1 - f ts.2 ≠ 0 := by
  have hdiff : AEMeasurable (fun ts : ℝ × ℝ => f ts.1 - f ts.2) LLFPS2005UnitSquare :=
    (hf.aestronglyMeasurable.comp_fst.aemeasurable).sub (hf.aestronglyMeasurable.comp_snd.aemeasurable)
  have hm : AEMeasurable (fun ts : ℝ × ℝ => LLFPS2011NegLogE (f ts.1 - f ts.2)) LLFPS2005UnitSquare :=
    LLFPS2011_negLogE_measurable.comp_aemeasurable hdiff
  filter_upwards [ae_lt_top' hm hN] with ts hts h0
  rw [h0, LLFPS2011_negLogE_zero] at hts
  exact lt_irrefl _ hts

/-- For `f ∈ L²(0,1)` of finite energy (`NegLog f < ∞`), the interaction `log|f(t) - f(s)|` is absolutely integrable
on the unit square: positive part by S2-005, negative part by finiteness of `NegLog`. -/
theorem LLFPS2025_log_integrable (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hN : LLFPS2011NegLog f ≠ ⊤) :
    Integrable (fun ts : ℝ × ℝ => Real.log |f ts.1 - f ts.2|) LLFPS2005UnitSquare := by
  have hpos := LLFPS2005_positive_log_pair_integrable hf
  have hdiff : AEMeasurable (fun ts : ℝ × ℝ => f ts.1 - f ts.2) LLFPS2005UnitSquare :=
    (hf.aestronglyMeasurable.comp_fst.aemeasurable).sub (hf.aestronglyMeasurable.comp_snd.aemeasurable)
  have hGm : AEMeasurable (fun ts : ℝ × ℝ => max 0 (-Real.log |f ts.1 - f ts.2|)) LLFPS2005UnitSquare :=
    aemeasurable_const.max
      (Real.measurable_log.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable hdiff)).neg
  have hne := LLFPS2025_ne_zero_ae hf hN
  have hNeg : LLFPS2011NegLog f = ∫⁻ ts, ENNReal.ofReal (max 0 (-Real.log |f ts.1 - f ts.2|))
      ∂LLFPS2005UnitSquare := by
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with ts hts
    exact LLFPS2011_negLogE_of_ne hts
  have hGint : Integrable (fun ts : ℝ × ℝ => max 0 (-Real.log |f ts.1 - f ts.2|)) LLFPS2005UnitSquare := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    refine (hasFiniteIntegral_iff_ofReal (μ := LLFPS2005UnitSquare)
      (f := fun ts : ℝ × ℝ => max 0 (-Real.log |f ts.1 - f ts.2|))
      (Filter.Eventually.of_forall fun ts => le_max_left _ _)).2 ?_
    rw [← hNeg]
    exact hN.lt_top
  have hfun : (fun ts : ℝ × ℝ => Real.log |f ts.1 - f ts.2|) =
      fun ts : ℝ × ℝ => max 0 (Real.log |f ts.1 - f ts.2|) - max 0 (-Real.log |f ts.1 - f ts.2|) :=
    funext fun ts => LLFPCond_aux_S2011_log_split _
  rw [hfun]
  exact hpos.sub hGint

/-- The source's "finite energy" (`F_{M,p}(f) < +∞`, `M > 0`) is exactly finiteness of the negative logarithmic part. -/
theorem LLFPS2025_negLog_ne_top {L : ℝ} {E : ℤ → ℝ} (hM : 0 < ∑' m : ℤ, E m)
    (hfin : LLFPS2011Functional L E f ≠ ⊤) : LLFPS2011NegLog f ≠ ⊤ :=
  fun h => hfin ((LLFPS2011_functional_eq_top_iff hM).2 h)

end FiniteEnergy

/-! ### The generic integration step -/

/-- **Integration of the pointwise tangent inequality** over the unit square.  `f`, `q` nondecreasing on `(0,1)`,
`f(t) != f(s)` and `q(t) != q(s)` almost everywhere, `log|f(t)-f(s)|`, `log|q(t)-q(s)|` and the shifted quotient
integrable: `∬ log|f(t)-f(s)| - ∬ log|q(t)-q(s)| ≤ ∬ [(f(t)-f(s))/(q(t)-q(s)) - 1]`. -/
theorem LLFPS2025_integrate {f q : ℝ → ℝ} (hf : MonotoneOn f (Ioo (0 : ℝ) 1)) (hq : MonotoneOn q (Ioo (0 : ℝ) 1))
    (hf0 : ∀ᵐ ts ∂LLFPS2005UnitSquare, f ts.1 - f ts.2 ≠ 0)
    (hq0 : ∀ᵐ ts ∂LLFPS2005UnitSquare, q ts.1 - q ts.2 ≠ 0)
    (hlf : Integrable (fun ts : ℝ × ℝ => Real.log |f ts.1 - f ts.2|) LLFPS2005UnitSquare)
    (hlq : Integrable (fun ts : ℝ × ℝ => Real.log |q ts.1 - q ts.2|) LLFPS2005UnitSquare)
    (hQ : Integrable (fun ts : ℝ × ℝ => (f ts.1 - f ts.2) / (q ts.1 - q ts.2) - 1) LLFPS2005UnitSquare) :
    (∫ ts : ℝ × ℝ, Real.log |f ts.1 - f ts.2| ∂LLFPS2005UnitSquare) -
        ∫ ts : ℝ × ℝ, Real.log |q ts.1 - q ts.2| ∂LLFPS2005UnitSquare ≤
      ∫ ts : ℝ × ℝ, ((f ts.1 - f ts.2) / (q ts.1 - q ts.2) - 1) ∂LLFPS2005UnitSquare := by
  rw [← integral_sub hlf hlq]
  refine integral_mono_ae (hlf.sub hlq) hQ ?_
  filter_upwards [hf0, hq0, LLFPCond_aux_S2025_unitSquare_mem] with ts h1 h2 ⟨h3, h4⟩
  have := LLFPS2025_pointwise (LLFPCond_aux_S2025_sign hf hq h3 h4) h1 h2
  simpa only using this

/-! ### The two step functions `p` agree -/

/-- The step function of S2-010 (`choose`-based) and that of S2-011 (`tsum` of indicators) are the same function
(`xi_m` on `J_m`, `0` elsewhere). -/
theorem LLFPS2025_P_eq (L : ℝ) {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k) :
    LLFPS2010P L E = LLFPS2011P L E := by
  funext t
  by_cases h : ∃ m : ℤ, t ∈ LLFPS2009J E m
  · obtain ⟨m, hm⟩ := h
    rw [LLFPS2010_P_eq L hE hs hM hm, LLFPS2011_P_eq L hE hs hM hm]
  · have h' : t ∉ ⋃ m : ℤ, LLFPS2009J E m := by
      intro ht
      obtain ⟨m, hm⟩ := mem_iUnion.1 ht
      exact h ⟨m, hm⟩
    rw [LLFPS2011_P_zero L h']
    simp only [LLFPS2010P, h, dite_false]

end LiebLiniger.FixedPeriod.Conditional
