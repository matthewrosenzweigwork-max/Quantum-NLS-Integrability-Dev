/-
`LLFP-S2-011` (CONDITIONAL node, support-only, no ledger credit), contract-free layer: the extended-real functional
`F_{M,p}(f) = (L/2) int_0^1 (f-p)^2 - M int_0^1 int_0^1 log|f(t)-f(s)|` (source l.444-450, `sp:eq:limitfunctional`) defined
WITHOUT infinite subtraction, from its three nonnegative extended-real parts
  quadratic part  `Q(f) = (L/2) int_0^1 (f-p)^2`            in `[0, oo]`,
  positive log    `P(f) = int int log^+ |f(t)-f(s)|`          in `[0, oo]`,
  negative log    `N(f) = int int (-log|f(t)-f(s)|)^+`        in `[0, oo]`, with the EXTENDED logarithm: the integrand is `+oo`
                  where `f(t) = f(s)` (Lean's `Real.log 0 = 0` is NOT used there),
as `F = (Q.toReal - M P.toReal) + M N` with the second summand coerced from `[0,oo]` into `EReal`; no `oo - oo` occurs.
For every `f in L^2(0,1)` (and `p in L^2`) `Q` and `P` are finite, so `.toReal` is faithful, `F f != bot`, and `F f = top` iff
`N f = top`; a level set of positive measure forces `N f = top` (hazard of the record).  When `N f < top` the value agrees with the
naive real formula.  Frozen SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
Aux names `LLFPCond_aux_S2011_*`, headlines `LLFPS2011_*`.  No contract.
-/
import LiebLiniger.FixedPeriod.Conditional.S2005Log
import LiebLiniger.FixedPeriod.Conditional.S2011Partition

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set
open scoped ENNReal

section Defs

/-- The extended-real negative logarithmic part `(-log|x|)^+` in `[0, oo]`: `+oo` at `x = 0` (where `-log|x| = +oo`), and
`ofReal (-log|x|)` for `x != 0` (this is `ofReal (max 0 (-log|x|))`, see `LLFPS2011_negLogE_of_ne`). -/
def LLFPS2011NegLogE (x : ℝ) : ℝ≥0∞ := if x = 0 then ⊤ else ENNReal.ofReal (-Real.log |x|)

/-- Quadratic part `(L/2) int_{(0,1)} (f-p)^2` in `[0, oo]` (lower integral of a nonnegative function: no junk value). -/
def LLFPS2011Quad (L : ℝ) (E : ℤ → ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (L / 2) * ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((f t - LLFPS2011P L E t) ^ 2)

/-- Positive logarithmic part `int int log^+ |f(t)-f(s)| dt ds` over `(0,1)^2` in `[0, oo]`. -/
def LLFPS2011PosLog (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ts : ℝ × ℝ, ENNReal.ofReal (max 0 (Real.log |f ts.1 - f ts.2|)) ∂LLFPS2005UnitSquare

/-- Negative logarithmic part `int int (-log|f(t)-f(s)|)^+ dt ds` over `(0,1)^2` in `[0, oo]`, with the extended logarithm
(`+oo` on `{f(t) = f(s)}`). -/
def LLFPS2011NegLog (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ts : ℝ × ℝ, LLFPS2011NegLogE (f ts.1 - f ts.2) ∂LLFPS2005UnitSquare

/-- **The functional `F_{M,p}`** (`M = sum_m E_m`, `p = LLFPS2011P L E`) as an `EReal`, with no infinite subtraction:
`F f = (Q.toReal - M P.toReal) + M N` where `Q, P, N in [0, oo]` are the three nonnegative parts above.  For `f in L^2(0,1)`
(the only case the source considers) `Q` and `P` are finite so `toReal` is faithful. -/
def LLFPS2011Functional (L : ℝ) (E : ℤ → ℝ) (f : ℝ → ℝ) : EReal :=
  (((LLFPS2011Quad L E f).toReal - (∑' m : ℤ, E m) * (LLFPS2011PosLog f).toReal : ℝ) : EReal) +
    ((ENNReal.ofReal (∑' m : ℤ, E m) * LLFPS2011NegLog f : ℝ≥0∞) : EReal)

end Defs

section Finite

variable {L : ℝ} {E : ℤ → ℝ} {f : ℝ → ℝ}

theorem LLFPS2011_negLogE_of_ne {x : ℝ} (hx : x ≠ 0) :
    LLFPS2011NegLogE x = ENNReal.ofReal (max 0 (-Real.log |x|)) := by
  simp only [LLFPS2011NegLogE, hx, ↓reduceIte]
  rcases le_total 0 (-Real.log |x|) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]

theorem LLFPS2011_negLogE_zero : LLFPS2011NegLogE 0 = ⊤ := by simp [LLFPS2011NegLogE]

theorem LLFPS2011_negLogE_measurable : Measurable LLFPS2011NegLogE := by
  unfold LLFPS2011NegLogE
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp continuous_abs.measurable).neg)

/-- The quadratic part is finite for `f, p in L^2(0,1)`. -/
theorem LLFPS2011_quad_lt_top (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hp : MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1))) : LLFPS2011Quad L E f < ⊤ := by
  have h : Integrable (fun t => (f t - LLFPS2011P L E t) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq (hf.sub hp).aestronglyMeasurable).1 (hf.sub hp)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.lintegral_lt_top

/-- The positive logarithmic part is finite for every `f in L^2(0,1)`. -/
theorem LLFPS2011_pos_lt_top (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) : LLFPS2011PosLog f < ⊤ :=
  (LLFPS2005_positive_log_pair_integrable hf).lintegral_lt_top

end Finite

section Functional

variable {L : ℝ} {E : ℤ → ℝ} {f : ℝ → ℝ}

/-- `F f` is never `-oo`: it is a real number plus an element of `[0, oo]`. -/
theorem LLFPS2011_functional_ne_bot (L : ℝ) (E : ℤ → ℝ) (f : ℝ → ℝ) : LLFPS2011Functional L E f ≠ ⊥ := by
  unfold LLFPS2011Functional
  generalize (LLFPS2011Quad L E f).toReal - (∑' m : ℤ, E m) * (LLFPS2011PosLog f).toReal = a
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe a) (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)))

/-- `F f = +oo` exactly when the (nonnegative) negative logarithmic part is infinite (`M > 0`). -/
theorem LLFPS2011_functional_eq_top_iff (hM : 0 < ∑' m : ℤ, E m) :
    LLFPS2011Functional L E f = ⊤ ↔ LLFPS2011NegLog f = ⊤ := by
  unfold LLFPS2011Functional
  rw [EReal.add_eq_top_iff_eq_top_right (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    EReal.coe_ennreal_eq_top_iff, ENNReal.mul_eq_top]
  have hMne : ENNReal.ofReal (∑' m : ℤ, E m) ≠ 0 := (ENNReal.ofReal_pos.2 hM).ne'
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact h
    · exact absurd h ENNReal.ofReal_ne_top
  · intro h
    exact Or.inl ⟨hMne, h⟩

/-- `F f` is a real number exactly when the negative logarithmic part is finite (`M > 0`). -/
theorem LLFPS2011_functional_finite_iff (hM : 0 < ∑' m : ℤ, E m) :
    (∃ r : ℝ, LLFPS2011Functional L E f = r) ↔ LLFPS2011NegLog f ≠ ⊤ := by
  have hiff := LLFPS2011_functional_eq_top_iff (L := L) (E := E) (f := f) hM
  constructor
  · rintro ⟨r, hr⟩ h
    rw [← hiff, hr] at h
    exact EReal.coe_ne_top _ h
  · intro h
    exact ⟨_, (EReal.coe_toReal (fun h' => h (hiff.1 h')) (LLFPS2011_functional_ne_bot L E f)).symm⟩

end Functional

section Hazard

variable {L : ℝ} {E : ℤ → ℝ} {f : ℝ → ℝ}

/-- **Hazard of the record.**  If a (measurable) `f` takes one value `c` on a set of positive measure in `(0,1)` (e.g. it is
flat on a subinterval), then the extended negative logarithmic part is `+oo` (Lean's `Real.log 0 = 0` is NOT used). -/
theorem LLFPS2011_negLog_eq_top_of_flat (hf : Measurable f) (c : ℝ)
    (hpos : 0 < (volume.restrict (Ioo (0 : ℝ) 1)) {t | f t = c}) : LLFPS2011NegLog f = ⊤ := by
  have hA : MeasurableSet {t | f t = c} := hf (measurableSet_singleton c)
  have hAA : MeasurableSet ({t | f t = c} ×ˢ {t | f t = c}) := hA.prod hA
  have hmu : 0 < LLFPS2005UnitSquare ({t | f t = c} ×ˢ {t | f t = c}) := by
    rw [LLFPS2005UnitSquare, Measure.prod_prod]
    exact ENNReal.mul_pos hpos.ne' hpos.ne'
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ⊤ * LLFPS2005UnitSquare ({t | f t = c} ×ˢ {t | f t = c}) :=
        (ENNReal.top_mul hmu.ne').symm
    _ = ∫⁻ ts, (({t | f t = c} ×ˢ {t | f t = c}).indicator (fun _ => (⊤ : ℝ≥0∞))) ts
          ∂LLFPS2005UnitSquare := (lintegral_indicator_const hAA _).symm
    _ ≤ LLFPS2011NegLog f := by
      refine lintegral_mono fun ts => ?_
      by_cases h : ts ∈ {t | f t = c} ×ˢ {t | f t = c}
      · rw [Set.indicator_of_mem h]
        have h1 : f ts.1 = c := h.1
        have h2 : f ts.2 = c := h.2
        rw [h1, h2, sub_self, LLFPS2011_negLogE_zero]
      · rw [Set.indicator_of_notMem h]
        exact zero_le

/-- A subinterval of `(0,1)` of positive length on which `f` is constant forces `N f = +oo`. -/
theorem LLFPS2011_negLog_eq_top_of_flat_interval (hf : Measurable f) {a b c : ℝ} (hab : a < b)
    (hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1) (hconst : ∀ t ∈ Ioo a b, f t = c) : LLFPS2011NegLog f = ⊤ := by
  refine LLFPS2011_negLog_eq_top_of_flat hf c ?_
  rw [Measure.restrict_apply' measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo a b) (fun t ht => ⟨hconst t ht, hsub ht⟩))
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)

/-- **Flat level set: `F f = +oo`** (`M > 0`). -/
theorem LLFPS2011_functional_eq_top_of_flat (hM : 0 < ∑' m : ℤ, E m) (hf : Measurable f) (c : ℝ)
    (hpos : 0 < (volume.restrict (Ioo (0 : ℝ) 1)) {t | f t = c}) : LLFPS2011Functional L E f = ⊤ :=
  (LLFPS2011_functional_eq_top_iff hM).2 (LLFPS2011_negLog_eq_top_of_flat hf c hpos)

/-- **Flat subinterval: `F f = +oo`** (`M > 0`). -/
theorem LLFPS2011_functional_eq_top_of_flat_interval (hM : 0 < ∑' m : ℤ, E m) (hf : Measurable f) {a b c : ℝ}
    (hab : a < b) (hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1) (hconst : ∀ t ∈ Ioo a b, f t = c) :
    LLFPS2011Functional L E f = ⊤ :=
  (LLFPS2011_functional_eq_top_iff hM).2 (LLFPS2011_negLog_eq_top_of_flat_interval hf hab hsub hconst)

end Hazard

section Consistency

theorem LLFPCond_aux_S2011_log_split (a : ℝ) : a = max 0 a - max 0 (-a) := by
  rcases le_total 0 a with h | h
  · simp [h]
  · simp [h, neg_nonneg.mpr h]

variable {L : ℝ} {E : ℤ → ℝ} {f : ℝ → ℝ}

/-- **Agreement with the naive formula.**  If `f, p in L^2(0,1)` and the negative logarithmic part is finite (i.e. the
interaction `log|f(t)-f(s)|` is integrable), then `F f` is the real number
`(L/2) int_0^1 (f-p)^2 - M int_0^1 int_0^1 log|f(t)-f(s)|` of `sp:eq:limitfunctional` (Bochner integrals). -/
theorem LLFPS2011_functional_eq_real (hL : 0 ≤ L) (hM : 0 < ∑' m : ℤ, E m)
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hp : MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hN : LLFPS2011NegLog f ≠ ⊤) :
    LLFPS2011Functional L E f =
      (((L / 2) * (∫ t in Ioo (0 : ℝ) 1, (f t - LLFPS2011P L E t) ^ 2)
        - (∑' m : ℤ, E m) * ∫ ts, Real.log |f ts.1 - f ts.2| ∂LLFPS2005UnitSquare : ℝ) : EReal) := by
  set M : ℝ := ∑' m : ℤ, E m with hMdef
  have hsq : Integrable (fun t => (f t - LLFPS2011P L E t) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq (hf.sub hp).aestronglyMeasurable).1 (hf.sub hp)
  have hQ : (LLFPS2011Quad L E f).toReal = (L / 2) * ∫ t in Ioo (0 : ℝ) 1, (f t - LLFPS2011P L E t) ^ 2 := by
    rw [LLFPS2011Quad, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => sq_nonneg _)
        hsq.aestronglyMeasurable]
  have hpos := LLFPS2005_positive_log_pair_integrable hf
  have hP : (LLFPS2011PosLog f).toReal = ∫ ts, max 0 (Real.log |f ts.1 - f ts.2|) ∂LLFPS2005UnitSquare := by
    rw [LLFPS2011PosLog]
    exact (integral_eq_lintegral_of_nonneg_ae (μ := LLFPS2005UnitSquare)
      (f := fun ts : ℝ × ℝ => max 0 (Real.log |f ts.1 - f ts.2|))
      (Filter.Eventually.of_forall fun ts => le_max_left _ _) hpos.aestronglyMeasurable).symm
  -- the negative part
  have hdiff : AEMeasurable (fun ts : ℝ × ℝ => f ts.1 - f ts.2) LLFPS2005UnitSquare :=
    (hf.aestronglyMeasurable.comp_fst.aemeasurable).sub (hf.aestronglyMeasurable.comp_snd.aemeasurable)
  have hGm : AEMeasurable (fun ts : ℝ × ℝ => max 0 (-Real.log |f ts.1 - f ts.2|)) LLFPS2005UnitSquare :=
    aemeasurable_const.max
      (Real.measurable_log.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable hdiff)).neg
  have hne : ∀ᵐ ts ∂LLFPS2005UnitSquare, f ts.1 - f ts.2 ≠ 0 := by
    have hm : AEMeasurable (fun ts : ℝ × ℝ => LLFPS2011NegLogE (f ts.1 - f ts.2)) LLFPS2005UnitSquare :=
      LLFPS2011_negLogE_measurable.comp_aemeasurable hdiff
    filter_upwards [ae_lt_top' hm hN] with ts hts h0
    rw [h0, LLFPS2011_negLogE_zero] at hts
    exact lt_irrefl _ hts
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
  have hNr : (LLFPS2011NegLog f).toReal = ∫ ts, max 0 (-Real.log |f ts.1 - f ts.2|) ∂LLFPS2005UnitSquare := by
    rw [hNeg]
    exact (integral_eq_lintegral_of_nonneg_ae (μ := LLFPS2005UnitSquare)
      (f := fun ts : ℝ × ℝ => max 0 (-Real.log |f ts.1 - f ts.2|))
      (Filter.Eventually.of_forall fun ts => le_max_left _ _) hGm.aestronglyMeasurable).symm
  have hlog : (∫ ts, Real.log |f ts.1 - f ts.2| ∂LLFPS2005UnitSquare) =
      (∫ ts, max 0 (Real.log |f ts.1 - f ts.2|) ∂LLFPS2005UnitSquare) -
        ∫ ts, max 0 (-Real.log |f ts.1 - f ts.2|) ∂LLFPS2005UnitSquare := by
    rw [← integral_sub hpos hGint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ts => LLFPCond_aux_S2011_log_split _)
  have hNE : ((ENNReal.ofReal M * LLFPS2011NegLog f : ℝ≥0∞) : EReal) =
      ((M * (LLFPS2011NegLog f).toReal : ℝ) : EReal) := by
    rw [← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hM.le]
  unfold LLFPS2011Functional
  rw [hNE, ← EReal.coe_add, hQ, hP, hNr, hlog, ← hMdef]
  congr 1
  ring

end Consistency

end LiebLiniger.FixedPeriod.Conditional
