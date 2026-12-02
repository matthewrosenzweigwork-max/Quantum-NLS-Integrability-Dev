/-
`LLFP-S3-015` (CONDITIONAL node, support-only, no ledger credit), contract-free layer:
"Remove the lower logarithmic cutoff in the limit functional" (`sp:lem:liminf`, source l.543-544 and the last
sentences of the proof, l.538-545).  For `f in L^2(0,1)` and `0 < delta <= 1` put
`T_delta(f) = (L/2) int_0^1 (f-p)^2 - M int int log max(|f(t)-f(s)|, delta)`.  Then `delta -> T_delta(f)` is
antitone on `(0,1]` (it increases as `delta` decreases) and `T_delta(f) -> F_{M,p}(f)` as `delta -> 0+` in `EReal`,
`F_{M,p}(f) = sup_{0<delta<=1} T_delta(f)`, the value `+oo` being allowed.  `F_{M,p}` is the extended-real functional
`LLFPS2011Functional` of S2-011 (three nonnegative parts, extended logarithm, no `oo - oo`).
Proof (record skeleton): for `0 < delta <= 1`, `log max(|x|, delta) = log^+|x| - min((-log|x|)^+, -log delta)`;
the positive part is integrable (S2-005), the truncated negative part is bounded, and the truncated negative parts increase
(in `-log delta`) to the extended negative part by monotone convergence (`lintegral_iSup'`).
No contract field is used: the statement holds for every `f in L^2(0,1)`, monotone or not, every `E >= 0` summable, `M >= 0`
(the `M = 0` branch is the same computation: `T_delta = F = Q(f)`).  Frozen SHA-256
25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.  Aux names `LLFPCond_aux_S3015_*`, headlines `LLFPS3015_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2011Functional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped ENNReal Topology

section Defs

/-- The logarithmically truncated functional
`T_delta(f) = (L/2) int_0^1 (f-p)^2 - M int int log max(|f(t)-f(s)|, delta)` (a real number for `f in L^2`). -/
def LLFPS3015Truncated (L : ℝ) (E : ℤ → ℝ) (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  (L / 2) * (∫ t in Ioo (0 : ℝ) 1, (f t - LLFPS2011P L E t) ^ 2)
    - (∑' m : ℤ, E m) * ∫ ts, Real.log (max |f ts.1 - f ts.2| δ) ∂LLFPS2005UnitSquare

/-- The truncated negative logarithmic part `int int min((-log|f(t)-f(s)|)^+, c)` (extended logarithm, `c = -log delta`). -/
def LLFPS3015NegTrunc (f : ℝ → ℝ) (c : ℝ) : ℝ≥0∞ :=
  ∫⁻ ts : ℝ × ℝ, min (LLFPS2011NegLogE (f ts.1 - f ts.2)) (ENNReal.ofReal c) ∂LLFPS2005UnitSquare

end Defs

section Pointwise

theorem LLFPCond_aux_S3015_min_ofReal (a b : ℝ) :
    min (ENNReal.ofReal a) (ENNReal.ofReal b) = ENNReal.ofReal (min a b) :=
  (ENNReal.ofReal_mono.map_min (a := a) (b := b)).symm

/-- Pointwise splitting: for `0 < delta <= 1`, `log max(|x|, delta) = log^+|x| - min((-log|x|)^+, -log delta)`. -/
theorem LLFPCond_aux_S3015_log_max (x δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.log (max |x| δ) =
      max 0 (Real.log |x|) - (min (LLFPS2011NegLogE x) (ENNReal.ofReal (-Real.log δ))).toReal := by
  have hlδ : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have hb : 0 ≤ -Real.log δ := neg_nonneg.2 hlδ
  by_cases hx : x = 0
  · subst hx
    simp [LLFPS2011NegLogE, hδ.le, ENNReal.toReal_ofReal hb]
  · have hr : 0 < |x| := abs_pos.2 hx
    have hne : LLFPS2011NegLogE x = ENNReal.ofReal (-Real.log |x|) := by
      simp [LLFPS2011NegLogE, hx]
    rw [hne, LLFPCond_aux_S3015_min_ofReal, ENNReal.toReal_ofReal']
    rcases le_or_gt 1 |x| with h1 | h1
    · have hlr : 0 ≤ Real.log |x| := Real.log_nonneg h1
      rw [max_eq_left (hδ1.trans h1), max_eq_right hlr, max_eq_right]
      · ring
      · exact (min_le_left _ _).trans (by linarith)
    · rcases le_or_gt δ |x| with h2 | h2
      · have hlr : Real.log |x| ≤ 0 := Real.log_nonpos hr.le h1.le
        have hle : Real.log δ ≤ Real.log |x| := Real.log_le_log hδ h2
        rw [max_eq_left h2, max_eq_left hlr, min_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      · have hlt : Real.log |x| < Real.log δ := Real.log_lt_log hr h2
        rw [max_eq_right h2.le, max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left hb]
        ring

end Pointwise

section Integrals

variable {f : ℝ → ℝ}

theorem LLFPCond_aux_S3015_diff_aemeasurable (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    AEMeasurable (fun ts : ℝ × ℝ => f ts.1 - f ts.2) LLFPS2005UnitSquare :=
  (hf.aestronglyMeasurable.comp_fst.aemeasurable).sub (hf.aestronglyMeasurable.comp_snd.aemeasurable)

theorem LLFPCond_aux_S3015_min_aemeasurable (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) (c : ℝ) :
    AEMeasurable (fun ts : ℝ × ℝ => min (LLFPS2011NegLogE (f ts.1 - f ts.2)) (ENNReal.ofReal c))
      LLFPS2005UnitSquare :=
  (LLFPS2011_negLogE_measurable.comp_aemeasurable (LLFPCond_aux_S3015_diff_aemeasurable hf)).min
    aemeasurable_const

instance LLFPCond_aux_S3015_instProb : IsProbabilityMeasure LLFPS2005UnitSquare := by
  unfold LLFPS2005UnitSquare
  infer_instance

theorem LLFPS3015_negTrunc_le_ofReal (f : ℝ → ℝ) (c : ℝ) : LLFPS3015NegTrunc f c ≤ ENNReal.ofReal c := by
  calc LLFPS3015NegTrunc f c ≤ ∫⁻ _ : ℝ × ℝ, ENNReal.ofReal c ∂LLFPS2005UnitSquare :=
        lintegral_mono fun _ => min_le_right _ _
    _ = ENNReal.ofReal c := by simp

theorem LLFPS3015_negTrunc_lt_top (f : ℝ → ℝ) (c : ℝ) : LLFPS3015NegTrunc f c < ⊤ :=
  lt_of_le_of_lt (LLFPS3015_negTrunc_le_ofReal f c) ENNReal.ofReal_lt_top

theorem LLFPS3015_negTrunc_le_negLog (f : ℝ → ℝ) (c : ℝ) : LLFPS3015NegTrunc f c ≤ LLFPS2011NegLog f :=
  lintegral_mono fun _ => min_le_left _ _

theorem LLFPS3015_negTrunc_mono (f : ℝ → ℝ) : Monotone (LLFPS3015NegTrunc f) := fun _ _ h =>
  lintegral_mono fun _ => min_le_min_left _ (ENNReal.ofReal_le_ofReal h)

/-- `PosLog` as a real integral. -/
theorem LLFPCond_aux_S3015_posLog_toReal (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (LLFPS2011PosLog f).toReal = ∫ ts, max 0 (Real.log |f ts.1 - f ts.2|) ∂LLFPS2005UnitSquare := by
  have hpos := LLFPS2005_positive_log_pair_integrable hf
  rw [LLFPS2011PosLog]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := LLFPS2005UnitSquare)
    (f := fun ts : ℝ × ℝ => max 0 (Real.log |f ts.1 - f ts.2|))
    (Filter.Eventually.of_forall fun ts => le_max_left _ _) hpos.aestronglyMeasurable).symm

/-- **The truncated interaction integral** (`0 < delta <= 1`): `int int log max(|f(t)-f(s)|, delta) = P(f) - N_{-log delta}(f)`. -/
theorem LLFPS3015_integral_trunc (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ∫ ts, Real.log (max |f ts.1 - f ts.2| δ) ∂LLFPS2005UnitSquare =
      (LLFPS2011PosLog f).toReal - (LLFPS3015NegTrunc f (-Real.log δ)).toReal := by
  have hpos := LLFPS2005_positive_log_pair_integrable hf
  have hm := LLFPCond_aux_S3015_min_aemeasurable hf (-Real.log δ)
  have hlt : ∀ᵐ ts ∂LLFPS2005UnitSquare,
      min (LLFPS2011NegLogE (f ts.1 - f ts.2)) (ENNReal.ofReal (-Real.log δ)) < ⊤ :=
    Filter.Eventually.of_forall fun ts => lt_of_le_of_lt (min_le_right _ _) ENNReal.ofReal_lt_top
  have hint : Integrable (fun ts : ℝ × ℝ =>
      (min (LLFPS2011NegLogE (f ts.1 - f ts.2)) (ENNReal.ofReal (-Real.log δ))).toReal)
      LLFPS2005UnitSquare :=
    integrable_toReal_of_lintegral_ne_top hm (LLFPS3015_negTrunc_lt_top f _).ne
  calc ∫ ts, Real.log (max |f ts.1 - f ts.2| δ) ∂LLFPS2005UnitSquare
      = ∫ ts, (max 0 (Real.log |f ts.1 - f ts.2|) -
          (min (LLFPS2011NegLogE (f ts.1 - f ts.2)) (ENNReal.ofReal (-Real.log δ))).toReal)
          ∂LLFPS2005UnitSquare :=
        integral_congr_ae (Filter.Eventually.of_forall fun ts =>
          LLFPCond_aux_S3015_log_max _ δ hδ hδ1)
    _ = (∫ ts, max 0 (Real.log |f ts.1 - f ts.2|) ∂LLFPS2005UnitSquare) -
          ∫ ts, (min (LLFPS2011NegLogE (f ts.1 - f ts.2)) (ENNReal.ofReal (-Real.log δ))).toReal
            ∂LLFPS2005UnitSquare := integral_sub hpos hint
    _ = (LLFPS2011PosLog f).toReal - (LLFPS3015NegTrunc f (-Real.log δ)).toReal := by
        rw [← LLFPCond_aux_S3015_posLog_toReal hf, integral_toReal hm hlt]
        rfl

end Integrals

section Monotone

variable {f : ℝ → ℝ}

/-- `sup_{n} min(x, n) = x` in `[0, oo]`. -/
theorem LLFPCond_aux_S3015_iSup_min (x : ℝ≥0∞) : ⨆ n : ℕ, min x (ENNReal.ofReal (n : ℝ)) = x := by
  refine le_antisymm (iSup_le fun n => min_le_left _ _) ?_
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne_top
  refine lt_of_lt_of_le (lt_min hc ?_) (le_iSup (fun n : ℕ => min x (ENNReal.ofReal (n : ℝ))) n)
  rwa [ENNReal.ofReal_natCast]

/-- **Monotone convergence of the negative part**: `N_n(f) ↑ N(f)` (`N` the extended negative logarithmic part). -/
theorem LLFPS3015_iSup_negTrunc (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⨆ n : ℕ, LLFPS3015NegTrunc f (n : ℝ) = LLFPS2011NegLog f := by
  have key := lintegral_iSup' (μ := LLFPS2005UnitSquare)
    (f := fun (n : ℕ) (ts : ℝ × ℝ) =>
      min (LLFPS2011NegLogE (f ts.1 - f ts.2)) (ENNReal.ofReal (n : ℝ)))
    (fun n => LLFPCond_aux_S3015_min_aemeasurable hf n)
    (Filter.Eventually.of_forall fun ts n m hnm =>
      min_le_min_left _ (ENNReal.ofReal_le_ofReal (by exact_mod_cast hnm)))
  simp only [LLFPCond_aux_S3015_iSup_min] at key
  exact key.symm

/-- The supremum of the truncated negative parts over all real cutoffs is the extended negative part. -/
theorem LLFPS3015_iSup_negTrunc_real (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⨆ c : ℝ, LLFPS3015NegTrunc f c = LLFPS2011NegLog f :=
  le_antisymm (iSup_le fun c => LLFPS3015_negTrunc_le_negLog f c)
    (by
      rw [← LLFPS3015_iSup_negTrunc hf]
      exact iSup_le fun n => le_iSup (fun c : ℝ => LLFPS3015NegTrunc f c) (n : ℝ))

theorem LLFPS3015_tendsto_negTrunc (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Tendsto (LLFPS3015NegTrunc f) atTop (𝓝 (LLFPS2011NegLog f)) := by
  have := tendsto_atTop_iSup (LLFPS3015_negTrunc_mono f)
  rwa [LLFPS3015_iSup_negTrunc_real hf] at this

end Monotone

section Main

variable {L : ℝ} {E : ℤ → ℝ} {f : ℝ → ℝ}

/-- Quadratic part as a real integral. -/
theorem LLFPCond_aux_S3015_quad_toReal (hL : 0 ≤ L) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hp : MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (LLFPS2011Quad L E f).toReal = (L / 2) * ∫ t in Ioo (0 : ℝ) 1, (f t - LLFPS2011P L E t) ^ 2 := by
  have hsq : Integrable (fun t => (f t - LLFPS2011P L E t) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_two_iff_integrable_sq (hf.sub hp).aestronglyMeasurable).1 (hf.sub hp)
  rw [LLFPS2011Quad, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => sq_nonneg _)
      hsq.aestronglyMeasurable]

/-- The real part `A = Q.toReal - M * P.toReal` of the functional. -/
def LLFPS3015A (L : ℝ) (E : ℤ → ℝ) (f : ℝ → ℝ) : ℝ :=
  (LLFPS2011Quad L E f).toReal - (∑' m : ℤ, E m) * (LLFPS2011PosLog f).toReal

/-- **Truncated functional = real part + M times the truncated negative part.** -/
theorem LLFPS3015_truncated_eq (hL : 0 ≤ L) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hp : MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1))) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    LLFPS3015Truncated L E f δ =
      LLFPS3015A L E f + (∑' m : ℤ, E m) * (LLFPS3015NegTrunc f (-Real.log δ)).toReal := by
  unfold LLFPS3015Truncated LLFPS3015A
  rw [LLFPS3015_integral_trunc hf hδ hδ1, ← LLFPCond_aux_S3015_quad_toReal hL hf hp]
  ring

/-- The truncated functional, in `EReal`, as `A + M * N_{-log delta}` with the second summand in `[0, oo)`. -/
theorem LLFPS3015_truncated_coe (hL : 0 ≤ L) (hM : 0 ≤ ∑' m : ℤ, E m)
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hp : MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1))) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((LLFPS3015Truncated L E f δ : ℝ) : EReal) =
      (LLFPS3015A L E f : EReal) +
        ((ENNReal.ofReal (∑' m : ℤ, E m) * LLFPS3015NegTrunc f (-Real.log δ) : ℝ≥0∞) : EReal) := by
  have hN := (LLFPS3015_negTrunc_lt_top f (-Real.log δ)).ne
  rw [LLFPS3015_truncated_eq hL hf hp hδ hδ1, EReal.coe_add,
    ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hM]

/-- The functional is the real part plus `M` times the extended negative part (definition unfolded). -/
theorem LLFPS3015_functional_eq :
    LLFPS2011Functional L E f =
      (LLFPS3015A L E f : EReal) + ((ENNReal.ofReal (∑' m : ℤ, E m) * LLFPS2011NegLog f : ℝ≥0∞) : EReal) :=
  rfl

/-- **Core theorem (contract-free).**  For `f, p in L^2(0,1)`, `L >= 0`, `M = sum E >= 0`:
(1) `T_delta(f)` increases as `delta` decreases on `(0,1]`; (2) `T_delta(f) -> F_{M,p}(f)` in `EReal` as `delta -> 0+`;
(3) `F_{M,p}(f) = sup_{0 < delta <= 1} T_delta(f)` (the value `+oo` allowed). -/
theorem LLFPS3015_core (hL : 0 ≤ L) (hM : 0 ≤ ∑' m : ℤ, E m)
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hp : MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (∀ δ δ' : ℝ, 0 < δ' → δ' ≤ δ → δ ≤ 1 →
        LLFPS3015Truncated L E f δ ≤ LLFPS3015Truncated L E f δ') ∧
    Tendsto (fun δ : ℝ => ((LLFPS3015Truncated L E f δ : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (LLFPS2011Functional L E f)) ∧
    LLFPS2011Functional L E f =
      ⨆ (δ : ℝ) (_ : 0 < δ ∧ δ ≤ 1), ((LLFPS3015Truncated L E f δ : ℝ) : EReal) := by
  have hneg : ∀ δ δ' : ℝ, 0 < δ' → δ' ≤ δ →
      LLFPS3015NegTrunc f (-Real.log δ) ≤ LLFPS3015NegTrunc f (-Real.log δ') := fun δ δ' h0 h =>
    LLFPS3015_negTrunc_mono f (neg_le_neg (Real.log_le_log h0 h))
  have h1 : ∀ δ δ' : ℝ, 0 < δ' → δ' ≤ δ → δ ≤ 1 →
      LLFPS3015Truncated L E f δ ≤ LLFPS3015Truncated L E f δ' := by
    intro δ δ' h0 h h1
    rw [LLFPS3015_truncated_eq hL hf hp (h0.trans_le h) h1, LLFPS3015_truncated_eq hL hf hp h0 (h.trans h1)]
    have := ENNReal.toReal_mono (LLFPS3015_negTrunc_lt_top f (-Real.log δ')).ne (hneg δ δ' h0 h)
    nlinarith
  -- tendsto
  have hT : Tendsto (fun δ : ℝ => -Real.log δ) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hN : Tendsto (fun δ : ℝ => LLFPS3015NegTrunc f (-Real.log δ)) (𝓝[>] 0) (𝓝 (LLFPS2011NegLog f)) :=
    (LLFPS3015_tendsto_negTrunc hf).comp hT
  have hM' : Tendsto (fun δ : ℝ => ((ENNReal.ofReal (∑' m : ℤ, E m) * LLFPS3015NegTrunc f (-Real.log δ) :
      ℝ≥0∞) : EReal)) (𝓝[>] 0)
      (𝓝 ((ENNReal.ofReal (∑' m : ℤ, E m) * LLFPS2011NegLog f : ℝ≥0∞) : EReal)) :=
    (continuous_coe_ennreal_ereal.tendsto _).comp
      (ENNReal.Tendsto.const_mul hN (Or.inr ENNReal.ofReal_ne_top))
  have hG : Tendsto (fun δ : ℝ => (LLFPS3015A L E f : EReal) +
      ((ENNReal.ofReal (∑' m : ℤ, E m) * LLFPS3015NegTrunc f (-Real.log δ) : ℝ≥0∞) : EReal))
      (𝓝[>] 0) (𝓝 (LLFPS2011Functional L E f)) := by
    have hc := (EReal.continuousAt_add (p := ((LLFPS3015A L E f : EReal),
      ((ENNReal.ofReal (∑' m : ℤ, E m) * LLFPS2011NegLog f : ℝ≥0∞) : EReal)))
      (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))).tendsto
    exact hc.comp (tendsto_const_nhds.prodMk_nhds hM')
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ using ⟨hδ.1, hδ.2.le⟩
  have h2 : Tendsto (fun δ : ℝ => ((LLFPS3015Truncated L E f δ : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (LLFPS2011Functional L E f)) := by
    refine hG.congr' ?_
    filter_upwards [hev] with δ hδ
    exact (LLFPS3015_truncated_coe hL hM hf hp hδ.1 hδ.2).symm
  refine ⟨h1, h2, le_antisymm ?_ (iSup₂_le fun δ hδ => ?_)⟩
  · refine le_of_tendsto h2 ?_
    filter_upwards [hev] with δ hδ
    exact le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ ∧ δ ≤ 1) => ((LLFPS3015Truncated L E f δ : ℝ) : EReal)) δ hδ
  · rw [LLFPS3015_truncated_coe hL hM hf hp hδ.1 hδ.2, LLFPS3015_functional_eq]
    exact add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (mul_le_mul' le_rfl (LLFPS3015_negTrunc_le_negLog f _)))

end Main

section Headline

/-- **`LLFP-S3-015` (headline).**  `L > 0`, `E_m >= 0` with finite polynomial action moments (`hMom`), `M = sum E_m > 0`,
`p = LLFPS2011P L E` the step function of the labels, and any `f in L^2(0,1)` (in particular any nondecreasing one):
the truncated functionals `(L/2) ||f-p||_2^2 - M int int log max(|f(t)-f(s)|, delta)` increase to `F_{M,p}(f)` as
`delta ↓ 0` (`delta <= 1`), the value `+oo` allowed; here `F_{M,p}(f)` is `LLFPS2011Functional`.
No Birkhoff / unit-period contract is used. -/
theorem LLFPS3015_limitFunctional_eq_sup_truncated (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (hM : 0 < ∑' m : ℤ, E m) (f : ℝ → ℝ) (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    (∀ δ δ' : ℝ, 0 < δ' → δ' ≤ δ → δ ≤ 1 →
        LLFPS3015Truncated L E f δ ≤ LLFPS3015Truncated L E f δ') ∧
    Tendsto (fun δ : ℝ => ((LLFPS3015Truncated L E f δ : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (LLFPS2011Functional L E f)) ∧
    LLFPS2011Functional L E f =
      ⨆ (δ : ℝ) (_ : 0 < δ ∧ δ ≤ 1), ((LLFPS3015Truncated L E f δ : ℝ) : EReal) :=
  LLFPS3015_core hL.le hM.le hf
    (LLFPS2011_P_memLp L hE (by simpa using hMom 0 le_rfl) hM (LLFPS2011_xi_sq_summable hE hMom))

end Headline

end LiebLiniger.FixedPeriod.Conditional
