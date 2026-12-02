/-
CONDITIONAL `LLFP-S2-005` (support-only, not rooted, no ledger credit), contract-free layer:
"Integrate the positive logarithmic tail".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.420-450 (`sp:prop:minimizer`):
for every real `f in L^2(0,1)`, `(t,s) |-> log^+ |f(t) - f(s)|` is integrable on `(0,1)^2`; in particular the positive
logarithmic part for `rho ⊗ rho` is integrable (finite second moment), and (with S2-004) the classical quantile `q`
has an absolutely integrable logarithmic interaction.

Pure measure theory (imports `Mathlib` only, no contract): `log^+ r <= r^2` and `|x-y|^2 <= 2 x^2 + 2 y^2`.
The generic lemma is independent of finiteness of the negative part (hazard of the record).
Names `LLFPS2005_*`, aux `LLFPCond_aux_S2005_*`.
-/
import Mathlib

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set

/-- `log^+ r <= r^2` for `r >= 0` (written for `r = |x - y|`). -/
theorem LLFPCond_aux_S2005_logPlus_le_sq (r : ℝ) (hr : 0 ≤ r) : max 0 (Real.log r) ≤ r ^ 2 := by
  rcases hr.eq_or_lt with h | h
  · subst h; simp
  · refine max_le (sq_nonneg r) ?_
    have := Real.log_le_sub_one_of_pos h
    nlinarith [sq_nonneg (r - 1 / 2)]

/-- Pointwise: `log^+ |a - b| <= 2 a^2 + 2 b^2`. -/
theorem LLFPCond_aux_S2005_pointwise (a b : ℝ) :
    max 0 (Real.log |a - b|) ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  refine (LLFPCond_aux_S2005_logPlus_le_sq _ (abs_nonneg _)).trans ?_
  rw [sq_abs]
  nlinarith [sq_nonneg (a + b)]

/-- **Generic positive-tail lemma.**  For ANY finite measure `ν` and `g in L^2(ν)` (real), the positive logarithmic part
`(x,y) |-> max 0 (log |g x - g y|)` is `ν ⊗ ν`-integrable.  No hypothesis on the negative part. -/
theorem LLFPS2005_positive_log_pair {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {g : α → ℝ} (hg : MemLp g 2 ν) :
    Integrable (fun z : α × α => max 0 (Real.log |g z.1 - g z.2|)) (ν.prod ν) := by
  have hsq : Integrable (fun x => g x ^ 2) ν := hg.integrable_sq
  have hb : Integrable (fun z : α × α => 2 * g z.1 ^ 2 + 2 * g z.2 ^ 2) (ν.prod ν) :=
    ((hsq.comp_fst ν).const_mul 2).add ((hsq.comp_snd ν).const_mul 2)
  have h1 : AEMeasurable (fun z : α × α => g z.1 - g z.2) (ν.prod ν) :=
    (hg.aestronglyMeasurable.comp_fst.aemeasurable).sub (hg.aestronglyMeasurable.comp_snd.aemeasurable)
  have hm : AEMeasurable (fun z : α × α => max 0 (Real.log |g z.1 - g z.2|)) (ν.prod ν) :=
    aemeasurable_const.max
      (Real.measurable_log.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable h1))
  refine hb.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (le_max_left _ _)]
  exact LLFPCond_aux_S2005_pointwise _ _

/-- The unit square `(0,1)^2` with Lebesgue probability on each factor. -/
def LLFPS2005UnitSquare : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))

instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- **Source statement, first sentence** (`sp:prop:minimizer`, l.~420): for any real `f in L^2(0,1)`,
`(t,s) |-> log^+ |f(t) - f(s)|` is integrable on the unit square.  Contract-free. -/
theorem LLFPS2005_positive_log_pair_integrable {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Integrable (fun ts : ℝ × ℝ => max 0 (Real.log |f ts.1 - f ts.2|)) LLFPS2005UnitSquare :=
  LLFPS2005_positive_log_pair hf

end LiebLiniger.FixedPeriod.Conditional
