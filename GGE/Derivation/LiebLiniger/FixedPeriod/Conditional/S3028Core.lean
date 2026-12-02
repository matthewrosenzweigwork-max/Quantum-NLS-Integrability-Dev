/-
Contract-free core of CONDITIONAL `LLFP-S3-028` (support-only, no ledger credit): passing bounded continuous tests through moving intervals.

Abstract statement.  Let `μ` be the unit measure (`volume` on `(0,1]`), `g_e, q : ℝ → ℝ` with `g_e, q ∈ L²(μ)` and `‖g_e - q‖_{L²(μ)} → 0` as `e ↓ 0`,
let `a(e), b(e) → a₀, b₀` with `Ioo (a e) (b e) ⊆ Ioc 0 1` eventually (and `Ioo a₀ b₀ ⊆ Ioc 0 1`).  Then for every bounded continuous `F : ℝ →ᵇ ℂ`
  `∫_{Ioo (a e) (b e)} F (g_e t) dt → ∫_{Ioo a₀ b₀} F (q t) dt`.

Proof (record skeleton, l.625-650 of the frozen source): `L²` convergence is convergence in measure; every sequence has an a.e. convergent subsequence
(`TendstoInMeasure.exists_seq_tendsto_ae`); `F` continuous sends it to a.e. convergence of `F ∘ g_e`; the indicators of the moving intervals converge off the two
endpoints `a₀, b₀`; dominated convergence with the constant bound `‖F‖∞` on the probability measure `μ` gives the limit along the subsequence; the full filter
`𝓝[>] 0` is countably generated, so `Filter.tendsto_of_subseq_tendsto` finishes.  (The record's `L¹`-plus-symmetric-difference bound is replaced by this equivalent
subsequence/dominated-convergence packaging; both only use convergence in measure, boundedness of `F` and endpoint convergence — no uniform continuity.)
-/
import LiebLiniger.FixedPeriod.CellAveraging
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod.CellAveragingCandidate
open scoped Topology ENNReal

/-- A set integral over a measurable subset of `(0,1]` is the integral of the indicator against `unitMeasure`. -/
theorem LLFPCond_aux_S3028_setIntegral_unit {A : Set ℝ} (hA : MeasurableSet A) (hAs : A ⊆ Ioc (0 : ℝ) 1)
    (f : ℝ → ℂ) : ∫ t in A, f t = ∫ t, A.indicator f t ∂unitMeasure := by
  rw [integral_indicator hA, unitMeasure, Measure.restrict_restrict hA, inter_eq_left.2 hAs]

/-- **Contract-free core.**  See the module header. -/
theorem LLFPCond_aux_S3028_core (g : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (a b : ℝ → ℝ) (a₀ b₀ : ℝ)
    (hg : ∀ e, MemLp (g e) 2 unitMeasure) (hq : MemLp q 2 unitMeasure)
    (hL2 : Tendsto (fun e => lpNorm (g e - q) 2 unitMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 a₀)) (hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 b₀))
    (hsub : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), Ioo (a e) (b e) ⊆ Ioc (0 : ℝ) 1)
    (hsub₀ : Ioo a₀ b₀ ⊆ Ioc (0 : ℝ) 1) (F : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun e => ∫ t in Ioo (a e) (b e), F (g e t)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Ioo a₀ b₀, F (q t))) := by
  -- replace the set integrals by indicator integrals against `unitMeasure`
  have hlim : ∫ t in Ioo a₀ b₀, F (q t) = ∫ t, (Ioo a₀ b₀).indicator (fun t => F (q t)) t ∂unitMeasure :=
    LLFPCond_aux_S3028_setIntegral_unit measurableSet_Ioo hsub₀ _
  rw [hlim]
  refine Tendsto.congr' (f₁ := fun e => ∫ t, (Ioo (a e) (b e)).indicator (fun t => F (g e t)) t ∂unitMeasure) ?_ ?_
  · filter_upwards [hsub] with e he
    exact (LLFPCond_aux_S3028_setIntegral_unit measurableSet_Ioo he _).symm
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  -- L² convergence along the sequence, then convergence in measure, then an a.e. convergent subsequence
  have hL2ns : Tendsto (fun n => lpNorm (g (ns n) - q) 2 unitMeasure) atTop (𝓝 0) := hL2.comp hns
  have hfin : ∀ n, eLpNorm (g (ns n) - q) 2 unitMeasure ≠ ∞ := fun n => ((hg (ns n)).sub hq).eLpNorm_ne_top
  have hE : Tendsto (fun n => eLpNorm (g (ns n) - q) 2 unitMeasure) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).1
      (by simpa only [toReal_eLpNorm, ENNReal.toReal_zero] using hL2ns)
    exact this
  have hmeas : TendstoInMeasure unitMeasure (fun n => g (ns n)) atTop q :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hE
  obtain ⟨φ, hφ, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨φ, ?_⟩
  have hnsφ : Tendsto (fun n => ns (φ n)) atTop (𝓝[>] (0 : ℝ)) := hns.comp hφ.tendsto_atTop
  have haφ : Tendsto (fun n => a (ns (φ n))) atTop (𝓝 a₀) := ha.comp hnsφ
  have hbφ : Tendsto (fun n => b (ns (φ n))) atTop (𝓝 b₀) := hb.comp hnsφ
  -- dominated convergence on the probability measure `unitMeasure`
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (F.continuous.comp_aestronglyMeasurable (hg (ns (φ n))).aestronglyMeasurable).indicator measurableSet_Ioo
  · intro n
    refine Eventually.of_forall fun t => ?_
    by_cases ht : t ∈ Ioo (a (ns (φ n))) (b (ns (φ n)))
    · simp only [indicator_of_mem ht]
      exact F.norm_coe_le_norm _
    · simp only [indicator_of_notMem ht, norm_zero]
      exact norm_nonneg _
  · have hnull : ∀ᵐ t ∂unitMeasure, t ∉ ({a₀, b₀} : Set ℝ) := by
      refine ae_restrict_of_ae ?_
      have h0 : volume ({a₀, b₀} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
      exact measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [hae, hnull] with t ht htn
    have htn' : t ≠ a₀ ∧ t ≠ b₀ := by simpa [not_or] using htn
    have hFt : Tendsto (fun n => F (g (ns (φ n)) t)) atTop (𝓝 (F (q t))) :=
      (F.continuous.tendsto _).comp ht
    by_cases hin : t ∈ Ioo a₀ b₀
    · rw [indicator_of_mem hin]
      refine hFt.congr' ?_
      filter_upwards [haφ.eventually (gt_mem_nhds hin.1), hbφ.eventually (lt_mem_nhds hin.2)] with n h1 h2
      rw [indicator_of_mem (show t ∈ Ioo (a (ns (φ n))) (b (ns (φ n))) from ⟨h1, h2⟩)]
    · rw [indicator_of_notMem hin]
      have hout : t < a₀ ∨ b₀ < t := by
        rcases lt_or_ge t a₀ with h | h
        · exact Or.inl h
        rcases lt_or_ge b₀ t with h' | h'
        · exact Or.inr h'
        exact absurd ⟨lt_of_le_of_ne h (Ne.symm htn'.1), lt_of_le_of_ne h' htn'.2⟩ hin
      refine tendsto_const_nhds.congr' ?_
      rcases hout with h | h
      · filter_upwards [haφ.eventually (lt_mem_nhds h)] with n h1
        rw [indicator_of_notMem fun hh => absurd hh.1 (not_lt.2 h1.le)]
      · filter_upwards [hbφ.eventually (gt_mem_nhds h)] with n h1
        rw [indicator_of_notMem fun hh => absurd hh.2 (not_lt.2 h1.le)]

end LiebLiniger.FixedPeriod.Conditional
