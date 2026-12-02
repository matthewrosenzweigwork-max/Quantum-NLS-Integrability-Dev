/-
`LLFP-S3-021` (support-only, not rooted, no ledger credit), CONTRACT-FREE core: "the diagonal-cell logarithmic contribution vanishes".
Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`, `sp:lem:recovery` (l.565-573):
`D_eps = bigcup_a (C_a^eps x C_a^eps)` (`C_a^eps = ((a-1)/N_eps, a/N_eps)`), `D_eps ⊂ {|t-s| <= 1/N_eps}`, and for the
absolutely integrable logarithmic interaction of the classical quantile `q`, `iint_{D_eps} log|q(t)-q(s)| -> 0` as `eps -> 0+`
"by dominated convergence" (the sets `D_eps` are not nested).

This file: for ANY `g` integrable on the unit square `(0,1)^2` (`LLFPS2005UnitSquare`), `int_{D_N} g -> 0` as `N -> infty`
(dominated convergence for the indicators of `D_N`; the diagonal `t = s` is null), and, composed with `N_eps -> infty`
(`LLFPS3018_NEps_tendsto_atTop`, the content of `LLFP-S3-002`), `int_{D_{N_eps}} g -> 0` as `eps -> 0+`.  No contract field.
Names `LLFPS3021_*`, aux `LLFPCond_aux_S3021_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3018Core
import LiebLiniger.FixedPeriod.Conditional.S2005Log

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod.CellAveragingCandidate
open scoped Topology ENNReal

/-- `D_N = bigcup_{a=1}^N (C_a x C_a)` for the open cells `C_a = ((a-1)/N, a/N)` (cell `i = a-1 : Fin N`). -/
def LLFPS3021DiagonalCells (N : ℕ) : Set (ℝ × ℝ) := ⋃ i : Fin N, openCell N i ×ˢ openCell N i

theorem LLFPCond_aux_S3021_measurable (N : ℕ) : MeasurableSet (LLFPS3021DiagonalCells N) :=
  MeasurableSet.iUnion fun i => by
    simp only [openCell]
    exact measurableSet_Ioo.prod measurableSet_Ioo

/-- `D_N ⊂ {|t - s| < 1/N}` (hence `⊂ {|t - s| <= 1/N}`, the record's inclusion). -/
theorem LLFPS3021_diagonalCells_subset_band {N : ℕ} {ts : ℝ × ℝ} (h : ts ∈ LLFPS3021DiagonalCells N) :
    |ts.1 - ts.2| < 1 / (N : ℝ) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ : (ts.1 ∈ openCell N i) ∧ (ts.2 ∈ openCell N i) := hi
  have e : (((i : ℕ) : ℝ) + 1) / (N : ℝ) = ((i : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by ring
  rw [e] at h2 h4
  rw [abs_lt]
  constructor <;> linarith

theorem LLFPCond_aux_S3021_subset_unit (N : ℕ) :
    LLFPS3021DiagonalCells N ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro ts h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ : (ts.1 ∈ openCell N i) ∧ (ts.2 ∈ openCell N i) := hi
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN.le
  have hle : (((i : ℕ) : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN]
    exact_mod_cast Nat.succ_le_of_lt i.2
  exact ⟨⟨h0.trans_lt h1, h2.trans_le hle⟩, ⟨h0.trans_lt h3, h4.trans_le hle⟩⟩

/-- The unit-square measure of the S2-005 layer is Lebesgue measure on `ℝ × ℝ` restricted to `(0,1) x (0,1)`. -/
theorem LLFPCond_aux_S3021_unit_eq :
    (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = LLFPS2005UnitSquare := by
  unfold LLFPS2005UnitSquare
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- The diagonal `{t = s}` is Lebesgue-null in the plane. -/
theorem LLFPCond_aux_S3021_diag_ae : ∀ᵐ ts : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), ts.1 ≠ ts.2 := by
  have hm : MeasurableSet {ts : ℝ × ℝ | ts.1 = ts.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have h0 : (volume : Measure (ℝ × ℝ)) {ts : ℝ × ℝ | ts.1 = ts.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {ts : ℝ × ℝ | ts.1 = ts.2} = {x} := by
      ext y; simp [eq_comm]
    simp [this]
  rw [ae_iff]
  simpa [ne_eq, not_not] using h0

/-- **Core (dominated convergence).**  For every `g` integrable on the unit square, `int_{D_N} g -> 0` as `N -> infty`.
The sets `D_N` are not nested; the indicators `1_{D_N}` tend to `0` off the null diagonal. -/
theorem LLFPS3021_tendsto_atTop {g : ℝ × ℝ → ℝ} (hg : Integrable g LLFPS2005UnitSquare) :
    Tendsto (fun N : ℕ => ∫ ts in LLFPS3021DiagonalCells N, g ts) atTop (𝓝 0) := by
  have hset : ∀ N : ℕ, ∫ ts in LLFPS3021DiagonalCells N, g ts =
      ∫ ts, (LLFPS3021DiagonalCells N).indicator g ts ∂LLFPS2005UnitSquare := by
    intro N
    rw [← LLFPCond_aux_S3021_unit_eq, integral_indicator (LLFPCond_aux_S3021_measurable N),
      Measure.restrict_restrict (LLFPCond_aux_S3021_measurable N),
      inter_eq_left.mpr (LLFPCond_aux_S3021_subset_unit N)]
  simp_rw [hset]
  have hmain := tendsto_integral_of_dominated_convergence (μ := LLFPS2005UnitSquare)
    (F := fun (N : ℕ) ts => (LLFPS3021DiagonalCells N).indicator g ts) (f := fun _ => (0 : ℝ))
    (bound := fun ts => ‖g ts‖)
    (fun N => hg.aestronglyMeasurable.indicator (LLFPCond_aux_S3021_measurable N))
    hg.norm
    (fun N => Filter.Eventually.of_forall fun ts => norm_indicator_le_norm_self _ _)
    (by
      have hne : ∀ᵐ ts : ℝ × ℝ ∂LLFPS2005UnitSquare, ts.1 ≠ ts.2 := by
        rw [← LLFPCond_aux_S3021_unit_eq]
        exact ae_restrict_of_ae LLFPCond_aux_S3021_diag_ae
      filter_upwards [hne] with ts hts
      have hd : 0 < |ts.1 - ts.2| := abs_pos.mpr (sub_ne_zero.mpr hts)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (⌈1 / |ts.1 - ts.2|⌉₊)] with N hN
      have hN' : 1 / |ts.1 - ts.2| < (N : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hN)
      have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN'
      have hnot : ts ∉ LLFPS3021DiagonalCells N := fun h => by
        have hb := LLFPS3021_diagonalCells_subset_band h
        rw [lt_div_iff₀ hNpos] at hb
        rw [div_lt_iff₀ hd] at hN'
        linarith
      exact (Set.indicator_of_notMem hnot g).symm)
  simpa using hmain

/-- **`LLFP-S3-021`, generic form.**  If `E >= 0` is summable with `M = sum E > 0` and `g` is integrable on the unit square, then
`int_{D_{N_eps}} g -> 0` as `eps -> 0+` (`N_eps = sum_m floor(E_m/eps)`). -/
theorem LLFPS3021_diagonal_tendsto_zero {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hM : 0 < ∑' m : ℤ, E m) {g : ℝ × ℝ → ℝ} (hg : Integrable g LLFPS2005UnitSquare) :
    Tendsto (fun ε : ℝ => ∫ ts in LLFPS3021DiagonalCells (LLFPS3018NEps E ε), g ts) (𝓝[>] 0) (𝓝 0) :=
  (LLFPS3021_tendsto_atTop hg).comp (LLFPS3018_NEps_tendsto_atTop hE hs hM)

end LiebLiniger.FixedPeriod.Conditional
