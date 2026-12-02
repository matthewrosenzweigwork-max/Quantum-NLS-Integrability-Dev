/-
`LLFP-S3-018` (support-only, not rooted, no ledger credit), CONTRACT-FREE core: "cell averages converge strongly in `L^2`".
Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`, `sp:lem:recovery` (l.553-554).

Statement.  For `N >= 1` the averaging operator is `A_N f = N * int_{C_a} f` on `C_a = ((a-1)/N, a/N)`
(`CellAveragingCandidate.openCellAverage`, literal open cells, actual integrals).
(1) For every `f in L^2(0,1)`: `||A_N f - f||_2 -> 0` as `N -> infty` (`LLFPS3018_cellAverage_tendsto_L2`).
(2) `n_m^eps = floor(E_m / eps)`, `N_eps = sum_m n_m^eps`; if `E >= 0` is summable with `M = sum E > 0` then `N_eps -> infty`
as `eps -> 0+` (`LLFPS3018_NEps_tendsto_atTop`, the content of `LLFP-S3-002`), and for every `q in L^2(0,1)`:
`||A_{N_eps} q - q||_2 -> 0` as `eps -> 0+` (`LLFPS3018_recovery_of_memLp`).
No contract field, no hypothesis beyond the statement.  The `L^2` contraction (`LLFP-S3-017`) and the density/uniform-continuity
argument are the already compiled `CellAveragingCandidate` lemmas (`cellAverage_L2_contraction`,
`cellAverage_continuous_tendsto_L2`, `cellAverage_tendsto_L2`); this file only restates them for the source open cells and adds `N_eps`.
Names `LLFPS3018_*`.
-/
import LiebLiniger.FixedPeriod.CellAveraging

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open LiebLiniger.FixedPeriod.CellAveragingCandidate
open scoped Topology ENNReal

/-- The source quantile interval `(0,1)` with Lebesgue measure. -/
abbrev LLFPS3018Unit : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- `N_eps = sum_m floor(E_m / eps)` (natural-number valued; the sum has finite support when `E` is summable, `eps > 0`). -/
def LLFPS3018NEps (E : ℤ → ℝ) (ε : ℝ) : ℕ := ∑' m : ℤ, ⌊E m / ε⌋₊

/-- **`LLFP-S3-018` (first sentence).**  Cell averages converge strongly in `L^2`: for every `f in L^2(0,1)`,
`A_N f -> f` in `L^2(0,1)` as `N -> infty` (`A_N f` is itself in `L^2`, so this is strong convergence in `L^2`). -/
theorem LLFPS3018_cellAverage_tendsto_L2 {f : ℝ → ℝ} (hf : MemLp f 2 LLFPS3018Unit) :
    (∀ N : ℕ, MemLp (openCellAverage N f) 2 LLFPS3018Unit) ∧
    Tendsto (fun N : ℕ => lpNorm (openCellAverage N f - f) 2 LLFPS3018Unit) atTop (𝓝 0) :=
  ⟨fun N => openCellAverage_memLp N f, source_cellAverage_tendsto_L2 hf⟩

/-- Along any sequence/filter of cell counts tending to infinity. -/
theorem LLFPS3018_cellAverage_tendsto_L2_comp {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {f : ℝ → ℝ} (hf : MemLp f 2 LLFPS3018Unit) :
    Tendsto (fun i => lpNorm (openCellAverage (N i) f - f) 2 LLFPS3018Unit) l (𝓝 0) :=
  source_cellAverage_tendsto_L2_comp hN hf

/-- `n_m^eps = floor(E_m/eps)` has finite support for `eps > 0` (only the finitely many `m` with `E_m >= eps` contribute). -/
theorem LLFPS3018_floor_summable {E : ℤ → ℝ} (hs : Summable E) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun m : ℤ => ⌊E m / ε⌋₊) := by
  apply summable_of_hasFiniteSupport
  have hev : ∀ᶠ m in Filter.cofinite, E m < ε := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)
  have hfin : {m : ℤ | ¬ E m < ε}.Finite := hev
  refine hfin.subset ?_
  intro m hm
  simp only [Function.mem_support] at hm
  by_contra hlt
  apply hm
  have : E m / ε < 1 := (div_lt_one hε).mpr (not_not.mp hlt)
  exact Nat.floor_eq_zero.mpr this

/-- **`LLFP-S3-002` content.**  If `E >= 0` is summable with `M = sum E > 0` then `N_eps -> infty` as `eps -> 0+`. -/
theorem LLFPS3018_NEps_tendsto_atTop {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hM : 0 < ∑' m : ℤ, E m) :
    Tendsto (LLFPS3018NEps E) (𝓝[>] 0) atTop := by
  obtain ⟨m0, hm0⟩ : ∃ m0, 0 < E m0 := by
    by_contra h
    push Not at h
    have : E = 0 := funext fun m => le_antisymm (h m) (hE m)
    subst this
    simp at hM
  have h1 : Tendsto (fun ε : ℝ => E m0 * ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hm0
  have h2 : Tendsto (fun ε : ℝ => ⌊E m0 / ε⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (h1.congr fun ε => (div_eq_mul_inv (E m0) ε).symm)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (LLFPS3018_floor_summable hs hε).le_tsum m0 (fun j _ => Nat.zero_le _)

/-- **`LLFP-S3-018` ("in particular").**  For every `q in L^2(0,1)` (the S2 quantile), `E >= 0` summable with `M > 0`:
`bar q_eps = A_{N_eps} q -> q` in `L^2(0,1)` as `eps -> 0+`. -/
theorem LLFPS3018_recovery_of_memLp {E : ℤ → ℝ} (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hM : 0 < ∑' m : ℤ, E m) {q : ℝ → ℝ} (hq : MemLp q 2 LLFPS3018Unit) :
    Tendsto (fun ε : ℝ => lpNorm (openCellAverage (LLFPS3018NEps E ε) q - q) 2 LLFPS3018Unit)
      (𝓝[>] 0) (𝓝 0) :=
  LLFPS3018_cellAverage_tendsto_L2_comp (LLFPS3018_NEps_tendsto_atTop hE hs hM) hq

end LiebLiniger.FixedPeriod.Conditional
