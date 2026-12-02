/-
CONDITIONAL `LLFP-S3-025` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Upgrade uniqueness of subsequential limits to the full L2 limit".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.589-620 (`sp:thm:rootlimit`, proof l.604-615):

  the full family `q_ε` converges strongly in `L²(0,1)` to `q` as `ε ↓ 0`.

Proof (record skeleton): if not, pick `η > 0`, `ε_n ↓ 0` with `‖q_{ε_n} - q‖₂ ≥ η`; compactness (S3-011) gives a subsequence with
`q_{ε_{n_k}} → f` strongly in `L²`, S3-024 identifies `f = q` a.e., contradicting `‖q_{ε_{n_k}} - q‖₂ ≥ η`.  Formally this is
`Filter.tendsto_of_subseq_tendsto` for the countably generated filter `𝓝[>] 0` (every sequence `ε_n → 0+` has a subsequence along which
`‖q_ε - q‖₂ → 0`).

The family `q_ε` is only defined for `ε` in the actually realized tail `GoodEpsilon` (`ε > 0`, `M_ε ≥ M/2`, i.e. `N_ε > 0`); `rootQuantileAt`
extends it by `0` outside the tail, which is irrelevant for the limit `ε ↓ 0` (the tail is a neighbourhood of `0+`, `eventually_goodEpsilon`).
-/
import LiebLiniger.FixedPeriod.Conditional.S3024Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal

/-- The Bethe-root quantile `q_ε` as a function of every real `ε`: the accepted `D.rootQuantile` when `ε` lies in the realized tail
(`ε > 0`, `M/2 ≤ M_ε`, i.e. `ε : D.GoodEpsilon`), and `0` otherwise (irrelevant as `ε ↓ 0`, the tail is a neighbourhood of `0+`). -/
def rootQuantileAt (D : Actions) (hM : 0 < D.mass) (e : ℝ) : ℝ → ℝ :=
  if h : 0 < e ∧ D.mass / 2 ≤ D.quantumMass e then D.rootQuantile hM ⟨e, h⟩ else 0

theorem rootQuantileAt_of_good (D : Actions) (hM : 0 < D.mass) (e : D.GoodEpsilon) :
    rootQuantileAt D hM e.1 = D.rootQuantile hM e := by
  unfold rootQuantileAt
  split_ifs with h
  · rfl
  · exact absurd e.2 h

theorem rootQuantileAt_eventually (D : Actions) (hM : 0 < D.mass) :
    ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), ∃ h : 0 < e ∧ D.mass / 2 ≤ D.quantumMass e,
      rootQuantileAt D hM e = D.rootQuantile hM ⟨e, h⟩ := by
  filter_upwards [D.eventually_goodEpsilon hM] with e he
  exact ⟨he, rootQuantileAt_of_good D hM ⟨e, he⟩⟩

/-- The `L²(0,1)` distance is insensitive to a.e. modification of the second argument. -/
theorem lpNorm_sub_congr_right {g f h : ℝ → ℝ} {μ : Measure ℝ} (hfh : f =ᵐ[μ] h) :
    lpNorm (g - f) 2 μ = lpNorm (g - h) 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  congr 1
  exact eLpNorm_congr_ae (by filter_upwards [hfh] with x hx; simp [hx])

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S3-025` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (fields really used: BK5 `sobolev`, BK6 `action`, only through S3-024 and its
S2/S3 parents).  The full family `q_ε` of Bethe-root quantile functions converges strongly in `L²(0,1)` to the S2 quantile `q` as `ε ↓ 0`:
`‖q_ε - q‖_{L²(0,1)} → 0` along `𝓝[>] 0` (`q_ε` is the accepted `D.rootQuantile`, extended by `0` outside the realized tail). -/
theorem LLFPS3025_of_fields (D : Actions) (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (θ : ℤ → ℝ) (hM : 0 < D.mass) :
    Tendsto (fun e : ℝ => lpNorm (rootQuantileAt D hM e -
        LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) 2
      (volume.restrict (Ioo (0 : ℝ) 1))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, f, hgood, hφ, hmono, hmem, -, hstrong⟩ := D.rootQuantile_subsequence hM ns hns
  have hfq := LLFPS3024_of_fields Φ D hS hact θ hM
    (fun n => (⟨ns (φ n), hgood n⟩ : D.GoodEpsilon)) (hns.comp hφ.tendsto_atTop) hmono hmem hstrong
  refine ⟨φ, ?_⟩
  refine (tendsto_congr fun n => ?_).2 hstrong
  rw [show rootQuantileAt D hM (ns (φ n)) = D.rootQuantile hM (⟨ns (φ n), hgood n⟩ : D.GoodEpsilon) from
    rootQuantileAt_of_good D hM ⟨ns (φ n), hgood n⟩]
  exact (lpNorm_sub_congr_right hfq).symm

/-- **`LLFP-S3-025` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`.**  Whole contract (BK5, BK6 really used). -/
theorem LLFPS3025_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) :
    Tendsto (fun e : ℝ => lpNorm (rootQuantileAt D hM e -
        LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) 2
      (volume.restrict (Ioo (0 : ℝ) 1))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  LLFPS3025_of_fields Φ D hB.sobolev hB.action θ hM

/-- The same, stated for the realized family `ε ↦ D.rootQuantile hM ε` on `GoodEpsilon`, along any net `ε_i ↓ 0` (sequences included),
together with `q ∈ L²(0,1)` so that this is strong convergence in the Hilbert space `L²(0,1)`. -/
theorem LLFPS3025_conditional_good (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    {ι : Type*} {l : Filter ι} (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ))) :
    MemLp (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) -
          LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) 2
        (volume.restrict (Ioo (0 : ℝ) 1))) l (𝓝 0) := by
  have hMom : ∀ s : ℝ, 0 ≤ s →
      Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / D.L) ^ 2) ^ s * D.E m) :=
    fun s _ => D.polynomial_summable s
  obtain ⟨-, -, -, -, hL2, -, -⟩ := LLFPS2009_of_fields D.L Φ hB.sobolev hB.action D.E D.nonnegative hMom θ hM
  refine ⟨hL2, ?_⟩
  have h := (LLFPS3025_conditional Φ D hB θ hM).comp hε
  refine (tendsto_congr fun i => ?_).2 h
  simp only [Function.comp_apply]
  rw [rootQuantileAt_of_good D hM (ε i)]

end Headline

end LiebLiniger.FixedPeriod.Conditional
