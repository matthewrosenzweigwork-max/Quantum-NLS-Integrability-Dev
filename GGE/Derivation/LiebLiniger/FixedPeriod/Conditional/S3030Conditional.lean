/-
CONDITIONAL `LLFP-S3-030` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Place quantum and classical label measures in one compact interval".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.582-603 (`sp:thm:rootlimit`):

  for each `m`, all quantum labeled measures `eps * sum_{a : p_a = xi_m} delta_{k_a}` are supported in
  `K_m = [xi_m - 2 sqrt(M/L), xi_m + 2 sqrt(M/L)]`, and so is `sigma_E` restricted to `G_m`;  `K_m` is compact.

Objects as in S3-029 (`D : Actions`, `L = D.L`, `E = D.E`, `M = D.mass`, `xi_m = D.frequency m`, `labeledRootMeasure D m eps`
the quantum measure, `sigma_E = reflectedGapMeasure D.L u_E`, `G_m = reflectedGap D.L u_E m`).  "Supported in `K`" is
`mu (K^c) = 0` (`MeasureSupportedIn`).

Proof.  Quantum measures (every `eps`, empty blocks included; CONTRACT-FREE): for `eps > 0` each atom `k_a` with `p_a = xi_m`
satisfies `|k_a - p_a| <= 2 sqrt(M/L)` (accepted cellwise global root bound `Actions.roots_global_displacement`, S3-007 content,
using `M_eps <= M`), i.e. `k_a ∈ K_m`; for `eps <= 0` the measure is `0`.  Classical measure: S3-029 gives weak convergence of the
quantum measures to `sigma_E|_{G_m}`; `K_m` is closed, so the portmanteau closed-set bound gives
`limsup nu_eps(K_m) <= nu(K_m)`, while `nu_eps(K_m) = nu_eps(univ) -> nu(univ)` (mass is weakly continuous); hence
`nu(univ) <= nu(K_m)` and `nu(K_m^c) = 0`.  Compactness of `K_m` is `isCompact_Icc`.

Contract fields used: none of its own; the classical part uses `LLFPExtBirkhoffContract` (BK5 `sobolev`, BK6 `action`) only through
S3-029 (-> S3-028 -> S3-025 ..., and S2-009).  The quantum part and compactness are contract-free.  See `S3030.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3029Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal

section Objects

/-- `mu` is supported in `K`: `mu (K^c) = 0`. -/
def MeasureSupportedIn (μ : Measure ℝ) (K : Set ℝ) : Prop := μ Kᶜ = 0

theorem MeasureSupportedIn.ae_mem {μ : Measure ℝ} {K : Set ℝ} (h : MeasureSupportedIn μ K) : ∀ᵐ x ∂μ, x ∈ K := by
  rw [ae_iff]
  exact h

/-- The common compact interval `K_m = [xi_m - 2 sqrt(M/L), xi_m + 2 sqrt(M/L)]` (depends on `m`, `E`, `L`; no uniform interval). -/
def labelInterval (D : Actions) (m : ℤ) : Set ℝ :=
  Icc (D.frequency m - 2 * Real.sqrt (D.mass / D.L)) (D.frequency m + 2 * Real.sqrt (D.mass / D.L))

theorem labelInterval_isCompact (D : Actions) (m : ℤ) : IsCompact (labelInterval D m) := isCompact_Icc

theorem labelInterval_isClosed (D : Actions) (m : ℤ) : IsClosed (labelInterval D m) := isClosed_Icc

/-- An atom of label `m` lies in `K_m` (accepted cellwise global root bound, S3-007 content). -/
theorem root_mem_labelInterval (D : Actions) (m : ℤ) {ε : ℝ} (hε : 0 < ε) {a : Fin (D.count ε)}
    (ha : a ∈ labeledIndexSet D ε m) : D.roots ε hε a ∈ labelInterval D m := by
  have h := Actions.roots_global_displacement D ε hε a
  have hlab : D.labels ε a = D.frequency m := by simpa [labeledIndexSet] using ha
  rw [hlab] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

end Objects

section Quantum

/-- **`LLFP-S3-030`, quantum part (CONTRACT-FREE).**  For every `m` and every `eps` (empty blocks included; `eps <= 0` is the junk
zero measure) the quantum labeled measure `eps * sum_{a : p_a = xi_m} delta_{k_a}` is supported in `K_m`. -/
theorem labeledRootMeasure_supportedIn (D : Actions) (m : ℤ) (ε : ℝ) :
    MeasureSupportedIn (labeledRootMeasure D m ε) (labelInterval D m) := by
  unfold MeasureSupportedIn
  by_cases hε : 0 < ε
  · rw [labeledRootMeasure_of_pos D m hε, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hmem := root_mem_labelInterval D m hε ha
    rw [Measure.smul_apply, Measure.dirac_apply' _ (labelInterval_isClosed D m).measurableSet.compl]
    simp [hmem]
  · rw [labeledRootMeasure_of_nonpos D m hε]
    rfl

end Quantum

section Limit

/-- Closed-set preservation of support under weak convergence of finite measures (portmanteau + continuity of the mass):
if `nu_e -> nu` weakly along a nontrivial filter and `nu_e` is eventually supported in a closed `K`, so is `nu`. -/
theorem supportedIn_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {μs : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ}
    (hT : Tendsto μs l (𝓝 ν)) {K : Set ℝ} (hK : IsClosed K)
    (hs : ∀ᶠ i in l, MeasureSupportedIn (μs i : Measure ℝ) K) : MeasureSupportedIn (ν : Measure ℝ) K := by
  have hlim := FiniteMeasure.limsup_measure_closed_le_of_tendsto hT hK
  have hmass : Tendsto (fun i => ((μs i : FiniteMeasure ℝ) : Measure ℝ) Set.univ) l (𝓝 ((ν : Measure ℝ) Set.univ)) := by
    have h := (ENNReal.tendsto_coe.mpr (hT.mass))
    simpa [FiniteMeasure.ennreal_mass] using h
  have heq : (fun i => ((μs i : FiniteMeasure ℝ) : Measure ℝ) K) =ᶠ[l]
      (fun i => ((μs i : FiniteMeasure ℝ) : Measure ℝ) Set.univ) := by
    filter_upwards [hs] with i hi
    have h0 : ((μs i : FiniteMeasure ℝ) : Measure ℝ) Kᶜ = 0 := hi
    have := measure_add_measure_compl (μ := ((μs i : FiniteMeasure ℝ) : Measure ℝ)) hK.measurableSet
    rw [h0, add_zero] at this
    exact this
  have hlimsup : l.limsup (fun i => ((μs i : FiniteMeasure ℝ) : Measure ℝ) K) = (ν : Measure ℝ) Set.univ := by
    rw [Filter.limsup_congr heq]
    exact hmass.limsup_eq
  rw [hlimsup] at hlim
  unfold MeasureSupportedIn
  rw [measure_compl hK.measurableSet (measure_ne_top _ _)]
  exact tsub_eq_zero_of_le hlim

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S3-030` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (fields really used: BK5 `sobolev`, BK6 `action`, only through
S3-029 / S3-028 / S2-009; no new field; no `M > 0` hypothesis: the zero-mass branch is the zero measure).
For every nonnegative admissible `E` (carrier `D : Actions`, `L = D.L > 0`), every choice of phases `theta` and every label `m`,
with `K_m = [xi_m - 2 sqrt(M/L), xi_m + 2 sqrt(M/L)]`:
`K_m` is compact, every quantum labeled measure `eps * sum_{a : p_a = xi_m} delta_{k_a}` (all `eps`, empty blocks allowed) is
supported in `K_m`, and `sigma_E` restricted to `G_m` is supported in `K_m`. -/
theorem LLFPS3030_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ) :
    IsCompact (labelInterval D m) ∧
      (∀ ε : ℝ, MeasureSupportedIn (labeledRootMeasure D m ε) (labelInterval D m)) ∧
      MeasureSupportedIn
        ((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
          (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)) (labelInterval D m) := by
  refine ⟨labelInterval_isCompact D m, fun ε => labeledRootMeasure_supportedIn D m ε, ?_⟩
  obtain ⟨ν, hν, hT⟩ := LLFPS3029_conditional_allMass Φ D hB θ m
  have hs := supportedIn_of_tendsto hT (labelInterval_isClosed D m)
    (Filter.Eventually.of_forall fun ε => by
      simpa only [coe_labeledRootFiniteMeasure] using labeledRootMeasure_supportedIn D m ε)
  rwa [hν] at hs

/-- Almost-everywhere form of the headline: `sigma_E|_{G_m}`-almost every point lies in `K_m`. -/
theorem LLFPS3030_conditional_ae (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (m : ℤ) :
    ∀ᵐ x ∂((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
        (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)), x ∈ labelInterval D m :=
  (LLFPS3030_conditional Φ D hB θ m).2.2.ae_mem

/-- With `M > 0` (the source's normalized-quantile convention): the same conclusion, from the `M > 0` headline of S3-029. -/
theorem LLFPS3030_conditional_of_pos (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) (m : ℤ) :
    MeasureSupportedIn
        ((reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)).restrict
          (reflectedGap D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) m)) (labelInterval D m) := by
  obtain ⟨ν, hν, hT⟩ := LLFPS3029_conditional Φ D hB θ hM m
  have hs := supportedIn_of_tendsto hT (labelInterval_isClosed D m)
    (Filter.Eventually.of_forall fun ε => by
      simpa only [coe_labeledRootFiniteMeasure] using labeledRootMeasure_supportedIn D m ε)
  rwa [hν] at hs

end Limit

end LiebLiniger.FixedPeriod.Conditional
