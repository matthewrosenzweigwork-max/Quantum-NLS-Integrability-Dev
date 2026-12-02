/-
CONDITIONAL `LLFP-S3-028` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Pass bounded continuous tests through moving label intervals".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.589-620 (`sp:thm:rootlimit`, proof l.625-650):

  for every bounded continuous `F`,  `∫_{J_m^ε} F(q_ε(t)) dt → ∫_{J_m} F(q(t)) dt`  as `ε ↓ 0`.

Here `J_m^ε = (left, right)` are the quantum label-block endpoints (`leftQuantumEndpoint`, `rightQuantumEndpoint`: cumulative occupation mass of the labels `< m`, `≤ m`
divided by `M_ε`), `J_m = D.labelBlock m` the classical block `(M⁻¹ ∑_{ℓ<m} E_ℓ, M⁻¹ ∑_{ℓ≤m} E_ℓ)`, `q_ε` the accepted Bethe-root quantile
(`rootQuantileAt`, S3-025) and `q` the S2 quantile of `σ_E/M`.  The endpoint convergence is the accepted S3-003 (`label_endpoint_tendsto`), the L² convergence
`q_ε → q` is S3-025 (conditional on BK5 + BK6); the passage to bounded continuous tests is the contract-free core `S3028Core`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3025Conditional
import LiebLiniger.FixedPeriod.Conditional.S3028Core
import LiebLiniger.FixedPeriod.PhysicalNonemptyQuantumBlock

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal

/-- `q_ε` (extended by `0` off the realized tail) is in `L²(0,1]` for every real `ε`. -/
theorem rootQuantileAt_memLp (D : Actions) (hM : 0 < D.mass) (e : ℝ) :
    MemLp (rootQuantileAt D hM e) 2 unitMeasure := by
  unfold rootQuantileAt
  split_ifs with h
  · exact D.rootQuantile_memLp hM ⟨e, h⟩ 2
  · exact MemLp.zero'

/-- Eventually as `ε ↓ 0`, the moving block `J_m^ε` lies in `(0,1]`. -/
theorem quantumBlock_subset_eventually (D : Actions) (hM : 0 < D.mass) (m : ℤ) :
    ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      Ioo (D.leftQuantumEndpoint e m) (D.rightQuantumEndpoint e m) ⊆ Ioc (0 : ℝ) 1 := by
  filter_upwards [D.eventually_goodEpsilon hM] with e he
  exact D.quantumBlock_subset_unit_of_count_pos e he.1 (D.goodEpsilon_count_pos hM ⟨e, he⟩) m

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S3-028` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (fields really used: BK5 `sobolev`, BK6 `action`, only through S3-025 and its parents
S3-024, S2-009, ...; no new field).  For every label `m` and every bounded continuous `F : ℝ →ᵇ ℂ`,
`∫_{J_m^ε} F(q_ε(t)) dt → ∫_{J_m} F(q(t)) dt` as `ε ↓ 0` (`𝓝[>] 0`), where `J_m^ε` is the moving quantum label block, `J_m = D.labelBlock m`,
`q_ε` the Bethe-root quantile and `q` the S2 quantile. -/
theorem LLFPS3028_of_fields (D : Actions) (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (θ : ℤ → ℝ) (hM : 0 < D.mass) (m : ℤ) (F : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun e : ℝ =>
        ∫ t in Ioo (D.leftQuantumEndpoint e m) (D.rightQuantumEndpoint e m), F (rootQuantileAt D hM e t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in D.labelBlock m,
        F (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) t))) := by
  have hMom : ∀ s : ℝ, 0 ≤ s →
      Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / D.L) ^ 2) ^ s * D.E m) :=
    fun s _ => D.polynomial_summable s
  obtain ⟨-, -, -, -, hL2, -, -⟩ := LLFPS2009_of_fields D.L Φ hS hact D.E D.nonnegative hMom θ hM
  have hq : MemLp (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) 2 unitMeasure := by
    rw [← source_unitMeasure_eq]; exact hL2
  have h25 := LLFPS3025_of_fields Φ D hS hact θ hM
  rw [source_unitMeasure_eq] at h25
  have hend := D.label_endpoint_tendsto hM m
  exact LLFPCond_aux_S3028_core (rootQuantileAt D hM) _ (fun e => D.leftQuantumEndpoint e m)
    (fun e => D.rightQuantumEndpoint e m) (D.leftEndpoint m) (D.rightEndpoint m)
    (rootQuantileAt_memLp D hM) hq h25 ((continuous_fst.tendsto _).comp hend) ((continuous_snd.tendsto _).comp hend)
    (quantumBlock_subset_eventually D hM m)
    (fun t ht => by
      have := D.labelBlock_subset_unit hM m ht
      exact ⟨this.1, this.2.le⟩) F

/-- **`LLFP-S3-028` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`.**  Whole contract (BK5, BK6 really used). -/
theorem LLFPS3028_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    (θ : ℤ → ℝ) (hM : 0 < D.mass) (m : ℤ) (F : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun e : ℝ =>
        ∫ t in Ioo (D.leftQuantumEndpoint e m) (D.rightQuantumEndpoint e m), F (rootQuantileAt D hM e t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in D.labelBlock m,
        F (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) t))) :=
  LLFPS3028_of_fields Φ D hB.sobolev hB.action θ hM m F

/-- The same on the realized family `ε ↦ D.rootQuantile hM ε` on `GoodEpsilon`, along any net `ε_i ↓ 0` (sequences included). -/
theorem LLFPS3028_conditional_good (D : Actions) (hB : LLFPExtBirkhoffContract Φ)
    (θ : ℤ → ℝ) (hM : 0 < D.mass) (m : ℤ) (F : BoundedContinuousFunction ℝ ℂ)
    {ι : Type*} {l : Filter ι} (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i =>
        ∫ t in Ioo (D.leftQuantumEndpoint (ε i).1 m) (D.rightQuantumEndpoint (ε i).1 m),
          F (D.rootQuantile hM (ε i) t))
      l
      (𝓝 (∫ t in D.labelBlock m,
        F (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) t))) := by
  have h := (LLFPS3028_conditional Φ D hB θ hM m F).comp hε
  refine (tendsto_congr fun i => ?_).2 h
  simp only [Function.comp_apply]
  rw [rootQuantileAt_of_good D hM (ε i)]

end Headline

end LiebLiniger.FixedPeriod.Conditional
