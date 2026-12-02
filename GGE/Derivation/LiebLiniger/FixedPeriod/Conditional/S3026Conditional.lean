/-
CONDITIONAL `LLFP-S3-026` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Upgrade the full limit to every finite Lr".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.589-625 (`sp:thm:rootlimit`, proof l.604-615,
the sentence "The global bound ... and the label tail bounds in every power imply uniform integrability of `|q_ε|^r` for every
finite `r`. Convergence in measure therefore upgrades to strong `L^r` convergence."):

  for every real `1 ≤ r < ∞`, `q_ε → q` strongly in `L^r(0,1)` as `ε ↓ 0`.

Proof (record skeleton): S3-025 gives `q_ε → q` in `L²(0,1)`, hence in measure (finite measure); S3-007 gives uniform integrability of
`|q_ε|^r` for every finite `r ≥ 1` (accepted theorem `rootQuantile_power_uniformIntegrable`), hence `UnifIntegrable (q_ε) r`; Vitali
(`tendsto_Lp_finite_of_tendstoInMeasure`) gives `q_ε → q` in `L^r`, once `q ∈ L^r` is known; this is Fatou along an a.e.-convergent
subsequence plus the `L^r` bound extracted from the uniform integrability (`UniformIntegrable` carries the `L¹` bound of `|q_ε|^r`).
No contract field beyond S3-025's (BK5 + BK6, only through S3-024) is used, and no new field is introduced.
-/
import LiebLiniger.FixedPeriod.Conditional.S3025Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal NNReal

section RootPowers

/-- (S3-007, exact) For every real `r ≥ 1` the family `q_ε`, `ε` in the realized tail, is uniformly integrable in `L^r(0,1)`: this is
the `L¹` uniform integrability of `|q_ε|^r` (accepted `rootQuantile_power_uniformIntegrable`) transported through
`‖g‖_{L^r}^r = ‖|g|^r‖_{L¹}`. -/
theorem rootQuantile_unifIntegrable_Lr (D : Actions) (hM : 0 < D.mass) (r : ℝ) (hr : 1 ≤ r) :
    UnifIntegrable (fun ε : D.GoodEpsilon => D.rootQuantile hM ε) (ENNReal.ofReal r) unitMeasure := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hpowers := (D.rootQuantile_power_uniformIntegrable hM r hr).1
  apply unifIntegrable_iff'.mpr
  intro η hη
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff'.mp hpowers
    (η ^ r) (ENNReal.rpow_pos_of_nonneg hη hr0.le)
  refine ⟨δ, hδ, ?_⟩
  intro ε s hs hμs
  have heq : eLpNorm (fun t => |D.rootQuantile hM ε t| ^ r) 1 (unitMeasure.restrict s) =
      eLpNorm (D.rootQuantile hM ε) (ENNReal.ofReal r) (unitMeasure.restrict s) ^ r := by
    simpa only [Real.norm_eq_abs, one_mul] using
      (eLpNorm_norm_rpow (p := 1) (q := r) (D.rootQuantile hM ε)
        (D.rootQuantile_memLp hM ε (ENNReal.ofReal r)).aestronglyMeasurable.restrict hr0)
  exact (ENNReal.rpow_le_rpow_iff hr0).mp (heq ▸ hbound ε s hs hμs)

/-- (S3-007, exact) `q_ε` is bounded in `L^r(0,1)` uniformly over the realized tail, for every real `r ≥ 1`. -/
theorem rootQuantile_eLpNorm_bounded_Lr (D : Actions) (hM : 0 < D.mass) (r : ℝ) (hr : 1 ≤ r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ε : D.GoodEpsilon,
      eLpNorm (D.rootQuantile hM ε) (ENNReal.ofReal r) unitMeasure ≤ C := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨C, hC⟩ := (D.rootQuantile_power_uniformIntegrable hM r hr).2
  refine ⟨(C : ℝ≥0∞) ^ r⁻¹, ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hr0.le) ENNReal.coe_ne_top, fun ε => ?_⟩
  have heq : eLpNorm (fun t => |D.rootQuantile hM ε t| ^ r) 1 unitMeasure =
      eLpNorm (D.rootQuantile hM ε) (ENNReal.ofReal r) unitMeasure ^ r := by
    simpa only [Real.norm_eq_abs, one_mul] using
      (eLpNorm_norm_rpow (p := 1) (q := r) (D.rootQuantile hM ε)
        (D.rootQuantile_memLp hM ε (ENNReal.ofReal r)).aestronglyMeasurable hr0)
  refine (ENNReal.rpow_le_rpow_iff hr0).mp ?_
  rw [ENNReal.rpow_inv_rpow hr0.ne', ← heq]
  exact hC ε

end RootPowers

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The sequence form on the realized tail: along any `ε_n ∈ GoodEpsilon` with `ε_n ↓ 0` (in the sense `ε_n → 0` in `𝓝[>] 0`),
`q ∈ L^r(0,1)` and `‖q_{ε_n} - q‖_{L^r(0,1)} → 0` (as an `eLpNorm`, `r ≥ 1` real). -/
theorem LLFPS3026_seq (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (r : ℝ) (hr : 1 ≤ r) (ε : ℕ → D.GoodEpsilon) (hε : Tendsto (fun n => (ε n).1) atTop (𝓝[>] (0 : ℝ))) :
    MemLp (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) (ENNReal.ofReal r)
        (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun n => eLpNorm (D.rootQuantile hM (ε n) -
          LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) (ENNReal.ofReal r)
        (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 0) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set q := LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) with hq
  obtain ⟨hL2, hT⟩ := LLFPS3025_conditional_good Φ D hB θ hM ε hε
  have hmem2 (n : ℕ) : MemLp (D.rootQuantile hM (ε n)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [source_unitMeasure_eq]
    exact D.rootQuantile_memLp hM (ε n) 2
  have hmeas (n : ℕ) : AEStronglyMeasurable (D.rootQuantile hM (ε n)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hmem2 n).aestronglyMeasurable
  -- L² convergence, as eLpNorm, then convergence in measure
  have hdiff : Tendsto (fun n => eLpNorm (D.rootQuantile hM (ε n) - q) 2
      (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hT
    rw [ENNReal.ofReal_zero] at h
    refine (tendsto_congr fun n => ?_).1 h
    exact ofReal_lpNorm ((hmem2 n).sub hL2)
  have hmeasure : TendstoInMeasure (volume.restrict (Ioo (0 : ℝ) 1)) (fun n => D.rootQuantile hM (ε n)) atTop q :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hdiff
  -- q ∈ L^r: Fatou along an a.e. subsequence and the uniform L^r bound
  obtain ⟨C, hCtop, hC⟩ := rootQuantile_eLpNorm_bounded_Lr D hM r hr
  obtain ⟨ms, -, hae⟩ := hmeasure.exists_seq_tendsto_ae
  have hqr : MemLp q (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine lt_of_le_of_lt ?_ hCtop.lt_top
    refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (f := fun i => D.rootQuantile hM (ε (ms i)))
      (Filter.Eventually.of_forall fun i => ?_) (fun i => hmeas (ms i)) hL2.aestronglyMeasurable hae
    rw [source_unitMeasure_eq]
    exact hC (ε (ms i))
  refine ⟨hqr, ?_⟩
  -- Vitali
  have hui : UnifIntegrable (fun n => D.rootQuantile hM (ε n)) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [source_unitMeasure_eq]
    exact (rootQuantile_unifIntegrable_Lr D hM r hr).comp ε
  exact tendsto_Lp_finite_of_tendstoInMeasure (by simpa using hr) ENNReal.ofReal_ne_top hmeas hqr hui hmeasure

/-- `q ∈ L^r(0,1)` for every real `r ≥ 1` (Fatou along an a.e.-convergent subsequence, from `LLFPS3026_seq`). -/
theorem LLFPS3026_memLp (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (r : ℝ) (hr : 1 ≤ r) :
    MemLp (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨u, -, humem, hu0⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  have hu : Tendsto u atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hu0, Filter.Eventually.of_forall fun n => (humem n).1⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (D.eventually_goodEpsilon hM))
  exact (LLFPS3026_seq Φ D hB θ hM r hr (fun n => ⟨u (n + N), hN (n + N) (Nat.le_add_left N n)⟩)
    (hu.comp (tendsto_add_atTop_nat N))).1

/-- **`LLFP-S3-026` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (fields really used: BK5 `sobolev`, BK6 `action`, only through
S3-025 and its S3-024/S2/S3 parents; the `L^r` upgrade itself uses only the exact S3-007 uniform integrability and Vitali).
For every real `1 ≤ r < ∞`, the full family `q_ε` of Bethe-root quantile functions converges strongly in `L^r(0,1)` to the S2
quantile `q`: `‖q_ε - q‖_{L^r(0,1)} → 0` along `𝓝[>] 0` (`q_ε` is the accepted `D.rootQuantile`, extended by `0` outside the
realized tail, as in S3-025). -/
theorem LLFPS3026_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (r : ℝ) (hr : 1 ≤ r) :
    Tendsto (fun e : ℝ => lpNorm (rootQuantileAt D hM e -
        LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually (D.eventually_goodEpsilon hM))
  let ε : ℕ → D.GoodEpsilon := fun n => ⟨ns (n + N), hN (n + N) (Nat.le_add_left N n)⟩
  have hε : Tendsto (fun n => (ε n).1) atTop (𝓝[>] (0 : ℝ)) := hns.comp (tendsto_add_atTop_nat N)
  obtain ⟨-, hT⟩ := LLFPS3026_seq Φ D hB θ hM r hr ε hε
  refine ⟨fun n => n + N, ?_⟩
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT
  refine (tendsto_congr fun n => ?_).2 (by simpa only [Function.comp_def, toReal_eLpNorm, ENNReal.toReal_zero] using h2)
  change lpNorm (rootQuantileAt D hM (ns (n + N)) - _) _ _ = lpNorm (D.rootQuantile hM (ε n) - _) _ _
  rw [show rootQuantileAt D hM (ns (n + N)) = D.rootQuantile hM (ε n) from rootQuantileAt_of_good D hM (ε n)]

/-- The same, stated for the realized family `ε ↦ D.rootQuantile hM ε` on `GoodEpsilon`, along any net `ε_i ↓ 0` (sequences included),
together with `q ∈ L^r(0,1)` so that this is strong convergence in `L^r(0,1)`. -/
theorem LLFPS3026_conditional_good (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (r : ℝ) (hr : 1 ≤ r) {ι : Type*} {l : Filter ι} (ε : ι → D.GoodEpsilon)
    (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ))) :
    MemLp (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) (ENNReal.ofReal r)
        (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) -
          LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) (ENNReal.ofReal r)
        (volume.restrict (Ioo (0 : ℝ) 1))) l (𝓝 0) := by
  refine ⟨LLFPS3026_memLp Φ D hB θ hM r hr, ?_⟩
  have h := (LLFPS3026_conditional Φ D hB θ hM r hr).comp hε
  refine (tendsto_congr fun i => ?_).2 h
  simp only [Function.comp_apply]
  rw [rootQuantileAt_of_good D hM (ε i)]

end Headline

end LiebLiniger.FixedPeriod.Conditional
