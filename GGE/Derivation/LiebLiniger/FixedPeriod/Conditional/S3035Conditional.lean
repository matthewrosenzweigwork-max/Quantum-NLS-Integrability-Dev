/-
CONDITIONAL `LLFP-S3-035` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Export weak convergence of the complete finite root measure".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.820-826 (`fld:eq:rootmeasure`, exporting
`sp:thm:rootlimit`):

  for every nonnegative admissible `E` at fixed `L > 0`, `eps * sum_{a=1}^{N_eps} delta_{k_a^eps}` converges weakly as a finite
  measure on `R` to `sigma_E`, `sigma_E(dr) = (L/pi) v_E(-r/2) dr`; equivalently `eps * sum_a F(k_a^eps) -> int F d sigma_E` for
  every bounded continuous complex `F`; this includes `M = 0` and is a full `eps`-down-to-zero limit.

Proof (record skeleton).  `M > 0`: `eps sum_a F(k_a) = M_eps int_0^1 F(q_eps(t)) dt` (`integral_quantumRootMeasure_eq_quantile`);
`q_eps -> q` in `L^1(0,1)` (S3-026, the `_seq` form with `r = 1`) gives convergence in measure; `F` bounded continuous gives
`int F o q_eps -> int F o q` (`tendsto_integral_comp_of_tendstoInMeasure`); `M_eps -> M` (`quantumMass_tendsto`); the quantile
pushforward (S2-009: `q_* Leb|(0,1) = rho dr`) and `sigma_E = M rho dr` identify `M int F(q) dt = int F d sigma_E`.
`M = 0`: `N_eps = 0` for all `eps` so `mu_eps = 0`, and `sigma_E(R) = sum_m sigma_E(G_m) = sum_m E_m = 0` (F0-012 total mass and
the gap masses of S2-009, i.e. BK6), so `sigma_E = 0`.
Weak convergence is stated in mathlib's topology of `FiniteMeasure R` (finite measures, as in the source) and, equivalently
(`FiniteMeasure.tendsto_iff_forall_integral_tendsto`, `..._rclike_tendsto`), as convergence of `int F d mu_eps` for bounded
continuous `F` (real and complex), and of `eps * sum_a F(k_a)`.

Contract fields (see `S3035.NOTES.md`): none new.  BK5 (`sobolev`) and BK6 (`action`) are used, for `M > 0` through S3-026 (and S2-009),
for `M = 0` BK6 only (to show `sigma_E = 0`).  The whole contract is taken (as S2-009, S3-025, S3-026 do).
-/
import LiebLiniger.FixedPeriod.Conditional.S3035Measure

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Sigma

/-- `sigma_u = M * (rho dr)`, `rho = sigma_u / M`: `reflectedGapMeasure` is `ofReal M` times the normalized measure `rho dr`. -/
theorem reflectedGapMeasure_eq_smul_rho (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))
    {M : ℝ} (hM : 0 < M) :
    reflectedGapMeasure L u = ENNReal.ofReal M • LLFPS2009Rho L u M := by
  unfold reflectedGapMeasure LLFPS2009Rho
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext r
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [LLFPCond_aux_S2003_density_eq, ← ENNReal.ofReal_mul hM.le]
  congr 1
  field_simp

end Sigma

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- `M = 0`: `sigma_E = 0` (F0-012 total mass `sigma_E(R) = sum_m sigma_E(G_m)` and the gap masses `sigma_E(G_m) = E_m` of
S2-009, BK6 `action`). -/
theorem LLFPS3035_sigma_zero (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : D.mass = 0) :
    reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) = 0 := by
  obtain ⟨hzero, -, -, -⟩ := occupation_vacuum_of_mass_zero D.E D.nonnegative D.mass_summable hM
  have hgap := LLFPCond_aux_S2009_gap_mass D.L Φ hB.action D.E θ D.nonnegative D.mass_summable
  have h1 := LLFPF0012_total_mass D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)
  refine Measure.measure_univ_eq_zero.mp ?_
  rw [h1]
  simp [hgap, hzero]

/-- `sigma_E(R) = M` (source: "In particular `sigma_E(R) = M`"), including `M = 0`. -/
theorem LLFPS3035_sigma_univ (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) Set.univ = ENNReal.ofReal D.mass := by
  rcases (tsum_nonneg D.nonnegative : 0 ≤ D.mass).eq_or_lt with h0 | hpos
  · have h00 : D.mass = 0 := h0.symm
    rw [LLFPS3035_sigma_zero Φ D hB θ h00, h00]
    simp
  · have hS := LLFPS2009_conditional_of_admissible D.L Φ hB D.bounds D.E D.nonnegative D.admissible θ hpos
    obtain ⟨hprob, -⟩ := hS
    rw [reflectedGapMeasure_eq_smul_rho D.L _ (M := ∑' k : ℤ, D.E k) hpos, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rfl

theorem LLFPS3035_sigma_isFinite (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    IsFiniteMeasure (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)) :=
  ⟨by rw [LLFPS3035_sigma_univ Φ D hB θ]; exact ENNReal.ofReal_lt_top⟩

/-- `M > 0`: `int F o q_eps -> int F o q` over `(0,1)` as `eps -> 0+` (S3-026 with `r = 1`, convergence in measure, dominated
convergence).  `q_eps` is `rootQuantileAt` (the accepted `D.rootQuantile`, extended by `0` off the realized tail). -/
theorem LLFPS3035_quantile_integral_tendsto (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ)
    (hM : 0 < D.mass) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun e : ℝ => ∫ t, F (rootQuantileAt D hM e t) ∂(volume.restrict (Ioo (0 : ℝ) 1))) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t, F (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) t)
        ∂(volume.restrict (Ioo (0 : ℝ) 1)))) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hns.eventually (D.eventually_goodEpsilon hM))
  let ε : ℕ → D.GoodEpsilon := fun n => ⟨ns (n + N), hN (n + N) (Nat.le_add_left N n)⟩
  have hε : Tendsto (fun n => (ε n).1) atTop (𝓝[>] (0 : ℝ)) := hns.comp (tendsto_add_atTop_nat N)
  obtain ⟨-, hT⟩ := LLFPS3026_seq Φ D hB θ hM 1 le_rfl ε hε
  rw [ENNReal.ofReal_one] at hT
  have hmeasure : TendstoInMeasure (volume.restrict (Ioo (0 : ℝ) 1)) (fun n => D.rootQuantile hM (ε n)) atTop
      (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hT
  have hmeas (n : ℕ) : AEStronglyMeasurable (D.rootQuantile hM (ε n)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [source_unitMeasure_eq]
    exact (D.rootQuantile_memLp hM (ε n) 2).aestronglyMeasurable
  have hlim := tendsto_integral_comp_of_tendstoInMeasure hmeas hmeasure F
  refine ⟨fun n => n + N, ?_⟩
  refine (tendsto_congr fun n => ?_).2 hlim
  change ∫ t, F (rootQuantileAt D hM (ns (n + N)) t) ∂_ = ∫ t, F (D.rootQuantile hM (ε n) t) ∂_
  rw [show rootQuantileAt D hM (ns (n + N)) = D.rootQuantile hM (ε n) from rootQuantileAt_of_good D hM (ε n)]

/-- `M > 0`: the weak limit identification `M int F(q) dt = int F d sigma_E`. -/
theorem LLFPS3035_quantile_integral_eq (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ)
    (hM : 0 < D.mass) (F : ℝ →ᵇ ℝ) :
    D.mass * ∫ t, F (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) t)
        ∂(volume.restrict (Ioo (0 : ℝ) 1)) =
      ∫ x, F x ∂(reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)) := by
  have hS := LLFPS2009_conditional_of_admissible D.L Φ hB D.bounds D.E D.nonnegative D.admissible θ hM
  obtain ⟨-, hmeasQ, -, hmap, -⟩ := hS
  rw [reflectedGapMeasure_eq_smul_rho D.L _ (M := ∑' k : ℤ, D.E k) hM, integral_smul_measure,
    ENNReal.toReal_ofReal (r := ∑' k : ℤ, D.E k) hM.le, smul_eq_mul]
  change (∑' k : ℤ, D.E k) * _ = _
  congr 1
  rw [← hmap, integral_map hmeasQ.aemeasurable F.continuous.aestronglyMeasurable]

/-- **`LLFP-S3-035`, test-function form (real bounded continuous `F`), CONDITIONAL on `LLFP-EXT-BIRKHOFF`.**
`int F d(eps sum_a delta_{k_a^eps}) -> int F d sigma_E` as `eps -> 0+`, for every nonnegative admissible `E` (including `M = 0`). -/
theorem LLFPS3035_integral_tendsto (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun e : ℝ => ∫ x, F x ∂(quantumRootMeasure D e)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F x ∂(reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)))) := by
  rcases (tsum_nonneg D.nonnegative : 0 ≤ D.mass).eq_or_lt with h0 | hM
  · rw [LLFPS3035_sigma_zero Φ D hB θ h0.symm]
    simp only [quantumRootMeasure_eq_zero_of_mass_zero D h0.symm, integral_zero_measure]
    exact tendsto_const_nhds
  · rw [← LLFPS3035_quantile_integral_eq Φ D hB θ hM F]
    have h := (D.quantumMass_tendsto).mul (LLFPS3035_quantile_integral_tendsto Φ D hB θ hM F)
    refine h.congr' ?_
    filter_upwards [D.eventually_goodEpsilon hM] with e he
    rw [integral_quantumRootMeasure_eq_quantile D hM ⟨e, he⟩ F, rootQuantileAt_of_good D hM ⟨e, he⟩,
      source_unitMeasure_eq]

/-- **`LLFP-S3-035` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (fields really used: BK5 `sobolev`, BK6 `action`; for `M > 0`
through S3-026 / S2-009, for `M = 0` BK6 only).
For every nonnegative admissible `E` (the carrier `D : Actions`, `L = D.L > 0`, `E = D.E`, source weight `D.c`; `M = 0` included) and
every choice of phases `theta`, with `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`, and `sigma_E = reflectedGapMeasure D.L u_E`
(`(L/pi) v_{u_E}(-r/2) dr`): the finite measures `mu_eps = eps * sum_{a=1}^{N_eps} delta_{k_a^eps}` on `R` converge weakly (in the
topology of `FiniteMeasure R`) to `sigma_E` as `eps -> 0+` (the full limit along `nhdsWithin 0 (Ioi 0)`). -/
theorem LLFPS3035_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    ∃ ν : FiniteMeasure ℝ,
      (ν : Measure ℝ) = reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) ∧
      Tendsto (quantumRootFiniteMeasure D) (𝓝[>] (0 : ℝ)) (𝓝 ν) := by
  have := LLFPS3035_sigma_isFinite Φ D hB θ
  refine ⟨⟨reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ), this⟩, rfl, ?_⟩
  refine FiniteMeasure.tendsto_of_forall_integral_tendsto fun F => ?_
  exact LLFPS3035_integral_tendsto Φ D hB θ F

/-- **`LLFP-S3-035`, complex test-function form.**  For every bounded continuous complex `F`,
`int F d mu_eps = eps * sum_a F(k_a^eps) -> int F d sigma_E` as `eps -> 0+`. -/
theorem LLFPS3035_conditional_complex (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (F : ℝ →ᵇ ℂ) :
    Tendsto (fun e : ℝ => ∫ x, F x ∂(quantumRootMeasure D e)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F x ∂(reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)))) := by
  obtain ⟨ν, hν, hT⟩ := LLFPS3035_conditional Φ D hB θ
  have h := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hT F
  rw [hν] at h
  exact h

/-- **`LLFP-S3-035`, discrete complex form** (the statement of the record, "equivalently"): for every bounded continuous complex
`F`, `eps * sum_{a=1}^{N_eps} F(k_a^eps) -> int F d sigma_E` as `eps -> 0+` (for `eps <= 0`, where no roots exist, the function is
the junk value `0`, irrelevant for the limit). -/
theorem LLFPS3035_conditional_sum (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (F : ℝ →ᵇ ℂ) :
    Tendsto (fun e : ℝ => if h : 0 < e then (e : ℂ) * ∑ a : Fin (D.count e), F (D.roots e h a) else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, F x ∂(reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)))) := by
  refine (LLFPS3035_conditional_complex Φ D hB θ F).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : 0 < e := he
  rw [integral_quantumRootMeasure D he' F, Complex.real_smul]
  simp only [he', dite_true]

end Headline

end LiebLiniger.FixedPeriod.Conditional
