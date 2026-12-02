/-
CONDITIONAL `LLFP-S3-032` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Converge every fixed even root moment".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.583-605 (`sp:thm:rootlimit`,
`sp:eq:chargepointwise`):

  for every integer `j >= 0`,   eps * sum_{a=1}^{N_eps} k_a^(2j)  ->  Q_(2j)(u_E)     (eps -> 0+),

`k_a` the exact ordered Bethe roots (`Actions.roots`), `N_eps` the particle number, `Q_(2j)(u_E)` the physical local charge
`periodLocalCharge L U j` of the smooth periodic representative `U` of `u_E` (F0-007), which equals `int r^(2j) sigma_E(dr)` (F0-013).

Proof (record skeleton): `eps sum_a k_a^(2j) = M_eps int_0^1 q_eps^(2j) dt` (cells of mass `1/N_eps`); S3-026 gives
`q_eps -> q` in `L^(2j)(0,1)` and `q in L^(2j)`, hence the norms, hence `int q_eps^(2j) -> int q^(2j)` (`2j` even, so
`int |f|^(2j) = int f^(2j)`); `M_eps -> M` (accepted `Actions.quantumMass_tendsto`); the quantile pushforward `q_* Leb|(0,1) = rho dr`
(S2-009) and `rho dr = M^{-1} sigma_E` give `M int q^(2j) dt = int r^(2j) sigma_E(dr)`, which is `Q_(2j)(u_E)` by F0-013; for `j = 0`
both sides are `M_eps -> M` (`int 1 = 1`).

No contract field beyond those of S3-026 / S2-009 / S2-001 (BK5 `sobolev`, BK6 `action`) is used, and no new field is introduced.
-/
import LiebLiniger.FixedPeriod.Conditional.S3026Conditional
import LiebLiniger.FixedPeriod.Conditional.F0013Moments
import LiebLiniger.FixedPeriod.Conditional.S2009Conditional
import LiebLiniger.FixedPeriod.Conditional.S2001Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped Topology ENNReal NNReal ContDiff

/-! ### Generic measure theory: even powers and `L^p` norms -/

section Generic

/-- For even `n >= 1`: `int f^n = (||f||_{L^n})^n` (`f in L^n`), since `|f|^n = f^n`. -/
theorem LLFPCond_aux_S3032_integral_pow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (n : ℕ)
    (hn : 1 ≤ n) (hev : Even n) (hf : MemLp f (ENNReal.ofReal (n : ℝ)) μ) :
    ∫ x, f x ^ n ∂μ = (eLpNorm f (ENNReal.ofReal (n : ℝ)) μ).toReal ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : ENNReal.ofReal (n : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 hn0).ne'
  have hptop : ENNReal.ofReal (n : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ (n : ℝ) ∂μ := integral_nonneg fun x => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm hp0 hptop, ENNReal.toReal_ofReal hn0.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_natCast, ← Real.rpow_mul hI,
    inv_mul_cancel₀ hn0.ne', Real.rpow_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Real.rpow_natCast, hev.pow_abs]

/-- Strong `L^n` convergence (`n` even, `n >= 1`) gives convergence of the `n`-th power integrals. -/
theorem LLFPCond_aux_S3032_tendsto_integral_pow {ι : Type*} {l : Filter ι} {μ : Measure ℝ} {g : ι → ℝ → ℝ} {q : ℝ → ℝ}
    (n : ℕ) (hn : 1 ≤ n) (hev : Even n) (hg : ∀ i, MemLp (g i) (ENNReal.ofReal (n : ℝ)) μ)
    (hq : MemLp q (ENNReal.ofReal (n : ℝ)) μ)
    (h : Tendsto (fun i => (eLpNorm (g i - q) (ENNReal.ofReal (n : ℝ)) μ).toReal) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, g i x ^ n ∂μ) l (𝓝 (∫ x, q x ^ n ∂μ)) := by
  have : Fact (1 ≤ ENNReal.ofReal (n : ℝ)) := ⟨ENNReal.one_le_ofReal.2 (by exact_mod_cast hn)⟩
  have hnorm : Tendsto (fun i => ‖(hg i).toLp (g i)‖) l (𝓝 ‖hq.toLp q‖) := by
    have h1 : Tendsto (fun i => (hg i).toLp (g i)) l (𝓝 (hq.toLp q)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      refine h.congr fun i => ?_
      rw [← MemLp.toLp_sub (hg i) hq, Lp.norm_toLp]
    exact h1.norm
  have h2 := hnorm.pow n
  simp only [Lp.norm_toLp] at h2
  rw [← LLFPCond_aux_S3032_integral_pow_eq n hn hev hq] at h2
  refine h2.congr fun i => ?_
  exact (LLFPCond_aux_S3032_integral_pow_eq n hn hev (hg i)).symm

end Generic

/-! ### The normalized spectral density is `M^{-1} sigma` -/

section Density

variable (L : ℝ) [Fact (0 < L)] (u : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- `rho dr = M^{-1} sigma_u` as measures (`rho = (L/(pi M)) v_u(-r/2)`, `sigma_u = (L/pi) v_u(-r/2) dr`). -/
theorem LLFPCond_aux_S3032_rho_eq_smul {M : ℝ} (hM : 0 < M) :
    LLFPS2009Rho L u M = ENNReal.ofReal M⁻¹ • reflectedGapMeasure L u := by
  unfold LLFPS2009Rho reflectedGapMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext r
  rw [LLFPCond_aux_S2003_density_eq, Pi.smul_apply, smul_eq_mul,
    ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]

/-- Integrals against `rho dr` are `M^{-1}` times integrals against `sigma_u`. -/
theorem LLFPCond_aux_S3032_rho_integral {M : ℝ} (hM : 0 < M) (f : ℝ → ℝ) :
    ∫ x, f x ∂(LLFPS2009Rho L u M) = M⁻¹ * ∫ x, f x ∂(reflectedGapMeasure L u) := by
  rw [LLFPCond_aux_S3032_rho_eq_smul L u hM, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hM.le),
    smul_eq_mul]

end Density

/-! ### The objects of the node -/

/-- The actual `eps`-dependent even root moment `eps * sum_{a=1}^{N_eps} k_a^(2j)` over the ordered Bethe roots
`k_a = D.roots eps` of the occupation configuration of `E` (source `sp:eq:chargepointwise`, left side); junk value `0` for
`eps <= 0`, where the root family does not exist (only `eps > 0` matters: the limit is along `𝓝[>] 0`). -/
def evenRootMoment (D : Actions) (j : ℕ) (e : ℝ) : ℝ :=
  if h : 0 < e then e * ∑ a : Fin (D.count e), (D.roots e h a) ^ (2 * j) else 0

theorem evenRootMoment_of_pos (D : Actions) (j : ℕ) {e : ℝ} (h : 0 < e) :
    evenRootMoment D j e = e * ∑ a : Fin (D.count e), (D.roots e h a) ^ (2 * j) := by
  simp [evenRootMoment, h]

/-- Exact finite identity: `eps sum_a k_a^(2j) = M_eps int_0^1 q_eps(t)^(2j) dt` (cells of mass `1/N_eps`, `M_eps = eps N_eps`). -/
theorem LLFPS3032_finite_identity (D : Actions) (hM : 0 < D.mass) (ε : D.GoodEpsilon) (j : ℕ) :
    ε.1 * ∑ a : Fin (D.count ε.1), (D.roots ε.1 ε.2.1 a) ^ (2 * j) =
      D.quantumMass ε.1 * ∫ t, (D.rootQuantile hM ε t) ^ (2 * j) ∂unitMeasure := by
  have hN := D.goodEpsilon_count_pos hM ε
  have h := integral_step_comp hN (D.roots ε.1 ε.2.1) (fun x : ℝ => x ^ (2 * j))
  have hq : (∫ t, (D.rootQuantile hM ε t) ^ (2 * j) ∂unitMeasure) =
      ∫ t, (fun x : ℝ => x ^ (2 * j)) (step (D.roots ε.1 ε.2.1) t) ∂unitMeasure := rfl
  have hNne : (D.count ε.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have key : ∀ (Q S : ℝ), Q = ε.1 * (D.count ε.1 : ℝ) → ε.1 * S = Q * (1 / (D.count ε.1 : ℝ) * S) := by
    intro Q S hQ
    rw [hQ]
    field_simp
  rw [hq, h]
  exact key _ _ (D.quantumMass_eq ε.1)

section Main

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The identification `M int_0^1 q^(2j) dt = int r^(2j) sigma_E(dr) = Q_(2j)(u_E)`.  BK5 and BK6 only through S2-009
(`q_* Leb|(0,1) = rho dr`) and F0-013 (no contract). -/
theorem LLFPS3032_identify (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U D.L)
    (hu : LLFPS2001InverseBirkhoff D.L Φ D.E θ = smoothPeriodL2 D.L U hU hper) (j : ℕ) :
    D.mass * ∫ t, (LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) t) ^ (2 * j)
        ∂(volume.restrict (Ioo (0 : ℝ) 1)) = periodLocalCharge D.L U j := by
  have hM' : 0 < ∑' k : ℤ, D.E k := hM
  obtain ⟨-, hmeas, -, hmap, -⟩ := LLFPS2009_conditional_of_admissible D.L Φ hB D.bounds D.E D.nonnegative D.admissible θ hM'
  have h1 := integral_map (μ := volume.restrict (Ioo (0 : ℝ) 1)) (φ := LLFPS2009Q D.L
    (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k)) (f := fun x : ℝ => x ^ (2 * j))
    hmeas.aemeasurable (by fun_prop)
  rw [hmap, LLFPCond_aux_S3032_rho_integral D.L _ hM'] at h1
  have hF := (LLFPF0013_even_moment D.L U hU hper (LLFPS2001InverseBirkhoff D.L Φ D.E θ)
    (hu ▸ smoothPeriodL2_coeFn D.L U hU hper) j).2
  rw [hF] at h1
  show (∑' k : ℤ, D.E k) * _ = _
  rw [← h1]
  field_simp

/-- **Net form.**  Along every net `eps_i ↓ 0` in the realized tail, `eps_i sum_a k_a^(2j) -> Q_(2j)(u_E)` for every `j >= 0`. -/
theorem LLFPS3032_good (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U D.L)
    (hu : LLFPS2001InverseBirkhoff D.L Φ D.E θ = smoothPeriodL2 D.L U hU hper) (j : ℕ)
    {ι : Type*} {l : Filter ι} (ε : ι → D.GoodEpsilon)
    (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ))) :
    Tendsto (fun i => (ε i).1 * ∑ a : Fin (D.count (ε i).1), (D.roots (ε i).1 (ε i).2.1 a) ^ (2 * j)) l
      (𝓝 (periodLocalCharge D.L U j)) := by
  have hmass : Tendsto (fun i => D.quantumMass (ε i).1) l (𝓝 D.mass) := D.quantumMass_tendsto.comp hε
  set q := LLFPS2009Q D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ) (∑' k : ℤ, D.E k) with hq
  have hint : Tendsto (fun i => ∫ t, (D.rootQuantile hM (ε i) t) ^ (2 * j) ∂unitMeasure) l
      (𝓝 (∫ t, q t ^ (2 * j) ∂(volume.restrict (Ioo (0 : ℝ) 1)))) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [mul_zero, pow_zero, integral_const, smul_eq_mul, mul_one]
      have e1 : unitMeasure.real univ = 1 := by
        simp [unitMeasure, Measure.real]
      have e2 : (volume.restrict (Ioo (0 : ℝ) 1)).real univ = 1 := by
        simp [Measure.real]
      rw [e1, e2]
      exact tendsto_const_nhds
    · have hn : 1 ≤ 2 * j := by omega
      have hr : (1 : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by exact_mod_cast hn
      obtain ⟨hqmem, hT⟩ := LLFPS3026_conditional_good Φ D hB θ hM ((2 * j : ℕ) : ℝ) hr ε hε
      rw [← source_unitMeasure_eq]
      refine LLFPCond_aux_S3032_tendsto_integral_pow (2 * j) hn ⟨j, by ring⟩ (fun i => ?_) hqmem ?_
      · rw [source_unitMeasure_eq]
        exact D.rootQuantile_memLp hM (ε i) _
      · refine hT.congr fun i => ?_
        rfl
  have hlim := hmass.mul hint
  rw [LLFPS3032_identify Φ D hB θ hM U hU hper hu j] at hlim
  refine hlim.congr fun i => ?_
  exact (LLFPS3032_finite_identity D hM (ε i) j).symm

/-- **`LLFP-S3-032` for a given smooth periodic representative.**  If `U` is a smooth `D.L`-periodic function with
`u_E = smoothPeriodL2 D.L U` (the smooth classical field), then for every `j >= 0`
`eps * sum_a k_a^(2j) -> Q_(2j)(u_E) = periodLocalCharge D.L U j` as `eps -> 0+`, and this limit is
`int r^(2j) sigma_E(dr)` (finite, F0-013). -/
theorem LLFPS3032_of_representative (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass)
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U D.L)
    (hu : LLFPS2001InverseBirkhoff D.L Φ D.E θ = smoothPeriodL2 D.L U hU hper) (j : ℕ) :
    Tendsto (evenRootMoment D j) (𝓝[>] (0 : ℝ)) (𝓝 (periodLocalCharge D.L U j)) ∧
      Integrable (fun r : ℝ => r ^ (2 * j)) (reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)) ∧
      ∫ r : ℝ, r ^ (2 * j) ∂(reflectedGapMeasure D.L (LLFPS2001InverseBirkhoff D.L Φ D.E θ)) =
        periodLocalCharge D.L U j := by
  refine ⟨?_, LLFPF0013_even_moment D.L U hU hper (LLFPS2001InverseBirkhoff D.L Φ D.E θ)
    (hu ▸ smoothPeriodL2_coeFn D.L U hU hper) j⟩
  have hrange : Set.range (Subtype.val : D.GoodEpsilon → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    rw [Subtype.range_coe_subtype]
    exact D.eventually_goodEpsilon hM
  refine (Filter.tendsto_comap'_iff hrange).1 ?_
  have h := LLFPS3032_good Φ D hB θ hM U hU hper hu j (l := Filter.comap (Subtype.val : D.GoodEpsilon → ℝ) (𝓝[>] (0 : ℝ)))
    id Filter.tendsto_comap
  refine h.congr fun ε => ?_
  simp only [Function.comp_apply, id_eq]
  exact (evenRootMoment_of_pos D j ε.2.1).symm

/-- **`LLFP-S3-032` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (whole contract passed as in S3-026; fields really used:
BK5 `sobolev` and BK6 `action`, through S2-001/S2-009/S3-026 and their parents; the moment step itself uses only the exact
F0-013, the exact `Actions.quantumMass_tendsto` and the `L^(2j)` convergence of S3-026).
For `D` the admissible action data, `M = sum_m E_m > 0`, arbitrary phases `theta`, `u_E = Phi_L^{-1}(z)`, `|z_{-m}|^2 = E_m`:
`u_E` is the circle class of a smooth `D.L`-periodic `U`, and for every integer `j >= 0`
`eps * sum_{a=1}^{N_eps} k_a^(2j) -> Q_(2j)(u_E) = periodLocalCharge D.L U j` as `eps -> 0+`
(`k_a` the exact ordered Bethe roots at scale `eps`, `evenRootMoment`). -/
theorem LLFPS3032_conditional (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) (hM : 0 < D.mass) :
    ∃ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U D.L),
      LLFPS2001InverseBirkhoff D.L Φ D.E θ = smoothPeriodL2 D.L U hU hper ∧
        ∀ j : ℕ, Tendsto (evenRootMoment D j) (𝓝[>] (0 : ℝ)) (𝓝 (periodLocalCharge D.L U j)) := by
  obtain ⟨U, hU, hper, hu⟩ := LLFPS2001_conditional_smoothPeriodL2 D.L Φ hB D.E D.nonnegative
    (fun s _ => D.polynomial_summable s) θ
  exact ⟨U, hU, hper, hu, fun j => (LLFPS3032_of_representative Φ D hB θ hM U hU hper hu j).1⟩

end Main

end LiebLiniger.FixedPeriod.Conditional
