/-
`LLFP-S3-016` (CONDITIONAL-tree node, support-only, no ledger credit): the logarithmic liminf inequality
(`sp:lem:liminf`, source l.531-545): along any strong-`L^2` compactness subsequence `q_ε -> f`,
`liminf_{ε↓0} F_ε(q_ε) >= F_{M,p}(f)`, including an infinite right side.

Objects (all concrete, from the accepted physical-quantile tree):
* `D : Actions` = period `L`, full weight coefficients `c`, admissible action sequence `E_m >= 0`; `M = D.mass = ∑ E_m > 0`.
* `ε i : D.GoodEpsilon` (`ε > 0`, `M/2 <= M_ε`), `q_ε = D.rootQuantile hM (ε i)` the equal-cell step function of the exact ordered
  Bethe roots, `p_ε = D.labelQuantile hM (ε i)` the equal-cell step function of the ordered labels `ξ_m` with multiplicities
  `n_m^ε = ⌊E_m/ε⌋`, `M_ε = D.quantumMass ε = ε N_ε`.
* `F_ε = D.discreteFunctional ε` (the literal source functional `(L/2)∫(f-p_ε)^2 - M_ε ∬ ℓ_ε(|f(t)-f(s)|)`).
* `F_{M,p} = LLFPS2011Functional D.L D.E` (S2-011 extended-real functional, `p = LLFPS2011P`) in the headline; the same
  statement with the accepted `limitFunctional` and `p = classicalLabel` in `LLFPS3016_liminf_unitL2`.
Proof (record skeleton): `ℓ_ε <= log max(·+ε, δ)` (S3-013); quadratic part (S3-012), truncated pair interaction (S3-014) and
`M_ε -> M` (S3-001) pass to the limit, giving `T_δ(f) <= liminf` for each `δ in (0,1]`; take the supremum over `δ` with
S3-015 (`F_{M,p}(f) = ⨆_δ T_δ(f)`).  No contract field.  Frozen SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
Aux names `LLFPCond_aux_S3016_*`, headlines `LLFPS3016_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3016Core
import LiebLiniger.FixedPeriod.Conditional.S3015Truncation

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles

section Bridge

theorem LLFPCond_aux_S3016_restrictedMass_lt (D : Actions) (m : ℤ) :
    D.restrictedMass (fun l => l < m) = ∑' l : Iio m, D.E l := by
  classical
  rw [Actions.restrictedMass, tsum_subtype (Iio m) D.E]
  congr 1
  funext k
  simp only [Set.indicator_apply, mem_Iio]

theorem LLFPCond_aux_S3016_restrictedMass_le (D : Actions) (m : ℤ) :
    D.restrictedMass (fun l => l ≤ m) = ∑' l : Iic m, D.E l := by
  classical
  rw [Actions.restrictedMass, tsum_subtype (Iic m) D.E]
  congr 1
  funext k
  simp only [Set.indicator_apply, mem_Iic]

/-- The physical label block `(M^{-1}∑_{l<m} E_l, M^{-1}∑_{l<=m} E_l)` is the S2 interval `J_m`. -/
theorem LLFPS3016_labelBlock_eq (D : Actions) (m : ℤ) : D.labelBlock m = LLFPS2009J D.E m := by
  unfold Actions.labelBlock LLFPS2009J Actions.leftEndpoint Actions.rightEndpoint
  rw [LLFPCond_aux_S3016_restrictedMass_lt, LLFPCond_aux_S3016_restrictedMass_le]
  simp only [Actions.mass, div_eq_inv_mul]

/-- The accepted classical label step function is the S2 step function `p`. -/
theorem LLFPS3016_classicalLabel_eq (D : Actions) (hM : 0 < D.mass) :
    D.classicalLabel hM = LLFPS2011P D.L D.E := by
  funext t
  unfold Actions.classicalLabel LLFPS2011P
  simp only [LLFPS3016_labelBlock_eq]
  rfl

theorem LLFPS3016_classicalLabel_memLp (D : Actions) (hM : 0 < D.mass) :
    MemLp (D.classicalLabel hM) 2 unitMeasure := by
  have h := (D.labelQuantile_Lr_tendsto hM 2 (by norm_num)).1
  rwa [ENNReal.ofReal_ofNat, source_unitMeasure_eq] at h

end Bridge

section Finite

/-- The root quantile `q_ε` as an element of `UnitL2`. -/
def LLFPS3016Q (D : Actions) (hM : 0 < D.mass) (e : D.GoodEpsilon) : UnitL2 :=
  (D.rootQuantile_memLp hM e 2).toLp (D.rootQuantile hM e)

/-- The label step function `p_ε` as an element of `UnitL2`. -/
def LLFPS3016P (D : Actions) (hM : 0 < D.mass) (e : D.GoodEpsilon) : UnitL2 :=
  (D.labelQuantile_memLp hM e 2).toLp (D.labelQuantile hM e)

/-- **Finite-`ε` lower bound.**  For every `ε` and `δ > 0`:
`(L/2)||q_ε - p_ε||^2 - M_ε ∬ log max(|q_ε(t)-q_ε(s)| + ε, δ) <= F_ε(q_ε)`. -/
theorem LLFPS3016_finite_lower (D : Actions) (hM : 0 < D.mass) (e : D.GoodEpsilon) {δ : ℝ} (hδ : 0 < δ) :
    quadraticPart D.L (LLFPS3016Q D hM e) (LLFPS3016P D hM e) -
        D.quantumMass e.1 * truncatedPairLog (LLFPS3016Q D hM e) e.1 δ ≤
      D.discreteFunctional e.1 (D.rootQuantile hM e) := by
  have hN := D.goodEpsilon_count_pos hM e
  have hint := LLFPCond_aux_S3016_ell_integral_le hN e.2.1 (D.roots e.1 e.2.1) hδ
  have hqm : 0 ≤ D.quantumMass e.1 := by
    rw [D.quantumMass_eq]
    exact mul_nonneg e.2.1.le (Nat.cast_nonneg _)
  unfold LLFPS3016Q LLFPS3016P
  rw [LLFPS3016_quadraticPart_toLp, LLFPS3016_truncatedPairLog_toLp (D.rootQuantile_memLp hM e 2)]
  unfold Actions.discreteFunctional
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hint hqm)

end Finite

section Limit

/-- **Truncated liminf** (record skeleton steps 1-2): for each `δ > 0`, the truncated limit functional is below the lower limit. -/
theorem LLFPS3016_truncated_le_liminf (D : Actions) (hM : 0 < D.mass) {ι : Type*} {l : Filter ι} [l.NeBot]
    (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure)
    (hq : Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) - f) 2 unitMeasure) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ((quadraticPart D.L (hf.toLp f) ((LLFPS3016_classicalLabel_memLp D hM).toLp (D.classicalLabel hM)) -
        D.mass * truncatedPairLog (hf.toLp f) 0 δ : ℝ) : EReal) ≤
      liminf (fun i => ((D.discreteFunctional (ε i).1 (D.rootQuantile hM (ε i)) : ℝ) : EReal)) l := by
  have hQ : Tendsto (fun i => LLFPS3016Q D hM (ε i)) l (𝓝 (hf.toLp f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [LLFPS3016Q, LLFPS3016_norm_toLp_sub] using hq
  have hP : Tendsto (fun i => LLFPS3016P D hM (ε i)) l
      (𝓝 ((LLFPS3016_classicalLabel_memLp D hM).toLp (D.classicalLabel hM))) := by
    have h1 := (D.labelQuantile_Lr_tendsto hM 2 (by norm_num)).2
    have h2 : Tendsto ε l (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) := tendsto_comap_iff.mpr hε
    have h3 := h1.comp h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, LLFPS3016P, ENNReal.ofReal_ofNat, source_unitMeasure_eq,
      LLFPS3016_norm_toLp_sub] using h3
  have hE0 : Tendsto (fun i => (ε i).1) l (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
  have hMε : Tendsto (fun i => D.quantumMass (ε i).1) l (𝓝 D.mass) :=
    D.quantumMass_tendsto.comp hε
  have hlim := (quadratic_part_tendsto D.L hQ hP).sub (mass_truncated_pair_log_tendsto hQ hE0 hMε hδ)
  have hlimE := (continuous_coe_real_ereal.tendsto _).comp hlim
  calc _ = liminf (fun i => ((quadraticPart D.L (LLFPS3016Q D hM (ε i)) (LLFPS3016P D hM (ε i)) -
          D.quantumMass (ε i).1 * truncatedPairLog (LLFPS3016Q D hM (ε i)) (ε i).1 δ : ℝ) : EReal)) l :=
        hlimE.liminf_eq.symm
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun i =>
        EReal.coe_le_coe_iff.mpr (LLFPS3016_finite_lower D hM (ε i) hδ))

end Limit

section Headline

/-- The truncated functional of S3-015 in the `UnitL2` carrier. -/
theorem LLFPS3016_truncated_eq (D : Actions) (hM : 0 < D.mass) {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) (δ : ℝ) :
    LLFPS3015Truncated D.L D.E f δ =
      quadraticPart D.L (hf.toLp f) ((LLFPS3016_classicalLabel_memLp D hM).toLp (D.classicalLabel hM)) -
        D.mass * truncatedPairLog (hf.toLp f) 0 δ := by
  unfold LLFPS3015Truncated
  rw [LLFPS3016_quadraticPart_toLp, LLFPS3016_truncatedPairLog_toLp hf, LLFPS3016_classicalLabel_eq]
  have hsq : LLFPS2005UnitSquare = unitMeasure.prod unitMeasure := by
    unfold LLFPS2005UnitSquare
    rw [source_unitMeasure_eq]
  rw [hsq, source_unitMeasure_eq]
  simp only [add_zero, truncatedLog]
  rfl

/-- **LLFP-S3-016 (headline).**  `D` is the concrete physical action datum; `ε i` a good-`ε` net along `l` with `ε → 0+`;
`q_ε = rootQuantile` the exact Bethe-root equal-cell step function; `q_ε → f` strongly in `L^2(0,1)`.  Then
`F_{M,p}(f) <= liminf F_ε(q_ε)` in `EReal` (the left side may be `+∞`).  Neither monotonicity of `f` nor any
contract field is needed. -/
theorem LLFPS3016_liminf (D : Actions) (hM : 0 < D.mass) {ι : Type*} {l : Filter ι} [l.NeBot]
    (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hq : Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) - f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) l (𝓝 0)) :
    LLFPS2011Functional D.L D.E f ≤
      liminf (fun i => ((D.discreteFunctional (ε i).1 (D.rootQuantile hM (ε i)) : ℝ) : EReal)) l := by
  have hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / D.L) ^ 2) ^ s * D.E m) :=
    fun s _ => D.polynomial_summable s
  have key := (LLFPS3015_limitFunctional_eq_sup_truncated D.L D.period_pos D.E D.nonnegative hMom hM f hf).2.2
  have hf' : MemLp f 2 unitMeasure := by rwa [source_unitMeasure_eq] at hf
  have hq' : Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) - f) 2 unitMeasure) l (𝓝 0) := by
    rwa [source_unitMeasure_eq] at hq
  rw [key]
  refine iSup₂_le fun δ hδ => ?_
  rw [LLFPS3016_truncated_eq D hM hf' δ]
  exact LLFPS3016_truncated_le_liminf D hM ε hε hf' hq' hδ.1

/-- The same inequality for the accepted-carrier extended functional `limitFunctional` (`ExtendedLogFunctional`), with
`p = classicalLabel` as an element of `UnitL2`. -/
theorem LLFPS3016_liminf_unitL2 (D : Actions) (hM : 0 < D.mass) {ι : Type*} {l : Filter ι} [l.NeBot]
    (ε : ι → D.GoodEpsilon) (hε : Tendsto (fun i => (ε i).1) l (𝓝[>] (0 : ℝ)))
    {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure)
    (hq : Tendsto (fun i => lpNorm (D.rootQuantile hM (ε i) - f) 2 unitMeasure) l (𝓝 0)) :
    limitFunctional D.L D.mass (hf.toLp f) ((LLFPS3016_classicalLabel_memLp D hM).toLp (D.classicalLabel hM)) ≤
      liminf (fun i => ((D.discreteFunctional (ε i).1 (D.rootQuantile hM (ε i)) : ℝ) : EReal)) l := by
  rw [limitFunctional_eq_iSup_truncatedIntegral _ _ _ _ hM]
  refine iSup₂_le fun δ hδ => ?_
  have := LLFPS3016_truncated_le_liminf D hM ε hε hf hq hδ.1
  simpa only [truncatedPairLog, pairLogKernel, add_zero, truncatedLog] using this

/-- **Compactness form** (source: "along any strong-`L^2` compactness subsequence"): every sequence `ε_n ↓ 0` has a subsequence
along which `q_ε` converges a.e. and strongly in `L^2` to a nondecreasing `f ∈ L^2(0,1)` (S3-011), and along it
`F_{M,p}(f) <= liminf F_ε(q_ε)`. -/
theorem LLFPS3016_liminf_of_compactness (D : Actions) (hM : 0 < D.mass) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ))) :
    ∃ (φ : ℕ → ℕ) (f : ℝ → ℝ) (hgood : ∀ n, 0 < ε (φ n) ∧ D.mass / 2 ≤ D.quantumMass (ε (φ n))),
      StrictMono φ ∧ MonotoneOn f (Ioo (0 : ℝ) 1) ∧ MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun n => lpNorm (D.rootQuantile hM ⟨ε (φ n), hgood n⟩ - f) 2
        (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 (0 : ℝ)) ∧
      LLFPS2011Functional D.L D.E f ≤
        liminf (fun n => ((D.discreteFunctional (ε (φ n)) (D.rootQuantile hM ⟨ε (φ n), hgood n⟩) : ℝ) : EReal))
          atTop := by
  obtain ⟨φ, f, hgood, hφ, hmono, hmem, -, hstrong⟩ := D.rootQuantile_subsequence hM ε hε
  refine ⟨φ, f, hgood, hφ, hmono, hmem, hstrong, ?_⟩
  exact LLFPS3016_liminf D hM (fun n => (⟨ε (φ n), hgood n⟩ : D.GoodEpsilon))
    (hε.comp hφ.tendsto_atTop) hmem hstrong

end Headline

end LiebLiniger.FixedPeriod.Conditional
