/-
`LLFP-S3-023` (CONDITIONAL-tree node, support-only, no ledger credit), GENERIC core: the cell-average recovery inequality
(`sp:lem:recovery`, source l.553-600)
`limsup_{ε↓0} F_ε(q̄_ε) <= (L/2)‖q - p‖² - M ∬ log|q(t) - q(s)|`, with `q̄_ε = A_{N_ε} q`, `N_ε = D.count ε = ∑_m ⌊E_m/ε⌋`,
`F_ε = D.discreteFunctional ε` (the literal source functional on the physical Bethe cells), `p = LLFPS2011P`.

`q : ℝ → ℝ` is an arbitrary function with: `q ∈ L²(0,1)`, `log|q(t) - q(s)|` integrable on `(0,1)²`, and the per-pair Jensen/log bound
`N² ∫_{C_a} ∫_{C_b} log|q(t) - q(s)| <= ℓ_ε(|q̄_a - q̄_b|)` for `a ≠ b` (the proved S3-020 inequality; hypothesis `hjen`).
The theorem uses: S3-001 (`quantumMass_tendsto`), S3-005 (`labelQuantile_Lr_tendsto`), S3-006 (`cellFunctional`, `ℓ_ε(0) = log ε - 1`),
S3-012 (`quadratic_part_tendsto`), S3-018 (`LLFPS3018_recovery_of_memLp`), S3-021 (`LLFPS3021_diagonal_tendsto_zero`) and the S3-022 content
`ε(log ε - 1) -> 0` (re-proved here from continuity of `x log x`).  No contract field.  Names `LLFPS3023_*`, aux `LLFPCond_aux_S3023_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3023Cells

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter Function
open scoped Topology ENNReal
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.VariationalLimitCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles

section Bridges

/-- `N_ε = D.count ε = ∑_m ⌊E_m/ε⌋` (the `LLFPS3018NEps` of the S3 conditional nodes), for `ε > 0`. -/
theorem LLFPS3023_count_eq (D : Actions) {ε : ℝ} (_hε : 0 < ε) : D.count ε = LLFPS3018NEps D.E ε := by
  rw [Actions.count_eq_particleNumber, particleNumber]
  unfold LLFPS3018NEps
  symm
  apply tsum_eq_sum
  intro m hm
  have h : m ∉ {m | occupation ε D.E m ≠ 0} := by
    intro hm'
    exact hm ((Set.Finite.mem_toFinset _).mpr hm')
  exact not_not.mp h

/-- `p_ε = step (labels ε) -> p` in `L²(0,1)` along `ε -> 0+` (S3-005, transferred from the good-`ε` subtype). -/
theorem LLFPS3023_label_tendsto (D : Actions) (hM : 0 < D.mass) :
    Tendsto (fun ε : ℝ => lpNorm (step (D.labels ε) - D.classicalLabel hM) 2 unitMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (D.labelQuantile_Lr_tendsto hM 2 (by norm_num)).2
  have hrange : Set.range (Subtype.val : D.GoodEpsilon → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [D.eventually_goodEpsilon hM] with ε hε
    exact ⟨⟨ε, hε⟩, rfl⟩
  have h' : Tendsto (fun e : D.GoodEpsilon => lpNorm (step (D.labels e.1) - D.classicalLabel hM) 2 unitMeasure)
      (Filter.comap (Subtype.val : D.GoodEpsilon → ℝ) (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [Actions.labelQuantile, ENNReal.ofReal_ofNat, source_unitMeasure_eq] using h
  exact (tendsto_comap'_iff (i := (Subtype.val : D.GoodEpsilon → ℝ)) hrange).mp h'

/-- `ε (log ε - 1) -> 0` as `ε -> 0+` (the S3-022 content). -/
theorem LLFPS3023_eps_log_tendsto : Tendsto (fun ε : ℝ => ε * (Real.log ε - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (𝓝 0) := by
    have := Real.continuous_mul_log.tendsto 0
    simpa using this
  have h2 : Tendsto (fun ε : ℝ => ε * Real.log ε - ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (h1.mono_left nhdsWithin_le_nhds).sub (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    simpa using this
  refine h2.congr fun ε => ?_
  ring

end Bridges

section Quadratic

/-- `(L/2) ∫ (A_{N_ε} q - p_ε)² -> (L/2) ∫ (q - p)²` (S3-018 for `A_{N_ε} q`, S3-005 for `p_ε`, S3-012). -/
theorem LLFPS3023_quadratic_tendsto (D : Actions) (hM : 0 < D.mass) {Q : ℝ → ℝ} (hQ : MemLp Q 2 unitMeasure) :
    Tendsto (fun ε : ℝ => D.L / 2 * ∫ t, (openCellAverage (D.count ε) Q t - step (D.labels ε) t) ^ 2 ∂unitMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (D.L / 2 * ∫ t, (Q t - D.classicalLabel hM t) ^ 2 ∂unitMeasure)) := by
  have hcl : MemLp (D.classicalLabel hM) 2 unitMeasure := LLFPS3016_classicalLabel_memLp D hM
  have hqm : ∀ ε : ℝ, MemLp (openCellAverage (D.count ε) Q) 2 unitMeasure := fun ε => by
    rw [← source_unitMeasure_eq]
    exact openCellAverage_memLp _ _
  have hpm : ∀ ε : ℝ, MemLp (step (D.labels ε)) 2 unitMeasure := fun ε => step_memLp _ 2
  have hQ' : MemLp Q 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by rwa [source_unitMeasure_eq]
  have h18 := LLFPS3018_recovery_of_memLp D.nonnegative D.mass_summable hM hQ'
  have h18' : Tendsto (fun ε : ℝ => lpNorm (openCellAverage (D.count ε) Q - Q) 2 unitMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine h18.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [LLFPS3023_count_eq D hε, LLFPS3018Unit, source_unitMeasure_eq]
  have ha : Tendsto (fun ε : ℝ => (hqm ε).toLp (openCellAverage (D.count ε) Q)) (𝓝[>] (0 : ℝ)) (𝓝 (hQ.toLp Q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [LLFPS3016_norm_toLp_sub (hqm _) hQ] using h18'
  have hb : Tendsto (fun ε : ℝ => (hpm ε).toLp (step (D.labels ε))) (𝓝[>] (0 : ℝ)) (𝓝 (hcl.toLp (D.classicalLabel hM))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [LLFPS3016_norm_toLp_sub (hpm _) hcl] using LLFPS3023_label_tendsto D hM
  have := quadratic_part_tendsto D.L ha hb
  simpa only [LLFPS3016_quadraticPart_toLp D.L (hqm _) (hpm _), LLFPS3016_quadraticPart_toLp D.L hQ hcl] using this

end Quadratic

section Core

/-- **The generic recovery inequality** (`sp:lem:recovery`, `sp:eq:recovery`).  See the file header for the hypotheses. -/
theorem LLFPS3023_core (D : Actions) (hM : 0 < D.mass) (Q : ℝ → ℝ)
    (hQ2 : MemLp Q 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hlog : Integrable (fun z : ℝ × ℝ => Real.log |Q z.1 - Q z.2|) LLFPS2005UnitSquare)
    (hjen : ∀ (ε : ℝ), 0 < ε → ∀ (N : ℕ) (a b : Fin N), a ≠ b →
      (N : ℝ) ^ 2 * ∫ t in openCell N a, ∫ s in openCell N b, Real.log |Q t - Q s| ≤
        ell ε |(N : ℝ) * (∫ t in openCell N a, Q t) - (N : ℝ) * ∫ s in openCell N b, Q s|) :
    limsup (fun ε : ℝ => ((D.discreteFunctional ε (openCellAverage (D.count ε) Q) : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      ((D.L / 2 * (∫ t in Ioo (0 : ℝ) 1, (Q t - LLFPS2011P D.L D.E t) ^ 2) -
        D.mass * ∫ z, Real.log |Q z.1 - Q z.2| ∂LLFPS2005UnitSquare : ℝ) : EReal) := by
  have hQ : MemLp Q 2 unitMeasure := by rwa [source_unitMeasure_eq] at hQ2
  set G : ℝ := ∫ z, Real.log |Q z.1 - Q z.2| ∂LLFPS2005UnitSquare with hG
  -- the diagonal-cell integrals along `N_ε = D.count ε`
  set Dint : ℝ → ℝ := fun ε => ∫ z in LLFPS3021DiagonalCells (D.count ε), Real.log |Q z.1 - Q z.2| with hDint
  set Bd : ℝ → ℝ := fun ε => D.L / 2 * (∫ t, (openCellAverage (D.count ε) Q t - step (D.labels ε) t) ^ 2 ∂unitMeasure) -
    ε * (Real.log ε - 1) - D.quantumMass ε * (G - Dint ε) with hBd
  -- finite-`ε` inequality
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < D.count ε := by
    filter_upwards [self_mem_nhdsWithin,
      (LLFPS3018_NEps_tendsto_atTop D.nonnegative D.mass_summable hM).eventually (eventually_gt_atTop 0)] with ε hε hp
    rwa [LLFPS3023_count_eq D hε]
  have hfin : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ((D.discreteFunctional ε (openCellAverage (D.count ε) Q) : ℝ) : EReal) ≤ ((Bd ε : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin, hpos] with ε hε hN
    have hε' : 0 < ε := hε
    refine EReal.coe_le_coe_iff.mpr ?_
    have h1 := LLFPS3023_cellFunctional_le hN hε' D.L (D.labels ε) Q
      (fun a b => ∫ t in openCell (D.count ε) a, ∫ s in openCell (D.count ε) b, Real.log |Q t - Q s|)
      (fun a b hab => hjen ε hε' (D.count ε) a b hab)
    have h2 := LLFPS3023_offdiag_sum hN hlog
    simp only at h2
    rw [D.discreteFunctional_eq_cellFunctional]
    simp only [hBd, hDint, D.quantumMass_eq]
    rw [hG, ← h2]
    exact h1
  -- the limit of the bound
  have hA := LLFPS3023_quadratic_tendsto D hM hQ
  have hE := LLFPS3023_eps_log_tendsto
  have hMq := D.quantumMass_tendsto
  have hD0 : Tendsto Dint (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := LLFPS3021_diagonal_tendsto_zero (E := D.E) D.nonnegative D.mass_summable hM (g := fun z : ℝ × ℝ => Real.log |Q z.1 - Q z.2|) hlog
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [hDint, LLFPS3023_count_eq D hε]
  have hBdT : Tendsto Bd (𝓝[>] (0 : ℝ))
      (𝓝 (D.L / 2 * (∫ t, (Q t - D.classicalLabel hM t) ^ 2 ∂unitMeasure) - 0 - D.mass * (G - 0))) :=
    (hA.sub hE).sub (hMq.mul ((tendsto_const_nhds (x := G)).sub hD0))
  have hR : D.L / 2 * (∫ t, (Q t - D.classicalLabel hM t) ^ 2 ∂unitMeasure) - 0 - D.mass * (G - 0) =
      D.L / 2 * (∫ t in Ioo (0 : ℝ) 1, (Q t - LLFPS2011P D.L D.E t) ^ 2) - D.mass * G := by
    rw [LLFPS3016_classicalLabel_eq D hM, source_unitMeasure_eq]
    ring
  rw [hR] at hBdT
  calc limsup (fun ε : ℝ => ((D.discreteFunctional ε (openCellAverage (D.count ε) Q) : ℝ) : EReal)) (𝓝[>] (0 : ℝ))
      ≤ limsup (fun ε : ℝ => ((Bd ε : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := limsup_le_limsup hfin
    _ = _ := ((continuous_coe_real_ereal.tendsto _).comp hBdT).limsup_eq

end Core

end LiebLiniger.FixedPeriod.Conditional
