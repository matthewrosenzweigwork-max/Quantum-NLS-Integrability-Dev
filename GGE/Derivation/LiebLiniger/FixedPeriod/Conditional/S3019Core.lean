/-
`LLFP-S3-019` (support-only, not rooted, no ledger credit), CONTRACT-FREE core: "classical quantile cell averages are strictly ordered".
Frozen source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`, `sp:lem:recovery` (l.553-554, the sentence
"These cell averages are strictly increasing, since the probability with quantile `q` is atomless").

Statement.  Let `mu` be an atomless Borel probability measure on `R` (`NullSingletonClass`) with increasing quantile `q = LLFPS2009Quantile mu`
and `q` integrable on `(0,1)` (in the spectral application `q in L^2(0,1)`, S2-009).  For `N` and the literal open cells
`C_a = ((a-1)/N, a/N)` (`CellAveragingCandidate.openCell N i`, cell `i = a - 1 : Fin N`), if `a < b` are two distinct cells then
`N * int_{C_a} q < N * int_{C_b} q`, i.e. `(A_N q)|_{C_a} < (A_N q)|_{C_b}`; hence `A_N q` is an ordered (`CellMonotone`) equal-cell step function.
No contract field, no spectral object.  Proof: monotonicity gives `A_a <= q(c) <= A_b` at the common endpoint `c = a/N` (for the lower cell);
equality `A_a = A_b` would force `q = q(c)` a.e. on `C_a`, hence `mu {q(c)} >= 1/N > 0`, contradicting atomlessness (`q_* Leb|(0,1) = mu`).
(This is the record's proof skeleton with the product-measure step replaced by its one-dimensional core: atomlessness of `mu`.)
Names `LLFPS3019_*`, aux `LLFPCond_aux_S3019_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2009Quantile
import LiebLiniger.FixedPeriod.CellAveraging
import LiebLiniger.FixedPeriod.DiscreteVariationalFunctional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter ProbabilityTheory
open LiebLiniger.FixedPeriod.CellAveragingCandidate
open LiebLiniger.FixedPeriod.DiscreteVariational
open LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped ENNReal

theorem LLFPCond_aux_S3019_pos {N : ℕ} (i : Fin N) : (0 : ℝ) < N :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))

/-- Open cells lie in `(0,1)`. -/
theorem LLFPCond_aux_S3019_subset_unit {N : ℕ} (i : Fin N) : openCell N i ⊆ Ioo (0 : ℝ) 1 := by
  have hN := LLFPCond_aux_S3019_pos i
  intro x hx
  have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN.le
  have hle : (((i : ℕ) : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN]
    exact_mod_cast Nat.succ_le_of_lt i.2
  exact ⟨h0.trans_lt hx.1, hx.2.trans_le hle⟩

theorem LLFPCond_aux_S3019_volume {N : ℕ} (i : Fin N) : volume (openCell N i) = ENNReal.ofReal (1 / (N : ℝ)) := by
  have hN := LLFPCond_aux_S3019_pos i
  rw [openCell, Real.volume_Ioo]
  congr 1
  field_simp
  ring

theorem LLFPCond_aux_S3019_volume_real {N : ℕ} (i : Fin N) : volume.real (openCell N i) = 1 / (N : ℝ) := by
  have hN := LLFPCond_aux_S3019_pos i
  rw [Measure.real, LLFPCond_aux_S3019_volume, ENNReal.toReal_ofReal (by positivity)]

theorem LLFPCond_aux_S3019_integrableOn {N : ℕ} (i : Fin N) {q : ℝ → ℝ}
    (hq : Integrable q (volume.restrict (Ioo (0 : ℝ) 1))) : IntegrableOn q (openCell N i) volume :=
  hq.mono_measure (Measure.restrict_mono (LLFPCond_aux_S3019_subset_unit i) le_rfl)

/-- On an open cell, the open-cell averaging function takes the cell's average value. -/
theorem LLFPS3019_openCellAverage_on_openCell {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (i : Fin N) {x : ℝ}
    (hx : x ∈ openCell N i) : openCellAverage N f x = (N : ℝ) * ∫ t in openCell N i, f t := by
  classical
  rw [openCellAverage, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    apply Set.indicator_of_notMem
    intro hxj
    exact Set.disjoint_left.mp (cells_pairwise_disjoint hN hji) (Ioo_subset_Ioc_self hxj) (Ioo_subset_Ioc_self hx)
  · simp

/-- **Core inequality.**  An atomless law's quantile cannot be a.e. constant on a cell. -/
theorem LLFPCond_aux_S3019_not_ae_const (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {N : ℕ} (i : Fin N) (x : ℝ) :
    ¬ (∀ᵐ t ∂(volume.restrict (openCell N i)), LLFPS2009Quantile μ t = x) := by
  intro hae
  have hq := LLFPS2009_quantile_measurable μ
  have hN := LLFPCond_aux_S3019_pos i
  have hs : MeasurableSet (openCell N i) := measurableSet_Ioo
  have h1 : ∀ᵐ t ∂volume, t ∈ openCell N i → t ∈ LLFPS2009Quantile μ ⁻¹' {x} ∩ Ioo (0 : ℝ) 1 := by
    filter_upwards [(ae_restrict_iff' hs).1 hae] with t ht hti
    exact ⟨ht hti, LLFPCond_aux_S3019_subset_unit i hti⟩
  have h2 : volume (openCell N i) ≤ volume (LLFPS2009Quantile μ ⁻¹' {x} ∩ Ioo (0 : ℝ) 1) :=
    measure_mono_ae h1
  have h3 : μ {x} = (volume.restrict (Ioo (0 : ℝ) 1)) (LLFPS2009Quantile μ ⁻¹' {x}) := by
    conv_lhs => rw [← LLFPS2009_quantile_map μ]
    rw [Measure.map_apply hq (measurableSet_singleton x)]
  rw [Measure.restrict_apply' measurableSet_Ioo] at h3
  have h4 : volume (openCell N i) ≤ μ {x} := h3 ▸ h2
  rw [measure_singleton, LLFPCond_aux_S3019_volume] at h4
  have : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  exact absurd h4 (not_le.mpr (ENNReal.ofReal_pos.mpr this))

/-- **`LLFP-S3-019` core (strict ordering of two cell averages).**  For an atomless Borel probability measure `mu` whose quantile
`q` is integrable on `(0,1)`, and two cells `a < b`, `N * int_{C_a} q < N * int_{C_b} q`. -/
theorem LLFPS3019_cell_average_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hq : Integrable (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1)))
    {N : ℕ} {a b : Fin N} (hab : a < b) :
    (N : ℝ) * ∫ t in openCell N a, LLFPS2009Quantile μ t <
      (N : ℝ) * ∫ t in openCell N b, LLFPS2009Quantile μ t := by
  set q := LLFPS2009Quantile μ with hqdef
  have hN := LLFPCond_aux_S3019_pos a
  have hmono := LLFPS2009_quantile_monotoneOn μ
  have hba : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
  have hbN : ((b : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt b.2
  -- the common endpoint c = (a+1)/N
  set c : ℝ := (((a : ℕ) : ℝ) + 1) / (N : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [hc, div_lt_one hN]
    linarith
  have hcm : c ∈ Ioo (0 : ℝ) 1 := ⟨hc0, hc1⟩
  have hint_a := LLFPCond_aux_S3019_integrableOn a hq
  have hint_b := LLFPCond_aux_S3019_integrableOn b hq
  have hlen : volume.real (openCell N a) = 1 / (N : ℝ) := LLFPCond_aux_S3019_volume_real a
  have hlen_b : volume.real (openCell N b) = 1 / (N : ℝ) := LLFPCond_aux_S3019_volume_real b
  have hsa : MeasurableSet (openCell N a) := measurableSet_Ioo
  have hsb : MeasurableSet (openCell N b) := measurableSet_Ioo
  -- q ≤ q c on C_a
  have hle_a : ∀ t ∈ openCell N a, q t ≤ q c := fun t ht =>
    hmono (LLFPCond_aux_S3019_subset_unit a ht) hcm ht.2.le
  have hge_b : ∀ s ∈ openCell N b, q c ≤ q s := fun s hs => by
    refine hmono hcm (LLFPCond_aux_S3019_subset_unit b hs) ?_
    have : c ≤ ((b : ℕ) : ℝ) / (N : ℝ) := by
      rw [hc]; exact div_le_div_of_nonneg_right hba hN.le
    exact this.trans hs.1.le
  have hA : (N : ℝ) * ∫ t in openCell N a, q t ≤ q c := by
    have h := setIntegral_mono_on hint_a (integrableOn_const (by simp [openCell, Real.volume_Ioo])) hsa hle_a
    rw [setIntegral_const, hlen, smul_eq_mul] at h
    calc (N : ℝ) * ∫ t in openCell N a, q t ≤ (N : ℝ) * (1 / (N : ℝ) * q c) := by gcongr
      _ = q c := by field_simp
  have hB : q c ≤ (N : ℝ) * ∫ t in openCell N b, q t := by
    have h := setIntegral_mono_on (integrableOn_const (by simp [openCell, Real.volume_Ioo])) hint_b hsb hge_b
    rw [setIntegral_const, hlen_b, smul_eq_mul] at h
    calc q c = (N : ℝ) * (1 / (N : ℝ) * q c) := by field_simp
      _ ≤ (N : ℝ) * ∫ t in openCell N b, q t := by gcongr
  refine lt_of_le_of_ne (hA.trans hB) ?_
  intro heq
  have hAeq : (N : ℝ) * ∫ t in openCell N a, q t = q c := le_antisymm hA (heq ▸ hB)
  -- then q = q c a.e. on C_a
  apply LLFPCond_aux_S3019_not_ae_const μ a (q c)
  have hconst : IntegrableOn (fun _ : ℝ => q c) (openCell N a) volume :=
    integrableOn_const (by simp [openCell, Real.volume_Ioo])
  have hdiff : ∫ t in openCell N a, (q c - q t) = 0 := by
    rw [integral_sub hconst hint_a, setIntegral_const, hlen, smul_eq_mul]
    have : ∫ t in openCell N a, q t = q c / (N : ℝ) := by
      field_simp
      linarith
    rw [this]
    field_simp
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (openCell N a)] fun t => q c - q t := by
    filter_upwards [ae_restrict_mem hsa] with t ht
    simpa using hle_a t ht
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn (hconst.sub hint_a)).1 hdiff
  filter_upwards [h0] with t ht
  have : q c - q t = 0 := ht
  linarith

/-- **`LLFP-S3-019` (record head).**  `a ↦ N * int_{C_a} q` is strictly increasing on `Fin N`. -/
theorem LLFPS3019_quantile_cell_averages_strictMono (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hq : Integrable (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1))) (N : ℕ) :
    StrictMono (fun a : Fin N => (N : ℝ) * ∫ t in openCell N a, LLFPS2009Quantile μ t) :=
  fun _ _ hab => LLFPS3019_cell_average_lt μ hq hab

/-- **Function form.**  For cells `a < b`, `A_N q|_{C_a} < A_N q|_{C_b}` (pointwise on the open cells). -/
theorem LLFPS3019_openCellAverage_lt (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hq : Integrable (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1)))
    {N : ℕ} {a b : Fin N} (hab : a < b) {t s : ℝ} (ht : t ∈ openCell N a) (hs : s ∈ openCell N b) :
    openCellAverage N (LLFPS2009Quantile μ) t < openCellAverage N (LLFPS2009Quantile μ) s := by
  have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact a.elim0)
  rw [LLFPS3019_openCellAverage_on_openCell hN _ a ht, LLFPS3019_openCellAverage_on_openCell hN _ b hs]
  exact LLFPS3019_cell_average_lt μ hq hab

/-- **"Hence `bar q` is an admissible ordered step function."**  `A_N q` is a nondecreasing equal-cell step function
(`CellMonotone N`, the S3-006 domain of `F_eps`): the cell values are strictly increasing and `A_N q = step x` a.e. on `(0,1]`. -/
theorem LLFPS3019_cellMonotone (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hq : Integrable (LLFPS2009Quantile μ) (volume.restrict (Ioo (0 : ℝ) 1))) (N : ℕ) :
    CellMonotone N (openCellAverage N (LLFPS2009Quantile μ)) := by
  refine ⟨fun a : Fin N => (N : ℝ) * ∫ t in openCell N a, LLFPS2009Quantile μ t,
    (LLFPS3019_quantile_cell_averages_strictMono μ hq N).monotone, ?_⟩
  have h1 : openCellAverage N (LLFPS2009Quantile μ) =ᵐ[volume] cellAverage N (LLFPS2009Quantile μ) :=
    openCellAverage_ae_eq N _
  have h2 : (step fun a : Fin N => (N : ℝ) * ∫ t in openCell N a, LLFPS2009Quantile μ t) =
      cellAverage N (LLFPS2009Quantile μ) := by
    funext x
    simp only [step, cellAverage]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ∫ t in openCell N i, LLFPS2009Quantile μ t = ∫ t in cell N i, LLFPS2009Quantile μ t :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hi]
  rw [h2]
  exact ae_restrict_of_ae h1

end LiebLiniger.FixedPeriod.Conditional
