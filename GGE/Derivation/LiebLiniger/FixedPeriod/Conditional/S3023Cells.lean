/-
`LLFP-S3-023` (CONDITIONAL-tree node, support-only, no ledger credit), CONTRACT-FREE cell layer: the finite-`ε` summation of the
recovery inequality (`sp:lem:recovery`, source l.555-600).

For `N > 0` and open cells `C_a = openCell N a`:
* `LLFPS3023_integral_unitSquare`   `∬_{(0,1)^2} g = ∑_{a,b} ∫_{C_a} ∫_{C_b} g`   (any `g` integrable on the unit square);
* `LLFPS3023_integral_diagonal`     `∬_{D_N} g = ∑_a ∫_{C_a} ∫_{C_a} g`,  `D_N = ⋃_a C_a × C_a`;
* `LLFPS3023_cellFunctional_le`     the finite-`ε` inequality: from the per-pair Jensen/log bounds `N² T_{ab} ≤ ℓ_ε(|q̄_a - q̄_b|)`
  (`a ≠ b`), `F_ε(A_N q) ≤ (L/2)‖A_N q - p‖² - ε(log ε - 1) - ε N ∑_{a ≠ b} T_{ab}` (the exact diagonal term `ε(log ε - 1)`
  restored by S3-006's `ℓ_ε(0) = log ε - 1`).
No hypothesis beyond the stated ones; no contract field.  Names `LLFPS3023_*`, aux `LLFPCond_aux_S3023_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S3016Liminf
import LiebLiniger.FixedPeriod.Conditional.S3019Core
import LiebLiniger.FixedPeriod.Conditional.S3021Core
import LiebLiniger.FixedPeriod.Conditional.S3018Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter Function
open scoped Topology ENNReal
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.CellAveragingCandidate
  LiebLiniger.FixedPeriod.DiscreteVariational LiebLiniger.FixedPeriod.PhysicalQuantiles

section Decomposition

theorem LLFPCond_aux_S3023_unitSquare_eq :
    LLFPS2005UnitSquare = (volume : Measure (ℝ × ℝ)).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  unfold LLFPS2005UnitSquare
  have h : (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) = (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [h, Measure.prod_restrict, ← Measure.volume_eq_prod]

theorem LLFPCond_aux_S3023_iUnion_prod {N : ℕ} (hN : 0 < N) :
    (⋃ p : Fin N × Fin N, cell N p.1 ×ˢ cell N p.2) = Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
  ext z
  simp only [mem_iUnion, mem_prod, Prod.exists]
  constructor
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨cell_subset_unit hN a ha, cell_subset_unit hN b hb⟩
  · rintro ⟨h1, h2⟩
    rw [← iUnion_cells hN] at h1 h2
    obtain ⟨a, ha⟩ := mem_iUnion.mp h1
    obtain ⟨b, hb⟩ := mem_iUnion.mp h2
    exact ⟨a, b, ha, hb⟩

theorem LLFPCond_aux_S3023_pairs_disjoint {N : ℕ} (hN : 0 < N) :
    Pairwise (Disjoint on fun p : Fin N × Fin N => cell N p.1 ×ˢ cell N p.2) := by
  intro p q hpq
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
  apply hpq
  have e1 : p.1 = q.1 := by
    by_contra h
    exact Set.disjoint_left.mp (cells_pairwise_disjoint hN h) h1 h3
  have e2 : p.2 = q.2 := by
    by_contra h
    exact Set.disjoint_left.mp (cells_pairwise_disjoint hN h) h2 h4
  exact Prod.ext e1 e2

theorem LLFPCond_aux_S3023_diag_disjoint {N : ℕ} (hN : 0 < N) :
    Pairwise (Disjoint on fun a : Fin N => openCell N a ×ˢ openCell N a) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨h1, _⟩ ⟨h3, _⟩
  exact Set.disjoint_left.mp (cells_pairwise_disjoint hN hab) (Ioo_subset_Ioc_self h1) (Ioo_subset_Ioc_self h3)

theorem LLFPCond_aux_S3023_openCell_ae (N : ℕ) (a : Fin N) : openCell N a =ᵐ[volume] cell N a :=
  Ioo_ae_eq_Ioc

/-- `∬_{(0,1)^2} g = ∑_{a,b} ∫_{C_a} ∫_{C_b} g` for the open cells of `N > 0` equal cells. -/
theorem LLFPS3023_integral_unitSquare {N : ℕ} (hN : 0 < N) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g LLFPS2005UnitSquare) :
    ∫ z, g z ∂LLFPS2005UnitSquare =
      ∑ a : Fin N, ∑ b : Fin N, ∫ t in openCell N a, ∫ s in openCell N b, g (t, s) := by
  rw [LLFPCond_aux_S3023_unitSquare_eq] at hg ⊢
  rw [← LLFPCond_aux_S3023_iUnion_prod hN]
  have hint : ∀ p : Fin N × Fin N, IntegrableOn g (cell N p.1 ×ˢ cell N p.2) volume := fun p =>
    hg.mono_measure (Measure.restrict_mono (by
      rw [LLFPCond_aux_S3023_iUnion_prod hN |>.symm]
      exact subset_iUnion (fun p : Fin N × Fin N => cell N p.1 ×ˢ cell N p.2) p) le_rfl)
  rw [integral_iUnion_fintype (s := fun p : Fin N × Fin N => cell N p.1 ×ˢ cell N p.2)
    (fun p => measurableSet_Ioc.prod measurableSet_Ioc)
    (LLFPCond_aux_S3023_pairs_disjoint hN) hint, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∫ z in cell N a ×ˢ cell N b, g z ∂(volume : Measure (ℝ × ℝ)) =
      ∫ t in cell N a, ∫ s in cell N b, g (t, s) :=
    setIntegral_prod (μ := volume) (ν := volume) g (hint (a, b))
  rw [h1]
  have h2 : (fun t : ℝ => ∫ s in cell N b, g (t, s)) = fun t => ∫ s in openCell N b, g (t, s) := by
    funext t
    exact setIntegral_congr_set (LLFPCond_aux_S3023_openCell_ae N b).symm
  rw [h2]
  exact setIntegral_congr_set (LLFPCond_aux_S3023_openCell_ae N a).symm

/-- `∬_{D_N} g = ∑_a ∫_{C_a} ∫_{C_a} g`. -/
theorem LLFPS3023_integral_diagonal {N : ℕ} (hN : 0 < N) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g LLFPS2005UnitSquare) :
    ∫ z in LLFPS3021DiagonalCells N, g z = ∑ a : Fin N, ∫ t in openCell N a, ∫ s in openCell N a, g (t, s) := by
  have hg' : IntegrableOn g (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) volume := by
    rwa [← LLFPCond_aux_S3021_unit_eq] at hg
  have hint : ∀ a : Fin N, IntegrableOn g (openCell N a ×ˢ openCell N a) volume := fun a =>
    hg'.mono_set (prod_mono (LLFPCond_aux_S3019_subset_unit a) (LLFPCond_aux_S3019_subset_unit a))
  unfold LLFPS3021DiagonalCells
  rw [integral_iUnion_fintype (s := fun a : Fin N => openCell N a ×ˢ openCell N a)
    (fun a => (measurableSet_Ioo).prod measurableSet_Ioo)
    (LLFPCond_aux_S3023_diag_disjoint hN) hint]
  exact Finset.sum_congr rfl fun a _ => setIntegral_prod (μ := volume) (ν := volume) g (hint a)

/-- The off-diagonal cell integrals are the unit-square integral minus the diagonal-cell integral. -/
theorem LLFPS3023_offdiag_sum {N : ℕ} (hN : 0 < N) {g : ℝ × ℝ → ℝ}
    (hg : Integrable g LLFPS2005UnitSquare) :
    ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, ∫ t in openCell N a, ∫ s in openCell N b, g (t, s) =
      ∫ z, g z ∂LLFPS2005UnitSquare - ∫ z in LLFPS3021DiagonalCells N, g z := by
  rw [LLFPS3023_integral_unitSquare hN hg, LLFPS3023_integral_diagonal hN hg]
  have : ∀ a : Fin N, ∑ b : Fin N, (∫ t in openCell N a, ∫ s in openCell N b, g (t, s)) =
      (∫ t in openCell N a, ∫ s in openCell N a, g (t, s)) +
        ∑ b ∈ Finset.univ.erase a, ∫ t in openCell N a, ∫ s in openCell N b, g (t, s) := fun a =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  simp only [this, Finset.sum_add_distrib]
  ring

end Decomposition

section Finite

theorem LLFPCond_aux_S3023_double_sum {N : ℕ} (K : Fin N → Fin N → ℝ) :
    ∑ a, ∑ b, K a b = ∑ a, K a a + ∑ a, ∑ b ∈ Finset.univ.erase a, K a b := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm

theorem LLFPCond_aux_S3023_openCellAverage_ae_step (N : ℕ) (Q : ℝ → ℝ) :
    openCellAverage N Q =ᵐ[unitMeasure]
      step (fun a : Fin N => (N : ℝ) * ∫ t in openCell N a, Q t) := by
  have h1 : openCellAverage N Q =ᵐ[volume] cellAverage N Q := openCellAverage_ae_eq N _
  have h2 : (step fun a : Fin N => (N : ℝ) * ∫ t in openCell N a, Q t) = cellAverage N Q := by
    funext x
    simp only [step, cellAverage]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ∫ t in openCell N i, Q t = ∫ t in cell N i, Q t :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hi]
  rw [h2]
  exact ae_restrict_of_ae h1

/-- **Finite-`ε` summation** (record skeleton step 1-2).  `T a b` stands for `∫_{C_a} ∫_{C_b} log|q(t) - q(s)|`; the hypothesis
`hT` is the (proved, S3-020) per-pair bound `N² T_{ab} ≤ ℓ_ε(|q̄_a - q̄_b|)` for `a ≠ b`, `q̄_a = N ∫_{C_a} q`.  Conclusion:
`F_ε(A_N q) ≤ (L/2)‖A_N q - p‖² - ε(log ε - 1) - ε N ∑_{a ≠ b} T_{ab}`. -/
theorem LLFPS3023_cellFunctional_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (L : ℝ) (p : Fin N → ℝ) (Q : ℝ → ℝ)
    (T : Fin N → Fin N → ℝ)
    (hT : ∀ a b : Fin N, a ≠ b → (N : ℝ) ^ 2 * T a b ≤
      ell ε |(N : ℝ) * (∫ t in openCell N a, Q t) - (N : ℝ) * ∫ s in openCell N b, Q s|) :
    cellFunctional L ε p (openCellAverage N Q) ≤
      L / 2 * (∫ t, (openCellAverage N Q t - step p t) ^ 2 ∂unitMeasure) - ε * (Real.log ε - 1) -
        ε * N * ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, T a b := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set x : Fin N → ℝ := fun a => (N : ℝ) * ∫ t in openCell N a, Q t with hx
  have hae := LLFPCond_aux_S3023_openCellAverage_ae_step N Q
  have hI : (∫ t, ∫ s, ell ε |openCellAverage N Q t - openCellAverage N Q s| ∂unitMeasure ∂unitMeasure) =
      (1 / (N : ℝ)) ^ 2 * ∑ a, ∑ b, ell ε |x a - x b| := by
    rw [← step_pair_integral hN x x (fun u v => ell ε |u - v|)]
    apply integral_congr_ae
    filter_upwards [hae] with t ht
    apply integral_congr_ae
    filter_upwards [hae] with s hs
    rw [ht, hs]
  have hsplit : ∑ a : Fin N, ∑ b : Fin N, ell ε |x a - x b| =
      ∑ a : Fin N, ell ε |x a - x a| + ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, ell ε |x a - x b| :=
    LLFPCond_aux_S3023_double_sum (fun a b => ell ε |x a - x b|)
  have hdiag : ∑ a : Fin N, ell ε |x a - x a| = (N : ℝ) * (Real.log ε - 1) := by
    simp only [sub_self, abs_zero, ell_zero hε, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hoff : (N : ℝ) ^ 2 * ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, T a b ≤
      ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, ell ε |x a - x b| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b hb => hT a b (Finset.mem_erase.mp hb).1.symm
  unfold cellFunctional
  rw [hI]
  set c : ℝ := Real.log ε - 1 with hc
  set Off : ℝ := ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, ell ε |x a - x b| with hOff
  set Sg : ℝ := ∑ a : Fin N, ∑ b ∈ Finset.univ.erase a, T a b with hSg
  have hS : ∑ a : Fin N, ∑ b : Fin N, ell ε |x a - x b| = (N : ℝ) * c + Off := by
    rw [hsplit, hdiag]
  rw [hS]
  have h3 : (N : ℝ) * Sg ≤ Off / N := by
    rw [le_div_iff₀ hNr]
    nlinarith [hoff]
  have h4 : ε * N * ((1 / (N : ℝ)) ^ 2 * ((N : ℝ) * c + Off)) = ε * c + ε * (Off / N) := by
    field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 hε.le
  linarith

end Finite

end LiebLiniger.FixedPeriod.Conditional
