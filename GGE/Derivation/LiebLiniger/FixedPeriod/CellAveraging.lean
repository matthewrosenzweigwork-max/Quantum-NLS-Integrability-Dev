import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic

/- UNCOMPILED source reconstruction: S3-017 and S3-018.
   Only literal finite cells and actual integrals occur in the averaging map.
   No assumed conditional-expectation identification or proof placeholders. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- Exact half-open partition of the quantile interval, equal to its open version a.e. -/
def unitMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure]

instance : unitMeasure.WeaklyRegular :=
  Measure.WeaklyRegular.restrict_of_measure_ne_top (by simp)

/-- Cell i=0,...,N-1 corresponds to source cell a=i+1. -/
def cell (N : ℕ) (i : Fin N) : Set ℝ :=
  Ioc ((i : ℕ) / (N : ℝ)) (((i : ℕ) + 1) / (N : ℝ))

def openCell (N : ℕ) (i : Fin N) : Set ℝ :=
  Ioo ((i : ℕ) / (N : ℝ)) (((i : ℕ) + 1) / (N : ℝ))

/-- The actual equal-cell averaging formula. -/
def cellAverage (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, (cell N i).indicator
    (fun _ => (N : ℝ) * ∫ t in cell N i, f t) x

/-- Literal open-cell version from the manuscript. -/
def openCellAverage (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, (openCell N i).indicator
    (fun _ => (N : ℝ) * ∫ t in openCell N i, f t) x

lemma cell_subset_unit {N : ℕ} (hN : 0 < N) (i : Fin N) :
    cell N i ⊆ Ioc (0 : ℝ) 1 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  intro x hx
  have hi : ((i : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.2
  refine ⟨lt_of_le_of_lt (div_nonneg (by positivity) hNr.le) hx.1, ?_⟩
  exact hx.2.trans ((div_le_one hNr).mpr hi)

lemma cell_length {N : ℕ} (hN : 0 < N) (i : Fin N) :
    volume.real (cell N i) = 1 / (N : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [cell, Real.volume_real_Ioc_of_le]
  · ring
  · exact (div_le_div_iff_of_pos_right hNr).mpr (by linarith)

lemma cell_measure_ne_zero {N : ℕ} (hN : 0 < N) (i : Fin N) :
    volume (cell N i) ≠ 0 := by
  intro h
  have hz : volume.real (cell N i) = 0 := by simp [Measure.real, h]
  rw [cell_length hN] at hz
  exact (one_div_pos.mpr (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).ne' hz

lemma cell_measure_ne_top (N : ℕ) (i : Fin N) :
    volume (cell N i) ≠ ∞ := by
  simp [cell, Real.volume_Ioc]

lemma cells_pairwise_disjoint {N : ℕ} (hN : 0 < N) :
    Pairwise (fun i j : Fin N => Disjoint (cell N i) (cell N j)) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hd (i j : Fin N) (hlt : i < j) : Disjoint (cell N i) (cell N j) := by
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hijr : ((i : ℕ) + 1 : ℝ) ≤ j := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    exact (not_lt_of_ge (hxi.2.trans
      ((div_le_div_iff_of_pos_right hNr).mpr hijr))) hxj.1
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hd i j hlt
  · exact (hd j i hgt).symm

lemma iUnion_cells {N : ℕ} (hN : 0 < N) :
    (⋃ i : Fin N, cell N i) = Ioc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · exact iUnion_subset fun i => cell_subset_unit hN i
  · intro x hx
    have hx' : x ∈ Ioc ((0 : ℕ) / (N : ℝ)) ((N : ℕ) / (N : ℝ)) := by
      simpa [Nat.ne_of_gt hN] using hx
    have hm := Ioc_subset_biUnion_Ioc N (fun i : ℕ => (i : ℝ) / N) hx'
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hm
    obtain ⟨hiN, hxi⟩ := mem_iUnion.mp hxi
    apply mem_iUnion.mpr
    refine ⟨⟨i, Finset.mem_range.mp hiN⟩, ?_⟩
    simpa only [cell, Nat.cast_add, Nat.cast_one] using hxi

lemma cellAverage_on_cell {N : ℕ} (hN : 0 < N)
    (f : ℝ → ℝ) (i : Fin N) {x : ℝ} (hx : x ∈ cell N i) :
    cellAverage N f x = (N : ℝ) * ∫ t in cell N i, f t := by
  classical
  rw [cellAverage, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    apply Set.indicator_of_notMem
    intro hxj
    exact Set.disjoint_left.mp (cells_pairwise_disjoint hN hji) hxj hx
  · simp

lemma cellAverage_memLp (N : ℕ) (f : ℝ → ℝ) :
    MemLp (cellAverage N f) 2 unitMeasure := by
  classical
  simpa only [cellAverage] using!
    memLp_finsetSum (p := (2 : ℝ≥0∞)) (μ := unitMeasure) Finset.univ
      (fun i _ => (memLp_const ((N : ℝ) * ∫ t in cell N i, f t)).indicator
        (by exact measurableSet_Ioc))

lemma integrableOn_cell {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : Integrable f unitMeasure) (i : Fin N) :
    IntegrableOn f (cell N i) volume := by
  exact hf.mono_measure (Measure.restrict_mono (cell_subset_unit hN i) le_rfl)

lemma lpNorm_two_eq_sqrt_integral_sq {f : ℝ → ℝ}
    (hf : MemLp f 2 unitMeasure) :
    lpNorm f 2 unitMeasure = Real.sqrt (∫ x, f x ^ 2 ∂unitMeasure) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, Real.sqrt_eq_rpow]
  norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The actual half-open and source open formulas agree outside their finitely
    many endpoints, expressed as a proved Lebesgue-a.e. equality. -/
lemma openCellAverage_ae_eq (N : ℕ) (f : ℝ → ℝ) :
    openCellAverage N f =ᵐ[volume] cellAverage N f := by
  classical
  have heach (i : Fin N) :
      (openCell N i).indicator (fun _ => (N : ℝ) * ∫ t in openCell N i, f t) =ᵐ[volume]
      (cell N i).indicator (fun _ => (N : ℝ) * ∫ t in cell N i, f t) := by
    have hint : (∫ t in openCell N i, f t) = ∫ t in cell N i, f t :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hint]
    exact indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Ioc
  have hall := ae_all_iff.mpr heach
  filter_upwards [hall] with x hx
  exact Finset.sum_congr rfl (fun i _ => hx i)

lemma source_unitMeasure_eq :
    volume.restrict (Ioo (0 : ℝ) 1) = unitMeasure :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc


lemma cell_jensen {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ}
    (hf : MemLp f 2 unitMeasure) (i : Fin N) :
    ((N : ℝ) * ∫ x in cell N i, f x) ^ 2 ≤
      (N : ℝ) * ∫ x in cell N i, f x ^ 2 := by
  have hfi := integrableOn_cell hN (hf.integrable (by norm_num)) i
  have hfi2 := integrableOn_cell hN hf.integrable_sq i
  have hj := (even_two.convexOn_pow (𝕜 := ℝ)).map_set_average_le
    (g := fun x : ℝ => x ^ 2) (f := f)
    (continuous_pow 2).continuousOn isClosed_univ
    (cell_measure_ne_zero hN i) (cell_measure_ne_top N i)
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hfi hfi2
  simpa only [setAverage_eq, cell_length hN i, one_div, inv_inv, smul_eq_mul,
    Function.comp_apply] using hj

lemma integral_cellAverage_sq_cell_le {N : ℕ} (hN : 0 < N)
    {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) (i : Fin N) :
    (∫ x in cell N i, cellAverage N f x ^ 2) ≤ ∫ x in cell N i, f x ^ 2 := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj : ((N : ℝ) * ∫ x in cell N i, f x) ^ 2 / (N : ℝ) ≤
      ∫ x in cell N i, f x ^ 2 := (div_le_iff₀ hNr).mpr
    (by simpa only [mul_comm] using cell_jensen hN hf i)
  calc
    (∫ x in cell N i, cellAverage N f x ^ 2) =
        (1 / (N : ℝ)) * ((N : ℝ) * ∫ x in cell N i, f x) ^ 2 := by
      rw [setIntegral_congr_fun (s := cell N i) (μ := volume) measurableSet_Ioc
        (fun x hx => congrArg (fun v : ℝ => v ^ 2) (cellAverage_on_cell hN f i hx)),
        setIntegral_const, cell_length hN i, smul_eq_mul]
    _ ≤ ∫ x in cell N i, f x ^ 2 := by
      simpa only [div_eq_mul_inv, mul_comm, mul_one, one_mul] using hj

/-- S3-017's squared-energy contraction for the actual finite averaging map. -/
theorem cellAverage_integral_sq_le {N : ℕ} (hN : 0 < N)
    {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) :
    (∫ x, cellAverage N f x ^ 2 ∂unitMeasure) ≤ ∫ x, f x ^ 2 ∂unitMeasure := by
  have hA := (cellAverage_memLp N f).integrable_sq
  have hF := hf.integrable_sq
  change (∫ x in Ioc (0 : ℝ) 1, cellAverage N f x ^ 2) ≤
    ∫ x in Ioc (0 : ℝ) 1, f x ^ 2
  simp only [← iUnion_cells hN]
  rw [integral_iUnion_fintype (s := cell N) (fun _ => measurableSet_Ioc) (cells_pairwise_disjoint hN)
      (fun i => integrableOn_cell hN hA i),
    integral_iUnion_fintype (s := cell N) (fun _ => measurableSet_Ioc) (cells_pairwise_disjoint hN)
      (fun i => integrableOn_cell hN hF i)]
  exact Finset.sum_le_sum (fun i _ => integral_cellAverage_sq_cell_le hN hf i)

/-- S3-017: contraction, with actual MemLp retained in the statement. -/
theorem cellAverage_L2_contraction {N : ℕ} (hN : 0 < N)
    {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) :
    lpNorm (cellAverage N f) 2 unitMeasure ≤ lpNorm f 2 unitMeasure := by
  rw [lpNorm_two_eq_sqrt_integral_sq (cellAverage_memLp N f),
    lpNorm_two_eq_sqrt_integral_sq hf]
  exact Real.sqrt_le_sqrt (cellAverage_integral_sq_le hN hf)

lemma cellAverage_sub {N : ℕ} (hN : 0 < N) {f g : ℝ → ℝ}
    (hf : MemLp f 2 unitMeasure) (hg : MemLp g 2 unitMeasure) :
    cellAverage N (f - g) = cellAverage N f - cellAverage N g := by
  classical
  funext x
  dsimp only [cellAverage, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hfi := integrableOn_cell hN (hf.integrable (by norm_num)) i
  have hgi := integrableOn_cell hN (hg.integrable (by norm_num)) i
  by_cases hx : x ∈ cell N i
  · simp only [Set.indicator_of_mem hx, integral_sub hfi hgi, mul_sub]
  · simp only [Set.indicator_of_notMem hx, sub_zero]

/-- S3-017's difference estimate. -/
theorem cellAverage_L2_difference_contraction {N : ℕ} (hN : 0 < N)
    {f g : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) (hg : MemLp g 2 unitMeasure) :
    lpNorm (cellAverage N f - cellAverage N g) 2 unitMeasure ≤
      lpNorm (f - g) 2 unitMeasure := by
  rw [← cellAverage_sub hN hf hg]
  exact cellAverage_L2_contraction hN (hf.sub hg)


lemma lpNorm_le_of_bound_on_unit {f : ℝ → ℝ} {C : ℝ}
    (hf : MemLp f 2 unitMeasure) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ C) :
    lpNorm f 2 unitMeasure ≤ C := by
  have henergy : (∫ x, f x ^ 2 ∂unitMeasure) ≤ C ^ 2 := by
    calc
      (∫ x in Ioc (0 : ℝ) 1, f x ^ 2) ≤ ∫ _ in Ioc (0 : ℝ) 1, C ^ 2 := by
        apply setIntegral_mono_on hf.integrable_sq (integrable_const _) measurableSet_Ioc
        intro x hx
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (f x)) hC).mpr (hbound x hx)
      _ = C ^ 2 := by simp [Real.volume_real_Ioc]
  rw [lpNorm_two_eq_sqrt_integral_sq hf]
  exact Real.sqrt_le_iff.mpr ⟨hC, henergy⟩

lemma cell_diameter_le {N : ℕ} (hN : 0 < N) (i : Fin N)
    {x y : ℝ} (hx : x ∈ cell N i) (hy : y ∈ cell N i) :
    dist y x ≤ 1 / (N : ℝ) := by
  rw [Real.dist_eq]
  have hw : (((i : ℕ) + 1 : ℝ) / (N : ℝ)) - ((i : ℕ) / (N : ℝ)) =
      1 / (N : ℝ) := by ring
  apply abs_le.mpr
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma cellAverage_sub_point_eq {N : ℕ} (hN : 0 < N) {g : ℝ → ℝ}
    (hg : MemLp g 2 unitMeasure) (i : Fin N) {x : ℝ} (hx : x ∈ cell N i) :
    cellAverage N g x - g x = (N : ℝ) * ∫ y in cell N i, (g y - g x) := by
  have hgi := integrableOn_cell hN (hg.integrable (by norm_num)) i
  have hconst : IntegrableOn (fun _ : ℝ => g x) (cell N i) volume :=
    integrableOn_const (cell_measure_ne_top N i)
  rw [cellAverage_on_cell hN g i hx, integral_sub hgi hconst,
    setIntegral_const, cell_length hN i, smul_eq_mul]
  have hnz : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp

/-- The literal averaging error is bounded by oscillation over one genuine cell. -/
lemma cellAverage_error_le_of_modulus {N : ℕ} (hN : 0 < N)
    {g : ℝ → ℝ} (hg : MemLp g 2 unitMeasure) {η : ℝ} (hη : 0 ≤ η)
    (hmod : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      dist y x ≤ 1 / (N : ℝ) → |g y - g x| ≤ η) :
    ∀ x ∈ Ioc (0 : ℝ) 1, |cellAverage N g x - g x| ≤ η := by
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp ((iUnion_cells hN).symm ▸ hx)
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnorm : ‖∫ y in cell N i, (g y - g x)‖ ≤ η * (1 / (N : ℝ)) := by
    rw [← cell_length hN i]
    apply norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.mpr (cell_measure_ne_top N i))
    intro y hy
    have hyu := cell_subset_unit hN i hy
    simpa only [Real.norm_eq_abs] using
      hmod x ⟨hx.1.le, hx.2⟩ y ⟨hyu.1.le, hyu.2⟩ (cell_diameter_le hN i hxi hy)
  rw [cellAverage_sub_point_eq hN hg i hxi, ← Real.norm_eq_abs,
    norm_mul, Real.norm_eq_abs, abs_of_pos hNr]
  calc
    (N : ℝ) * ‖∫ y in cell N i, (g y - g x)‖ ≤ (N : ℝ) * (η * (1 / (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hnorm hNr.le
    _ = η := by field_simp

/-- First stage of S3-018: uniform continuity on the actual compact interval. -/
theorem cellAverage_continuous_tendsto_L2 {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) (hg2 : MemLp g 2 unitMeasure) :
    Tendsto (fun N : ℕ => lpNorm (cellAverage N g - g) 2 unitMeasure) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    exact Filter.Eventually.of_forall (fun N => hc.trans_le lpNorm_nonneg)
  · intro η hη
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hg) (η / 2) (half_pos hη)
    have hsmall : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < δ :=
      tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hδ
    filter_upwards [Filter.eventually_gt_atTop 0, hsmall] with N hN hmesh
    have hbound : ∀ x ∈ Ioc (0 : ℝ) 1, |cellAverage N g x - g x| ≤ η / 2 := by
      apply cellAverage_error_le_of_modulus hN hg2 (half_pos hη).le
      intro x hx y hy hxy
      have hclose := hδg y hy x hx (hxy.trans_lt hmesh)
      exact (by simpa only [Real.dist_eq] using hclose.le)
    have hnorm := lpNorm_le_of_bound_on_unit ((cellAverage_memLp N g).sub hg2)
      (half_pos hη).le hbound
    exact hnorm.trans_lt (half_lt_self hη)

/-- S3-018: the actual cell averages converge for every L2 function. The proof
    chooses a continuous approximation first, then chooses the mesh size. -/
theorem cellAverage_tendsto_L2 {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) :
    Tendsto (fun N : ℕ => lpNorm (cellAverage N f - f) 2 unitMeasure) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro c hc
    exact Filter.Eventually.of_forall (fun N => hc.trans_le lpNorm_nonneg)
  · intro η hη
    have hη4 : 0 < η / 4 := by positivity
    obtain ⟨g, hg, hg2⟩ := hf.exists_boundedContinuous_eLpNorm_sub_le
      (by norm_num) (ENNReal.ofReal_pos.mpr hη4).ne'
    have happrox : lpNorm (f - (g : ℝ → ℝ)) 2 unitMeasure ≤ η / 4 := by
      have ht := ENNReal.toReal_mono (by simp) hg
      simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hη4.le] using ht
    have hcont := cellAverage_continuous_tendsto_L2 g.continuous.continuousOn hg2
    have hsmall : ∀ᶠ N in atTop,
        lpNorm (cellAverage N (g : ℝ → ℝ) - (g : ℝ → ℝ)) 2 unitMeasure < η / 4 :=
      hcont.eventually_lt_const hη4
    filter_upwards [Filter.eventually_gt_atTop 0, hsmall] with N hN hgN
    have htriangle1 := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
      (h := f) (cellAverage_memLp N f) (cellAverage_memLp N (g : ℝ → ℝ)) (by norm_num)
    have htriangle2 := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub
      (h := f) (cellAverage_memLp N (g : ℝ → ℝ)) hg2 (by norm_num)
    have hcontract := cellAverage_L2_difference_contraction hN hf hg2
    have hsym : lpNorm ((g : ℝ → ℝ) - f) 2 unitMeasure =
        lpNorm (f - (g : ℝ → ℝ)) 2 unitMeasure := lpNorm_sub_comm _ _ _ _
    rw [hsym] at htriangle2
    linarith only [htriangle1, htriangle2, hcontract, happrox, hgN, hη]

/-- Immediate source consumer: no nestedness of partitions is needed. -/
theorem cellAverage_tendsto_L2_comp {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {f : ℝ → ℝ} (hf : MemLp f 2 unitMeasure) :
    Tendsto (fun i => lpNorm (cellAverage (N i) f - f) 2 unitMeasure) l (𝓝 0) :=
  (cellAverage_tendsto_L2 hf).comp hN

lemma openCellAverage_memLp (N : ℕ) (f : ℝ → ℝ) :
    MemLp (openCellAverage N f) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [source_unitMeasure_eq]
  exact (cellAverage_memLp N f).ae_eq (ae_restrict_of_ae (openCellAverage_ae_eq N f).symm)

lemma openCellAverage_sub_lpNorm_eq (N : ℕ) (f : ℝ → ℝ) :
    lpNorm (openCellAverage N f - f) 2 unitMeasure =
      lpNorm (cellAverage N f - f) 2 unitMeasure := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  congr 1
  have hA : openCellAverage N f =ᵐ[unitMeasure] cellAverage N f :=
    ae_restrict_of_ae (openCellAverage_ae_eq N f)
  apply eLpNorm_congr_ae
  filter_upwards [hA] with x hx
  exact congrArg (fun v : ℝ => v - f x) hx

/-- S3-018 for exactly the source's open cells and source interval measure. -/
theorem source_cellAverage_tendsto_L2 {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Tendsto (fun N : ℕ =>
      lpNorm (openCellAverage N f - f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 0) := by
  rw [source_unitMeasure_eq] at hf ⊢
  simpa only [openCellAverage_sub_lpNorm_eq] using cellAverage_tendsto_L2 hf

/-- The recovery averages at the actual diverging particle counts converge. -/
theorem source_cellAverage_tendsto_L2_comp {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Tendsto (fun i =>
      lpNorm (openCellAverage (N i) f - f) 2 (volume.restrict (Ioo (0 : ℝ) 1))) l (𝓝 0) :=
  (source_cellAverage_tendsto_L2 hf).comp hN

end LiebLiniger.FixedPeriod.CellAveragingCandidate
