import LiebLiniger.FixedPeriod.PhysicalQuantileCore
import Mathlib.MeasureTheory.Measure.Real

 


set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Topology ENNReal
namespace LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.CellAveragingCandidate

/-- Union of exactly the selected original equal cells, with their original
half-open endpoint convention. -/
def selectedCellUnion {N : ℕ} (S : Finset (Fin N)) : Set ℝ :=
  ⋃ i ∈ S, cell N i

lemma selectedCellUnion_subset_unit {N : ℕ} (hN : 0 < N)
    (S : Finset (Fin N)) : selectedCellUnion S ⊆ Ioc (0 : ℝ) 1 := by
  exact iUnion₂_subset (fun i _ => cell_subset_unit hN i)

lemma selectedCellUnion_measurable {N : ℕ} (S : Finset (Fin N)) :
    MeasurableSet (selectedCellUnion S) :=
  Finset.measurableSet_biUnion S (fun _ _ => measurableSet_Ioc)

lemma selectedCellUnion_measure_ne_top {N : ℕ} (hN : 0 < N)
    (S : Finset (Fin N)) : volume (selectedCellUnion S) ≠ ∞ := by
  apply ne_of_lt
  exact (measure_mono (selectedCellUnion_subset_unit hN S)).trans_lt (by simp)

lemma selectedCellUnion_volume_real {N : ℕ} (hN : 0 < N)
    (S : Finset (Fin N)) :
    volume.real (selectedCellUnion S) = (S.card : ℝ) / (N : ℝ) := by
  classical
  have hd : Set.Pairwise (↑S) (Function.onFun Disjoint (cell N)) := by
    intro i _ j _ hij
    exact cells_pairwise_disjoint hN hij
  change volume.real (⋃ i ∈ S, cell N i) = _
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc)
    (fun i _ => cell_measure_ne_top N i)]
  simp only [cell_length hN, Finset.sum_const, nsmul_eq_mul]
  ring

/-- A complex test of the actual step function is integrable on each original
cell, because it is exactly constant there. This requires neither Borelness nor
boundedness outside the finite set of actual roots. -/
lemma step_comp_complex_integrableOn_cell {N : ℕ} (hN : 0 < N)
    (v : Fin N → ℝ) (F : ℝ → ℂ) (i : Fin N) :
    IntegrableOn (fun t => F (step v t)) (cell N i) volume := by
  have hc : IntegrableOn (fun _ : ℝ => F (v i)) (cell N i) volume :=
    integrableOn_const (cell_measure_ne_top N i)
  exact hc.congr_fun (fun t ht => by rw [step_on_cell hN v i ht]) measurableSet_Ioc

/-- Exact complex-valued integral over any selected original cells. The same
roots and the same cell indices occur on both sides, including an empty set. -/
theorem selectedCellUnion_complex_integral {N : ℕ} (hN : 0 < N)
    (v : Fin N → ℝ) (F : ℝ → ℂ) (S : Finset (Fin N)) :
    IntegrableOn (fun t => F (step v t)) (selectedCellUnion S) volume ∧
      (∫ t in selectedCellUnion S, F (step v t)) =
        (1 / (N : ℝ)) • ∑ i ∈ S, F (v i) := by
  classical
  have hd : Set.Pairwise (↑S) (Function.onFun Disjoint (cell N)) := by
    intro i _ j _ hij
    exact cells_pairwise_disjoint hN hij
  have hf : ∀ i ∈ S, IntegrableOn (fun t => F (step v t)) (cell N i) volume :=
    fun i _ => step_comp_complex_integrableOn_cell hN v F i
  have hint : IntegrableOn (fun t => F (step v t)) (selectedCellUnion S) volume :=
    integrableOn_finset_iUnion.2 hf
  refine ⟨hint, ?_⟩
  change (∫ t in ⋃ i ∈ S, cell N i, F (step v t)) = _
  rw [integral_biUnion_finset (s := cell N) (μ := volume)
      (f := fun t : ℝ => F (step v t)) S (fun _ _ => measurableSet_Ioc) hd hf,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [setIntegral_congr_fun (s := cell N i) (μ := volume) measurableSet_Ioc
    (fun t ht => congrArg F (step_on_cell hN v i ht)), setIntegral_const, cell_length hN]

/-- A source interval on which the actual label step equals a fixed label is
exactly its selected-cell union a.e., once the actual endpoint-count identity
has been earned. This is a finite-measure comparison, not an assumed partition. -/
lemma selectedCellUnion_ae_eq_of_label_interval {N : ℕ} (hN : 0 < N)
    (labels : Fin N → ℝ) (label : ℝ) (B : Set ℝ)
    (hBm : MeasurableSet B) (hBu : B ⊆ Ioc (0 : ℝ) 1)
    (hlabel : ∀ t ∈ B, step labels t = label)
    (hvol : volume.real B =
      ((Finset.univ.filter (fun i => labels i = label)).card : ℝ) / (N : ℝ)) :
    B =ᵐ[volume] selectedCellUnion (Finset.univ.filter (fun i => labels i = label)) := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun i => labels i = label)
  have hsub : B ⊆ selectedCellUnion S := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_cells hN).symm ▸ hBu ht)
    have heq : labels i = label := (step_on_cell hN labels i hi).symm.trans (hlabel t ht)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, hi⟩
  have hBfin : volume B ≠ ∞ :=
    ne_of_lt ((measure_mono hBu).trans_lt (by simp))
  have hCfin := selectedCellUnion_measure_ne_top hN S
  have hreal : volume.real (selectedCellUnion S) = volume.real B :=
    (selectedCellUnion_volume_real hN S).trans hvol.symm
  have hmeasure : volume (selectedCellUnion S) = volume B :=
    (measureReal_eq_measureReal_iff hCfin hBfin).mp hreal
  exact ae_eq_of_subset_of_measure_ge hsub hmeasure.le hBm.nullMeasurableSet hCfin

end LiebLiniger.FixedPeriod.PhysicalQuantiles
