import LiebLiniger.FixedPeriod.PhysicalLabelApproximation
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Concrete S3-005 consumer, pending its exact Approximation prerequisites.
Every real finite exponent r≥1 is retained. The SAME actual labels converge
to the literal classical action-block label. No Lr moment, UI or convergence
assumption is stored or supplied as a target premise. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
open LiebLiniger.FixedPeriod.CellAveragingCandidate

lemma labelQuantile_unifIntegrable_Lr (D : Actions) (hM : 0 < D.mass)
    (r : ℝ) (hr : 1 ≤ r) :
    UnifIntegrable (fun ε : D.GoodEpsilon => D.labelQuantile hM ε)
      (ENNReal.ofReal r) unitMeasure := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hpowers := (D.labelQuantile_power_uniformIntegrable hM r hr).1
  apply unifIntegrable_iff'.mpr
  intro η hη
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff'.mp hpowers
    (η ^ r) (ENNReal.rpow_pos_of_nonneg hη hrpos.le)
  refine ⟨δ, hδ, ?_⟩
  intro ε s hs hμs
  have heq : eLpNorm (fun t => |D.labelQuantile hM ε t| ^ r) 1 (unitMeasure.restrict s) =
      eLpNorm (D.labelQuantile hM ε) (ENNReal.ofReal r) (unitMeasure.restrict s) ^ r := by
    simpa only [Real.norm_eq_abs, one_mul] using
      (eLpNorm_norm_rpow (p := 1) (q := r) (D.labelQuantile hM ε)
        (D.labelQuantile_memLp hM ε (ENNReal.ofReal r)).aestronglyMeasurable.restrict hrpos)
  exact (ENNReal.rpow_le_rpow_iff hrpos).mp (heq ▸ hbound ε s hs hμs)

lemma labelQuantile_ae_tendsto_sequence (D : Actions) (hM : 0 < D.mass)
    (ε : ℕ → D.GoodEpsilon)
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝[>] (0 : ℝ))) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun n => D.labelQuantile hM (ε n) t) atTop (𝓝 (D.classicalLabel hM t)) := by
  filter_upwards [D.labelQuantile_eventually_eq_ae hM] with t ht
  apply tendsto_const_nhds.congr'
  filter_upwards [hε.eventually ht] with n hn
  obtain ⟨hg, heq⟩ := hn
  exact heq.symm

/-- The source label Lr conclusion for every positive-epsilon sequence.
The classical label's genuine Lr membership is earned by Fatou BEFORE Vitali. -/
theorem labelQuantile_sequence_Lr (D : Actions) (hM : 0 < D.mass)
    (r : ℝ) (hr : 1 ≤ r) (ε : ℕ → D.GoodEpsilon)
    (hε : Tendsto (fun n => (ε n).1) atTop (𝓝[>] (0 : ℝ))) :
    MemLp (D.classicalLabel hM) (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun n => lpNorm (D.labelQuantile hM (ε n) - D.classicalLabel hM)
        (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1))) atTop (𝓝 (0 : ℝ)) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hrpos).ne'
  have hptop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hmem (n : ℕ) : MemLp (D.labelQuantile hM (ε n)) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [source_unitMeasure_eq]
    exact D.labelQuantile_memLp hM (ε n) (ENNReal.ofReal r)
  have hnorm (n : ℕ) : lpNorm (D.labelQuantile hM (ε n)) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) ≤ ((2 / D.mass) * D.labelMoment r) ^ r⁻¹ := by
    rw [source_unitMeasure_eq]
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hptop
      (D.labelQuantile_memLp hM (ε n) (ENNReal.ofReal r)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hrpos.le, Real.norm_eq_abs]
    exact Real.rpow_le_rpow
      (integral_nonneg (fun t => Real.rpow_nonneg (abs_nonneg _) r))
      (D.labelQuantile_power_integral_le hM (ε n) r hrpos.le) (inv_nonneg.mpr hrpos.le)
  have hae := D.labelQuantile_ae_tendsto_sequence hM ε hε
  have hmeas (n : ℕ) := (hmem n).aestronglyMeasurable
  have hpmeas := aestronglyMeasurable_of_tendsto_ae atTop hmeas hae
  have hEbound (n : ℕ) : eLpNorm (D.labelQuantile hM (ε n)) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal (((2 / D.mass) * D.labelMoment r) ^ r⁻¹) := by
    rw [← ofReal_lpNorm (hmem n)]
    exact ENNReal.ofReal_le_ofReal (hnorm n)
  have hpbound := Lp.eLpNorm_le_of_ae_tendsto
    (Filter.Eventually.of_forall hEbound) hmeas hpmeas hae
  have hpmem : MemLp (D.classicalLabel hM) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) := hpbound.trans_lt ENNReal.ofReal_lt_top
  have hui : UnifIntegrable (fun n => D.labelQuantile hM (ε n)) (ENNReal.ofReal r)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [source_unitMeasure_eq]
    simpa only [Function.comp_def] using!
      (D.labelQuantile_unifIntegrable_Lr hM r hr).comp ε
  have hpone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr
  have hstrong := tendsto_Lp_finite_of_tendsto_ae hpone hptop hmeas hpmem hui hae
  refine ⟨hpmem, ?_⟩
  simpa only [Function.comp_def, toReal_eLpNorm, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hstrong

/-- The actually realized good-epsilon tail has exactly the original full
positive-epsilon limiting filter after forgetting its proof certificate. -/
lemma goodEpsilon_filter_map (D : Actions) (hM : 0 < D.mass) :
    Filter.map (Subtype.val : D.GoodEpsilon → ℝ)
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) = 𝓝[>] (0 : ℝ) := by
  apply Filter.map_comap_of_mem
  filter_upwards [D.eventually_goodEpsilon hM] with ε hε
  exact ⟨⟨ε, hε⟩, rfl⟩

/-- S3-005 for the full positive-epsilon family on its proved tail, for every
finite real r≥1. The map identity above makes the tail restriction explicit. -/
theorem labelQuantile_Lr_tendsto (D : Actions) (hM : 0 < D.mass) (r : ℝ) (hr : 1 ≤ r) :
    MemLp (D.classicalLabel hM) (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      Tendsto (fun ε : D.GoodEpsilon => lpNorm (D.labelQuantile hM ε - D.classicalLabel hM)
        (ENNReal.ofReal r) (volume.restrict (Ioo (0 : ℝ) 1)))
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (0 : ℝ)) := by
  have hrange : Set.range (Subtype.val : D.GoodEpsilon → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [D.eventually_goodEpsilon hM] with ε hε
    exact ⟨⟨ε, hε⟩, rfl⟩
  letI : NeBot (Filter.comap (Subtype.val : D.GoodEpsilon → ℝ) (𝓝[>] (0 : ℝ))) :=
    Filter.NeBot.comap_of_range_mem (inferInstance : NeBot (𝓝[>] (0 : ℝ))) hrange
  obtain ⟨ε, hε⟩ := exists_seq_tendsto
    (Filter.comap (Subtype.val : D.GoodEpsilon → ℝ) (𝓝[>] (0 : ℝ)))
  have hp := (D.labelQuantile_sequence_Lr hM r hr ε (tendsto_comap_iff.mp hε)).1
  letI : Filter.IsCountablyGenerated
      (Filter.comap (Subtype.val : D.GoodEpsilon → ℝ) (𝓝[>] (0 : ℝ))) :=
    Filter.comap.isCountablyGenerated (𝓝[>] (0 : ℝ))
      (Subtype.val : D.GoodEpsilon → ℝ)
  refine ⟨hp, (Filter.tendsto_iff_seq_tendsto
    (k := Filter.comap (Subtype.val : D.GoodEpsilon → ℝ) (𝓝[>] (0 : ℝ)))).mpr ?_⟩
  intro ε hε
  simpa only [Function.comp_def] using!
    (D.labelQuantile_sequence_Lr hM r hr ε (tendsto_comap_iff.mp hε)).2

end LiebLiniger.FixedPeriod.PhysicalQuantiles.Actions
