/-
`LLFP-S2-010` (CONDITIONAL node, support-only, no ledger credit), contract-free layer: the step function `p` and the
fact that the label intervals `J_m = (M^{-1} sum_{l<m} E_l, M^{-1} sum_{l<=m} E_l)` (source l.433-437,
`sp:eq:labelinterval`) are pairwise disjoint, have length `E_m / M`, lie in `(0,1)` and cover `(0,1)` up to a Lebesgue null set.
(This is the content of the sibling node `LLFP-S2-008` that the quantile identity needs; it is proved here directly from the
definition of `J_m` of `S2009Core`, for ANY nonnegative summable `E` with `M = sum E > 0`; no spectral input, no contract.)
Frozen SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
Aux names `LLFPCond_aux_S2010_*`, headlines `LLFPS2010_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2009Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- The increasing step function `p` of the source: `p = xi_m = 2 pi m / L` on `J_m` (and the junk value `0` outside the
union of the `J_m`, which is a null subset of `(0,1)` together with the endpoints, see `LLFPS2010_ae_mem_iUnion`). -/
def LLFPS2010P (L : ℝ) (E : ℤ → ℝ) (t : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ m : ℤ, t ∈ LLFPS2009J E m then 2 * Real.pi * (h.choose : ℝ) / L else 0

section Partition

variable {E : ℤ → ℝ}

theorem LLFPCond_aux_S2010_tsum_mono (hE : ∀ m, 0 ≤ E m) (hs : Summable E) {s t : Set ℤ} (h : s ⊆ t) :
    ∑' l : s, E l ≤ ∑' l : t, E l := by
  rw [tsum_subtype s E, tsum_subtype t E]
  exact Summable.tsum_le_tsum (fun l => Set.indicator_le_indicator_of_subset h hE l) (hs.indicator s)
    (hs.indicator t)

theorem LLFPCond_aux_S2010_Iic_eq (hs : Summable E) (m : ℤ) :
    ∑' l : Iic m, E l = ∑' l : Iio m, E l + E m := by
  have h : (Iic m).indicator E = (Iio m).indicator E + ({m} : Set ℤ).indicator E := by
    funext l
    by_cases h1 : l < m
    · simp [h1, h1.le, h1.ne]
    · by_cases h2 : l = m
      · subst h2; simp
      · have h3 : ¬ l ≤ m := fun h => h1 (lt_of_le_of_ne h h2)
        simp [h1, h2, h3]
  rw [tsum_subtype, tsum_subtype]
  simp only [h, Pi.add_apply]
  rw [Summable.tsum_add (hs.indicator _) (hs.indicator _), tsum_eq_single (f := ({m} : Set ℤ).indicator E) m (fun l hl => by simp [hl])]
  simp

theorem LLFPCond_aux_S2010_Iic_le (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (m : ℤ) :
    ∑' l : Iic m, E l ≤ ∑' k : ℤ, E k := by
  have := LLFPCond_aux_S2010_tsum_mono hE hs (subset_univ (Iic m))
  rwa [tsum_univ] at this

theorem LLFPCond_aux_S2010_nonneg (hE : ∀ m, 0 ≤ E m) (s : Set ℤ) : 0 ≤ ∑' l : s, E l :=
  tsum_nonneg fun l => hE l

/-- The interval `J_m` has length `E_m / M`. -/
theorem LLFPCond_aux_S2010_volume_J (_hE : ∀ m, 0 ≤ E m) (hs : Summable E) (m : ℤ) :
    volume (LLFPS2009J E m) = ENNReal.ofReal ((∑' k : ℤ, E k)⁻¹ * E m) := by
  rw [LLFPS2009J, Real.volume_Ioo, LLFPCond_aux_S2010_Iic_eq hs m]
  congr 1
  ring

/-- `J_m` lies in `(0,1)` (`E >= 0`). -/
theorem LLFPCond_aux_S2010_J_subset (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k) (m : ℤ) :
    LLFPS2009J E m ⊆ Ioo (0 : ℝ) 1 := by
  have hM0 : 0 ≤ (∑' k : ℤ, E k)⁻¹ := inv_nonneg.2 hM.le
  refine Ioo_subset_Ioo (mul_nonneg hM0 (LLFPCond_aux_S2010_nonneg hE _)) ?_
  calc (∑' k : ℤ, E k)⁻¹ * ∑' l : Iic m, E l ≤ (∑' k : ℤ, E k)⁻¹ * ∑' k : ℤ, E k :=
        mul_le_mul_of_nonneg_left (LLFPCond_aux_S2010_Iic_le hE hs m) hM0
    _ = 1 := inv_mul_cancel₀ hM.ne'

/-- The `J_m` are pairwise disjoint. -/
theorem LLFPS2010_J_disjoint (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k) :
    Pairwise (Function.onFun Disjoint (LLFPS2009J E)) := by
  have hM0 : 0 ≤ (∑' k : ℤ, E k)⁻¹ := inv_nonneg.2 hM.le
  have key : ∀ {m m' : ℤ}, m < m' → Disjoint (LLFPS2009J E m) (LLFPS2009J E m') := by
    intro m m' h
    rw [Set.disjoint_left]
    intro t ht ht'
    have hle : ∑' l : Iic m, E l ≤ ∑' l : Iio m', E l :=
      LLFPCond_aux_S2010_tsum_mono hE hs (fun l (hl : l ≤ m) => lt_of_le_of_lt hl h)
    have := mul_le_mul_of_nonneg_left hle hM0
    exact absurd (lt_trans ht.2 (lt_of_le_of_lt this ht'.1)) (lt_irrefl _)
  intro m m' h
  rcases lt_or_gt_of_ne h with h | h
  · exact key h
  · exact (key h).symm

/-- `p = xi_m` on `J_m` (the intervals are disjoint, so the value is well defined). -/
theorem LLFPS2010_P_eq (L : ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k)
    {m : ℤ} {t : ℝ} (ht : t ∈ LLFPS2009J E m) :
    LLFPS2010P L E t = 2 * Real.pi * (m : ℝ) / L := by
  have h : ∃ m : ℤ, t ∈ LLFPS2009J E m := ⟨m, ht⟩
  have hc : h.choose = m := by
    by_contra hne
    exact Set.disjoint_left.1 (LLFPS2010_J_disjoint hE hs hM hne) h.choose_spec ht
  classical
  simp only [LLFPS2010P, h, hc, dite_true]

/-- The `J_m` cover `(0,1)` up to a Lebesgue null set: their lengths `E_m / M` add up to `1`. -/
theorem LLFPS2010_ae_mem_iUnion (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∃ m : ℤ, t ∈ LLFPS2009J E m := by
  have hM0 : 0 ≤ (∑' k : ℤ, E k)⁻¹ := inv_nonneg.2 hM.le
  have hsub : (⋃ m : ℤ, LLFPS2009J E m) ⊆ Ioo (0 : ℝ) 1 :=
    iUnion_subset fun m => LLFPCond_aux_S2010_J_subset hE hs hM m
  have hmeas : ∀ m : ℤ, MeasurableSet (LLFPS2009J E m) := fun m => measurableSet_Ioo
  have hvol : volume (⋃ m : ℤ, LLFPS2009J E m) = 1 := by
    rw [measure_iUnion (LLFPS2010_J_disjoint hE hs hM) hmeas,
      tsum_congr (LLFPCond_aux_S2010_volume_J hE hs),
      ← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg hM0 (hE m)) (hs.mul_left _), tsum_mul_left,
      inv_mul_cancel₀ hM.ne', ENNReal.ofReal_one]
  have hnull : volume (Ioo (0 : ℝ) 1 \ ⋃ m : ℤ, LLFPS2009J E m) = 0 := by
    rw [measure_sdiff hsub (MeasurableSet.iUnion hmeas).nullMeasurableSet (by rw [hvol]; exact ENNReal.one_ne_top),
      hvol, Real.volume_Ioo]
    simp
  have h1 := (measure_eq_zero_iff_ae_notMem.1 hnull)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h1] with t ht hmem
  by_contra hno
  exact ht ⟨hmem, by simpa [mem_iUnion] using hno⟩

/-- Countable-union step: a property holding almost everywhere on every `J_m` holds almost everywhere on `(0,1)`
(the exceptional sets, together with the null set of endpoints, are countably many null sets). -/
theorem LLFPS2010_ae_of_forall_J (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k)
    {P : ℝ → Prop} (h : ∀ m : ℤ, ∀ᵐ t ∂(volume.restrict (LLFPS2009J E m)), P t) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), P t := by
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ m : ℤ, t ∈ LLFPS2009J E m → P t := by
    rw [ae_all_iff]
    intro m
    exact (ae_restrict_iff' measurableSet_Ioo).1 (h m)
  filter_upwards [ae_restrict_of_ae hall, LLFPS2010_ae_mem_iUnion hE hs hM] with t h1 h2
  obtain ⟨m, hm⟩ := h2
  exact h1 m hm

end Partition

end LiebLiniger.FixedPeriod.Conditional
