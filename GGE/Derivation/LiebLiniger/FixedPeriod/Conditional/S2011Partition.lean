/-
`LLFP-S2-011` (CONDITIONAL node, support-only, no ledger credit), contract-free layer: the increasing step function `p`
of the source (`p = xi_m = 2 pi m / L` on `J_m`, source l.433-437, `sp:eq:labelinterval`) and the facts about it that the
functional `F_{M,p}` needs: `p` is measurable, vanishes off the (pairwise disjoint) intervals `J_m`, equals `xi_m` on `J_m`,
and is in `L^2(0,1)` whenever the polynomial action moments are finite.  (This is the content of the sibling node
`LLFP-S2-008` that the functional needs; it is proved here directly from the definition `LLFPS2009J` of `S2009Core`, for ANY
`E >= 0` with `M = sum E > 0` and `sum xi_m^2 E_m < infinity`; no spectral input, no contract.)
Frozen SHA-256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561.
Aux names `LLFPCond_aux_S2011_*`, headlines `LLFPS2011_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S2009Core

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- The step function `p` of the source: `p = xi_m = 2 pi m / L` on `J_m`, and `0` off `⋃ J_m` (the complement in `(0,1)`
is a null set, the countably many endpoints of the `J_m`). -/
def LLFPS2011P (L : ℝ) (E : ℤ → ℝ) (t : ℝ) : ℝ :=
  ∑' m : ℤ, (LLFPS2009J E m).indicator (fun _ => 2 * Real.pi * (m : ℝ) / L) t

section Partition

variable {E : ℤ → ℝ}

theorem LLFPCond_aux_S2011_tsum_mono (hE : ∀ m, 0 ≤ E m) (hs : Summable E) {s t : Set ℤ} (h : s ⊆ t) :
    ∑' l : s, E l ≤ ∑' l : t, E l := by
  rw [tsum_subtype s E, tsum_subtype t E]
  exact Summable.tsum_le_tsum (fun l => Set.indicator_le_indicator_of_subset h hE l) (hs.indicator s)
    (hs.indicator t)

theorem LLFPCond_aux_S2011_Iic_eq (hs : Summable E) (m : ℤ) :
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
  rw [Summable.tsum_add (hs.indicator _) (hs.indicator _),
    tsum_eq_single (f := ({m} : Set ℤ).indicator E) m (fun l hl => by simp [hl])]
  simp

theorem LLFPCond_aux_S2011_Iic_le (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (m : ℤ) :
    ∑' l : Iic m, E l ≤ ∑' k : ℤ, E k := by
  have := LLFPCond_aux_S2011_tsum_mono hE hs (subset_univ (Iic m))
  rwa [tsum_univ] at this

theorem LLFPCond_aux_S2011_nonneg (hE : ∀ m, 0 ≤ E m) (s : Set ℤ) : 0 ≤ ∑' l : s, E l :=
  tsum_nonneg fun l => hE l

/-- The interval `J_m` has length `E_m / M`. -/
theorem LLFPS2011_volume_J (hs : Summable E) (m : ℤ) :
    volume (LLFPS2009J E m) = ENNReal.ofReal ((∑' k : ℤ, E k)⁻¹ * E m) := by
  rw [LLFPS2009J, Real.volume_Ioo, LLFPCond_aux_S2011_Iic_eq hs m]
  congr 1
  ring

/-- `J_m` lies in `(0,1)` (`E >= 0`). -/
theorem LLFPS2011_J_subset (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k) (m : ℤ) :
    LLFPS2009J E m ⊆ Ioo (0 : ℝ) 1 := by
  have hM0 : 0 ≤ (∑' k : ℤ, E k)⁻¹ := inv_nonneg.2 hM.le
  refine Ioo_subset_Ioo (mul_nonneg hM0 (LLFPCond_aux_S2011_nonneg hE _)) ?_
  calc (∑' k : ℤ, E k)⁻¹ * ∑' l : Iic m, E l ≤ (∑' k : ℤ, E k)⁻¹ * ∑' k : ℤ, E k :=
        mul_le_mul_of_nonneg_left (LLFPCond_aux_S2011_Iic_le hE hs m) hM0
    _ = 1 := inv_mul_cancel₀ hM.ne'

/-- The `J_m` are pairwise disjoint. -/
theorem LLFPS2011_J_disjoint (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k) :
    Pairwise (Function.onFun Disjoint (LLFPS2009J E)) := by
  have hM0 : 0 ≤ (∑' k : ℤ, E k)⁻¹ := inv_nonneg.2 hM.le
  have key : ∀ {m m' : ℤ}, m < m' → Disjoint (LLFPS2009J E m) (LLFPS2009J E m') := by
    intro m m' h
    rw [Set.disjoint_left]
    intro t ht ht'
    have hle : ∑' l : Iic m, E l ≤ ∑' l : Iio m', E l :=
      LLFPCond_aux_S2011_tsum_mono hE hs (fun l (hl : l ≤ m) => lt_of_le_of_lt hl h)
    have := mul_le_mul_of_nonneg_left hle hM0
    exact absurd (lt_trans ht.2 (lt_of_le_of_lt this ht'.1)) (lt_irrefl _)
  intro m m' h
  rcases lt_or_gt_of_ne h with h | h
  · exact key h
  · exact (key h).symm

/-- `p = xi_m` on `J_m` (the intervals are disjoint, so the value is well defined). -/
theorem LLFPS2011_P_eq (L : ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k)
    {m : ℤ} {t : ℝ} (ht : t ∈ LLFPS2009J E m) :
    LLFPS2011P L E t = 2 * Real.pi * (m : ℝ) / L := by
  classical
  unfold LLFPS2011P
  rw [tsum_eq_single m]
  · exact Set.indicator_of_mem ht _
  · intro n hnm
    apply Set.indicator_of_notMem
    intro htn
    exact Set.disjoint_left.1 (LLFPS2011_J_disjoint hE hs hM hnm) htn ht

/-- `p = 0` off `⋃ J_m`. -/
theorem LLFPS2011_P_zero (L : ℝ) {t : ℝ} (ht : t ∉ ⋃ m : ℤ, LLFPS2009J E m) : LLFPS2011P L E t = 0 := by
  have h0 : ∀ m : ℤ, (LLFPS2009J E m).indicator (fun _ => 2 * Real.pi * (m : ℝ) / L) t = 0 := fun m =>
    Set.indicator_of_notMem (fun h => ht (mem_iUnion.2 ⟨m, h⟩)) _
  unfold LLFPS2011P
  simp only [h0, tsum_zero]

theorem LLFPS2011_P_stronglyMeasurable (L : ℝ) (E : ℤ → ℝ) : StronglyMeasurable (LLFPS2011P L E) :=
  StronglyMeasurable.tsum (fun m : ℤ =>
    stronglyMeasurable_const.indicator (show MeasurableSet (LLFPS2009J E m) from measurableSet_Ioo))

theorem LLFPCond_aux_S2011_sq_integrableOn_J (L : ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hM : 0 < ∑' k : ℤ, E k) (m : ℤ) :
    IntegrableOn (fun t : ℝ => LLFPS2011P L E t ^ 2) (LLFPS2009J E m) volume := by
  have hc : IntegrableOn (fun _t : ℝ => (2 * Real.pi * (m : ℝ) / L) ^ 2) (LLFPS2009J E m) volume :=
    integrableOn_const (by rw [LLFPS2011_volume_J hs]; exact ENNReal.ofReal_ne_top)
  refine hc.congr_fun (fun t ht => ?_) measurableSet_Ioo
  simp only [LLFPS2011_P_eq L hE hs hM ht]

theorem LLFPCond_aux_S2011_sq_integral_J (L : ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E)
    (hM : 0 < ∑' k : ℤ, E k) (m : ℤ) :
    (∫ t : ℝ in LLFPS2009J E m, LLFPS2011P L E t ^ 2) =
      (2 * Real.pi * (m : ℝ) / L) ^ 2 * ((∑' k : ℤ, E k)⁻¹ * E m) := by
  have hM0 : 0 ≤ (∑' k : ℤ, E k)⁻¹ := inv_nonneg.2 hM.le
  calc (∫ t : ℝ in LLFPS2009J E m, LLFPS2011P L E t ^ 2)
      = ∫ _t : ℝ in LLFPS2009J E m, (2 * Real.pi * (m : ℝ) / L) ^ 2 :=
        setIntegral_congr_fun (show MeasurableSet (LLFPS2009J E m) from measurableSet_Ioo)
          (fun t ht => by simp only [LLFPS2011_P_eq L hE hs hM ht])
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, LLFPS2011_volume_J hs,
        ENNReal.toReal_ofReal (mul_nonneg hM0 (hE m))]
      ring

/-- **`p in L^2(0,1)`** (the quadratic part of `F_{M,p}` is finite): `p^2` is integrable on `(0,1)` (its integral is
`M^{-1} sum_m xi_m^2 E_m`, block by block `LLFPCond_aux_S2011_sq_integral_J`; only the finiteness is stated). -/
theorem LLFPS2011_P_sq_integrable (L : ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k)
    (hξ : Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m)) :
    Integrable (fun t : ℝ => LLFPS2011P L E t ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hunion : IntegrableOn (fun t : ℝ => LLFPS2011P L E t ^ 2) (⋃ m : ℤ, LLFPS2009J E m) volume := by
    apply integrableOn_iUnion_of_summable_integral_norm
      (fun m : ℤ => LLFPCond_aux_S2011_sq_integrableOn_J L hE hs hM m)
    refine ((hξ.mul_left (∑' k : ℤ, E k)⁻¹).congr (fun m => ?_))
    symm
    calc (∫ t : ℝ in LLFPS2009J E m, ‖LLFPS2011P L E t ^ 2‖)
        = ∫ t : ℝ in LLFPS2009J E m, LLFPS2011P L E t ^ 2 := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun t => Real.norm_of_nonneg (sq_nonneg _))
      _ = _ := LLFPCond_aux_S2011_sq_integral_J L hE hs hM m
      _ = _ := by ring
  have hind : (fun t : ℝ => LLFPS2011P L E t ^ 2) =
      (⋃ m : ℤ, LLFPS2009J E m).indicator (fun t : ℝ => LLFPS2011P L E t ^ 2) := by
    funext t
    by_cases ht : t ∈ ⋃ m : ℤ, LLFPS2009J E m
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, LLFPS2011_P_zero L ht]; norm_num
  have hI : Integrable (fun t : ℝ => LLFPS2011P L E t ^ 2) volume := by
    rw [hind]
    exact hunion.integrable_indicator (MeasurableSet.iUnion (fun _ => measurableSet_Ioo))
  exact hI.restrict

theorem LLFPS2011_P_memLp (L : ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : 0 < ∑' k : ℤ, E k)
    (hξ : Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m)) :
    MemLp (LLFPS2011P L E) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq (LLFPS2011_P_stronglyMeasurable L E).aestronglyMeasurable).2
    (LLFPS2011_P_sq_integrable L hE hs hM hξ)

/-- The first polynomial action moment (`s = 1`) gives the summability of `xi_m^2 E_m` used above. -/
theorem LLFPS2011_xi_sq_summable {L : ℝ} (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m)) :
    Summable (fun m : ℤ => (2 * Real.pi * (m : ℝ) / L) ^ 2 * E m) := by
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (sq_nonneg _) (hE m)) (fun m => ?_) (hMom 1 zero_le_one)
  rw [Real.rpow_one]
  nlinarith [hE m, sq_nonneg (2 * Real.pi * (m : ℝ) / L)]

end Partition

end LiebLiniger.FixedPeriod.Conditional
